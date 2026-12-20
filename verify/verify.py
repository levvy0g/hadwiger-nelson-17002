"""Exact verification of the periodic partial six-coloring by Levy Ezra."""
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")
sys.dont_write_bytecode = True
import void_map

INT_RE = re.compile(r"[+-]?[0-9]+\Z")
UINT_RE = re.compile(r"[0-9]+\Z")


class AuditError(Exception):
    pass


def rat(x, what: str) -> Fraction:
    if type(x) is bool or isinstance(x, float):
        raise AuditError(f"{what}: float/bool {x!r} rejected")
    if type(x) is int:
        return Fraction(x)
    if isinstance(x, list):
        raise AuditError(f"{what}: Q(sqrt D) number {x!r} -- this audit handles rationals only")
    if not isinstance(x, str):
        raise AuditError(f"{what}: expected int or 'p/q', got {type(x).__name__}")
    num, sep, den = x.partition("/")
    if not INT_RE.match(num) or (sep and not UINT_RE.match(den)):
        raise AuditError(f"{what}: not an exact rational {x!r}")
    d = int(den) if sep else 1
    if d == 0:
        raise AuditError(f"{what}: zero denominator")
    return Fraction(int(num), d)


# ============================================================================ model


class Piece:
    __slots__ = ("idx", "cell", "color", "V", "own_e", "own_v", "area2", "bb")


class Inst:
    """Piece translated by pU + qW (integer coordinates, units 1/S)."""
    __slots__ = ("P", "pq", "V", "E", "bb", "owner", "color")

    def __init__(self, P: Piece, pq, t):
        self.P, self.pq = P, pq
        self.V = [(x + t[0], y + t[1]) for x, y in P.V]
        n = len(self.V)
        self.E = [(self.V[i][0], self.V[i][1], self.V[(i + 1) % n][0] - self.V[i][0],
                   self.V[(i + 1) % n][1] - self.V[i][1]) for i in range(n)]
        self.bb = (P.bb[0] + t[0], P.bb[1] + t[0], P.bb[2] + t[1], P.bb[3] + t[1])
        self.owner = (P.cell, pq[0], pq[1])
        self.color = P.color


def cross3(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def isqrt_up(n: int) -> int:
    r = isqrt(n)
    return r if r * r == n else r + 1


def sqrt_bounds(fr: Fraction, digits: int = 12):
    """Rigorous decimal bounds lo <= sqrt(fr) <= hi."""
    scale = 10 ** digits
    v = fr.numerator * scale * scale
    lo = isqrt(v // fr.denominator)
    exact = lo * lo * fr.denominator == v
    return Fraction(lo, scale), Fraction(lo if exact else lo + 1, scale)


def fmt_bounds(fr: Fraction, digits: int = 12) -> str:
    lo, hi = sqrt_bounds(fr, digits)
    return f"[{float(lo):.{digits}f}, {float(hi):.{digits}f}]"


class Model:
    def __init__(self, out: dict):
        if not isinstance(out, dict):
            raise AuditError("candidate must be a dict")
        fld = out.get("field")
        if fld not in (None, {}) and not (isinstance(fld, dict) and fld.get("sqrt", 1) == 1):
            raise AuditError(f"field {fld!r}: only Q is supported by this audit")
        lat = out.get("lattice")
        if not (isinstance(lat, list) and len(lat) == 2 and all(isinstance(v, list) and len(v) == 2 for v in lat)):
            raise AuditError("lattice must be [[ux, uy], [wx, wy]]")
        Uq = [rat(c, "lattice") for c in lat[0]]
        Wq = [rat(c, "lattice") for c in lat[1]]
        cells = out.get("cells")
        if not isinstance(cells, list) or not cells:
            raise AuditError("cells must be a non-empty list")
        raw = []
        self.cell_color = []
        for ci, c in enumerate(cells):
            col = c.get("color") if isinstance(c, dict) else None
            if type(col) is not int or not 0 <= col <= 7:
                raise AuditError(f"cell {ci}: bad colour {col!r}")
            self.cell_color.append(col)
            plist = c.get("pieces") or [{k: c[k] for k in ("polygon", "own_edges", "own_vertices") if k in c}]
            for pj, pc in enumerate(plist):
                poly = pc.get("polygon")
                if not isinstance(poly, list) or len(poly) < 3:
                    raise AuditError(f"cell {ci} piece {pj}: polygon needs >= 3 vertices")
                V = []
                for v in poly:
                    if not (isinstance(v, list) and len(v) == 2):
                        raise AuditError(f"cell {ci} piece {pj}: vertex must be [x, y]")
                    V.append((rat(v[0], "x"), rat(v[1], "y")))
                n = len(V)
                oe, ov = pc.get("own_edges"), pc.get("own_vertices")
                for name, lst in (("own_edges", oe), ("own_vertices", ov)):
                    if lst is not None and (not isinstance(lst, list) or len(lst) != n
                                            or any(type(b) is not bool for b in lst)):
                        raise AuditError(f"cell {ci} piece {pj}: {name} must be {n} booleans")
                raw.append((ci, pj, V, list(oe or [False] * n), list(ov or [False] * n)))
        self.forb_q = {}
        rf = out.get("forbidden") or {}
        if not isinstance(rf, dict):
            raise AuditError("forbidden must be a dict colour -> distance^2")
        used = sorted(set(self.cell_color) - {0})
        for k in rf:
            if not str(k).lstrip("-").isdigit() or int(k) not in used:
                raise AuditError(f"forbidden distance for an unused colour {k!r}")
        for col in used:
            q = rat(rf.get(str(col), rf.get(col, 1)), f"forbidden[{col}]")
            if q <= 0:
                raise AuditError(f"forbidden[{col}] must be > 0")
            self.forb_q[col] = q
        # ---- integer scaling
        S = 1
        for f in Uq + Wq + [x for _, _, V, _, _ in raw for p in V for x in p]:
            S = S * f.denominator // gcd(S, f.denominator)
        self.S = S
        self.U = (int(Uq[0] * S), int(Uq[1] * S))
        self.W = (int(Wq[0] * S), int(Wq[1] * S))
        self.det = self.U[0] * self.W[1] - self.U[1] * self.W[0]
        if self.det == 0:
            raise AuditError("degenerate lattice")
        self.pieces = []
        for ci, pj, V, oe, ov in raw:
            P = Piece()
            P.idx, P.cell, P.color = len(self.pieces), ci, self.cell_color[ci]
            P.V = [(int(x * S), int(y * S)) for x, y in V]
            P.own_e, P.own_v = oe, ov
            P.area2 = sum(P.V[i][0] * P.V[(i + 1) % len(V)][1] - P.V[(i + 1) % len(V)][0] * P.V[i][1]
                          for i in range(len(V)))
            xs, ys = [p[0] for p in P.V], [p[1] for p in P.V]
            P.bb = (min(xs), max(xs), min(ys), max(ys))
            self.pieces.append(P)
        self.Rv = isqrt_up(max(x * x + y * y for P in self.pieces for x, y in P.V))
        self.forb_S2 = {c: q * S * S for c, q in self.forb_q.items()}   # forbidden distance^2 in units 1/S^2
        self._inst = {}

    def t(self, p, q):
        return (p * self.U[0] + q * self.W[0], p * self.U[1] + q * self.W[1])

    def pq_range(self, reach: int):
        """(p, q) with |pU + qW| <= reach (units 1/S), independently bounded, unioned with [-2, 2]^2."""
        nU = isqrt_up(self.U[0] ** 2 + self.U[1] ** 2)
        nW = isqrt_up(self.W[0] ** 2 + self.W[1] ** 2)
        ad = abs(self.det)
        P = max(2, -(-reach * nW // ad))
        Q = max(2, -(-reach * nU // ad))
        return [(p, q) for p in range(-P, P + 1) for q in range(-Q, Q + 1)]

    def instances(self, reach: int):
        if reach not in self._inst:
            self._inst[reach] = [Inst(P, pq, self.t(*pq)) for pq in self.pq_range(reach) for P in self.pieces]
        return self._inst[reach]


# ============================================================================ exact geometry


def interiors_disjoint(A, B) -> bool:
    """Convex polygons (CCW): interiors disjoint <=> some edge normal of A or B separates them weakly."""
    for V in (A, B):
        n = len(V)
        for i in range(n):
            ax, ay = V[i]
            nx, ny = V[(i + 1) % n][1] - ay, ax - V[(i + 1) % n][0]
            pa = [nx * x + ny * y for x, y in A]
            pb = [nx * x + ny * y for x, y in B]
            if max(pa) <= min(pb) or max(pb) <= min(pa):
                return True
    return False


def closed_disjoint(A, B) -> bool:
    for V in (A, B):
        n = len(V)
        for i in range(n):
            ax, ay = V[i]
            nx, ny = V[(i + 1) % n][1] - ay, ax - V[(i + 1) % n][0]
            pa = [nx * x + ny * y for x, y in A]
            pb = [nx * x + ny * y for x, y in B]
            if max(pa) < min(pb) or max(pb) < min(pa):
                return True
    return False


def pt_seg_d2(p, a, b) -> Fraction:
    abx, aby = b[0] - a[0], b[1] - a[1]
    apx, apy = p[0] - a[0], p[1] - a[1]
    t = apx * abx + apy * aby
    L = abx * abx + aby * aby
    if t <= 0:
        return Fraction(apx * apx + apy * apy)
    if t >= L:
        return Fraction((p[0] - b[0]) ** 2 + (p[1] - b[1]) ** 2)
    return Fraction((apx * apx + apy * apy) * L - t * t, L)


def min_d2(A, B):
    """(squared distance, witness) between closed convex polygons."""
    if not closed_disjoint(A, B):
        return Fraction(0), ("touch", None, None)
    best, wit = None, None
    for X, Y, tag in ((A, B, "A-vertex/B-edge"), (B, A, "B-vertex/A-edge")):
        m = len(Y)
        for i, p in enumerate(X):
            for j in range(m):
                d = pt_seg_d2(p, Y[j], Y[(j + 1) % m])
                if best is None or d < best:
                    best, wit = d, (tag, i, j)
    return best, wit


def max_d2(VA, VB) -> tuple:
    best, wit = -1, None
    for i, a in enumerate(VA):
        for j, b in enumerate(VB):
            d = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
            if d > best:
                best, wit = d, (i, j)
    return best, wit


def classify(inst: Inst, X: int, Y: int, den: int):
    """Exact location of the point (X/den, Y/den) w.r.t. the closed convex instance:
    None (outside) | ('I',) | ('E', k) | ('V', k)."""
    zeros = []
    for k, (ax, ay, ex, ey) in enumerate(inst.E):
        c = ex * (Y - ay * den) - ey * (X - ax * den)
        if c < 0:
            return None
        if c == 0:
            zeros.append(k)
    if not zeros:
        return ("I",)
    n = len(inst.V)
    for k in zeros:
        for v in (k, (k + 1) % n):
            vx, vy = inst.V[v]
            if X == vx * den and Y == vy * den:
                return ("V", v)
    return ("E", zeros[0])


def owners_of(cands, X, Y, den):
    containing = []
    for inst in cands:
        if X < inst.bb[0] * den or X > inst.bb[1] * den or Y < inst.bb[2] * den or Y > inst.bb[3] * den:
            continue
        loc = classify(inst, X, Y, den)
        if loc is not None:
            containing.append((inst, loc))
    ids = {inst.owner for inst, _ in containing}
    if len(ids) == 1:                       # surrounded only by pieces of one cell instance
        return ids, containing
    own = set()
    for inst, loc in containing:
        if loc[0] == "I" or (loc[0] == "E" and inst.P.own_e[loc[1]]) or (loc[0] == "V" and inst.P.own_v[loc[1]]):
            own.add(inst.owner)
    return own, containing


# ============================================================================ checks


def check_convexity(M: Model, rep: dict, fails: list):
    bad = []
    for P in M.pieces:
        V, n = P.V, len(P.V)
        if len(set(V)) != n:
            bad.append({"piece": P.idx, "cell": P.cell, "why": f"repeated vertices ({n - len(set(V))} duplicates)"})
            continue
        ok = True
        for i in range(n):
            a, b = V[i], V[(i + 1) % n]
            for j in range(n):
                if j in (i, (i + 1) % n):
                    continue
                if cross3(a, b, V[j]) <= 0:
                    bad.append({"piece": P.idx, "cell": P.cell, "why": f"vertex {j} not strictly left of edge {i}"})
                    ok = False
                    break
            if not ok:
                break
        if ok and P.area2 <= 0:
            bad.append({"piece": P.idx, "cell": P.cell, "why": "non-positive area"})
    rep["P1_strict_convexity"] = {"pieces": len(M.pieces), "vertices": sum(len(P.V) for P in M.pieces),
                                  "failures": bad, "ok": not bad}
    if bad:
        fails.append(f"P1: {len(bad)} piece(s) not strictly convex CCW simple polygons, e.g. {bad[0]}")


def check_area(M: Model, rep: dict, fails: list):
    tot = sum(P.area2 for P in M.pieces)
    deleted = sum(P.area2 for P in M.pieces if P.color == 0)
    u = Fraction(deleted, 2 * abs(M.det))
    ok = tot == 2 * abs(M.det)
    rep["P2_area"] = {"sum_piece_area_exact": str(Fraction(tot, 2 * M.S * M.S)),
                      "lattice_covolume_exact": str(Fraction(abs(M.det), M.S * M.S)),
                      "deleted_area_exact": str(Fraction(deleted, 2 * M.S * M.S)),
                      "uncovered_fraction_exact": str(u),
                      "covered_fraction_exact": str(1 - u),
                      "inverse_uncovered_exact": str(1 / u) if u else None,
                      "equal": ok, "ok": ok}
    if not ok:
        fails.append(f"P2: piece areas {Fraction(tot, 2 * M.S ** 2)} != covolume {Fraction(abs(M.det), M.S ** 2)}")


def check_overlaps(M: Model, rep: dict, fails: list):
    reach = 2 * M.Rv + 1
    insts = M.instances(reach)
    pairs = overl = 0
    bad = []
    for P in M.pieces:
        for J in insts:
            if J.P.idx == P.idx and J.pq == (0, 0):
                continue
            if J.bb[1] < P.bb[0] or P.bb[1] < J.bb[0] or J.bb[3] < P.bb[2] or P.bb[3] < J.bb[2]:
                continue
            pairs += 1
            if not interiors_disjoint(P.V, J.V):
                overl += 1
                if len(bad) < 10:
                    bad.append({"piece": P.idx, "other": J.P.idx, "translate": list(J.pq)})
    rng = M.pq_range(reach)
    rep["P3_interiors_disjoint"] = {"translate_box": [min(p for p, _ in rng), max(p for p, _ in rng),
                                                      min(q for _, q in rng), max(q for _, q in rng)],
                                    "candidate_pairs_tested": pairs, "overlapping_pairs": overl,
                                    "examples": bad, "ok": overl == 0}
    if overl:
        fails.append(f"P3: {overl} overlapping piece pairs, e.g. {bad[0]}")


def check_ownership(M: Model, rep: dict, fails: list):
    near = M.instances(2 * M.Rv + 1)
    seen = {}
    probes = bad = 0
    examples = []
    kinds = {"vertex": 0, "segment": 0}
    for P in M.pieces:
        n = len(P.V)
        for i in range(n):
            a, b = P.V[i], P.V[(i + 1) % n]
            abx, aby = b[0] - a[0], b[1] - a[1]
            L = abx * abx + aby * aby
            br = {0: a, L: b}
            for J in near:
                if J.bb[1] < min(a[0], b[0]) or J.bb[0] > max(a[0], b[0]) or \
                        J.bb[3] < min(a[1], b[1]) or J.bb[2] > max(a[1], b[1]):
                    continue
                for q in J.V:
                    if cross3(a, b, q) == 0:
                        t = (q[0] - a[0]) * abx + (q[1] - a[1]) * aby
                        if 0 < t < L:
                            br[t] = q
            pts = [br[t] for t in sorted(br)]
            probe = [((x, y), 1, "vertex") for x, y in pts]
            probe += [((pts[k][0] + pts[k + 1][0], pts[k][1] + pts[k + 1][1]), 2, "segment") for k in range(len(pts) - 1)]
            for (X, Y), den, kind in probe:
                key = (Fraction(X, den), Fraction(Y, den))
                if key in seen:
                    continue
                own, cont = owners_of(near, X, Y, den)
                seen[key] = len(own)
                probes += 1
                kinds[kind] += 1
                if len(own) != 1:
                    bad += 1
                    if len(examples) < 10:
                        examples.append({"point": [str(key[0] / M.S), str(key[1] / M.S)], "kind": kind,
                                         "owners": sorted(own), "containing": len(cont)})
    rep["O_ownership"] = {"probes": probes, "by_kind": kinds, "not_exactly_one_owner": bad, "examples": examples,
                          "ok": bad == 0,
                          "argument": "interior points: owned only by their piece (interiors disjoint + coverage); "
                                      "boundary points: every boundary point is, modulo the lattice, on an edge of a "
                                      "base piece; ownership is constant on each open elementary segment"}
    if bad:
        fails.append(f"O: {bad} boundary points not owned by exactly one cell instance, e.g. {examples[0]}")


def point_owner(M: Model, near, X, Y, den=1):
    own, _ = owners_of(near, X, Y, den)
    return next(iter(own)) if len(own) == 1 else None


def check_distances(M: Model, rep: dict, fails: list, probe_reach: Fraction = Fraction(6, 5)):
    S = M.S
    near = M.instances(2 * M.Rv + 1)
    out = {}
    by_cell = {}
    for P in M.pieces:
        by_cell.setdefault(P.cell, []).append(P)
    cols = sorted(M.forb_q)
    reach_len = max(max(sqrt_bounds(q)[1] for q in M.forb_q.values()), probe_reach)
    reach = 2 * M.Rv + int(math.ceil(reach_len * S)) + 1
    far = M.instances(reach)
    rho_int = int(math.ceil(reach_len * S)) + 1
    for col in cols:
        D2 = M.forb_S2[col]
        # ---- diameter of every cell instance of this colour
        mx, mx_wit = -1, None
        eq_pairs = []
        for cell, plist in by_cell.items():
            if M.cell_color[cell] != col:
                continue
            verts = list(dict.fromkeys(v for P in plist for v in P.V))
            d, w = max_d2(verts, verts)
            if d > mx:
                mx, mx_wit = d, (cell, verts[w[0]], verts[w[1]])
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    dd = (verts[i][0] - verts[j][0]) ** 2 + (verts[i][1] - verts[j][1]) ** 2
                    if dd == D2:
                        oi = point_owner(M, near, *verts[i])
                        oj = point_owner(M, near, *verts[j])
                        eq_pairs.append({"cell": cell, "both_owned_by_cell": oi == oj == (cell, 0, 0)})
        diam_ok = mx < D2 or (mx == D2 and not any(e["both_owned_by_cell"] for e in eq_pairs))
        # ---- separation between different instances of this colour
        mn, mn_wit = None, None
        unsafe = []
        for P in M.pieces:
            if P.color != col:
                continue
            for J in far:
                if J.color != col or J.owner == (P.cell, 0, 0):
                    continue
                if J.bb[0] - P.bb[1] > rho_int or P.bb[0] - J.bb[1] > rho_int or \
                        J.bb[2] - P.bb[3] > rho_int or P.bb[2] - J.bb[3] > rho_int:
                    continue
                d, w = min_d2(P.V, J.V)
                if mn is None or d < mn:
                    mn, mn_wit = d, {"piece": P.idx, "cell": P.cell, "other_piece": J.P.idx, "other_cell": J.P.cell,
                                     "translate": list(J.pq), "witness": w[0]}
                if d <= D2:
                    # safe only if every distance between the two cell instances is < d_c
                    vA = [v for Q in by_cell[P.cell] for v in Q.V]
                    tt = M.t(*J.pq)
                    vB = [(x + tt[0], y + tt[1]) for Q in by_cell[J.P.cell] for x, y in Q.V]
                    far_d, _ = max_d2(vA, vB)
                    if not far_d < D2:
                        unsafe.append({"piece": P.idx, "other_piece": J.P.idx, "translate": list(J.pq),
                                       "min_dist_sq": str(d / (S * S)), "equality": d == D2})
        sep_ok = not unsafe
        entry = {"forbidden_distance_sq": str(M.forb_q[col]),
                 "forbidden_distance": fmt_bounds(M.forb_q[col]),
                 "max_cell_diameter_sq": str(Fraction(mx, S * S)),
                 "max_cell_diameter": fmt_bounds(Fraction(mx, S * S)),
                 "diameter_witness_cell": mx_wit[0] if mx_wit else None,
                 "diameter_equalities": eq_pairs,
                 "min_separation_sq": str(mn / (S * S)) if mn is not None else f">= {reach_len}^2",
                 "min_separation": fmt_bounds(mn / (S * S)) if mn is not None else f">= {float(reach_len)}",
                 "separation_witness": mn_wit, "unsafe_pairs": unsafe[:10], "n_unsafe": len(unsafe),
                 "diameter_ok": diam_ok, "separation_ok": sep_ok, "ok": diam_ok and sep_ok}
        out[str(col)] = entry
        if not entry["ok"]:
            fails.append(f"D: colour {col}: diameter_ok={diam_ok} separation_ok={sep_ok} "
                         f"(max diam^2 {entry['max_cell_diameter_sq']}, min sep^2 {entry['min_separation_sq']}, "
                         f"forbidden^2 {entry['forbidden_distance_sq']})")
    rep["D_distances"] = out


def verify():
    folder = Path(__file__).resolve().parent
    source = void_map.SOURCE
    raw = source.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "e8f38880ac8a96620681794ac19a1987f5a665fb5e03ea8c59af8d501c28a932"
    data = json.loads(raw)
    canonical = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(canonical).hexdigest()[:16] == "791fbd55dc3e144c"
    model = Model(data)
    assert model.forb_q == dict.fromkeys(range(1,7), 1)
    report, errors = {}, []
    for check in (check_convexity, check_area, check_overlaps, check_ownership, check_distances):
        check(model, report, errors)
        assert not errors, errors
    rho = Fraction(report["P2_area"]["inverse_uncovered_exact"])
    assert rho == Fraction(921844771786187379087130,54217565558311843657)
    assert 17002 < rho < 17003
    for c in report["D_distances"].values():
        assert Fraction(c["max_cell_diameter_sq"]) < Fraction("0.999999999394403")**2
        assert Fraction(c["min_separation_sq"]) > Fraction("1.000000000003999")**2
    print("PC6-791fbd55dc3e144c PASS  1/u =",rho,flush=True)
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/"check"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O2",folder/"check.cpp","-o",exe],check=True)
        subprocess.run([exe],input=raw,check=True)
    subprocess.run([sys.executable,"-B",folder/"signed_bound.py"],check=True)
    X,Y,tiles,gaps = void_map.read_period()
    area2 = 0
    for gap in gaps:
        groups = [[] for _ in range(6)]
        for color,tile in tiles:
            groups[color-1].extend(void_map.translated(gap,tile,X,Y))
        area2 += void_map.blocked(gap,groups)
    blocked = area2*rho/(2*X*Y)
    assert blocked == Fraction(274672102404384626769467,277593935658556639523840)
    assert rho/blocked < 17184
    print("PASS blocked fraction >=",blocked)
    print("PASS reciprocal upper bound",rho/blocked,"< 17184")


if __name__ == "__main__":
    verify()
