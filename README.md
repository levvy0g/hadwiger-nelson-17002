# A periodic partial six-coloring of the plane and a bound for unit-distance graphs

**Levy Ezra**

[Paper](paper/main.pdf) · [Rational certificate](data/coloring.json) · [LaTeX sources](paper/arxiv_bundle.tar.gz)

## Theorem

There is a doubly periodic partial six-coloring of the Euclidean plane in which each color avoids distance one. For the uncovered fraction $u$,

$$
1/u = 921844771786187379087130 / 54217565558311843657
    \approx 17{,}002.695755.
$$

**Every unit-distance graph in the plane on at most 17,002 vertices is six-colorable.**
Under uniform translation modulo the period lattice, the expected number of uncovered vertices is at most $17{,}002u<1$. Some translate therefore colors every vertex.

## Construction and bounds

Four staggered rows form two bands. A tile can extend across its nominal baseline wherever the opposing tile recedes. These signed profiles reduce the gaps at both seams. A period has 108 colored and 282 deleted convex polygons with vertices on the grid of step $10^{-12}$.

- For the alternating bands of Proposition 3, $1/u<17{,}100$ even with unequal profiles and circular arcs.
- If all original colored points stay fixed, at least 98.94% of the deleted area is blocked in every color. Any extension has $1/u<17{,}184$.

Both bounds concern the specified geometry. The chromatic number of the whole plane is still open.

## Verification

From the repository root, use Python 3.9 or later and a C++20 compiler with `__int128` support (Clang or GCC).

```sh
python3 verify/verify.py
```

The command checks certificate `PC6-791fbd55dc3e144c`, including area, disjoint interiors, unique boundary ownership, distance extrema and both bounds. Python uses only its standard library. The C++ program builds in a temporary directory. A successful run exits with status zero.
