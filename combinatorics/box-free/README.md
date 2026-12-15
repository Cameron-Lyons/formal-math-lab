# Box-free 2-colorings of 3D grids

These packages study 2-colorings of $a \times b \times n$ grids avoiding monochromatic axis-aligned boxes (8 corners of one color), following Genkin (`10.5281/zenodo.24457907`):

- [`5x8/`](5x8/) verifies a box-free stack of height 45 for $5 \times 8 \times n$, narrowing the maximum height to 45 or 46 (Question 8.4).
- [`6x7/`](6x7/) proves the exact maximum height $n = 52$ for $6 \times 7 \times n$ in Lean's kernel (Question 8.1).
