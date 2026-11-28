# Fixed-height grid snakes

Exact formulas for the longest induced path ("snake") on $h \times n$ grid graphs:

- [`height-13/`](height-13/) — $+48$ cells every 6 columns for $n \ge 7$ (C++23 frontier checker + Python constructor).
- [`height-14/`](height-14/) — Exact formula for all $n \ge 1$ ($+52$ every 6 columns for $n \ge 18$, 8 exceptions), formalized in Lean 4.
- [`height-15/`](height-15/) — Exact formula $\lfloor (28n+10)/3 \rfloor$ for all $n \ge 1$ with 11 exceptions (C++23 frontier checker + Python constructor).
