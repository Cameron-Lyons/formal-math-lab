# Fixed-height grid snakes

These directories give exact formulas for the longest induced path ("snake") on $h \times n$ grid graphs:

- [`height-13/`](height-13/) proves a $+48$-cell increment every 6 columns for $n \ge 7$ using a C++23 frontier checker and Python constructor.
- [`height-14/`](height-14/) proves the exact formula for all $n \ge 1$ ($+52$ every 6 columns for $n \ge 18$, with 8 exceptions) in Lean 4.
- [`height-15/`](height-15/) proves the exact formula $\lfloor (28n+10)/3 \rfloor$ for all $n \ge 1$ with 11 exceptions using a C++23 frontier checker and Python constructor.
