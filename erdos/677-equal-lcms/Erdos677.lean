module

public import Erdos677.BlockLCM
public import Erdos677.Bounded
public import Erdos677.Displacement
public import Erdos677.Gap
public import Erdos677.Height
public import Erdos677.Initial
public import Erdos677.Period
public import Erdos677.Shift
public import Erdos677.SixCubics
public import Erdos677.SixElliptic

@[expose] public section

namespace Erdos677
open Finset

/-- A kernel-checked exclusion with no endpoint bound: every disjoint
equal-length pair of blocks whose starts differ by at most 52. -/
theorem no_collision_shift_le_52 {n m k : ℕ} (hk : 0 < k) (hd : n+k ≤ m)
    (hD : m ≤ n+52) : lcmInterval m k ≠ lcmInterval n k := by
  intro heq
  apply no_collision_through_1000 hk hd _ heq
  apply endpoint_le_of_bounds_check hk hd hD heq
  decide +kernel

end Erdos677
