import Erdos708.Statement
import Erdos708.H97.SplitHinge97
import Erdos708.H883.Split.SplitHinge9

/-!
Permanent axiom verification file for Milestone 2 of the Erdős 708 Split-Hinge formalization:
* `Erdos708H883Split.split_hinge9` (`c9 = 57389/6400` 8-mantissa Split Hinge, 49 explicit scales + geometric tail)
* `Erdos708H883Split.g_le_9` (`g(n) ≤ 9 n` for all `n ≥ 1` in pure Mathlib language)
* `Erdos708H97.g_le_10` (`g(n) ≤ 10 n` for all `n ≥ 1` in pure Mathlib language)
-/

/--
info: 'Erdos708H883Split.split_hinge9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H883Split.split_hinge9

/--
info: 'Erdos708H883Split.g_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H883Split.g_le_9

/--
info: 'Erdos708H97.g_le_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H97.g_le_10
