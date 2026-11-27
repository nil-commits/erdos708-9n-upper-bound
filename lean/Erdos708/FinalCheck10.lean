import Erdos708.Statement
import Erdos708.H97.SplitHinge97
import Erdos708.H883.HalfKnapsack

/-!
Permanent axiom verification file for Milestone 1 of the Erdős 708 Split-Hinge formalization:
* `Erdos708H97.split_hinge97` (`97/10` Large-Prime Split Hinge, 29 scales)
* `Erdos708H97.g_le_10` (`g(n) ≤ 10 n` for all `n ≥ 1` in pure Mathlib language)
* `Erdos708Split.g_le_9_of_split_hinge` (`SplitHinge c → g(n) ≤ 9 n` for `1 ≤ c ≤ 897/100`)
* `Erdos708H883.HalfKnapsack.rounding_knapsack_half` (`D₁ = 1721/1280 ≤ 2321/1280`)
-/

/--
info: 'Erdos708H97.split_hinge97' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H97.split_hinge97

/--
info: 'Erdos708H97.g_le_10' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H97.g_le_10

/--
info: 'Erdos708Split.g_le_9_of_split_hinge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708Split.g_le_9_of_split_hinge

/--
info: 'Erdos708H883.HalfKnapsack.rounding_knapsack_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos708H883.HalfKnapsack.rounding_knapsack_half
