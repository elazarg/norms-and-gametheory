module

public import Normative.Guidance
public import MathEconLib.GameTheory.Equilibrium.Problem

/-!
# Menus of feasible states

A menu limits the incumbent and the targets of deviations. A validity
condition separately tests incumbents. It need not limit deviations.
-/

@[expose] public section

namespace NormsAndGameTheory

open MathEconLib.GameTheory Normative
open Normative.Guidance (survives)

variable {S I V : Type*}

/-- Restricting feasibility can remove deviations as well as incumbents. -/
def restrictTo (G : EquilibriumProblem I S V) (M : Set S) : EquilibriumProblem I S V where
  valid x := x ∈ M ∧ G.valid x
  deviation i x y := y ∈ M ∧ G.deviation i x y
  value := G.value

section Ordered
variable [Preorder V] (G : EquilibriumProblem I S V)

/-- The equilibrium correspondence of a fixed problem as feasibility varies. -/
def equilibria : Guidance S where
  choose M := {x | (restrictTo G M).IsEquilibrium x}
  subset _ _ h := h.valid.1

theorem mem_equilibria (M : Set S) (x : S) :
    x ∈ (equilibria G).choose M ↔ x ∈ M ∧ G.valid x ∧
      ∀ i y, y ∈ M → G.deviation i x y → G.value i y ≤ G.value i x :=
  ⟨fun h => ⟨h.valid.1, h.valid.2, fun i y hy d => h.deviation_le i y ⟨hy, d⟩⟩,
   fun h => ⟨⟨h.1, h.2.1⟩, fun i y d => h.2.2 i y d.1 d.2⟩⟩

theorem equilibria_pairwise :
    equilibria G = Guidance.pairwise
      (fun x y => G.valid x ∧ ∀ i, G.deviation i x y → G.value i y ≤ G.value i x) := by
  apply Guidance.ext
  funext M
  ext x
  rw [mem_equilibria]
  exact ⟨fun h => ⟨h.1, fun y hy => ⟨h.2.1, fun i => h.2.2 i y hy⟩⟩,
    fun h => ⟨h.1, (h.2 x h.1).1, fun i y hy => (h.2 y hy).2 i⟩⟩

theorem equilibrium_conditions : (equilibria G).Contracts ∧ (equilibria G).Expands :=
  (Guidance.pairwise_iff _).mp ⟨_, equilibria_pairwise G⟩

/-- From all the choices one recovers validity and the comparison against
each single target at valid states. The deviator's identity can be hidden. -/
theorem survives_equilibria (x y : S) :
    survives (equilibria G) x y ↔
      G.valid x ∧ ∀ i, G.deviation i x y → G.value i y ≤ G.value i x := by
  rw [survives, mem_equilibria]
  constructor
  · exact fun h => ⟨h.2.1, fun i => h.2.2 i y (by simp)⟩
  · rintro ⟨hx, h⟩
    refine ⟨by simp, hx, ?_⟩
    intro i z hz d
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact h i d

theorem singleton_iff_valid (x : S) :
    x ∈ (equilibria G).choose {x} ↔ G.valid x := by
  simpa [survives] using survives_equilibria G x x

/-- Requiring permission only of incumbents filters the old choices. -/
theorem refine_choose (P M : Set S) :
    (equilibria (G.refine (· ∈ P))).choose M = (equilibria G).choose M ∩ P := by
  ext x
  simp only [mem_equilibria, EquilibriumProblem.refine_valid,
    EquilibriumProblem.refine_deviation, EquilibriumProblem.refine_value, Set.mem_inter_iff]
  tauto

/-- Removing prohibited targets as well can only add equilibria among the
permitted states. -/
theorem refine_subset (P M : Set S) :
    (equilibria (G.refine (· ∈ P))).choose M ⊆ (equilibria G).choose (M ∩ P) := by
  rw [refine_choose]
  exact Guidance.screen_subset (equilibrium_conditions G).1 P M

/-- The two interventions agree for all menus precisely when no prohibited
target can dislodge a permitted, valid incumbent by itself. -/
theorem refine_eq_restrict_iff (P : Set S) :
    (∀ M, (equilibria (G.refine (· ∈ P))).choose M = (equilibria G).choose (M ∩ P)) ↔
    ∀ x ∈ P, G.valid x → ∀ y ∉ P, survives (equilibria G) x y := by
  have ⟨hc, he⟩ := equilibrium_conditions G
  simp only [refine_choose, Guidance.screen_eq_restrict_iff hc he, singleton_iff_valid]

end Ordered

/-- A deviator indexed by a target values exactly that target. The given
pair test specifies where a deviation to it is possible. -/
def testingProblem (passes : S → S → Prop) : EquilibriumProblem S S Prop where
  valid x := passes x x
  deviation i x y := y = i ∧ ¬ passes x y
  value i y := y = i

theorem equilibria_testing (passes : S → S → Prop) :
    equilibria (testingProblem passes) = Guidance.pairwise passes := by
  apply Guidance.ext
  funext M
  ext x
  rw [mem_equilibria]
  constructor
  · rintro ⟨hx, hv, best⟩
    refine ⟨hx, fun y hy => ?_⟩
    by_contra h
    have he : x = y := best y y hy ⟨rfl, h⟩ rfl
    exact h (he ▸ (show passes x x from hv))
  · rintro ⟨hx, h⟩
    exact ⟨hx, h x hx, fun _ y hy d => (d.2 (h y hy)).elim⟩

/-- With unrestricted deviations, two reward levels suffice for exactly
the rules satisfying contraction and nonempty expansion. -/
theorem equilibrium_representation_iff (C : Guidance S) :
    (∃ G : EquilibriumProblem S S Prop, equilibria G = C) ↔ C.Contracts ∧ C.Expands := by
  rw [← Guidance.pairwise_iff]
  exact ⟨fun ⟨G, h⟩ => ⟨_, h.symm.trans (equilibria_pairwise G)⟩,
    fun ⟨p, h⟩ => ⟨testingProblem p, (equilibria_testing p).trans h.symm⟩⟩

end NormsAndGameTheory
