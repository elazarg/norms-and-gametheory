module

public import NormsAndGameTheory.MathEcon
public import NormsAndGameTheory.Deviations
public import GameTheory.Core.Potential

/-!
# Observing a game under changes in feasibility

Payoffs stay fixed. A feasible deviation must change at most one coordinate.
For product menus this is exactly Nash in the game with restricted actions.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory Normative
open Normative.Guidance (survives)

variable {ι : Type*} {sig : GameSignature ι} [DecidableEq ι]
variable {V : Type*} [Preorder V] (u : Profile sig → ι → V)

/-- Pure equilibria on each feasible set of profiles. -/
def nashChoice : Guidance (Profile sig) :=
  equilibria (strategicGame u).nashProblem

theorem mem_nashChoice (M : Set (Profile sig)) (x : Profile sig) :
    x ∈ (nashChoice u).choose M ↔
      x ∈ M ∧ ∀ i a, Profile.update x i a ∈ M → u (Profile.update x i a) i ≤ u x i := by
  rw [nashChoice, mem_equilibria]
  constructor
  · exact fun h => ⟨h.1, fun i a ha => h.2.2 i _ ha ⟨a, rfl⟩⟩
  · rintro ⟨hx, best⟩
    refine ⟨hx, trivial, ?_⟩
    rintro i y hy ⟨a, rfl⟩
    exact best i a hy

/-- A GameTheory preference over outcome laws and a MathEconLib payoff
order agree on pure Nash if they agree on realized unilateral comparisons.
The preference away from those comparisons is unrestricted. -/
theorem nash_of_comparisons {F : GameForm ι} (w : Profile F.sig → ι → V)
    (r : WeakPreference ι F.sig.Outcome)
    (matchesOnMoves : ∀ x i a, r i (F.play x) (F.play (Profile.update x i a)) ↔
        w (Profile.update x i a) i ≤ w x i) (x : Profile F.sig) :
    x ∈ (nashChoice w).choose Set.univ ↔ IsNash F r x := by
  simp only [mem_nashChoice, isNash_iff, matchesOnMoves, Set.mem_univ, true_and, forall_const]

theorem univ_iff_nash (u : Profile sig → ι → ℝ) (x : Profile sig) :
    x ∈ (nashChoice u).choose Set.univ ↔ IsNash (profileForm sig) (euPreference u) x := by
  rw [mem_nashChoice, nash_iff_mathEcon, MathEconLib.GameTheory.StrategicGame.isNash_iff]
  simp only [Set.mem_univ, true_and, forall_const]
  rfl

/-- On a product menu the test agrees with changing the players' strategy types
to the corresponding subtypes in MathEconLib. -/
theorem product_iff_nash (B : ∀ i, Set (sig.Strategy i)) (x : ∀ i, B i) :
    (fun i => (x i).val) ∈ (nashChoice u).choose {z | ∀ i, z i ∈ B i} ↔
      ((strategicGame u).comapActions (fun i (a : B i) => a.val)).IsNash x := by
  rw [mem_nashChoice, MathEconLib.GameTheory.StrategicGame.isNash_iff]
  let y : Profile sig := fun i => (x i).val
  have eq (i : ι) (a : B i) :
      (fun j => (Function.update x i a j).val) = Profile.update y i a.val :=
    funext (Function.apply_update (fun j (b : B j) => b.val) x i a)
  constructor
  · rintro ⟨_, best⟩ i a
    change u (fun j => (Function.update x i a j).val) i ≤ u y i
    rw [eq]
    apply best
    rw [← eq]
    exact fun j => (Function.update x i a j).property
  · intro h
    refine ⟨fun i => (x i).property, ?_⟩
    intro i a ha
    have hai : a ∈ B i := by simpa using ha i
    have hb := h i ⟨a, hai⟩
    change u (fun j => (Function.update x i ⟨a, hai⟩ j).val) i ≤ u y i at hb
    rw [eq] at hb
    exact hb

theorem nash_pairwise : (nashChoice u).Contracts ∧ (nashChoice u).Expands :=
  equilibrium_conditions (strategicGame u).nashProblem

/-- A genuinely different unilateral target identifies its deviator.
If the target is unchanged, every player is indifferent. -/
theorem survives_update (x : Profile sig) (i : ι) (a : sig.Strategy i) :
    survives (nashChoice u) x (Profile.update x i a) ↔
      u (Profile.update x i a) i ≤ u x i := by
  rw [survives, mem_nashChoice]
  constructor
  · exact fun h => h.2 i a (by simp)
  · intro h
    refine ⟨by simp, ?_⟩
    intro j b hb
    rcases Set.mem_insert_iff.mp hb with he | hb
    · rw [he]
    have he := Set.mem_singleton_iff.mp hb
    by_cases hij : j = i
    · subst j
      rwa [he]
    · have hb' : b = x j := by
        simpa [hij] using congrFun he j
      rw [hb', Profile.update_eq_self]

theorem survives_of_no_move {x y : Profile sig}
    (h : ∀ i a, Profile.update x i a ≠ y) :
    survives (nashChoice u) x y := by
  rw [survives, mem_nashChoice]
  refine ⟨by simp, ?_⟩
  intro i a ha
  rw [(Set.mem_insert_iff.mp ha).resolve_right (h i a)]

/-- All feasible-set observations carry exactly the comparisons made by
individual deviators. Two-point unilateral menus already suffice. -/
theorem nashChoice_eq_iff {W : Type*} [Preorder W] (v : Profile sig → ι → W) :
    nashChoice u = nashChoice v ↔
      ∀ x i a, (u (Profile.update x i a) i ≤ u x i ↔
                 v (Profile.update x i a) i ≤ v x i) := by
  constructor
  · intro h x i a
    rw [← survives_update, ← survives_update, h]
  · intro h
    apply Guidance.ext
    funext M
    ext x
    simp only [mem_nashChoice, h]

/-- A shared score reproduces all menu choices precisely when it is an
ordinal potential for the original game. -/
theorem common_payoff_iff_potential (u : Profile sig → ι → ℝ) (p : Profile sig → ℝ) :
    nashChoice u = nashChoice (fun x _ => p x) ↔
      IsOrdinalPotential (profileForm sig) u p := by
  rw [nashChoice_eq_iff]
  constructor
  · intro h
    refine ⟨fun x i => GameTheory.Math.Probability.payoffIntegrable_pure x (fun y => u y i), ?_⟩
    intro i x a
    simpa only [profileForm, id_eq, expectedUtility_pure, Profile.update, not_le] using not_congr (h x i a)
  · intro h x i a
    simpa only [profileForm, id_eq, expectedUtility_pure, Profile.update, not_lt] using
      not_congr (h.comparison i x a)

/-- Stability against strict gains only. With incomplete preferences this
allows an incumbent that is incomparable with some available deviations. -/
def undominated : Guidance (Profile sig) where
  choose M := {x | x ∈ M ∧ ∀ i a, Profile.update x i a ∈ M → ¬ u x i < u (Profile.update x i a) i}
  subset _ _ h := h.1

theorem nash_subset_undominated (M : Set (Profile sig)) :
    (nashChoice u).choose M ⊆ (undominated u).choose M := by
  intro x hx
  obtain ⟨hm, best⟩ := (mem_nashChoice u M x).mp hx
  exact ⟨hm, fun i a ha => not_lt_of_ge (best i a ha)⟩

/-- Completeness is needed exactly on the pairs that the player can compare
by deviating. Comparisons across different opponents are immaterial. -/
theorem nash_eq_undominated_iff :
    nashChoice u = undominated u ↔
      ∀ x i a, u (Profile.update x i a) i ≤ u x i ∨ u x i ≤ u (Profile.update x i a) i := by
  constructor
  · intro he x i a
    by_cases h : u x i ≤ u (Profile.update x i a) i
    · exact .inr h
    left
    rw [← survives_update, he]
    refine ⟨by simp, ?_⟩
    intro j b hb gain
    rcases Set.mem_insert_iff.mp hb with e | hb
    · rw [e] at gain; exact lt_irrefl _ gain
    have e := Set.mem_singleton_iff.mp hb
    by_cases hji : j = i
    · subst j; rw [e] at gain; exact h gain.le
    · have hb' : b = x j := by simpa [hji] using congrFun e j
      rw [hb', Profile.update_eq_self] at gain
      exact lt_irrefl _ gain
  · intro h
    apply Guidance.ext
    funext M
    apply Set.Subset.antisymm (nash_subset_undominated u M)
    intro x hx
    refine (mem_nashChoice u M x).mpr ⟨hx.1, ?_⟩
    intro i a ha
    exact (h x i a).elim id fun hw => by
      by_contra bad
      exact hx.2 i a ha (lt_of_le_not_ge hw bad)

end NormsAndGameTheory
