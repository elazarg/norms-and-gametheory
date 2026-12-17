module

public import Normative.Guidance
public import GameTheory.Core.Response
public import Mathlib.InformationTheory.Hamming

/-!
# Joint guidance and unilateral deviations

The group compares whole profiles. A player can change only one coordinate.
The two choices use the same payoffs but different menus.
-/

@[expose] public section

noncomputable section

namespace NormsAndGameTheory

open GameTheory

variable {ι : Type*} {sig : GameSignature ι}

/-- The outcome records the entire profile. We keep the original strategy spaces. -/
abbrev profileForm (sig : GameSignature ι) : GameForm ι :=
  GameForm.deterministic (sig.mapOutcome (Profile sig)) id

/-- More of the common payoff ranks higher. -/
def byPayoff {X : Type*} (u : X → ℝ) : Normative.Ranking X where
  ge x y := u y ≤ u x
  refl _ := le_rfl
  trans h k := le_trans k h

section Unilateral

variable [DecidableEq ι]

/-- Each player compares the current profile with a different menu. -/
theorem nash_iff_greatest (u : Profile sig → ι → ℝ) (x : Profile sig) :
    IsNash (profileForm sig) (euPreference u) x ↔
      ∀ i, x ∈ (byPayoff (fun y => u y i)).greatest.choose
        (Set.range (Profile.update x i)) := by
  rw [isNash_iff]
  simp only [profileForm, id_eq, euPreference_pure_iff]
  constructor
  · intro h i
    refine ⟨⟨x i, Profile.update_eq_self x i⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact h i a
  · exact fun h i a => (h i).2 _ ⟨a, rfl⟩

/-- A member of the set that has no other member one unilateral change away. -/
def IsolatedIn (P : Set (Profile sig)) (x : Profile sig) : Prop :=
  x ∈ P ∧ ∀ i a, a ≠ x i → Profile.update x i a ∉ P

/-- Even a weak Nash neighbour would contradict strictness on the return move.
This obstruction applies to arbitrary outcome laws and preferences. -/
theorem strict_isolated {F : GameForm ι} {r : WeakPreference ι F.sig.Outcome}
    {x : Profile F.sig} (h : IsStrictNash F r x) :
    IsolatedIn {y | IsNash F r y} x := by
  refine ⟨h.isNash, ?_⟩
  intro i a ha hy
  have back := (isNash_iff _).mp hy i (x i)
  rw [Profile.update_idem, Profile.update_eq_self] at back
  exact ((h i).2 a ha).2 back

end Unilateral

section Distance

variable [Fintype ι]

open scoped Classical

/-- The least number of players who would have to change their strategy to
reach a permitted profile. The results below assume a nonempty permitted set. -/
def distanceTo (P : Set (Profile sig)) (x : Profile sig) : ℕ :=
  sInf (hammingDist x '' P)

private theorem nearest {P : Set (Profile sig)} (hP : P.Nonempty) (x : Profile sig) :
    ∃ y ∈ P, hammingDist x y = distanceTo P x :=
  Nat.sInf_mem (hP.image (hammingDist x))

theorem distanceTo_eq_zero {P : Set (Profile sig)} (hP : P.Nonempty) (x : Profile sig) :
    distanceTo P x = 0 ↔ x ∈ P := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := nearest hP x
    rwa [hammingDist_eq_zero.mp (he.trans h)]
  · intro hx
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x, hx, hammingDist_self x⟩)

variable [DecidableEq ι]

/-- A single player can always reduce positive distance by copying that
coordinate of a nearest permitted profile. -/
theorem closer {P : Set (Profile sig)} (hP : P.Nonempty) {x : Profile sig} (hx : x ∉ P) :
    ∃ i a, distanceTo P (Profile.update x i a) < distanceTo P x := by
  obtain ⟨y, hy, he⟩ := nearest hP x
  have hne : x ≠ y := fun e => hx (e.symm ▸ hy)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨i, y i, lt_of_le_of_lt (Nat.sInf_le ⟨y, hy, rfl⟩) ?_⟩
  rw [← he]
  apply Finset.card_lt_card
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      simp at hj
    · simpa only [Finset.mem_filter, Profile.update_of_ne x (y i) h] using hj
  · intro h
    have bad := h (show i ∈ Finset.univ.filter (fun j => x j ≠ y j) by simp [hi])
    simp at bad

/-- Common incentives can realize every nonempty set of joint permissions.
The global optima and the pure Nash equilibria both recover the set.
The strict equilibria recover precisely its isolated members. -/
theorem exists_common_payoff {P : Set (Profile sig)} (hP : P.Nonempty) :
    ∃ u : Profile sig → ℝ,
      (byPayoff u).greatest.choose Set.univ = P ∧
      {x | IsNash (profileForm sig) (euPreference (fun y _ => u y)) x} = P ∧
      {x | IsStrictNash (profileForm sig) (euPreference (fun y _ => u y)) x} =
        {x | IsolatedIn P x} := by
  let u (x : Profile sig) : ℝ := -(distanceTo P x : ℝ)
  let r := euPreference (fun (x : Profile sig) (_ : ι) => u x)
  have best {x : Profile sig} (hx : x ∈ P) (y : Profile sig) : u y ≤ u x := by
    simp [u, (distanceTo_eq_zero hP x).mpr hx]
  have better {x : Profile sig} (hx : x ∉ P) :
      ∃ i a, u x < u (Profile.update x i a) := by
    obtain ⟨i, a, h⟩ := closer hP hx
    exact ⟨i, a, neg_lt_neg (Nat.cast_lt.mpr h)⟩
  have nash : {x | IsNash (profileForm sig) r x} = P := by
    ext x
    rw [Set.mem_ofPred_eq, nash_iff_greatest]
    constructor
    · intro h
      by_contra hx
      obtain ⟨i, a, ha⟩ := better hx
      exact ha.not_ge ((h i).2 _ ⟨a, rfl⟩)
    · exact fun hx i => ⟨⟨x i, Profile.update_eq_self x i⟩, fun y _ => best hx y⟩
  refine ⟨u, ?_, nash, ?_⟩
  · ext x
    constructor
    · intro h
      by_contra hx
      obtain ⟨i, a, ha⟩ := better hx
      exact ha.not_ge (h.2 _ (Set.mem_univ _))
    · exact fun hx => ⟨Set.mem_univ _, fun y _ => best hx y⟩
  · ext x
    constructor
    · intro h
      exact nash ▸ strict_isolated (F := profileForm sig) (r := r) h
    · rintro ⟨hx, hi⟩ i
      refine ⟨(euPreference_pure_iff _ _ _ _).mpr le_rfl, ?_⟩
      intro a ha
      refine ⟨(euPreference_pure_iff _ _ _ _).mpr (best hx _), ?_⟩
      intro back
      have h : u x ≤ u (Profile.update x i a) :=
        (euPreference_pure_iff _ _ _ _).mp back
      apply hi i a ha
      apply (distanceTo_eq_zero hP _).mp
      simpa [u, (distanceTo_eq_zero hP x).mpr hx] using h

/-- Allowing different payoffs for different players cannot remove the
obstruction to realizing the permitted profiles as exactly the strict equilibria. -/
theorem strict_implementation_iff {P : Set (Profile sig)} (hP : P.Nonempty) :
    (∃ u : Profile sig → ι → ℝ,
      {x | IsStrictNash (profileForm sig) (euPreference u) x} = P) ↔
    ∀ x ∈ P, IsolatedIn P x := by
  constructor
  · rintro ⟨u, rfl⟩ x hx
    refine ⟨hx, ?_⟩
    intro i a ha hy
    exact (strict_isolated hx).2 i a ha (IsStrictNash.isNash hy)
  · intro h
    obtain ⟨u, _, _, hs⟩ := exists_common_payoff hP
    refine ⟨fun y _ => u y, hs.trans ?_⟩
    exact Set.ext fun x => ⟨fun hx => hx.1, h x⟩

end Distance

end NormsAndGameTheory
