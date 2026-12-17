module

public import NormsAndGameTheory.Menus

/-!
# Recovering a strategic game from joint choices

On a line only one player varies. The choices on pairs from that line
determine the player's ranking at that fixed profile of opponents.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory Normative
open Normative.Guidance (survives)

variable {ι : Type*} {sig : GameSignature ι} [DecidableEq ι]

/-- The revealed comparison when only player `i` can change strategy. -/
def onLine (C : Guidance (Profile sig)) (x : Profile sig) (i : ι)
    (a b : sig.Strategy i) : Prop :=
  survives C (Profile.update x i a) (Profile.update x i b)

theorem onLine_nashChoice {V : Type*} [Preorder V] (u : Profile sig → ι → V) (x : Profile sig) (i : ι)
    (a b : sig.Strategy i) :
    onLine (nashChoice u) x i a b ↔
      u (Profile.update x i b) i ≤ u (Profile.update x i a) i := by
  simpa only [onLine, Profile.update_idem] using
    survives_update u (Profile.update x i a) i b

/-- Only unilateral comparisons can exclude an incumbent. On each line
these comparisons must form a preorder, possibly incomplete. -/
structure WithPreorders (C : Guidance (Profile sig)) : Prop where
  contracts : C.Contracts
  expands : C.Expands
  remote : ∀ x y, (∀ i a, Profile.update x i a ≠ y) → survives C x y
  reflexive : ∀ x, survives C x x
  transitive : ∀ x i, Rank.Transitive (onLine C x i)

theorem ordinal_nashChoice {V : Type*} [Preorder V] (u : Profile sig → ι → V) :
    WithPreorders (nashChoice u) where
  contracts := (nash_pairwise u).1
  expands := (nash_pairwise u).2
  remote _ _ := survives_of_no_move u
  reflexive x := by
    simp only [survives, Set.pair_eq_singleton]
    exact (singleton_iff_valid (strategicGame u).nashProblem x).mpr trivial
  transitive x i a b c := by
    simp only [onLine_nashChoice]
    exact fun h k => le_trans k h

variable {C : Guidance (Profile sig)}

/-- Once the observable conditions hold it suffices to represent only
comparisons with one player's replacements. -/
theorem WithPreorders.choice_eq {V : Type*} [Preorder V] (h : WithPreorders C)
    (u : Profile sig → ι → V)
    (localOrder : ∀ x i a, u (Profile.update x i a) i ≤ u x i ↔
      survives C x (Profile.update x i a)) : nashChoice u = C := by
  have agree (x y : Profile sig) : survives (nashChoice u) x y ↔ survives C x y := by
    by_cases reachable : ∃ i a, Profile.update x i a = y
    · obtain ⟨i, a, rfl⟩ := reachable
      exact (survives_update u x i a).trans (localOrder x i a)
    · have far : ∀ i a, Profile.update x i a ≠ y := fun i a e => reachable ⟨i, a, e⟩
      exact iff_of_true (survives_of_no_move u far) (h.remote x y far)
  calc
    nashChoice u = Guidance.pairwise (survives (nashChoice u)) :=
      Guidance.eq_pairwise (nash_pairwise u).1 (nash_pairwise u).2
    _ = Guidance.pairwise (survives C) :=
      congrArg Guidance.pairwise (funext fun x => funext fun y => propext (agree x y))
    _ = C := (Guidance.eq_pairwise h.contracts h.expands).symm

/-- One standard per rival on the unilateral line. A profile meets the
standard if it survives comparison against that rival. -/
def standardsMet (C : Guidance (Profile sig)) (x : Profile sig) (i : ι) :
    Set (Profile sig) :=
  {y | (∃ a, Profile.update x i a = y) ∧ survives C x y}

/-- Any preordered payoff representation can be replaced by sets of
standards ordered by inclusion. No finiteness or completeness is needed. -/
theorem ordinal_representation_iff (C : Guidance (Profile sig)) :
    (∃ u : Profile sig → ι → Set (Profile sig), nashChoice u = C) ↔ WithPreorders C := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ordinal_nashChoice u
  · intro h
    refine ⟨standardsMet C, h.choice_eq _ ?_⟩
    intro x i a
    constructor
    · intro le
      exact (le (a := Profile.update x i a)
        ⟨⟨_, Profile.update_eq_self _ _⟩, h.reflexive _⟩).2
    · intro he
      rintro _ ⟨⟨b, rfl⟩, hb⟩
      rw [Profile.update_idem] at hb ⊢
      refine ⟨⟨b, rfl⟩, ?_⟩
      have tr := h.transitive x i (x i) a b
      simp only [onLine, Profile.update_eq_self] at tr
      exact tr he hb

/-- Real payoffs also require completeness on each line. -/
structure Strategic (C : Guidance (Profile sig)) : Prop extends WithPreorders C where
  total : ∀ x i, Rank.Total (onLine C x i)

theorem strategic_nashChoice (u : Profile sig → ι → ℝ) : Strategic (nashChoice u) where
  toWithPreorders := ordinal_nashChoice u
  total x i a b := by
    rw [onLine_nashChoice, onLine_nashChoice]
    exact le_total _ _

/-- The payoff on a line is unique only up to preservation of its weak order. -/
private theorem line_payoff [∀ i, Finite (sig.Strategy i)] {C : Guidance (Profile sig)}
    (h : Strategic C) (x : Profile sig) (i : ι) :
    ∃ f : sig.Strategy i → ℝ, ∀ a b, onLine C x i a b ↔ f b ≤ f a := by
  let R : MathEconLib.Preferences.CompletePreference (sig.Strategy i) :=
    { le := fun a b => onLine C x i b a
      isPreorder :=
        { refl := fun a => (h.total x i a a).elim id id
          trans := fun a b c hab hbc => h.transitive x i c b a hbc hab }
      isTotal := ⟨fun a b => h.total x i b a⟩ }
  obtain ⟨f, hf⟩ := R.exists_isRepresentedBy_real
  exact ⟨f, fun a b => hf b a⟩

/-- Reset the moving player's coordinate to choose the same representative
of a line from any point on it. Even an empty strategy type poses no problem,
since a profile provides a witness for every coordinate. -/
private noncomputable def base (x : Profile sig) (i : ι) : Profile sig :=
  Profile.update x i (Classical.choice (show Nonempty (sig.Strategy i) from ⟨x i⟩))

private theorem base_update (x : Profile sig) (i : ι) (a : sig.Strategy i) :
    base (Profile.update x i a) i = base x i :=
  Profile.update_idem ..

/-- Exact test on all menus. Only the individual action sets need be finite.
There can be infinitely many players. -/
theorem nash_representation_iff [∀ i, Finite (sig.Strategy i)]
    (C : Guidance (Profile sig)) :
    (∃ u : Profile sig → ι → ℝ, nashChoice u = C) ↔ Strategic C := by
  constructor
  · rintro ⟨u, rfl⟩
    exact strategic_nashChoice u
  · intro h
    choose f hf using line_payoff h
    let u := fun (x : Profile sig) (i : ι) => f (base x i) i (x i)
    refine ⟨u, h.toWithPreorders.choice_eq u ?_⟩
    intro x i a
    simp only [u, base_update, Profile.update_same]
    rw [← hf]
    simp only [onLine, base, Profile.update_idem, Profile.update_eq_self]

end NormsAndGameTheory
