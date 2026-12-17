module

public import Normative.Scheme
public import NormsAndGameTheory.Menus

/-!
# Identifying normative value with incentives

At a profile each player considers replacements of their own action.
An action is permitted exactly when the resulting profile is permitted.
The game supplies a possible ranking for that decision.
-/

@[expose] public section

namespace NormsAndGameTheory
open GameTheory Normative

universe p a o

variable {ι : Type p} {sig : GameSignature.{p,a,o} ι} {E : Type*} [DecidableEq ι]

/-- Holding the other players fixed turns a joint rule into an individual menu filter. -/
def permissions (P : Set (Profile sig)) (x : Profile sig) (i : ι) :
    Guidance (sig.Strategy i) where
  choose M := {b | b ∈ M ∧ Profile.update x i b ∈ P}
  subset _ _ h := h.1

/-- The rankings and permissions come from a single scheme. The classification
of events is supplied independently. The meanings of standards may vary by state. -/
def Generated (D : Dynamics (Profile sig) E) (P : Set (Profile sig))
    (R : Profile sig → ∀ i, Normative.Ranking (sig.Strategy i)) : Prop :=
  ∃ (N : Type (max p a)) (c : Scheme (Profile sig) E N sig.Strategy)
    (k : System (Profile sig) E N sig.Strategy),
    k ∈ c.models ∧ k.toDynamics = D ∧
    k.conduct = fun x i => (R x i, permissions P x i)

/-- The scheme test reduces to closure of permissions under the supplied
ranking on each unilateral menu. -/
theorem generated_iff (D : Dynamics (Profile sig) E) (P : Set (Profile sig))
    (R : Profile sig → ∀ i, Normative.Ranking (sig.Strategy i)) :
    Generated D P R ↔ ∀ x i b c, (R x i).ge b c →
      Profile.update x i c ∈ P → Profile.update x i b ∈ P := by
  unfold Generated
  rw [Scheme.free_iff D (fun x i => (R x i, permissions P x i))]
  constructor
  · intro h x i b c hbc hc
    obtain ⟨Q, upper, he⟩ := h x i
    have agree (a : sig.Strategy i) : Profile.update x i a ∈ P ↔ a ∈ Q := by
      simpa [permissions] using Set.ext_iff.mp (he Set.univ) a
    exact (agree b).mpr (upper hbc ((agree c).mp hc))
  · intro h x i
    exact ⟨{b | Profile.update x i b ∈ P}, fun {b c} => h x i b c, fun _ => rfl⟩

/-- With normative value unobserved, every permission set and every classification
of events can be realized, independently of any fixed game played on these profiles. -/
theorem exists_generated (D : Dynamics (Profile sig) E) (P : Set (Profile sig)) :
    ∃ R, Generated D P R := by
  refine ⟨fun _ _ => ⟨Eq, fun _ => rfl, Eq.trans⟩, (generated_iff ..).mpr ?_⟩
  rintro x i b c (rfl : b = c)
  exact id

/-- Player `i` evaluates a replacement by its private payoff. -/
def incentives (u : Profile sig → ι → ℝ) (x : Profile sig) (i : ι) :
    Normative.Ranking (sig.Strategy i) :=
  byPayoff (fun b => u (Profile.update x i b) i)

/-- If the private ranking is also normative value, leaving permission must
strictly hurt the deviator. Comparisons entirely within permission remain free. -/
theorem generated_incentives_iff (D : Dynamics (Profile sig) E)
    (P : Set (Profile sig)) (u : Profile sig → ι → ℝ) :
    Generated D P (incentives u) ↔
      ∀ x ∈ P, ∀ i b, Profile.update x i b ∉ P → u (Profile.update x i b) i < u x i := by
  rw [generated_iff]
  constructor
  · intro h x hx i b hb
    apply lt_of_not_ge
    intro he
    apply hb
    apply h x i b (x i)
    · simpa only [incentives, byPayoff, Profile.update_eq_self] using he
    · rwa [Profile.update_eq_self]
  · intro h x i b c hbc hc
    by_contra hb
    have hl := h _ hc i b (by rwa [Profile.update_idem])
    rw [Profile.update_idem] at hl
    exact hl.not_ge hbc

/-- On a singleton permission set, agreement between private and normative
rankings is exactly strict Nash at that profile. Other equilibria may exist. -/
theorem generated_singleton_iff (D : Dynamics (Profile sig) E)
    (u : Profile sig → ι → ℝ) (x : Profile sig) :
    Generated D {x} (incentives u) ↔ IsStrictNash (profileForm sig) (euPreference u) x := by
  rw [generated_incentives_iff, strictNash_iff_mathEcon]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h i b hb
    exact h i b fun e => hb (by simpa using congrFun e i)
  · intro h i b hb
    exact h i b fun e => hb (by rw [e, Profile.update_eq_self])

/-- If relative value and permission come from the scheme, deleting prohibited
targets cannot create an extra equilibrium among the permitted incumbents. -/
theorem generated_refine_eq_restrict {D : Dynamics (Profile sig) E}
    {P : Set (Profile sig)} {u : Profile sig → ι → ℝ}
    (h : Generated D P (incentives u)) (M : Set (Profile sig)) :
    (equilibria ((strategicGame u).nashProblem.refine (· ∈ P))).choose M =
      (nashChoice u).choose (M ∩ P) := by
  apply (refine_eq_restrict_iff (strategicGame u).nashProblem P).mpr _ M
  intro x hx _ y hy
  by_cases reach : ∃ i a, Profile.update x i a = y
  · obtain ⟨i, a, rfl⟩ := reach
    exact (survives_update u x i a).mpr
      ((generated_incentives_iff D P u).mp h x hx i a hy).le
  · exact survives_of_no_move u fun i a e => reach ⟨i, a, e⟩

/-- An isolated permitted profile is then a strict equilibrium. If it has
a permitted neighbour, strictness would contradict that neighbour being Nash. -/
theorem strict_iff_isolated_of_generated {D : Dynamics (Profile sig) E}
    {P : Set (Profile sig)} {u : Profile sig → ι → ℝ}
    (h : Generated D P (incentives u))
    (stable : ∀ x ∈ P, IsNash (profileForm sig) (euPreference u) x)
    {x : Profile sig} (hx : x ∈ P) :
    IsStrictNash (profileForm sig) (euPreference u) x ↔ IsolatedIn P x := by
  constructor
  · intro hs
    exact ⟨hx, fun i a ha hy => (strict_isolated hs).2 i a ha (stable _ hy)⟩
  · intro hi
    rw [strictNash_iff_mathEcon]
    exact fun i b hb => (generated_incentives_iff D P u).mp h x hx i b (hi.2 i b hb)

end NormsAndGameTheory
