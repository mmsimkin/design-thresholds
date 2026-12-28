module

public import DesignThresholds.Shared.RestrictionStep
public import DesignThresholds.Shared.LargeGroups

@[expose] public section

/-! Actual word groups and the weighted output of a restriction step in §5. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- Removing all symbols at the current slot gives the key used to group words. -/
def key (slot : E → I) (i : I) (P : Finset E) := P.filter (fun e => slot e ≠ i)

omit [DecidableEq E] in
private theorem key_eq_self {slot : E → I} {i : I} {T : Finset E} (off : OffSlot slot i T) :
    key slot i T = T := Finset.filter_true_of_mem off

private theorem key_insert {slot : E → I} {i : I} {T : Finset E} {e : E}
    (off : OffSlot slot i T) (atSlot : slot e = i) : key slot i (insert e T) = T := by
  unfold key
  rw [Finset.filter_insert, ite_eq_right (not_not_intro atSlot)]
  exact key_eq_self off

omit [DecidableEq I] in
private theorem insert_injective_off {slot : E → I} {i : I} {T : Finset E}
    (off : OffSlot slot i T) {e f : E} (he : slot e = i)
    (eq : insert e T = insert f T) : e = f := by
  have h : e ∈ insert f T := eq ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp h).resolve_right (fun ht => off e ht he)

/-- Distinct keys T carry their local symbol sets. The last field describes the input
family exactly. -/
structure Grouping (slot : E → I) (i : I) (W : Finset (Finset E)) where
  keys : Finset (Finset E)
  symbols : Finset E → Finset E
  off : ∀ T ∈ keys, OffSlot slot i T
  atSlot : ∀ T ∈ keys, ∀ e ∈ symbols T, slot e = i
  input : ∀ P, P ∈ W ↔ ∃ T ∈ keys, ∃ e ∈ symbols T, insert e T = P

/-- Any family with exactly one visible symbol per word at this slot admits the
paper's grouping by identical other entries. -/
def Grouping.ofWords (slot : E → I) (i : I) (W : Finset (Finset E))
    (uniq : ∀ P ∈ W, Set.InjOn slot (P : Set E))
    (full : ∀ P ∈ W, ∃ e ∈ P, slot e = i) : Grouping slot i W where
  keys := W.image (key slot i)
  symbols T := (W.biUnion id).filter (fun e => slot e = i ∧ insert e T ∈ W)
  off := by
    intro T hT
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hT
    exact fun _ hx => (Finset.mem_filter.mp hx).2
  atSlot := fun _ _ _ he => (Finset.mem_filter.mp he).2.1
  input := by
    intro P
    constructor
    · intro hP
      obtain ⟨e, heP, he⟩ := full P hP
      have eq : insert e (key slot i P) = P := by
        ext x
        simp only [key, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hx, _⟩)
          exacts [heP, hx]
        · intro hx
          by_cases h : slot x = i
          · exact Or.inl (uniq P hP hx heP (h.trans he.symm))
          · exact Or.inr ⟨hx, h⟩
      exact ⟨_, Finset.mem_image_of_mem _ hP, e, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨P, hP, heP⟩, he, by rw [eq]; exact hP⟩, eq⟩
    · rintro ⟨_, _, _, he, rfl⟩
      exact (Finset.mem_filter.mp he).2.2

namespace Grouping

variable {slot : E → I} {i : I} {W : Finset (Finset E)}

private theorem parent_iff (D : Grouping slot i W) {T : Finset E} {e : E}
    (off : OffSlot slot i T) (atSlot : slot e = i) :
    insert e T ∈ W ↔ T ∈ D.keys ∧ e ∈ D.symbols T := by
  constructor
  · intro h
    obtain ⟨T', ht, f, hf, eq⟩ := (D.input _).mp h
    have he := D.atSlot T' ht f hf
    have eqT := congrArg (key slot i) eq
    rw [key_insert (D.off T' ht) he, key_insert off atSlot] at eqT
    subst T'
    exact ⟨ht, insert_injective_off off he eq ▸ hf⟩
  · rintro ⟨ht, he⟩
    exact (D.input _).mpr ⟨T, ht, e, he, rfl⟩

/-- The output of one group, once its action has been decided. -/
def batch (action : GroupAction) (T A : Finset E) : Finset (Finset E) :=
  match action with
  | .reject => ∅
  | .star => {T}
  | .optional => A.image (fun e => insert e T)

def result (D : Grouping slot i W) (g : Finset E → GroupAction) :=
  D.keys.biUnion (fun T => batch (g T) T (D.symbols T))

/-- A nonrejected group must have a retained symbol. -/
def Supported (D : Grouping slot i W) (g : Finset E → GroupAction) (R : Finset E) : Prop :=
  ∀ T ∈ D.keys, g T ≠ .reject → ∃ f ∈ D.symbols T, f ∈ R

theorem outputs (D : Grouping slot i W) (g : Finset E → GroupAction) (R : Finset E)
    (hs : D.Supported g R) (P : Finset E) :
    P ∈ D.result g ↔ Output slot i R W (.groups g) P := by
  constructor
  · intro hp
    obtain ⟨T, ht, hp⟩ := Finset.mem_biUnion.mp hp
    have off := D.off T ht
    cases act : g T with
    | reject => simp [batch, act] at hp
    | star =>
      obtain ⟨f, hf, hr⟩ := hs T ht (by simp [act])
      have heq : P = T := by simpa [batch, act] using hp
      subst P
      exact Output.star act off (D.atSlot _ ht _ hf) hr ((D.input _).mpr ⟨T, ht, f, hf, rfl⟩)
    | optional =>
      obtain ⟨f, hf, hr⟩ := hs T ht (by simp [act])
      rw [act] at hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      exact Output.optional act off (D.atSlot _ ht _ he) ((D.input _).mpr ⟨_, ht, _, he, rfl⟩)
        (D.atSlot _ ht _ hf) hr ((D.input _).mpr ⟨_, ht, _, hf, rfl⟩)
  · intro h
    cases h with
    | star act off atSlot _ parent =>
      obtain ⟨ht, _⟩ := (D.parent_iff off atSlot).mp parent
      exact Finset.mem_biUnion.mpr ⟨_, ht, by simp [act, batch]⟩
    | optional act off atSlot parent _ _ _ =>
      obtain ⟨ht, he⟩ := (D.parent_iff off atSlot).mp parent
      exact Finset.mem_biUnion.mpr ⟨_, ht, by rw [act]; exact Finset.mem_image_of_mem _ he⟩

private theorem batch_key (D : Grouping slot i W) {g : Finset E → GroupAction} {T P : Finset E}
    (ht : T ∈ D.keys) (hp : P ∈ batch (g T) T (D.symbols T)) : key slot i P = T := by
  have off := D.off T ht
  cases act : g T with
  | reject => simp [batch, act] at hp
  | star =>
    have eq : P = T := by simpa [batch, act] using hp
    rw [eq, key_eq_self off]
  | optional =>
    rw [act] at hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact key_insert off (D.atSlot _ ht _ he)

def parentWeight (m : ℕ) (Λ : ℝ) (T : Finset E) := Λ ^ (m - (T.card + 1))

/-- Exact mass after each group is rejected, starred, or preserved. -/
theorem mass_result (D : Grouping slot i W) (g : Finset E → GroupAction) (m : ℕ) (Λ : ℝ)
    (bound : ∀ T ∈ D.keys, T.card < m) :
    familyMass m Λ (D.result g) = ∑ T ∈ D.keys, match g T with
      | .reject => 0
      | .star => Λ * parentWeight m Λ T
      | .optional => (D.symbols T).card * parentWeight m Λ T := by
  unfold familyMass result
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro T ht
    cases act : g T with
    | reject => simp [batch]
    | star =>
      simp only [batch, Finset.sum_singleton, wordWeight, parentWeight]
      have := bound T ht
      rw [show m-T.card = m-(T.card+1)+1 by omega, pow_succ, mul_comm]
    | optional =>
      unfold batch
      rw [Finset.sum_image]
      · have eq (e : E) (he : e ∈ D.symbols T) : wordWeight m Λ (insert e T) = parentWeight m Λ T := by
          have hn : e ∉ T := fun heT => D.off _ ht e heT (D.atSlot _ ht e he)
          simp [wordWeight, parentWeight, Finset.card_insert_of_notMem hn]
        rw [Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul]
      · exact fun _ he _ _ h => insert_injective_off (D.off T ht) (D.atSlot T ht _ he) h
  · intro T ht U hu hne
    exact Finset.disjoint_left.mpr fun {_} ha hb =>
      hne ((D.batch_key ht ha).symm.trans (D.batch_key hu hb))

/-- If every group keeps all its symbols, the resulting family is precisely the input. -/
theorem input_mass (D : Grouping slot i W) (m : ℕ) (Λ : ℝ)
    (bound : ∀ T ∈ D.keys, T.card < m) :
    familyMass m Λ W = groupMass D.keys D.symbols (parentWeight m Λ) := by
  have heq : D.result (fun _ => .optional) = W := by
    ext P
    rw [D.input P]
    simp [result, batch]
  calc
    _ = familyMass m Λ (D.result (fun _ => .optional)) := congrArg (familyMass m Λ) heq.symm
    _ = _ := ?_
  rw [D.mass_result _ m Λ bound]
  unfold groupMass
  apply Finset.sum_congr rfl
  intro T _
  exact mul_comm _ _

/-- The large-group two-hit rule and the small-group one-hit rule. -/
def policy (D : Grouping slot i W) (large : Finset (Finset E)) (H : Finset E) (T : Finset E) :=
  if T ∈ large then
    if 2 ≤ (H ∩ D.symbols T).card then GroupAction.optional else .reject
  else if Disjoint H (D.symbols T) then .reject else .star

omit [DecidableEq I] in
theorem policy_supported (D : Grouping slot i W) (large : Finset (Finset E)) (H : Finset E) :
    D.Supported (D.policy large H) H := by
  intro T _ hn
  by_contra! h
  have hd : Disjoint H (D.symbols T) := Finset.disjoint_left.mpr (fun {_} hx ha => h _ ha hx)
  have hem := Finset.disjoint_iff_inter_eq_empty.mp hd
  exact hn (by simp [policy, hd, hem])

omit [DecidableEq I] in
/-- Every group declared optional has a retained replacement different from a
specified displayed symbol. -/
theorem policy_optional_other (D : Grouping slot i W) (large : Finset (Finset E)) (H T : Finset E)
    (act : D.policy large H T = .optional) (e : E) :
    ∃ f ∈ D.symbols T, f ∈ H ∧ f ≠ e := by
  have htwo : 2 ≤ (H ∩ D.symbols T).card := by
    by_contra! h
    unfold policy at act
    split_ifs at act
    omega
  by_contra! h
  have hle : (H ∩ D.symbols T).card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    (h x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1).trans
      (h y (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hy).1).symm)
  omega

/-- Per-step family transition using exactly the sample-based group rule. -/
theorem policy_step (D : Grouping slot i W) {original : Finset (Finset E)} {O : Finset I}
    {Q R : Finset E} (run : Run slot R original O Q W) (fresh : i ∉ O)
    (large : Finset (Finset E)) :
    Run slot R original (insert i O) Q (D.result (D.policy large R)) :=
  run.step fresh (.groups (D.policy large R)) (D.outputs _ _ (D.policy_supported large R))

/-- The genuine output mass equals the input mass of the large groups less the
large-group loss, plus Λ times the hit weight of the small groups. -/
theorem policy_mass (D : Grouping slot i W) (m : ℕ) (Λ : ℝ)
    (bound : ∀ T ∈ D.keys, T.card < m) (large : Finset (Finset E))
    (hl : large ⊆ D.keys) (H : Finset E) :
    familyMass m Λ (D.result (D.policy large H)) =
      groupMass large D.symbols (parentWeight m Λ) - largeLoss large D.symbols (parentWeight m Λ) H +
      Λ * hitWeight (D.keys \ large) D.symbols (parentWeight m Λ) H := by
  classical
  rw [D.mass_result _ m Λ bound]
  rw [← Finset.sum_sdiff hl]
  unfold groupMass largeLoss
  rw [← Finset.sum_sub_distrib]
  rw [hitWeight_eq, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro T ht
    by_cases hc : 2 ≤ (H ∩ D.symbols T).card
    · have h' : ¬ (H ∩ D.symbols T).card ≤ 1 := by omega
      simp [policy, ht, hc, h', mul_comm]
    · have h' : (H ∩ D.symbols T).card ≤ 1 := by omega
      simp [policy, ht, hc, h']

  · apply Finset.sum_congr rfl
    intro T ht
    have hn := (Finset.mem_sdiff.mp ht).2
    by_cases hd : Disjoint H (D.symbols T) <;> simp [policy, hn, hd]

end Grouping
end DesignThresholds.Shared.Restriction
