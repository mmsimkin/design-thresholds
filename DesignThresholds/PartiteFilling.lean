module

public import DesignThresholds.PartiteLift
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Complete signed partite fillings with a bounded list and rooted support
(Appendix A, bounded rooted fillings). -/
noncomputable section
namespace DesignThresholds.PartiteLift
variable {K V : Type*} [DecidableEq K] [DecidableEq V]

/-- Number of signed occurrences after collecting equal entries. -/
def mass {X : Type*} (a : X →₀ ℤ) : ℤ := a.sum (fun _ z => |z|)

theorem mass_on {X : Type*} (a : X →₀ ℤ) {S : Finset X} (h : a.support ⊆ S) :
    mass a = ∑ x ∈ S, |a x| := a.sum_of_support_subset h _ (by simp)

theorem mass_add {X : Type*} (a b : X →₀ ℤ) : mass (a+b) ≤ mass a + mass b := by
  classical
  rw [mass_on (a+b) Finsupp.support_add,mass_on a (Finset.subset_union_left (s₂ := b.support)),
    mass_on b (Finset.subset_union_right (s₁ := a.support)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => abs_add_le ..)

private theorem mass_sub {X : Type*} (a b : X →₀ ℤ) : mass (a-b) ≤ mass a + mass b := by
  classical
  rw [mass_on (a-b) Finsupp.support_sub,mass_on a (Finset.subset_union_left (s₂ := b.support)),
    mass_on b (Finset.subset_union_right (s₁ := a.support)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => by
    rw [sub_apply, sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le (a x) (-(b x)))

theorem mass_push {X Y : Type*} (f : X → Y) (a : X →₀ ℤ) : mass (Finsupp.mapDomain f a) ≤ mass a := by
  classical
  rw [mass_on _ Finsupp.mapDomain_support]
  calc
    _ ≤ ∑ y ∈ a.support.image f, ∑ x ∈ a.support, if f x = y then |a x| else 0 := by
      apply Finset.sum_le_sum
      intro y _
      simp only [Finsupp.mapDomain,Finsupp.sum,_root_.sum_apply,Finsupp.single_apply]
      apply (Finset.abs_sum_le_sum_abs ..).trans_eq
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : y = f x <;> simp [h, eq_comm (a := f x)]
    _ = _ := by
      rw [Finset.sum_comm]
      change _ = ∑ x ∈ a.support, |a x|
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.mem_image_of_mem f hx]

omit [DecidableEq V] in
theorem marginal_self {I : Finset K} {b : SignedRows K V} (typed : ∀ t ∈ b.support, Typed I t) :
    marginal I b = b := by
  unfold marginal
  conv_rhs => rw [← Finsupp.mapDomain_id (v := b)]
  apply Finsupp.mapDomain_congr rfl
  intro t ht
  apply Finset.filter_true_of_mem
  intro x hx
  exact (typed t ht).1 ▸ Finset.mem_image_of_mem Prod.fst hx

omit [DecidableEq V] in
private theorem marginal_sub (J : Finset K) (a b : SignedRows K V) :
    marginal J (a-b) = marginal J a - marginal J b :=
  (Finsupp.mapDomain.addMonoidHom (restrict J)).map_sub a b

/-- One rank-r face array per part type; agreement is required on the common
parts of each pair. Agreement on smaller shared types follows by projection. -/
def OverlapBalanced (types : Finset (Finset K)) (B : Finset K → SignedRows K V) : Prop :=
  ∀ I ∈ types, ∀ J ∈ types, marginal (I ∩ J) (B I) = marginal (I ∩ J) (B J)

/-- Integral common extension of consistent signed part-type arrays. One
fresh label per part suffices to keep all old labels of a block together in
one input support row. The explicit mass bound counts signed occurrences.
The type list may be empty and the common rank may be zero. -/
theorem rooted_filling (A : Finset K) (old : Row K V) (z : K → V)
    (fresh : ∀ i ∈ A, (i,z i) ∉ old) (types : Finset (Finset K)) (B : Finset K → SignedRows K V)
    (inside : ∀ I ∈ types, I ⊆ A) (typed : ∀ I ∈ types, ∀ u ∈ (B I).support, Typed I u)
    (balanced : OverlapBalanced types B) {M : ℤ} (size : ∀ I ∈ types, mass (B I) ≤ M) :
    ∃ F : SignedRows K V, (∀ I ∈ types, marginal I F = B I) ∧
      (∀ t ∈ F.support, Typed A t ∧ ∃ I ∈ types, ∃ u ∈ (B I).support, t ∩ old ⊆ u) ∧
      mass F ≤ ((2:ℤ)^types.card-1)*M := by
  classical
  induction types using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp [mass]⟩
  | @insert I types hI ih =>
    have mem : ∀ J ∈ types, J ∈ insert I types := fun _ => Finset.mem_insert_of_mem
    have memI : I ∈ insert I types := Finset.mem_insert_self ..
    obtain ⟨F,oldm,oldrows,oldmass⟩ := ih (fun _ h => inside _ (mem _ h))
      (fun _ h => typed _ (mem _ h)) (fun J hJ T hT => balanced J (mem J hJ) T (mem T hT))
      (fun _ h => size _ (mem _ h))
    let diff := B I - marginal I F
    let extra := Finsupp.mapDomain (pad A I z) diff
    have isub := inside I memI
    have diffRows (u : Row K V) (hu : u ∈ diff.support) :
        Typed I u ∧ ∃ J ∈ insert I types, ∃ v ∈ (B J).support, u ∩ old ⊆ v := by
      rcases Finset.mem_union.mp (Finsupp.support_sub hu) with hj | hj
      · exact ⟨typed I memI u hj,I,memI,u,hj,Finset.inter_subset_left⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
        obtain ⟨shape,J,hJ,v,hv,oldin⟩ := oldrows t ht
        exact ⟨typed_restrict isub shape,J,mem J hJ,v,hv,
          (Finset.inter_subset_inter_right (Finset.filter_subset ..)).trans oldin⟩
    have zero (J) (hJ : J ∈ types) : marginal (I ∩ J) diff = 0 := by
      rw [show diff = _ - _ from rfl,marginal_sub,marginal_marginal Finset.inter_subset_left,
        balanced I memI J (mem J hJ),← oldm J hJ,marginal_marginal Finset.inter_subset_right,
        sub_self]
    refine ⟨F + extra,?_,?_,?_⟩
    · intro J hJ
      change Finsupp.mapDomain _ (F+extra) = B J
      rw [Finsupp.mapDomain_add]
      change marginal J F + marginal J extra = B J
      rw [show extra = _ from rfl,marginal_pad (inside J hJ)]
      rcases Finset.mem_insert.mp hJ with eq | hj
      · subst J
        rw [Finset.inter_self,marginal_self (fun u hu => (diffRows u hu).1)]
        have same : Finsupp.mapDomain (pad I I z) diff = diff := by
          have eq : pad I I z = restrict I := by funext u; simp [pad]
          rw [eq]; exact marginal_self (fun u hu => (diffRows u hu).1)
        rw [same]
        dsimp only [diff]; exact add_sub_cancel _ _
      · rw [zero J hj,Finsupp.mapDomain_zero,add_zero,oldm J hj]
    · intro t ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht
      · obtain ⟨shape,J,hJ,u,hu,sub⟩ := oldrows t ht
        exact ⟨shape,J,mem J hJ,u,hu,sub⟩
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
        obtain ⟨shape,J,hJ,v,hv,oldin⟩ := diffRows u hu
        refine ⟨typed_pad isub z shape,J,hJ,v,hv,?_⟩
        intro x hx
        obtain ⟨hpad,hxold⟩ := Finset.mem_inter.mp hx
        rcases (mem_pad _).mp hpad with h | ⟨ha,_,hz⟩
        · exact oldin (Finset.mem_inter.mpr ⟨h.1,hxold⟩)
        · have eq : x = (x.1,z x.1) := Prod.ext rfl hz
          exact False.elim (fresh x.1 ha (eq ▸ hxold))
    · have step := mass_add F extra
      have ex : mass extra ≤ mass diff := mass_push .. 
      have dx := mass_sub (B I) (marginal I F)
      have rest : mass (marginal I F) ≤ mass F := mass_push ..
      change mass diff ≤ _ at dx
      rw [Finset.card_insert_of_notMem hI,pow_succ]
      linarith only [step,ex,dx,rest,oldmass,size I memI]

/-- Slice of a physical signed array on a single part type. -/
def slice (I : Finset K) (Z : SignedRows K V) := Z.filter (fun t => t.image Prod.fst = I)

/-- Balance for the physical input in Appendix A: sums on any fewer than r
parts agree between every two containing types. -/
def Balanced (A : Finset K) (r : ℕ) (Z : SignedRows K V) : Prop :=
  ∀ I ∈ A.powersetCard r, ∀ J ∈ A.powersetCard r, ∀ T ⊆ I, T ⊆ J → T.card < r →
    marginal T (slice I Z) = marginal T (slice J Z)

/-- All signed faces assemble into one integral combination of full block
boundaries, whose old labels lie inside one actual support face. The mass of
each input slice is bounded by M, and the bound on occurrences depends only
on M and the number of face types. -/
theorem rooted_boundary_filling (A : Finset K) (r : ℕ) (Z : SignedRows K V) {M : ℤ}
    (shape : ∀ u ∈ Z.support, u.image Prod.fst ∈ A.powersetCard r ∧ Typed (u.image Prod.fst) u)
    (balanced : Balanced A r Z) (bounded : ∀ I ∈ A.powersetCard r, mass (slice I Z) ≤ M)
    (old : Row K V) (z : K → V) (fresh : ∀ i ∈ A, (i,z i) ∉ old) :
    ∃ F : SignedRows K V, inclusion r F = Z ∧
      (∀ t ∈ F.support, Typed A t ∧ ∃ u ∈ Z.support, t ∩ old ⊆ u) ∧
      mass F ≤ ((2:ℤ)^(A.card.choose r)-1)*M := by
  classical
  have typed (I) (_ : I ∈ A.powersetCard r) (u) (hu : u ∈ (slice I Z).support) : Typed I u := by
    obtain ⟨hu,eq⟩ := Finset.mem_filter.mp hu
    exact eq ▸ (shape u hu).2
  have compat : OverlapBalanced (A.powersetCard r) (fun I => slice I Z) := by
    intro I hI J hJ
    by_cases same : I = J
    · rw [same]
    · apply balanced I hI J hJ _ Finset.inter_subset_left Finset.inter_subset_right
      have hi := (Finset.mem_powersetCard.mp hI).2
      have hj := (Finset.mem_powersetCard.mp hJ).2
      apply lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans_eq hi)
      intro eq
      have left := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := I) (s₂ := J)) (le_of_eq (hi.trans eq.symm))
      have right := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := I) (s₂ := J)) (le_of_eq (hj.trans eq.symm))
      exact same (left.symm.trans right)
  obtain ⟨F,proj,support,cost⟩ := rooted_filling A old z fresh (A.powersetCard r) (fun I => slice I Z)
    (fun _ h => (Finset.mem_powersetCard.mp h).1) typed compat bounded
  refine ⟨F,?_,?_,by simpa only [Finset.card_powersetCard] using cost⟩
  · rw [inclusion_eq_marginals r (fun t ht => (support t ht).1),Finset.sum_congr rfl proj]
    ext u
    simp only [_root_.sum_apply,slice,Finsupp.filter_apply,Finset.sum_ite_eq]
    by_cases hu : u ∈ Z.support
    · simp [(shape u hu).1]
    · simp [Finsupp.notMem_support_iff.mp hu]
  · intro t ht
    obtain ⟨shape,I,_,u,hu,sub⟩ := support t ht
    exact ⟨shape,u,(Finset.mem_filter.mp hu).1,sub⟩

end DesignThresholds.PartiteLift
