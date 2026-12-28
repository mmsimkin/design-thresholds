module

public import DesignThresholds.Demand
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-! Ordinary links at pivots in the rank induction of §3. -/
noncomputable section
namespace DesignThresholds.Precover

variable {n : ℕ}

/-- The physical vertices outside a pivot, in a deterministic order. -/
def outside (S : Finset (Fin n)) : Fin (n-S.card) ≃ ↥Sᶜ :=
  (finCongr (show n - S.card = Sᶜ.card by simp [Finset.card_compl])).trans Sᶜ.equivFin.symm

def label (S : Finset (Fin n)) : Fin (n-S.card) ↪ Fin n :=
  (outside S).toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem label_not_mem (S : Finset (Fin n)) (i : Fin (n-S.card)) : label S i ∉ S :=
  Finset.mem_compl.mp ((outside S i).2)

theorem label_range (S : Finset (Fin n)) (v : Fin n) (h : v ∉ S) :
    ∃ i, label S i = v := by
  obtain ⟨i,hi⟩ := (outside S).surjective ⟨v,Finset.mem_compl.mpr h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def lift (S : Finset (Fin n)) (I : Finset (Fin (n-S.card))) : Finset (Fin n) :=
  S ∪ I.map (label S)

theorem base_subset (S : Finset (Fin n)) (I : Finset (Fin (n-S.card))) : S ⊆ lift S I :=
  Finset.subset_union_left

theorem lift_card (S : Finset (Fin n)) (I : Finset (Fin (n-S.card))) :
    (lift S I).card = S.card+I.card := by
  unfold lift
  rw [Finset.card_union_of_disjoint,Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx'
  exact label_not_mem S i hx

theorem lift_subset_lift {S : Finset (Fin n)} {I J : Finset (Fin (n-S.card))} :
    lift S I ⊆ lift S J ↔ I ⊆ J := by
  constructor
  · intro h x hx
    have h' := h (Finset.mem_union_right S (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
    rcases Finset.mem_union.mp h' with bad | good
    · exact (label_not_mem S x bad).elim
    · exact (Finset.mem_map' _).mp good
  · intro h
    exact Finset.union_subset_union_right (Finset.map_subset_map.mpr h)

def liftEmbedding (S : Finset (Fin n)) : Finset (Fin (n-S.card)) ↪ Finset (Fin n) :=
  ⟨lift S,fun _ _ h => Finset.Subset.antisymm (lift_subset_lift.mp h.subset) (lift_subset_lift.mp h.symm.subset)⟩

theorem exists_lift {S E : Finset (Fin n)} (h : S ⊆ E) :
    ∃ I : Finset (Fin (n-S.card)), lift S I = E := by
  let I := E.preimage (label S) (label S).injective.injOn
  refine ⟨I,?_⟩
  ext v
  simp only [lift,Finset.mem_union,Finset.mem_map, I,Finset.mem_preimage]
  constructor
  · rintro (hs | ⟨x,hx,rfl⟩)
    · exact h hs
    · exact hx
  · intro hv
    by_cases hs : v∈S
    · exact Or.inl hs
    · obtain ⟨x,rfl⟩ := label_range S v hs
      exact Or.inr ⟨x,hv,rfl⟩

theorem star_map (S : Finset (Fin n)) (k : ℕ) (I : Finset (Fin (n-S.card))) :
    (star (ordinary (n-S.card) k) I).map (liftEmbedding S) =
      star (ordinary n (S.card+k)) (lift S I) := by
  ext E
  simp only [Finset.mem_map,star,Finset.mem_filter,mem_ordinary]
  constructor
  · rintro ⟨J,⟨sz,sub⟩,rfl⟩
    exact ⟨(lift_card S J).trans (congrArg (S.card + ·) sz),lift_subset_lift.mpr sub⟩
  · rintro ⟨sz,sub⟩
    obtain ⟨J,rfl⟩ := exists_lift ((base_subset S I).trans sub)
    rw [lift_card] at sz
    exact ⟨J,⟨by omega,lift_subset_lift.mp sub⟩,rfl⟩

/-- Every incidence congruence of the ordinary link is exactly the ambient
congruence at the union of its test set with the pivot. -/
theorem divisible_link {q r : ℕ} (S : Finset (Fin n)) (sr : S.card ≤ r)
    {m : Finset (Fin n) → ℕ} (hm : Robust.OrdinaryDivisible q r n m) :
    Robust.OrdinaryDivisible (q-S.card) (r-S.card) (n-S.card) (fun e => m (lift S e)) := by
  intro i hi I hI
  have sz := mem_ordinary.mp hI
  have hi' : S.card+i<r := by omega
  have test := hm (S.card+i) hi' (lift S I) (mem_ordinary.mpr ((lift_card S I).trans (by rw [sz])))
  have hr : r = S.card+(r-S.card) := by omega
  rw [show star (ordinary n r) (lift S I) = (star (ordinary (n-S.card) (r-S.card)) I).map
    (liftEmbedding S) by rw [star_map,←hr],Finset.sum_map] at test
  simpa only [Nat.sub_sub] using! test

/-- Lifting distinct link blocks through the pivot preserves each link face degree. -/
theorem degree_lift (S : Finset (Fin n)) (A : Finset (Finset (Fin (n-S.card))))
    (I : Finset (Fin (n-S.card))) :
    degree (A.map (liftEmbedding S)) (lift S I) = degree A I := by
  unfold degree
  rw [Finset.filter_map]
  rw [Finset.card_map]
  congr 1
  ext Q
  simp only [Finset.mem_filter,Function.comp_apply]
  change (_ ∧ lift S I ⊆ lift S Q) ↔ _
  rw [lift_subset_lift]

/-- A batch through S uses at most λ copies of any r-face, including side
faces. For each side face f, choose an r-set through S inside S ∪ f once. -/
theorem batch_degree_le {V : Type*} [DecidableEq V] {r lam : ℕ} (S : Finset V)
    (hr : S.card ≤ r) (A : Finset (Finset V)) (pivot : ∀ Q∈A, S ⊆ Q)
    (through : ∀ e : Finset V, e.card = r → S ⊆ e → degree A e ≤ lam)
    (f : Finset V) (size : f.card = r) : degree A f ≤ lam := by
  have enough : r ≤ (S∪f).card := size ▸ Finset.card_le_card (Finset.subset_union_right : f ⊆ S∪f)
  obtain ⟨e,base,small,he⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left : S ⊆ S∪f) hr enough
  apply le_trans _ (through e he base)
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨hQ,inside⟩ := Finset.mem_filter.mp hQ
  exact Finset.mem_filter.mpr ⟨hQ,small.trans (Finset.union_subset (pivot Q hQ) inside)⟩

/-- An actual solution of the link problem lifts to a legal physical batch,
subject to the manuscript's side-face test. Its physical blocks stay distinct
and exhaust all residual demands through the pivot. -/
theorem lift_packing {q r lam : ℕ} (S : Finset (Fin n)) (sr : S.card ≤ r) (rq : r ≤ q)
    (m : Finset (Fin n) → ℕ) (bounded : ∀ e, m e ≤ lam)
    (A : Finset (Finset (Fin (n-S.card)))) (blocks : A ⊆ ordinary (n-S.card) (q-S.card))
    (cover : ∀ e ∈ ordinary (n-S.card) (r-S.card), degree A e = m (lift S e))
    (side : ∀ Q ∈ A, ∀ f ⊆ lift S Q, f.card = r → ¬ S ⊆ f → m f = lam) :
    let physical := A.map (liftEmbedding S)
    physical ⊆ ordinary n q ∧
      (∀ f ∈ ordinary n r, S ⊆ f → degree physical f = m f) ∧
      (∀ f ∈ ordinary n r, degree physical f ≤ m f) := by
  let physical := A.map (liftEmbedding S)
  have hthrough (f : Finset (Fin n)) (sz : f.card = r) (base : S ⊆ f) : degree physical f = m f := by
    obtain ⟨I,rfl⟩ := exists_lift base
    rw [lift_card] at sz
    exact (degree_lift S A I).trans (cover I (mem_ordinary.mpr (by omega)))
  have pivot (Q) (hQ : Q∈physical) : S ⊆ Q := by
    obtain ⟨I,_,rfl⟩ := Finset.mem_map.mp hQ
    exact base_subset S I
  refine ⟨?_,fun f hf => hthrough f (mem_ordinary.mp hf),?_⟩
  · intro Q hQ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp hQ
    have sz := mem_ordinary.mp (blocks hI)
    apply mem_ordinary.mpr
    change (lift S I).card = q
    rw [lift_card]
    omega
  · intro f hf
    have sz := mem_ordinary.mp hf
    by_cases base : S ⊆ f
    · exact (hthrough f sz base).le
    by_cases hit : ∃ Q∈A, f ⊆ lift S Q
    · obtain ⟨Q,hQ,inside⟩ := hit
      rw [side Q hQ f inside sz base]
      exact batch_degree_le S sr physical pivot (fun e rank sub => (hthrough e rank sub).le.trans (bounded e)) f sz
    · have no : (physical.filter (f ⊆ ·)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro Q hQ
        obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hQ
        obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp mem
        exact hit ⟨I,hI,sub⟩
      change (physical.filter (f ⊆ ·)).card ≤ _
      simp [no]

end DesignThresholds.Precover
