module

public import DesignThresholds.FreshSteps
public import DesignThresholds.OrdinaryLink

@[expose] public section

/-! Transfer from a lower-rank link sample to its assigned physical block
coordinates in the precover. A zero-demand face can rule out an unassigned block. -/
noncomputable section
namespace DesignThresholds.Bernoulli
variable {E F : Type*} [DecidableEq E] [DecidableEq F]

theorem expect_map (Q : Finset E) (ι : E ↪ F) (p : ℝ) (X : Finset F → ℝ) :
    expect (Q.map ι) p X = expect Q p (fun H => X (H.map ι)) := by
  induction Q using Finset.induction_on generalizing X with
  | empty => simp [expect,weight]
  | @insert e Q he ih =>
    rw [Finset.map_insert,expect_insert (by simpa using he),expect_insert he,ih X,
      ih (fun H => X (insert (ι e) H))]
    simp [Finset.map_insert]

theorem prob_map (Q : Finset E) (ι : E ↪ F) (p : ℝ) (A : Finset F → Prop) :
    prob (Q.map ι) p A = prob Q p (fun H => A (H.map ι)) := by
  classical
  rw [←expect_indicator,←expect_indicator,expect_map]

/-- Restricting to predetermined coordinates gives their Bernoulli law. -/
theorem prob_inter (Q B : Finset E) (sub : B ⊆ Q) (p : ℝ) (A : Finset E → Prop) :
    prob Q p (fun H => A (H∩B)) = prob B p A := by
  classical
  rw [←expect_indicator,←expect_indicator]
  conv_lhs => arg 1; rw [←Finset.union_sdiff_of_subset sub]
  rw [expect_union _ _ Finset.disjoint_sdiff]
  apply expect_congr
  intro H hH
  apply (expect_congr p ?_).trans (expect_const _ p _)
  intro K hK
  have d : Disjoint K B := Finset.disjoint_left.mpr fun {_} hx => (Finset.mem_sdiff.mp (hK hx)).2
  rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hH,
    Finset.disjoint_iff_inter_eq_empty.mp d,Finset.union_empty]

end DesignThresholds.Bernoulli

namespace DesignThresholds.Precover

/-- Any chosen block outside the assigned domain would either be forbidden
or use a zero-demand face. -/
theorem solution_assigned {V : Type*} [DecidableEq V] {Q B Z A : Finset (Finset V)}
    (faces : Finset (Finset V)) (m : Finset V → ℕ) (legal : A ⊆ Q \ Z)
    (exactDegrees : ∀ e ∈ faces, degree A e = m e)
    (outside : ∀ t ∈ Q, t ∉ B → t ∈ Z ∨ ∃ e∈faces, e⊆t ∧ m e=0) : A ⊆ B := by
  classical
  intro t ht
  obtain ⟨inQ,notZ⟩ := Finset.mem_sdiff.mp (legal ht)
  by_contra notB
  rcases outside t inQ notB with forbidden | ⟨e,face,through,zero⟩
  · exact notZ forbidden
  · have pos : 0 < degree A e := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,through⟩⟩
    rw [exactDegrees e face,zero] at pos
    omega

/-- A successful lower-rank link solution gives a physical packing using
only the current assigned coordinates and meeting the side-face tests. -/
theorem physical_step {n q r lam : ℕ} (S : Finset (Fin n)) (sr : S.card ≤ r) (rq : r ≤ q)
    (m : Finset (Fin n) → ℕ) (bounded : ∀ e, m e ≤ lam)
    (B Z : Finset (Finset (Fin (n-S.card)))) (subB : B ⊆ ordinary (n-S.card) (q-S.card))
    (outside : ∀ t∈ordinary (n-S.card) (q-S.card), t ∉ B →
      t ∈ Z ∨ ∃ e∈ordinary (n-S.card) (r-S.card), e⊆t ∧ m (lift S e)=0)
    (side : ∀ Q∈B \ Z, ∀ f ⊆ lift S Q, f.card = r → ¬ S ⊆ f → m f = lam)
    {p₀ p : ℝ} (hp₀ : 0≤p₀) (hinc : p₀≤p) (hp : p≤1) :
    Bernoulli.prob (ordinary (n-S.card) (q-S.card)) p₀
      (Robust.Decomposes (ordinary (n-S.card) (r-S.card)) Z (fun e => m (lift S e))) ≤
    Bernoulli.prob (B.map (liftEmbedding S)) p (fun H =>
      ∃ Y ⊆ H \ Z.map (liftEmbedding S), Y ⊆ ordinary n q ∧
        (∀ e ∈ ordinary n r, S ⊆ e → degree Y e = m e) ∧
        (∀ e ∈ ordinary n r, degree Y e ≤ m e)) := by
  classical
  apply (Bernoulli.prob_mono_param _ hp₀ hinc hp (A := Robust.Decomposes _ _ _)
    (fun _ _ sub ⟨A,allowed,cov⟩ => ⟨A,allowed.trans (fun _ ht => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩),cov⟩)).trans
  rw [Bernoulli.prob_map,←Bernoulli.prob_inter _ _ subB]
  apply Bernoulli.prob_mono_event (hp₀.trans hinc) hp
  intro H hH yes
  obtain ⟨A,allowed,coverage⟩ := yes
  have legal : A ⊆ ordinary (n-S.card) (q-S.card) \ Z :=
    allowed.trans (fun _ ht => Finset.mem_sdiff.mpr ⟨hH (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩)
  have inB := solution_assigned _ _ legal coverage outside
  have packing := lift_packing S sr rq m bounded A (fun _ ht => (Finset.mem_sdiff.mp (legal ht)).1)
    coverage (fun t ht => side t (Finset.mem_sdiff.mpr ⟨inB ht,(Finset.mem_sdiff.mp (legal ht)).2⟩))
  refine ⟨A.map (liftEmbedding S),?_,packing⟩
  intro t ht
  obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨sample,noZ⟩ := Finset.mem_sdiff.mp (allowed hI)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨I,Finset.mem_inter.mpr ⟨sample,inB hI⟩,rfl⟩,
    fun hz => noZ ((Finset.mem_map' _).mp hz)⟩

end DesignThresholds.Precover
