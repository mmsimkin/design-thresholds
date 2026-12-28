module

public import DesignThresholds.PartiteLink
public import DesignThresholds.PivotSample

@[expose] public section

/-! Fixed-pivot physical batches and their probability on the actually
assigned transversal blocks. A fictitious bit through a zero-demand row
cannot be used by any successful packing. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset
variable {q n j r lam : ℕ}

namespace Pivot
theorem degree_lift (S : Pivot q n j) (A : Finset (Finset (Fin (q-j)×Fin n))) (I : Finset (Fin (q-j)×Fin n)) :
    degree (A.map S.embedding) (S.lift I) = degree A I := by
  unfold degree
  rw [filter_map,card_map]
  congr 1
  ext Q
  simp only [mem_filter,Function.comp_apply]
  change (_ ∧ S.lift I ⊆ S.lift Q) ↔ _
  rw [lift_subset]
end Pivot

theorem lift_packing (S : Pivot q n j) (sr : j≤r) (rq : r≤q) (m : Finset (Fin q×Fin n)→ℕ) (bounded : ∀e,m e≤lam)
    (A : Finset (Finset (Fin (q-j)×Fin n))) (blocks : A⊆partite (q-j) n (q-j))
    (cover : ∀e∈partite (q-j) n (r-j),degree A e=m (S.lift e))
    (side : ∀Q∈A,∀ f⊆S.lift Q, f.card=r → ¬ S.base⊆f → m f=lam) :
    let physical := A.map S.embedding
    physical ⊆partite q n q ∧ (∀e∈partite q n r,S.base⊆e → degree physical e=m e) ∧
      ∀e∈partite q n r, degree physical e≤m e := by
  intro physical
  have grown (Q) (hQ : Q∈A) : S.lift Q∈partite q n q := by
    simpa only [Nat.add_sub_of_le (sr.trans rq)] using S.lift_transversal.mpr (blocks hQ)
  have ranks : physical⊆partite q n q := by
    intro Q hQ
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hQ
    exact grown b hb
  have through (f) (face : f∈partite q n r) (base : S.base⊆f) : degree physical f=m f := by
    obtain ⟨I,rfl⟩ := S.exists_lift face base
    apply (S.degree_lift A I).trans (cover I ?_)
    exact S.lift_transversal.mp (by rwa [Nat.add_sub_of_le sr])
  have cap (e : Finset (Fin q×Fin n)) (size : e.card=r) (base : S.base⊆e) : degree physical e≤lam := by
    by_cases hit : (physical.filter (e⊆·)).Nonempty
    · obtain ⟨Q,hQ⟩ := hit
      obtain ⟨block,inside⟩ := mem_filter.mp hQ
      have face := Bulk.Partite.downward (ranks block) inside
      rw [size] at face
      exact (through e face base).le.trans (bounded e)
    · simp [degree,not_nonempty_iff_eq_empty.mp hit]
  have allBase (Q) (hQ : Q∈physical) : S.base⊆Q := by
    obtain ⟨I,_,rfl⟩ := mem_map.mp hQ
    exact subset_union_left
  refine ⟨ranks,through,?_⟩
  intro f face
  by_cases base : S.base⊆f
  · exact (through f face base).le
  · by_cases hit : (physical.filter (f⊆·)).Nonempty
    · obtain ⟨Q,hQ⟩ := hit
      obtain ⟨block,inside⟩ := mem_filter.mp hQ
      obtain ⟨I,hi,rfl⟩ := mem_map.mp block
      rw [side I hi f inside (mem_partite.mp face).1 base]
      exact batch_degree_le S.base ((mem_partite.mp S.rank).1.le.trans sr) physical allBase cap f (mem_partite.mp face).1
    · simp [degree,not_nonempty_iff_eq_empty.mp hit]

/-- A successful lower-rank link solution gives a physical packing using
only the current assigned coordinates and meeting the side-face tests. -/
theorem physical_step {n q j r lam : ℕ} (S : Pivot q n j) (sr : j≤r) (rq : r ≤ q)
    (m : Finset (Fin q×Fin n) → ℕ) (bounded : ∀ e, m e ≤ lam)
    (B Z : Finset (Finset ((Fin (q-j)×Fin n)))) (subB : B ⊆ partite (q-j) n (q-j))
    (outside : ∀ t∈partite (q-j) n (q-j), t ∉ B →
      t ∈ Z ∨ ∃ e∈partite (q-j) n (r-j), e⊆t ∧ m (S.lift e)=0)
    (side : ∀ Q∈B \ Z, ∀ f ⊆ S.lift Q, f.card = r → ¬ S.base ⊆ f → m f = lam)
    {p₀ p : ℝ} (hp₀ : 0≤p₀) (hinc : p₀≤p) (hp : p≤1) :
    Bernoulli.prob (partite (q-j) n (q-j)) p₀
      (Robust.Decomposes (partite (q-j) n (r-j)) Z (fun e => m (S.lift e))) ≤
    Bernoulli.prob (B.map (S.embedding)) p (fun H =>
      ∃ Y ⊆ H \ Z.map (S.embedding), Y ⊆ partite q n q ∧
        (∀ e ∈ partite q n r, S.base ⊆ e → degree Y e = m e) ∧
        (∀ e ∈ partite q n r, degree Y e ≤ m e)) := by
  classical
  apply (Bernoulli.prob_mono_param _ hp₀ hinc hp (A := Robust.Decomposes _ _ _)
    (fun _ _ sub ⟨A,allowed,cov⟩ => ⟨A,allowed.trans (fun _ ht => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩),cov⟩)).trans
  rw [Bernoulli.prob_map,←Bernoulli.prob_inter _ _ subB]
  apply Bernoulli.prob_mono_event (hp₀.trans hinc) hp
  intro H hH yes
  obtain ⟨A,allowed,coverage⟩ := yes
  have legal : A ⊆ partite (q-j) n (q-j) \ Z :=
    allowed.trans (fun _ ht => Finset.mem_sdiff.mpr ⟨hH (Finset.mem_sdiff.mp ht).1,(Finset.mem_sdiff.mp ht).2⟩)
  have inB := solution_assigned _ _ legal coverage outside
  have packing := lift_packing S sr rq m bounded A (fun _ ht => (Finset.mem_sdiff.mp (legal ht)).1)
    coverage (fun t ht => side t (Finset.mem_sdiff.mpr ⟨inB ht,(Finset.mem_sdiff.mp (legal ht)).2⟩))
  refine ⟨A.map (S.embedding),?_,packing⟩
  intro t ht
  obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨sample,noZ⟩ := Finset.mem_sdiff.mp (allowed hI)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨I,Finset.mem_inter.mpr ⟨sample,inB hI⟩,rfl⟩,
    fun hz => noZ ((Finset.mem_map' _).mp hz)⟩


/-- Conditional on the robust statement only at the lower rank. The part
size stays n and the constant in front of the physical failure rate is one. -/
theorem lower_rank_pivot (jr : j<r) (rq : r<q)
    (lower : Robust.PartiteInput (q-j) (r-j) lam) {a ψ : ℝ} (ap : 0<a) (pp : 0<ψ) :
    ∃ ζ>0,∃ N : ℕ,∀ n≥N,∀ (S : Pivot q n j) (O : Set (Finset (Fin (q-j)×Fin n)))
      (m : Finset (Fin q×Fin n)→ℕ) (B Z : Finset (Finset (Fin (q-j)×Fin n))),
    Robust.Balanced q r n m → (∀e,m e≤lam) →
    Robust.Instance (partite (q-j) n) (Robust.partClasses (q-j) n) (q-j) (r-j) lam n ζ O (fun e=>m (S.lift e)) Z →
    B⊆partite (q-j) n (q-j) →
    (∀t∈partite (q-j) n (q-j),t∉B → t∈Z ∨ ∃e∈partite (q-j) n (r-j),e⊆t ∧ m (S.lift e)=0) →
    (∀Q∈B \ Z, ∀f⊆S.lift Q,f.card=r → ¬S.base⊆f → m f=lam) →
    ∀ p : ℝ,rate (q-r) n 1 (r+a+ψ)≤p → p≤1 →
    1-Real.exp (-(a+j+ψ/4)*Real.log n) ≤ Bernoulli.prob (B.map S.embedding) p (fun H =>
      ∃ Y⊆H \ Z.map S.embedding,Y⊆partite q n q ∧ (∀f∈partite q n r,S.base⊆f → degree Y f=m f) ∧
        ∀f∈partite q n r,degree Y f≤m f) := by
  obtain ⟨ζ,zp,N,run⟩ := lower (a+j+ψ/4) (ψ/4) (by positivity) (by positivity)
  refine ⟨ζ,zp,max N 1,?_⟩
  intro n hn S O m B Z bal cap host dom outside side p main hp
  have ind := run n (by omega) O _ Z host (S.balanced_link jr.le bal)
  have args : ((r-j:ℕ):ℝ)+(a+j+ψ/4)+ψ/4=r+a+ψ/2 := by rw [Nat.cast_sub jr.le];ring
  rw [show q-j-(r-j)=q-r by omega,args] at ind
  have logn : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have mono : rate (q-r) n 1 (r+a+ψ/2) ≤ rate (q-r) n 1 (r+a+ψ) := by unfold rate;gcongr;linarith only [pp]
  exact ind.trans (physical_step S jr.le rq.le m cap B Z dom outside side (by unfold rate;positivity) (mono.trans main) hp)

end DesignThresholds.Precover.Partite
