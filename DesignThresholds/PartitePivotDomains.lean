module

public import DesignThresholds.PartitePivotForbidden

@[expose] public section

/-! The predetermined exposure domain, including unused auxiliary link bits
on forbidden or zero-demand coordinates. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite.Restrictions
open Finset Cascade
variable {q n r j lam : ℕ} (F : Restrictions q n)

def domain (S : Row q n) := (star (partite q n q) S).filter (Survives F.past)

def linkPool (r : ℕ) (m : Row q n→ℕ) (S : Pivot q n j) :=
  (partite (q-j) n (q-j)).filter (fun t=>Survives F.past (S.lift t) ∧ ∀e∈(S.lift t).powersetCard r,S.base⊆e → m e≠0)

def linkForbidden (r lam : ℕ) (γ : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ) (S : Pivot q n j) :=
  (partite (q-j) n (q-j)).filter (fun t=> S.lift t∈F.forbidden r lam γ O m S.base)

theorem map_linkForbidden (O : Set (Row q n)) (γ : ℝ) (m : Row q n→ℕ) (S : Pivot q n j) (jq : j≤q) :
    (F.linkForbidden r lam γ O m S).map S.embedding=F.forbidden r lam γ O m S.base := by
  ext Q
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp ht).2
  · intro h
    obtain ⟨star,_,_⟩ := mem_filter.mp h
    obtain ⟨rank,base⟩ := mem_filter.mp star
    obtain ⟨t,rfl⟩ := S.exists_lift rank base
    exact mem_map.mpr ⟨t,mem_filter.mpr ⟨S.lift_transversal.mp (by rwa [Nat.add_sub_of_le jq]),h⟩,rfl⟩

theorem link_pool_domain (m : Row q n→ℕ) (S : Pivot q n j) (jq : j≤q) :
    (F.linkPool r m S).map S.embedding ⊆ F.domain S.base := by
  intro Q hQ
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hQ
  obtain ⟨rank,live,_⟩ := mem_filter.mp ht
  have grown : S.lift t ∈ partite q n q := by
    simpa only [Nat.add_sub_of_le jq] using S.lift_transversal.mpr rank
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨grown,subset_union_left⟩,live⟩

theorem outside_pool (O : Set (Row q n)) (γ : ℝ) (m : Row q n→ℕ) (S : Pivot q n j) (jr : j≤r) (jq : j≤q)
    {t} (rank : t∈partite (q-j) n (q-j)) (out : t∉F.linkPool r m S) :
    t∈F.linkForbidden r lam γ O m S ∨ ∃e∈partite (q-j) n (r-j), e⊆t ∧ m (S.lift e)=0 := by
  have grown : S.lift t∈partite q n q := by simpa only [Nat.add_sub_of_le jq] using S.lift_transversal.mpr rank
  by_cases pos : ∀e∈(S.lift t).powersetCard r,S.base⊆e → m e≠0
  · have old : ¬Survives F.past (S.lift t) := fun h => out (mem_filter.mpr ⟨rank,h,pos⟩)
    have dirty : ¬Survives (F.records r O) (S.lift t) :=
      fun live => old (fun P hP => live P (mem_union_right _ hP))
    exact Or.inl (mem_filter.mpr ⟨rank,mem_filter.mpr ⟨mem_filter.mpr ⟨grown,subset_union_left⟩,
      pos,Or.inr (Or.inr (Or.inl dirty))⟩⟩)
  · push Not at pos
    obtain ⟨E,inQ,base,zero⟩ := pos
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp inQ
    have legal := Bulk.Partite.downward grown inc
    rw [sz] at legal
    obtain ⟨e,rfl⟩ := S.exists_lift legal base
    exact Or.inr ⟨e,S.lift_transversal.mp (by rwa [Nat.add_sub_of_le jr]),S.lift_subset.mp inc,zero⟩

theorem usable_pool (S : Pivot q n j) (jq : j≤q) {O : Set (Row q n)} {γ : ℝ} {m : Row q n→ℕ} {t}
    (ok : t∈F.linkPool r m S \ F.linkForbidden r lam γ O m S) : ¬F.rejects r lam γ O m S.base (S.lift t) := by
  obtain ⟨inPool,allowed⟩ := mem_sdiff.mp ok
  obtain ⟨rank,_,pos⟩ := mem_filter.mp inPool
  have grown : S.lift t∈partite q n q := by simpa only [Nat.add_sub_of_le jq] using S.lift_transversal.mpr rank
  exact fun no => allowed (mem_filter.mpr ⟨rank,mem_filter.mpr ⟨mem_filter.mpr ⟨grown,subset_union_left⟩,pos,no⟩⟩)

theorem usable_side {O : Set (Row q n)} {γ : ℝ} {m : Row q n→ℕ} {S Q e : Row q n}
    (ok : ¬F.rejects r lam γ O m S Q) (sub : e⊆Q) (size : e.card=r) (side : ¬S⊆e) :
    m e=lam ∧ e∉F.special := by
  constructor
  · by_contra wrong
    exact ok (Or.inr (Or.inr (Or.inr (Or.inr ⟨e,mem_powersetCard.mpr ⟨sub,size⟩,side,Or.inl wrong⟩))))
  · intro hit
    exact ok (Or.inr (Or.inr (Or.inr (Or.inr ⟨e,mem_powersetCard.mpr ⟨sub,size⟩,side,Or.inr hit⟩))))

theorem link_forbidden_degree (O : Set (Row q n)) (γ : ℝ) (m : Row q n→ℕ) (S : Pivot q n j) (jq : j≤q)
    (e : Row (q-j) n) :
    degree (F.linkForbidden r lam γ O m S) e=degree (F.forbidden r lam γ O m S.base) (S.lift e) := by
  rw [←F.map_linkForbidden O γ m S jq,S.degree_lift]

theorem restore_domain (O : Set (Row q n)) (γ : ℝ) (m : Row q n→ℕ) (S : Pivot q n j) (jq : j≤q)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    Bernoulli.prob ((F.linkPool r m S).map S.embedding) p (fun H =>
      ∃Y⊆H \ (F.linkForbidden r lam γ O m S).map S.embedding,Y⊆partite q n q ∧
        (∀e∈partite q n r,S.base⊆e → degree Y e=m e) ∧ ∀e∈partite q n r,degree Y e≤m e) ≤
    Bernoulli.prob (F.domain S.base) p (fun H =>
      ∃Y⊆H,(∀t∈Y,t∈partite q n q ∧ S.base⊆t ∧ ¬F.rejects r lam γ O m S.base t) ∧
        (∀e∈partite q n r,S.base⊆e → degree Y e=m e) ∧ ∀e∈partite q n r,degree Y e≤m e) := by
  rw [←Bernoulli.prob_inter _ _ (F.link_pool_domain m S jq)]
  apply Bernoulli.prob_mono_event hp hp'
  intro H _ yes
  obtain ⟨Y,allowed,rank,coverage,fit⟩ := yes
  refine ⟨Y,fun t ht => (mem_inter.mp (mem_sdiff.mp (allowed ht)).1).1,?_,coverage,fit⟩
  intro t ht
  obtain ⟨mem,notB⟩ := mem_sdiff.mp (allowed ht)
  obtain ⟨Q,pool,rfl⟩ := mem_map.mp (mem_inter.mp mem).2
  exact ⟨rank ht,subset_union_left,F.usable_pool S jq (mem_sdiff.mpr ⟨pool,fun h => notB (mem_map.mpr ⟨Q,h,rfl⟩)⟩)⟩

end DesignThresholds.Precover.Partite.Restrictions
