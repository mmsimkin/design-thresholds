module

public import DesignThresholds.PivotForbidden

@[expose] public section

/-! Projection of the physical exclusions to the link. Positive-coordinate
restriction is restored to the entire past-independent exposure domain. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Restrictions
open Finset
variable {n : ℕ} (F : Restrictions n)

def domain (q : ℕ) (S : Finset (Fin n)) :=
  (star (ordinary n q) S).filter (Cascade.Survives F.past)

def usable (O : Set (Finset (Fin n))) (r lam : ℕ) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S Q : Finset (Fin n)) : Prop :=
  ¬ F.rejects O r lam γ m S Q

def linkPool (q r : ℕ) (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) :=
  (ordinary (n-S.card) (q-S.card)).filter (fun t => Cascade.Survives F.past (lift S t) ∧
    ∀ e∈(lift S t).powersetCard r,S⊆e → m e≠0)

def linkForbidden (O : Set (Finset (Fin n))) (q r lam : ℕ) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) :=
  (ordinary (n-S.card) (q-S.card)).filter (fun t => lift S t∈F.forbidden O q r lam γ m S)

theorem map_linkForbidden {q r lam : ℕ} (O : Set (Finset (Fin n))) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) (sq : S.card≤q) :
    (F.linkForbidden O q r lam γ m S).map (liftEmbedding S)=F.forbidden O q r lam γ m S := by
  ext Q
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp ht).2
  · intro h
    obtain ⟨star,_,_⟩ := mem_filter.mp h
    obtain ⟨good,through⟩ := mem_filter.mp star
    obtain ⟨t,rfl⟩ := exists_lift through
    have rank := mem_ordinary.mp good
    rw [lift_card] at rank
    exact mem_map.mpr ⟨t,mem_filter.mpr ⟨mem_ordinary.mpr (by omega),h⟩,rfl⟩

theorem link_pool_domain {q r : ℕ} (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) (sq : S.card≤q) :
    (F.linkPool q r m S).map (liftEmbedding S) ⊆ F.domain q S := by
  intro Q hQ
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hQ
  obtain ⟨rank,prior,_⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr (by
    change (lift S t).card=q
    rw [lift_card,mem_ordinary.mp rank]; omega),base_subset ..⟩,prior⟩

theorem outside_pool {q r lam : ℕ} (O : Set (Finset (Fin n))) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) (sq : S.card≤q) {t}
    (rank : t∈ordinary (n-S.card) (q-S.card)) (out : t∉F.linkPool q r m S) :
    t∈F.linkForbidden O q r lam γ m S ∨
      ∃ e∈ordinary (n-S.card) (r-S.card), e⊆t ∧ m (lift S e)=0 := by
  classical
  by_cases pos : ∀ e∈(lift S t).powersetCard r,S⊆e → m e≠0
  · have old : ¬Cascade.Survives F.past (lift S t) := fun h => out (mem_filter.mpr ⟨rank,h,pos⟩)
    obtain ⟨R,rec,part⟩ : ∃ R∈F.past,R⊆lift S t := by simpa [Cascade.Survives] using old
    exact Or.inl (mem_filter.mpr ⟨rank,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr
      (by rw [lift_card,mem_ordinary.mp rank]; omega),base_subset ..⟩,pos,Or.inr (Or.inr (Or.inl ⟨R,rec,part⟩))⟩⟩)
  · push Not at pos
    obtain ⟨E,mem,through,zero⟩ := pos
    obtain ⟨e,rfl⟩ := exists_lift through
    obtain ⟨part,sz⟩ := mem_powersetCard.mp mem
    rw [lift_card] at sz
    exact Or.inr ⟨e,mem_ordinary.mpr (by omega),lift_subset_lift.mp part,zero⟩

theorem usable_pool {q r lam : ℕ} {O : Set (Finset (Fin n))} {γ : ℝ}
    {m : Finset (Fin n)→ℕ} {S : Finset (Fin n)} (sq : S.card≤q) {t}
    (h : t∈F.linkPool q r m S \ F.linkForbidden O q r lam γ m S) :
    F.usable O r lam γ m S (lift S t) := by
  obtain ⟨pool,no⟩ := mem_sdiff.mp h
  obtain ⟨rank,_,pos⟩ := mem_filter.mp pool
  intro reject
  exact no (mem_filter.mpr ⟨rank,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr
    (by rw [lift_card,mem_ordinary.mp rank]; omega),base_subset ..⟩,pos,reject⟩⟩)

theorem usable_side {r lam : ℕ} {O : Set (Finset (Fin n))} {γ : ℝ} {m : Finset (Fin n)→ℕ}
    {S Q e : Finset (Fin n)} (ok : F.usable O r lam γ m S Q) (sub : e⊆Q) (rank : e.card=r)
    (side : ¬S⊆e) : m e=lam ∧ e∉F.special := by
  constructor
  · by_contra no
    exact ok (Or.inr (Or.inr (Or.inr (Or.inr ⟨e,mem_powersetCard.mpr ⟨sub,rank⟩,side,Or.inl no⟩))))
  · intro marked
    exact ok (Or.inr (Or.inr (Or.inr (Or.inr ⟨e,mem_powersetCard.mpr ⟨sub,rank⟩,side,Or.inr marked⟩))))

/-- Actual link degrees are exactly the restricted physical degrees, also at a
face with zero demand. -/
theorem link_forbidden_degree {q r lam : ℕ} (O : Set (Finset (Fin n))) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) (sq : S.card≤q)
    (e : Finset (Fin (n-S.card))) :
    degree (F.linkForbidden O q r lam γ m S) e = degree (F.forbidden O q r lam γ m S) (lift S e) := by
  rw [←F.map_linkForbidden O γ m S sq,degree_lift]

/-- A batch found on sampled positive coordinates is also a legal batch on
the full assigned domain. Zero-demand blocks never enter the chosen packing. -/
theorem restore_domain {q r lam : ℕ} (O : Set (Finset (Fin n))) (γ : ℝ) (m : Finset (Fin n)→ℕ)
    (S : Finset (Fin n)) (sq : S.card≤q) {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    Bernoulli.prob ((F.linkPool q r m S).map (liftEmbedding S)) p (fun H =>
      ∃ Y⊆H \ (F.linkForbidden O q r lam γ m S).map (liftEmbedding S), Y⊆ordinary n q ∧
        (∀ e∈ordinary n r, S⊆e → degree Y e=m e) ∧ (∀ e∈ordinary n r, degree Y e≤m e)) ≤
    Bernoulli.prob (F.domain q S) p (fun H =>
      ∃ Y⊆H, (∀ t∈Y,t∈ordinary n q ∧ S⊆t ∧ F.usable O r lam γ m S t) ∧
        (∀ e∈ordinary n r, S⊆e → degree Y e=m e) ∧ (∀ e∈ordinary n r, degree Y e≤m e)) := by
  rw [←Bernoulli.prob_inter _ _ (F.link_pool_domain m S sq)]
  apply Bernoulli.prob_mono_event hp hp'
  intro H _ yes
  obtain ⟨Y,allowed,rank,coverage,fit⟩ := yes
  refine ⟨Y,fun t ht => (mem_inter.mp (mem_sdiff.mp (allowed ht)).1).1,?_,coverage,fit⟩
  intro t ht
  obtain ⟨mem,notB⟩ := mem_sdiff.mp (allowed ht)
  obtain ⟨Q,pool,rfl⟩ := mem_map.mp (mem_inter.mp mem).2
  exact ⟨rank ht,base_subset ..,F.usable_pool sq (mem_sdiff.mpr ⟨pool,fun h => notB (mem_map.mpr ⟨Q,h,rfl⟩)⟩)⟩

end DesignThresholds.Precover.Restrictions
