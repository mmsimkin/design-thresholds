module

public import DesignThresholds.DependentExposure

@[expose] public section

/-! In a residual link, previously exposed lifts are deterministic zeros.
Their values remain fixed on every further link fibre. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset
open scoped Classical
variable {Ω E B : Type*} [DecidableEq E] [DecidableEq B]

def link (lift : B ↪ E) (D' : Finset B) (R P : Finset E) := D'.filter (fun b=>lift b∈P ∧ lift b∉R)

theorem link_split (lift : B ↪ E) (R P : Finset E) {S D' : Finset B} (sub : S⊆D') :
    P∩(R∪S.map lift)=(P∩R)∪(link lift D' R P∩S).map lift := by
  ext f
  simp only [mem_inter,mem_union,mem_map,link,mem_filter]
  constructor
  · rintro ⟨inP,prior|⟨b,hs,rfl⟩⟩
    · exact Or.inl ⟨inP,prior⟩
    by_cases old : lift b∈R
    · exact Or.inl ⟨inP,old⟩
    · exact Or.inr ⟨b,⟨⟨sub hs,inP,old⟩,hs⟩,rfl⟩
  · rintro (⟨inP,prior⟩|⟨b,⟨⟨_,ib,_⟩,hs⟩,rfl⟩)
    · exact ⟨inP,Or.inl prior⟩
    · exact ⟨ib,Or.inr ⟨b,hs,rfl⟩⟩

theorem link_fiber (lift : B ↪ E) (U : Finset Ω) (P : Ω→Finset E) {R value : Finset E}
    (vsub : value⊆R) {D' S v' : Finset B} (sub : S⊆D') (fresh : Disjoint (v'.map lift) R) :
    fiber (fiber U P R value) (fun x=>link lift D' R (P x)) S v'=
      fiber U P (R∪S.map lift) (value∪v'.map lift) := by
  ext x
  simp only [fiber,mem_filter,link_split lift R (P x) sub]
  constructor
  · rintro ⟨⟨inU,eq⟩,eq'⟩
    exact ⟨inU,by rw [eq,eq']⟩
  · rintro ⟨inU,eq⟩
    let A := P x∩R
    let L := (link lift D' R (P x)∩S).map lift
    have off : Disjoint L R := by
      apply disjoint_left.mpr
      rintro _ hit
      obtain ⟨b,inc,rfl⟩ := mem_map.mp hit
      exact (mem_filter.mp (mem_inter.mp inc).1).2.2
    have split : A∪L=value∪v'.map lift := eq
    have left : A=value := by
      ext f
      constructor
      · intro hit
        exact (mem_union.mp (split ▸ mem_union_left L hit)).resolve_right
          (fun mem=>disjoint_left.mp fresh mem (mem_inter.mp hit).2)
      · intro hit
        exact (mem_union.mp (split.symm ▸ mem_union_left (v'.map lift) hit)).resolve_right
          (fun mem=>disjoint_left.mp off mem (vsub hit))
    refine ⟨⟨inU,left⟩,map_injective lift ?_⟩
    change L=v'.map lift
    ext f
    constructor
    · intro hit
      exact (mem_union.mp (split ▸ mem_union_right A hit)).resolve_left
        (fun mem=>disjoint_left.mp off hit (vsub mem))
    · intro hit
      exact (mem_union.mp (split.symm ▸ mem_union_right value hit)).resolve_left
        (fun mem=>disjoint_left.mp fresh hit (mem_inter.mp mem).2)


theorem inherit {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset E} {D : Finset E}
    {stars : Finset (Finset E)} {budget p : ℝ} (parent : Exposure w U P D stars budget p)
    (nn : ∀x∈U,0≤w x) (lift : B ↪ E) (D' : Finset B) (inside : D'.map lift⊆D)
    {R value : Finset E} (revealed : R⊆D) (vsub : value⊆R) (stars' : Finset (Finset B)) (b' : ℝ)
    {p' : ℝ} (pn : 0≤p) (increase : p≤p')
    (room : ∀S⊆D',Admissible stars' b' S → Admissible stars budget (R∪S.map lift)) :
    Exposure w (fiber U P R value) (fun x=>link lift D' R (P x)) D' stars' b' p' := by
  intro S sub admiss v' vsub' W free
  let P' := fun x=>link lift D' R (P x)
  let V := fiber (fiber U P R value) P' S v'
  have base : 0≤mass w V := mass_nonneg (fun x hx=>nn x (mem_filter.mp (mem_filter.mp hx).1).1)
  have nn' := pn.trans increase
  by_cases vf : Disjoint (v'.map lift) R
  · have agree : V=fiber U P (R∪S.map lift) (value∪v'.map lift) := link_fiber lift U P vsub sub vf
    by_cases wf : Disjoint (W.map lift) R
    · have restriction : W.map lift⊆D \ (R∪S.map lift) := by
        rintro _ hit
        obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
        obtain ⟨dom,ns⟩ := mem_sdiff.mp (free hb)
        exact mem_sdiff.mpr ⟨inside (mem_map_of_mem lift dom),fun prior=>(mem_union.mp prior).elim
          (fun mem=>disjoint_left.mp wf (mem_map_of_mem lift hb) mem) (fun mem=>ns (by obtain ⟨a,ha,eq⟩ := mem_map.mp mem; exact lift.injective eq ▸ ha))⟩
      have same (x : Ω) : W⊆P' x ↔ W.map lift⊆P x := by
        constructor
        · rintro incl _ hit
          obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
          exact (mem_filter.mp (incl hb)).2.1
        · intro incl b hb
          exact mem_filter.mpr ⟨(mem_sdiff.mp (free hb)).1,incl (mem_map_of_mem lift hb),
            fun mem=>disjoint_left.mp wf (mem_map_of_mem lift hb) mem⟩
      have bound := parent (R∪S.map lift) (union_subset revealed ((map_subset_map.mpr sub).trans inside)) (room S sub admiss)
        (value∪v'.map lift) (union_subset_union vsub (map_subset_map.mpr vsub')) (W.map lift) restriction
      change mass w (V.filter (fun x=>W⊆P' x))≤mass w V*p'^W.card
      rw [filter_congr (fun x _=>same x)]
      rw [←agree,card_map] at bound
      exact bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn increase W.card) base)
    · have zero : V.filter (fun x=>W⊆P' x)=∅ := eq_empty_iff_forall_notMem.mpr fun x hx=>wf (by
        apply disjoint_left.mpr
        rintro _ hit
        obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
        exact (mem_filter.mp ((mem_filter.mp hx).2 hb)).2.2)
      change mass w (V.filter (fun x=>W⊆P' x))≤mass w V*p'^W.card
      rw [zero,mass,sum_empty]
      exact mul_nonneg base (pow_nonneg nn' _)
  · have zero : V=∅ := eq_empty_iff_forall_notMem.mpr fun x hx=>vf (by
      apply disjoint_left.mpr
      rintro _ hit
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hit
      have inc := mem_inter.mp ((mem_filter.mp hx).2.symm ▸ hb : b∈P' x∩S)
      exact (mem_filter.mp inc.1).2.2)
    change mass w (V.filter _)≤mass w V*p'^W.card
    simp [zero,mass]

end DesignThresholds.Dependent
