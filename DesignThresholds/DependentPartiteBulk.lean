module

public import DesignThresholds.DependentHostWindow
public import DesignThresholds.PartiteFreshBulk
public import DesignThresholds.PartiteBulk

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The transversal final packing in Proposition 16, on the physical untouched
main domain and one independent auxiliary sample. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Ordinary (choose_rates auxiliaryRate pivotRate ordinaryScale)
open Finset Filter Dependent
open scoped Classical

theorem dependent_bulk_rate {q r lam : ℕ} (hr : 0<r) (rq : r<q) (lp : 0<lam)
    {a b K : ℝ} (ap : 0≤a) (bp : 0<b) (kp : 0<K) :
    ∃ δ₀ C : ℝ,0<δ₀ ∧ 0<C ∧ ∀ β B : ℝ,0<β → 0≤B → ∀ᶠ n : ℕ in atTop,
    ∀δ : ℝ,0≤δ → δ≤δ₀ → ∀(O : Set (Face q n)) (m : Face q n→ℕ) (Y Z : Finset (Face q n)),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n δ O m Z →
    Robust.Balanced q r n m → Y⊆partite q n r → (∀f∈Y,0 < m f) → (∀I∈partite q n (r-1),(degree Y I:ℝ)≤δ*n) →
    (∀e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤B*Real.sqrt (n*Real.log n)) →
    (∀f∈faces r m Y,β*(n:ℝ)^(q-r)≤(ReserveThinning.central (host q Z) Y r f).card) →
    ∀{X : Type} (w : X→ℝ) (T : Finset X) (P : X→Finset (Face q n)) (ground : Finset (Face q n)),ground⊆partite q n q →
    (∀x∈T,0≤w x) → Upper w T P ground (K*Real.log n/(n:ℝ)^(q-r)) →
    (∀x∈T,0<w x → ∀f∈faces r m Y,b*Real.log n≤degree (P x∩ground) f) →
    (∑x∈T,w x*Bernoulli.prob (partite q n q) (auxiliaryRate (q-r) n C)
      (fun H=>¬Leaves r m Y (((P x∩ground)∪H)\Z)))≤ Dependent.mass w T*((5*q.choose r+(q.choose r)^2:ℕ):ℝ)*(n:ℝ)^(-a) := by
  let s := q-r
  have sp : 0<s := Nat.sub_pos_of_lt rq
  let d := q.choose r
  have dp : 0<d := Nat.choose_pos rq.le
  let θ := b/2
  have tp : 0<θ := half_pos bp
  let ε := lossListCutoff θ ((r:ℝ)+a) K/2
  have ep : 0<ε := half_pos (cutoff_pos tp (add_nonneg (Nat.cast_nonneg _) ap) kp)
  let Cw := (lam:ℝ)+1
  have wp : 0<Cw := by dsimp [Cw];positivity
  obtain ⟨δ₁,δp,Nw,weights⟩ := partite_weights q r lam
  obtain ⟨_,A,_,An,rates⟩ := choose_rates (s:=s) (r:=r) sp dp lp ap (by linarith : 0<K+1) wp
  obtain ⟨δ₂,δp₂,Ne,extension⟩ := uniform_strong_blocks q r ep
  obtain ⟨Nd,ξ,ξp,ξs,nib⟩ := nibble hr rq
  let c := 3*r+⌈a⌉₊+5
  have cs : 2*(r:ℝ)+a<c := by dsimp [c];push_cast;linarith only [Nat.le_ceil a,Nat.cast_nonneg r (α:=ℝ)]
  refine ⟨min δ₁ δ₂,Cw+1,lt_min δp δp₂,by positivity,?_⟩
  intro β B hp Bn
  let ρ := β/(2*lam*d)
  have ρp : 0<ρ := by dsimp [ρ];positivity
  filter_upwards [host_window d lam r c d s dp lp sp ap ξp ξs.le ρp An tp kp cs,rates ξ ξp,
    tendsto_bulkScale.eventually_ge_atTop (Nd:ℝ),eventually_ge_atTop Nw,eventually_ge_atTop Ne,eventually_ge_atTop (1:ℕ),row_error_small (4*(3:ℝ)^d*r*B+1) (by positivity)]
    with n run hRate big nw ne n1 smallRow
  intro δ hδ small O m Y Z data balanced yr yp sparse disc reserve X w T P ground inQ nn upper minDeg
  obtain ⟨z,wb,supp,rows⟩ := weights n nw δ B hδ (small.trans (min_le_left ..)) Bn O m Y Z data balanced yr yp sparse disc
  have off (t : Face q n) (bad : t∉blocks r m Y Z) : z t=0 := by
    by_contra ne
    obtain ⟨allowed,pos⟩ := supp t ne
    exact bad (mem_filter.mpr ⟨allowed,fun f hf => mem_filter.mpr ⟨subface (mem_sdiff.mp allowed).1 hf,pos f hf⟩⟩)
  let D := (bulkScale n:ℝ)
  let t := auxiliaryRate s n (Cw+1)
  let pt := pivotRate s n lam d ξ
  let sc := ordinaryScale D
  obtain ⟨W,stats⟩ := draw m Y Z data.bounded z (fun t=>(wb t).1) off rows hRate.main hRate.aux
    hRate.ordinary hRate.pivot (fun i=>(add_le_add (mul_le_mul_of_nonneg_left (wb i.val).2 hRate.ordinary) le_rfl).trans hRate.budget)
  have Upos := projected_positive m Y (r:=r)
  have roots : (U r m Y).image Prod.fst⊆partite q n r := Upos ▸ filter_subset ..
  have width (i : host q Z) : (bd r i).card=d := by rw [bd,card_powersetCard,(mem_partite.mp (mem_sdiff.mp i.property).1).1]
  have incl (i : host q Z) : bd r i⊆partite q n r := fun _ h => subface (mem_sdiff.mp i.property).1 h
  let p := K*Real.log n/(n:ℝ)^s
  let p₀ := rate s n s.factorial (r+a+(K+1))
  have logn := Real.log_nonneg (by exact_mod_cast n1 : 1≤(n:ℝ))
  have dom : p≤p₀ := by
    have f : 1≤(s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
    have coef : K ≤ s.factorial*((r:ℝ)+a+(K+1)) := by
      have paid := mul_le_mul_of_nonneg_right f (by positivity : 0≤(r:ℝ)+a+(K+1))
      linarith only [paid,ap,Nat.cast_nonneg r (α:=ℝ)]
    exact div_le_div_of_nonneg_right (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right coef logn) (by positivity)
  have pn : 0≤p := by dsimp [p];positivity
  have star (f) : p*((Product.star (bd (q:=q) (Z:=Z) r) f).card:ℝ)≤A*Real.log n := calc
    _ ≤ (n:ℝ)^s*(p₀+t) := by
      rw [mul_comm p];apply mul_le_mul (by exact_mod_cast star_bound Z f) (dom.trans (le_add_of_nonneg_right hRate.aux.1)) pn (by positivity)
    _ ≤ _ := hRate.star
  have aux (f) : ∑i∈Product.star (bd (q:=q) (Z:=Z) r) f,W.aux i≤A*Real.log n := by
    simp only [stats.auxiliary,sum_const,nsmul_eq_mul]
    exact (mul_le_mul (by exact_mod_cast star_bound Z f : ((Product.star (bd (q:=q) (Z:=Z) r) f).card:ℝ)≤(n:ℝ)^s)
      (le_add_of_nonneg_left hRate.main.1) hRate.aux.1 (by positivity)).trans hRate.star
  have pair (v) (hv : v∈Draw.pairs (partite q n r)) : (p+t)*((univ.filter (fun i : host q Z=>v.1∈bd r i ∧ v.2∈bd r i)).card:ℝ)≤A*Real.log n/n := by
    rw [mul_comm (p+t)]
    exact (mul_le_mul (by exact_mod_cast pair_bound Z hv : ((univ.filter (fun i : host q Z=>v.1∈bd r i ∧ v.2∈bd r i)).card:ℝ)≤(n:ℝ)^(s-1))
      (add_le_add dom le_rfl) (add_nonneg pn hRate.aux.1) (by positivity)).trans hRate.pair
  let row := physicalRow (partite q n q) Z
  have miss (f) (live : f∈(U r m Y).image Prod.fst) : ((slots (partite q n q) ground f\usable row (bd r) (eligible r m Y Z) f).card:ℝ)≤ε*(n:ℝ)^s := by
    have l := Upos ▸ live
    obtain ⟨fr,positive⟩ := mem_filter.mp l
    have good := (data.supported f (fun z=>by simp [Fractional.residual,z] at positive)).2
    have dens := extension n ne δ hδ (small.trans (min_le_right ..)) lam O m Y Z data yr sparse f fr good
    apply missing_from_density (partite q n q) Z ground (eligible r m Y Z) f ep.le (by positivity) (c:=1) le_rfl
    · rw [card_partite_face_star fr,div_one,Nat.cast_pow]
    · rw [div_one];exact dens.trans (Nat.cast_le.mpr (availability_count lp O m Y Z l))
  have rm (c) (hc : c∈U r m Y) : ρ*D^(1-ξ/2) ≤ Product.degreeMean W.law (fun _ o => Draw.resLabels (designated m) o) c ∧
      Product.degreeMean W.law (fun _ o => Draw.resLabels (designated m) o) c ≤ 2*D := by
    rw [stats.pivot c hc]
    have live : c.1∈faces r m Y := Upos ▸ mem_image_of_mem Prod.fst hc
    have upper : (ReserveThinning.central (host q Z) Y r c.1).card ≤ n^s := by
      rw [← reserve_count]
      exact (card_le_card (filter_subset_filter _ (Subset.rfl (s := univ)))).trans (by
        apply le_trans _ (star_bound Z c.1)
        exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
    refine ⟨?_,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr upper) hRate.pivot).trans ?_⟩
    · rw [← hRate.reserve_lower β]
      exact mul_le_mul_of_nonneg_right (reserve c.1 live) hRate.pivot
    · simpa only [Nat.cast_pow] using hRate.reserve_upper
  let goal (x : X) (H : Finset (Face q n)) := Leaves r m Y (((P x∩ground)∪H)\Z)
  have monotone (x : X) (H J : Finset (Face q n)) (sub : H⊆J) (yes : goal x H) : goal x J :=
    yes.mono (sdiff_subset_sdiff (union_subset_union Subset.rfl sub) Subset.rfl)
  apply run (partite q n q) Z ground inQ (U r m Y) Prod.fst Y (partite q n r) incl roots yr
    (by rw [card_partite]) W (designated m) pick (fun _=>rfl) (fun _=>rfl)
    (copies_disjoint ..) (eligible r m Y Z) (pick_allowed m Y Z) width (multiplicity m Y data.bounded)
    nn P upper (fun _ hf=>(mem_partite.mp (roots hf)).1) (fun x hx pos f hf=>by
      simpa only [show 2*θ=b by dsimp [θ];ring] using minDeg x hx pos f (Upos ▸ hf)) miss (fun f _=>star f) aux
    hRate.aux.1 hRate.aux.2 stats.auxiliary pair (fun c _=>(stats.side c).trans hRate.side)
    (fun c hc=>(stats.ordinary c hc).trans smallRow) rm goal (fun x _=>monotone x)
  intro x _ y okay
  let M := restrictMain row ground (P x)
  obtain ⟨fam,sub,L,hL,count⟩ := nib D big m Y Z yp W (mark M y) _ c (ballSize n) lam okay
  rw [mark_main,mark_aux] at sub
  refine ⟨fam,sub.trans ?_,L,hL,count⟩
  intro Q hQ
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hQ
  refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp i.prop).2⟩
  rcases mem_union.mp hi with present|drawn
  · exact mem_union_left _ (mem_filter.mp present).2
  · exact mem_union_right _ (mem_map_of_mem row drawn)

/-- The order-uniform dependent final packing, with an arbitrary prescribed
failure prefactor and a fixed auxiliary price preceding the reserve density. -/
theorem dependent_bulk {q r lam : ℕ} (hr : 0<r) (rq : r<q) (lp : 0<lam)
    {a b K : ℝ} (ap : 0≤a) (bp : 0<b) (kp : 0<K) :
    ∃ δ₀ C : ℝ,0<δ₀ ∧ 0<C ∧ ∀ β B : ℝ,0<β → 0≤B → ∀ η : ℝ,0<η → ∀ᶠ n : ℕ in atTop,
    ∀δ : ℝ,0≤δ → δ≤δ₀ → ∀(O : Set (Face q n)) (m : Face q n→ℕ) (Y Z : Finset (Face q n)),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n δ O m Z →
    Robust.Balanced q r n m → Y⊆partite q n r → (∀f∈Y,0 < m f) → (∀I∈partite q n (r-1),(degree Y I:ℝ)≤δ*n) →
    (∀e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤B*Real.sqrt (n*Real.log n)) →
    (∀f∈faces r m Y,β*(n:ℝ)^(q-r)≤(ReserveThinning.central (host q Z) Y r f).card) →
    ∀{X : Type} (w : X→ℝ) (T : Finset X) (P : X→Finset (Face q n)) (ground : Finset (Face q n)),ground⊆partite q n q →
    (∀x∈T,0≤w x) → Upper w T P ground (K*Real.log n/(n:ℝ)^(q-r)) →
    (∀x∈T,0<w x → ∀f∈faces r m Y,b*Real.log n≤degree (P x∩ground) f) →
    (∑x∈T,w x*Bernoulli.prob (partite q n q) (auxiliaryRate (q-r) n C)
      (fun H=>¬Leaves r m Y (((P x∩ground)∪H)\Z)))≤ Dependent.mass w T*η*(n:ℝ)^(-a) := by
  obtain ⟨δ,C,pos,cp,run⟩ := dependent_bulk_rate (lam:=lam) hr rq lp (by linarith : 0≤a+1) bp kp
  refine ⟨δ,C,pos,cp,?_⟩
  intro β B hp Bn η ep
  filter_upwards [run β B hp Bn,vanishing_cost (a:=a) (c:=((5*q.choose r+(q.choose r)^2:ℕ):ℝ)) ep] with n pack charge
  intro δ' dn small O m Y Z data balanced yr yp sparse discrepancy reserve X w T P ground inQ nn upper minDeg
  exact (pack δ' dn small O m Y Z data balanced yr yp sparse discrepancy reserve w T P ground inQ nn upper minDeg).trans
    (charge (mass w T) (mass_nonneg nn))

end DesignThresholds.Bulk.Partite
