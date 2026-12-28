module

public import DesignThresholds.PartiteBaseline

@[expose] public section

/-! Physical, nonnegative approximate fractional weights for §2 on q labelled
parts. The block-weight ceiling is independent of the reserve discrepancy. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset Switch
open scoped Classical
variable {q r n lam : ℕ} [NeZero n]

private theorem word_exists {B : Face q n} (legal : B∈partite q n q) :
    ∃x : Fin q→Fin n,graph univ x=B := by
  obtain ⟨I,_,x,eq⟩ := transversal_iff_graph.mp (mem_partite.mp legal)
  have same : I=univ := (graph_parts I x).symm.trans ((congrArg (Finset.image Prod.fst) eq.symm).trans (typed_full legal).1)
  exact ⟨x,same ▸ eq.symm⟩

private def word (B : Face q n) : Fin q→Fin n :=
  if legal : B∈partite q n q then (word_exists legal).choose else fun _=>0

private theorem graph_word {B : Face q n} (legal : B∈partite q n q) : graph univ (word B)=B := by
  simpa only [word,dite_eq_left legal] using (word_exists legal).choose_spec

private theorem word_graph (x : Fin q→Fin n) : word (graph univ x)=x := by
  have legal : graph univ x∈partite q n q := by simpa only [card_univ,Fintype.card_fin] using graph_legal univ x
  funext i
  exact (graph_eq_iff ..).mp (graph_word legal) i (mem_univ _)

private def normalized (r : ℕ) (g : (Fin q→Fin n)→ℝ) (B : Face q n) :=
  if B∈partite q n q then g (word B)/(n:ℝ)^(q-r) else 0

private theorem normalized_row (g : (Fin q→Fin n)→ℝ) (I : Finset (Fin q)) (rank : I.card=r) (x : Fin q→Fin n) :
    ∑B∈star (partite q n q) (graph I x),normalized r g B=project I g x := by
  have eq : (fun t=>g (word (graph univ t)))=g := by funext t;rw [word_graph]
  rw [←eq,project_physical (subset_univ I) (fun B=>g (word B)),typedPool_full,card_univ,Fintype.card_fin,rank]
  simp only [word_graph]
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro B hb
  exact ite_eq_left (mem_filter.mp hb).1

omit [NeZero n] in
/-- All host and reserve inputs follow the partite fractional weighting
paragraph. The residual error is at most a fixed multiple of sqrt(log n / n)
and genuine zero rows receive zero physical weight. -/
theorem partite_weights (q r lam : ℕ) :
    ∃ ζ₀ > (0:ℝ),∃ N : ℕ,∀ n≥N,∀ (ζ B : ℝ),0≤ζ → ζ≤ζ₀ → 0≤B →
    ∀ (O : Set (Face q n)) (m : Face q n→ℕ) (Y Z : Finset (Face q n)),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
    Robust.Balanced q r n m → Y⊆partite q n r → (∀f∈Y,0 < m f) →
    (∀e∈partite q n (r-1),(degree Y e:ℝ)≤ζ*n) →
    (∀ e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤B*Real.sqrt (n*Real.log n)) →
    ∃ w : Face q n→ℝ, (∀t,0≤w t ∧ w t≤(lam+1:ℝ)/(n:ℝ)^(q-r)) ∧
      (∀t, w t≠0 → t∈partite q n q \ Z ∧ ∀ e∈t.powersetCard r,0<Fractional.residual m Y e) ∧
      ∀e∈partite q n r,|(Fractional.residual m Y e:ℝ)-∑t∈star (partite q n q) e,w t| ≤
        (4*(3:ℝ)^(q.choose r)*r*B+1)*Real.sqrt (Real.log n/n) := by
  let C := (3:ℝ)^(q.choose r)
  let θ := 1/(8*C*((lam:ℝ)+1))
  have cp : 0<C := by dsimp only [C];positivity
  have tp : 0<θ := by dsimp only [θ];positivity
  have normCap : 2*C*(θ*lam)≤1 := by
    dsimp only [θ];field_simp; nlinarith only [cp,mul_nonneg cp.le (Nat.cast_nonneg lam (α:=ℝ))]
  have contraction : C*θ≤1/4 := by
    dsimp only [θ];field_simp; nlinarith only [cp,mul_nonneg cp.le (Nat.cast_nonneg lam (α:=ℝ))]
  obtain ⟨ζ₀,zp,N,extensions⟩ := uniform_strong_blocks q r tp
  refine ⟨ζ₀,zp,max N 2,?_⟩
  intro n hn ζ B zn small bp O m Y Z host balanced yRank yPos sparse discrepancy
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  haveI : NeZero n := ⟨by omega⟩
  have logp : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  let τ := Real.sqrt (Real.log n/n)
  have tauPos : 0<τ := Real.sqrt_pos.mpr (div_pos logp np)
  have rootEq : τ*n=Real.sqrt (n*Real.log n) := by
    dsimp only [τ]; rw [Real.sqrt_div logp.le,Real.sqrt_mul np.le]
    have sq := Real.sq_sqrt np.le
    field_simp; linarith only [sq]
  let h := Fractional.residual m Y
  let row (I : Finset (Fin q)) (x : Fin q→Fin n) : ℝ := h (graph I x)
  let f (x : Fin q→Fin n) : ℝ := initialWeight r lam h Z (graph univ x)
  let H := fun x=>0<f x
  let types := (ordinary q r).toList
  have len : types.length=q.choose r := by simp [types,card_ordinary]
  have supply := extensions n (by omega) ζ zn small lam O m Y Z host yRank sparse
  have counts := initial_estimates (r:=r) (θ:=θ) (O:=O) tp.le host.bounded (Y:=Y) (Z:=Z) (fun I rk x positive => by
    have legal : graph I x∈partite q n r := rk ▸ graph_legal I x
    apply supply _ legal
    apply (host.supported _ ?_).2
    exact fun zero=>by simp [Fractional.residual,zero] at positive)
  have mismatch := residual_compatibility m Y yPos balanced (mul_nonneg bp tauPos.le) (fun e he I hi J hj sub1 sub2 => by
    rw [mul_assoc,rootEq];exact discrepancy e he I hi J hj sub1 sub2)
  have typeOf (I : Finset (Fin q)) (hi : I∈types) : I∈ordinary q r := mem_toList.mp hi
  have localRow (I : Finset (Fin q)) : project I (row I)=row I := by
    funext x
    apply project_local
    intro t y
    change (h (graph I (I.piecewise t y)):ℝ)=_
    rw [(graph_eq_iff I (I.piecewise t y) t).mpr (fun i hi => by simp [piecewise,hi])]
  let goal := (4*C*r*B+1)*τ
  have gp : 0<goal := by dsimp only [goal];positivity
  obtain ⟨g,support,moved,accurate⟩ := repair_weights types row H f (B:=θ*lam) (δ:=r*(B*τ)) (loss:=θ)
    (by positivity) (by positivity) tp.le gp (fun I _=>localRow I)
    (fun I hi J hj=>mismatch I (typeOf I hi) J (typeOf J hj))
    (fun I hi x=>(counts I (mem_ordinary.mp (typeOf I hi)) x).1)
    (fun x no => le_antisymm (le_of_not_gt no) (Nat.cast_nonneg _))
    (fun I hi x zero=>(counts I (mem_ordinary.mp (typeOf I hi)) x).2.1 (Nat.cast_eq_zero.mp zero))
    (fun I hi x live=>(counts I (mem_ordinary.mp (typeOf I hi)) x).2.2 (fun z => live (by change (Fractional.residual m Y (graph I x):ℝ)=0; exact_mod_cast z)))
    (by rw [len];change 4*C*(r*(B*τ))≤(4*C*r*B+1)*τ;nlinarith only [tauPos])
    (by simpa only [len] using contraction)
  have cap (x) : 0≤g x ∧ g x≤lam+1 := by
    by_cases yes : H x
    · have lower : (1:ℝ)≤f x := by
        change (1:ℝ)≤(initialWeight r lam h Z (graph univ x):ℝ)
        exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp yes))
      have upper : f x≤lam := Nat.cast_le.mpr (initial_ceiling ..)
      have movement := (moved x).trans (by simpa only [len] using normCap)
      exact ⟨by linarith only [(abs_le.mp movement).1,lower],by linarith only [(abs_le.mp movement).2,upper]⟩
    · rw [support x yes];exact ⟨le_rfl,by positivity⟩
  refine ⟨normalized r g,?_,?_,?_⟩
  · intro t
    by_cases legal : t∈partite q n q
    · rw [normalized,ite_eq_left legal]
      exact ⟨div_nonneg (cap _).1 (by positivity),div_le_div_of_nonneg_right (cap _).2 (by positivity)⟩
    · rw [normalized,ite_eq_right legal];exact ⟨le_rfl,by positivity⟩
  · intro t nonzero
    by_cases legal : t∈partite q n q
    · have positive : H (word t) := by
        by_contra no
        exact nonzero (by rw [normalized,ite_eq_left legal,support _ no,zero_div])
      change 0<(initialWeight r lam h Z (graph univ (word t)):ℝ) at positive
      rw [graph_word legal] at positive
      have pre := Nat.cast_pos.mp positive
      have allow : t∉Z := by intro bad;simp [initialWeight,bad] at pre
      exact ⟨mem_sdiff.mpr ⟨legal,allow⟩,fun e he => pre.trans_le (initial_face _ Z he)⟩
    · exact (nonzero (ite_eq_right legal)).elim
  · intro e he
    obtain ⟨I,rk,x,rfl⟩ := transversal_iff_graph.mp (mem_partite.mp he)
    rw [normalized_row g I rk x]
    exact accurate I (mem_toList.mpr (mem_ordinary.mpr rk)) x

end DesignThresholds.Bulk.Partite
