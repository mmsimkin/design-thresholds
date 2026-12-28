module

public import DesignThresholds.BulkGadgets

@[expose] public section

/-! Multiplicative initial weights for ordinary demands. A strong completion
contributes exactly the root's share, and other permitted blocks only reduce it. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Fractional

def baseline {n : ℕ} (q r lam : ℕ) (m : Finset (Fin n) → ℕ) (Y : Finset (Finset (Fin n))) (Q : Finset (Fin n)) : ℝ :=
  (((q-r).factorial:ℝ)/(n:ℝ)^(q-r))*
    ((∏ f ∈ Q.powersetCard r,(residual m Y f:ℝ))/(lam:ℝ)^((q.choose r)-1))

private theorem side_prod {n q r : ℕ} {Q e : Finset (Fin n)} (qc : Q.card=q)
    (hit : e ∈ Q.powersetCard r) (h : Finset (Fin n) → ℝ) {lam : ℕ}
    (hn : ∀ f ∈ Q.powersetCard r,0 ≤ h f) (cap : ∀ f ∈ Q.powersetCard r,h f ≤ lam) :
    (∏ f ∈ Q.powersetCard r,h f) ≤ h e*(lam:ℝ)^(q.choose r-1) := by
  rw [← mul_prod_erase _ h hit]
  apply mul_le_mul_of_nonneg_left _ (hn _ hit)
  calc _ ≤ ∏ _f ∈ (Q.powersetCard r).erase e,(lam:ℝ) := by
         exact prod_le_prod₀ (fun f hf => hn f (mem_of_mem_erase hf)) (fun f hf => cap f (mem_of_mem_erase hf))
       _ = _ := by simp [card_erase_of_mem hit,card_powersetCard,qc]

theorem baseline_bounds {n q r lam : ℕ} (lp : 0 < lam) (np : 0 < n) {m : Finset (Fin n) → ℕ}
    (bound : ∀ f,m f ≤ lam) {Y Z : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (hq : Q ∈ blocks q r m Y Z) :
    (q-r).factorial/((n:ℝ)^(q-r)*(lam:ℝ)^((q.choose r)-1)) ≤ baseline q r lam m Y Q ∧
    baseline q r lam m Y Q ≤ (q-r).factorial*(lam:ℝ)^q.choose r/(n:ℝ)^(q-r) := by
  obtain ⟨hQ,pos⟩ := mem_filter.mp hq
  have npos : 0 < (n:ℝ)^(q-r) := by positivity
  have lpos : 0 < (lam:ℝ)^(q.choose r-1) := by positivity
  have one : 1 ≤ (lam:ℝ)^(q.choose r-1) := one_le_pow₀ (Nat.one_le_cast.mpr lp)
  have qc := mem_ordinary.mp (mem_sdiff.mp hQ).1
  let prod := ∏ f ∈ Q.powersetCard r,(residual m Y f:ℝ)
  have lo : 1 ≤ prod := by
    simpa only [prod_const_one] using (prod_le_prod₀ (s := Q.powersetCard r) (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1))
      (fun f hf => (Nat.one_le_cast (α := ℝ)).mpr (mem_filter.mp (pos hf)).2))
  have hi : prod ≤ (lam:ℝ)^(q.choose r) := by
    calc _ ≤ ∏ _f ∈ Q.powersetCard r,(lam:ℝ) := prod_le_prod₀ (fun f _ => Nat.cast_nonneg _)
          (fun f _ => Nat.cast_le.mpr ((Nat.sub_le ..).trans (bound f)))
         _ = _ := by simp [card_powersetCard,qc]
  change _ ≤ ((q-r).factorial:ℝ)/_* (prod/_) ∧ ((q-r).factorial:ℝ)/_* (prod/_) ≤ _
  constructor
  · field_simp
    exact lo
  · have v := (div_le_self (zero_le_one.trans lo) one).trans hi
    calc _ ≤ ((q-r).factorial:ℝ)/(n:ℝ)^(q-r)*(lam:ℝ)^q.choose r :=
          mul_le_mul_of_nonneg_left v (by positivity)
         _ = _ := by ring

theorem baseline_row {n q r lam : ℕ} (rq : r ≤ q) (lp : 0 < lam) (np : 0 < n)
    {O : Set (Finset (Fin n))} {m : Finset (Fin n) → ℕ} (bounded : ∀ f,m f≤lam)
    {Y Z : Finset (Finset (Fin n))} {e : Finset (Fin n)} (live : e ∈ faces r m Y)
    {ε : ℝ} (strong : (1-ε)*(n:ℝ)^(q-r)/(q-r).factorial ≤ (Extension.strongBlocks q r e O m lam Y Z).card) :
    let row := ∑ Q ∈ star (blocks q r m Y Z) e,baseline q r lam m Y Q
    (1-ε)*residual m Y e ≤ row ∧ row ≤ residual m Y e := by
  let H := star (blocks q r m Y Z) e
  let S := Extension.strongBlocks q r e O m lam Y Z
  let s := q-r
  let a := ((s.factorial:ℝ)/(n:ℝ)^s)
  let u := (residual m Y e:ℝ)
  have ap : 0 ≤ a := by dsimp [a]; positivity
  have up : 0 ≤ u := Nat.cast_nonneg _
  have npos : 0 < (n:ℝ)^s := by positivity
  have fp : 0 < (s.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have den : 0 < (lam:ℝ)^((q.choose r)-1) := by positivity
  obtain ⟨er,ep⟩ := mem_filter.mp live
  have esz := mem_ordinary.mp er
  have cap (Q) (hq : Q∈H) : baseline q r lam m Y Q ≤ a*u := by
    obtain ⟨QH,eq⟩ := mem_filter.mp hq
    have qc := mem_ordinary.mp (mem_sdiff.mp (mem_filter.mp QH).1).1
    apply mul_le_mul_of_nonneg_left _ ap
    apply (div_le_iff₀ den).mpr
    exact side_prod qc (mem_powersetCard.mpr ⟨eq,esz⟩) _ (fun _ _ => Nat.cast_nonneg _)
      (fun f _ => Nat.cast_le.mpr ((Nat.sub_le ..).trans (bounded f)))
  have strongFacts (Q) (hQ : Q∈S) : Q ∈ H ∧ baseline q r lam m Y Q = a*u := by
    obtain ⟨qo,eq,free,full⟩ := mem_filter.mp hQ
    have qc := mem_ordinary.mp qo
    have hit : e∈Q.powersetCard r := mem_powersetCard.mpr ⟨eq,esz⟩
    have side (f) (hf : f∈(Q.powersetCard r).erase e) : residual m Y f=lam := by
      obtain ⟨ne,fq⟩ := mem_erase.mp hf
      obtain ⟨_,mf,off⟩ := (full f fq).resolve_left ne
      simp [residual,mf,off]
    constructor
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨qo,free⟩,?_⟩,eq⟩
      intro f hf
      refine mem_filter.mpr ⟨mem_ordinary.mpr (mem_powersetCard.mp hf).2,?_⟩
      by_cases same : f=e
      · exact same ▸ ep
      · rw [side f (mem_erase.mpr ⟨same,hf⟩)]; exact lp
    · unfold baseline
      rw [← mul_prod_erase _ _ hit]
      have prod : (∏ f ∈ (Q.powersetCard r).erase e,(residual m Y f:ℝ))=(lam:ℝ)^(q.choose r-1) := by
        rw [prod_congr rfl (fun f hf => congrArg (Nat.cast : ℕ → ℝ) (side f hf))]
        simp [card_erase_of_mem hit,card_powersetCard,qc]
      rw [prod,mul_div_cancel_right₀ _ den.ne']
  have sub : S⊆H := fun Q hQ => (strongFacts Q hQ).1
  have rowlo : S.card*(a*u) ≤ ∑ Q∈H,baseline q r lam m Y Q := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (fun Q hQ _ => ((baseline_bounds lp np bounded (mem_filter.mp hQ).1).1).trans' (by positivity)))
    rw [sum_congr rfl (fun Q hQ => (strongFacts Q hQ).2)]; simp
  have upper : (H.card:ℝ) ≤ (n:ℝ)^s/s.factorial := by
    have sub' : H ⊆ star (ordinary n q) e := fun Q hQ => mem_filter.mpr
      ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hQ).1).1).1,(mem_filter.mp hQ).2⟩
    have b := card_le_card sub'
    rw [card_ordinary_star e (esz ▸ rq),esz] at b
    apply (Nat.cast_le.mpr b).trans
    apply (Nat.choose_le_pow_div s (n-r)).trans
    gcongr
    exact_mod_cast Nat.sub_le n r
  constructor
  · apply le_trans _ rowlo
    apply le_trans _ (mul_le_mul_of_nonneg_right strong (mul_nonneg ap up))
    dsimp only [a,s,u]
    field_simp; rfl
  · apply (sum_le_sum cap).trans
    simp only [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right upper (mul_nonneg ap up)).trans
    dsimp only [a]
    field_simp; rfl

end DesignThresholds.Bulk.Fractional
