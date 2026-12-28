module

public import DesignThresholds.PartitePrepared

@[expose] public section

/-! The two final independent physical draws after any successful preparation.
The main sample is shared between the partite precover and bulk lemma. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace DesignThresholds.Precover.Partite
open Finset
variable {n q r lam : ℕ} {γ : ℝ}

def finalFailure (q r : ℕ) (m : Row q n→ℕ) (Z installed : Finset (Row q n))
    (p pAux : ℝ) :=
  Bernoulli.expect (partite q n q) p (fun M => Bernoulli.prob (partite q n q) pAux
    (fun A => ¬Robust.Decomposes (partite q n r) Z m (M∪A∪installed)))

/-- The only conditioning is on already exposed pivot coordinates. No step
postulates independence of the terminal residual and the full main layer. -/
theorem Preparation.split_failure {D : Data q r lam n γ} {m : Row q n→ℕ}
    {Z installed : Finset (Row q n)} {β : ℝ} (prep : Preparation D m Z installed β)
    (rq : r≤q) {p pAux e₁ e₂ : ℝ} (hp : 0≤p) (hp' : p≤1) (ha : 0≤pAux) (ha' : pAux≤1)
    (eb : 0≤e₂) (pre : Bernoulli.prob D.exposed p (fun H => ¬D.Packs H)≤e₁)
    (bulk : ∀ P,D.Packing P → Bulk.Partite.failure (q:=q) r (D.remainder P) D.special (D.forbidden∪P) p pAux ≤ e₂) :
    finalFailure q r m Z installed p pAux ≤ e₁+e₂ := by
  let Q := partite q n q
  let fresh := Q \ D.exposed
  let fail (M : Finset (Row q n)) := Bernoulli.prob Q pAux
    (fun A => ¬Robust.Decomposes (partite q n r) Z m (M∪A∪installed))
  have partition : D.exposed∪fresh=Q := union_sdiff_of_subset (filter_subset ..)
  change Bernoulli.expect Q p fail ≤ _
  conv_lhs => arg 1;rw [←partition]
  rw [Bernoulli.expect_union _ _ disjoint_sdiff]
  have each (H) (_ : H⊆D.exposed) :
      Bernoulli.expect fresh p (fun K => fail (H∪K))≤(if ¬D.Packs H then 1 else 0)+e₂ := by
    by_cases ok : D.Packs H
    · rw [ite_eq_right (not_not_intro ok),zero_add]
      obtain ⟨P,chosen,pack⟩ := ok
      have transfer := Bulk.Partite.failure_on_fresh (D.remainder P) D.special (D.forbidden∪P) fresh Q
        (D.untouched_main rq pack) sdiff_subset hp hp' ha ha'
      apply le_trans _ (transfer.trans (bulk P pack))
      apply Bernoulli.expect_mono _ hp hp'
      intro K _
      apply Bernoulli.prob_mono_event ha ha'
      intro A _ no useful
      exact no (prep.finish chosen pack useful)
    · rw [ite_eq_left ok]
      apply le_trans _ (le_add_of_nonneg_right eb)
      rw [←Bernoulli.expect_const fresh p 1]
      apply Bernoulli.expect_mono _ hp hp'
      intro K _
      exact (Bernoulli.prob_mono_event ha ha' (B:=fun _ => True) (fun _ _ _ => trivial)).trans_eq
        (Bernoulli.prob_true Q pAux)
  apply (Bernoulli.expect_mono _ hp hp' each).trans
  rw [Bernoulli.expect_add,Bernoulli.expect_indicator,Bernoulli.expect_const]
  exact add_le_add pre le_rfl

/-- CONDITIONAL partite §8 finish. For every fixed real reserve density
and arbitrarily small error coefficient, the main and auxiliary layers
finish every physically prepared configuration with failure o(n^(-a)).
The density thresholds and auxiliary constant precede all the finite data. -/
theorem prepared_partite_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀ j,1≤j → j<r → Robust.PartiteInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ap : 0<a) (ψp : 0<ψ) :
    ∃ γ₀ C : ℝ,0<γ₀ ∧ 0<C ∧ ∀ β Bstar : ℝ,0<β → 0≤Bstar → ∀ γ : ℝ,0<γ → γ≤γ₀ → ∀ ε : ℝ,0<ε →
    ∀ᶠ n : ℕ in atTop,∀ (D : Data q r lam n γ) (m : Row q n→ℕ)
      (Z installed : Finset (Row q n)),Preparation D m Z installed β →
      (∀e∈partite q n (r-1),∀I∈ordinary q r,∀J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
        |ReserveThinning.faceProjection I e D.special-ReserveThinning.faceProjection J e D.special|≤Bstar*Real.sqrt (n*Real.log n)) →
      finalFailure q r m Z installed (rate (q-r) n 1 (r+a+ψ))
        (Bulk.Ordinary.auxiliaryRate (q-r) n C) ≤ ε*(n:ℝ)^(-a) := by
  obtain ⟨g,B,hg,bp,pre⟩ := partite_precover hr rq hl lower ap ψp
  obtain ⟨δ,C,dp,cp,bulk⟩ := Bulk.Partite.logarithmic_bulk hr rq hl ap ψp
  let K := 2+(q.choose r:ℝ)
  have kp : 0<K := by dsimp [K];positivity
  refine ⟨min g (min 1 (δ/K)),C,lt_min hg (lt_min (by norm_num) (div_pos dp kp)),cp,?_⟩
  intro β Bstar hpβ Bn γ hpγ small ε eps
  have half := half_pos eps
  have unit := (small.trans (min_le_right ..)).trans (min_le_left ..)
  have tol : Data.postTolerance q r γ≤δ := by
    change K*γ≤δ
    rw [mul_comm,←le_div_iff₀ kp]
    exact (small.trans (min_le_right ..)).trans (min_le_right ..)
  obtain ⟨Nb,full⟩ := bulk (β/2) Bstar (half_pos hpβ) Bn (ε/2) half
  obtain ⟨M,hM⟩ := exists_nat_ge ((lam:ℝ)/γ)
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*lam:ℝ)/β)
  let s := q-r
  have sr : 0<s := Nat.sub_pos_of_lt rq
  let c := (1:ℝ)*(r+a+ψ)
  let t := ψ/4
  have tp : 0<t := by dsimp [t];positivity
  have grow := (tendsto_rpow_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [pre γ hpγ (small.trans (min_le_left ..)),eventually_ge_atTop (max Nb (max M (max 1 N))),
    grow.eventually_ge_atTop (B/(ε/2)),Bulk.scale_bounds,
    Bulk.log_rate_small c (ε:=1) (by norm_num), Bulk.log_rate_small (2*C) (ε:=1) (by norm_num)] with n hpre hn growN scale mainSmall auxSmall
  intro D m Z installed prep discrepancy
  have one : 1≤n := by omega
  have num : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have logPos : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast one)
  have room : (lam:ℝ)≤γ*n := by
    rw [mul_comm,←div_le_iff₀ hpγ];exact hM.trans (by exact_mod_cast (by omega : M≤n))
  have chosen : 2*(lam:ℝ)≤β*n := by
    rw [mul_comm β (n:ℝ),←div_le_iff₀ hpβ];exact hN.trans (by exact_mod_cast (by omega : N≤n))
  have ns : (n:ℝ)≤(n:ℝ)^s := le_self_pow₀ (by exact_mod_cast one) sr.ne'
  have enough : (lam:ℝ)≤β*(n:ℝ)^s/2 := by
    linarith only [chosen,mul_le_mul_of_nonneg_left ns hpβ.le]
  let p := rate s n 1 (r+a+ψ)
  let pa := Bulk.Ordinary.auxiliaryRate s n C
  have pp : 0≤p := by dsimp [p,rate];positivity
  have hiP : p≤1 := mainSmall s sr
  have paPos : 0≤pa := by dsimp [pa,Bulk.Ordinary.auxiliaryRate];positivity
  have hiA : pa≤1 := by
    apply le_trans _ (auxSmall s sr)
    apply div_le_div_of_nonneg_right _ (pow_nonneg num.le _)
    calc _ ≤ C*(2*Real.log n) := mul_le_mul_of_nonneg_left scale.2 cp.le
         _ = _ := by ring
  apply (prep.split_failure rq.le pp hiP paPos hiA (mul_nonneg half.le (Real.rpow_nonneg num.le (-a)))
    (hpre D p pp hiP le_rfl) (fun P pack => ?_)).trans
  · have decay : B*Real.exp (-(a+ψ/4)*Real.log n) ≤ ε/2*(n:ℝ)^(-a) := by
      have factor : B≤(ε/2)*(n:ℝ)^t := by
        rw [mul_comm,←div_le_iff₀ half]
        exact growN
      rw [show -(a+ψ/4)*Real.log n=Real.log n*(-a)-Real.log n*t by dsimp [t];ring,
        Real.exp_sub,←Real.rpow_def_of_pos num,←Real.rpow_def_of_pos num]
      rw [mul_div_assoc',div_le_iff₀ (Real.rpow_pos_of_pos num _)]
      calc _ ≤ ((ε/2)*(n:ℝ)^t)*(n:ℝ)^(-a) := mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg num.le _)
           _ = _ := by ring
    linarith only [decay]
  · apply full n (by omega) _ (mul_nonneg kp.le hpγ.le) tol D.D (D.remainder P) D.special (D.forbidden∪P)
      (D.post_instance rq hpγ.le unit one room pack) (D.post_balanced pack) D.special_rank
      (fun f hf => D.reserve_positive pack prep.available hf) _ discrepancy (fun f hf => D.post_reserve enough prep.supply pack hf)
    intro I hI
    have ri := (mem_partite.mp hI).1
    have lower2 : (2:ℝ)*γ≤K*γ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hpγ.le
    exact (D.special_ridge hpγ.le unit I (by omega)).trans (mul_le_mul_of_nonneg_right lower2 (Nat.cast_nonneg n))

end DesignThresholds.Precover.Partite
