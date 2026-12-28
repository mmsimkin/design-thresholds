module

public import DesignThresholds.ArrivalEvents

@[expose] public section

/-! Both fixed arrival levels of Appendix B, uniformly for per-block
joint outcomes whose marginal probabilities equal the specified rates. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Classical Topology

/-- Quantified scalar inputs for every physical host satisfying the
displayed one-order accuracy. -/
theorem arrival_tilts {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (lam : ℕ) (c A : ℝ) (cp : 0<c) :
    ∃ b t v : ℝ, 0<b ∧ b<((r:ℝ)-1/32)/4 ∧ t≤0 ∧ v≤0 ∧
    ∀ᶠ n : ℕ in atTop,∀D : ℕ,(n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D →
      Real.exp ((Real.exp t-1)*(((D-2-n^(s-1):ℕ):ℝ)*rate s n c (r-1/32))-t*(b*Real.log n))
          ≤ (n:ℝ)^(-(r:ℝ)+1/8) ∧
      Real.exp ((Real.exp v-1)*((D:ℝ)*rate s n c (r+1/32))-v*lam)
          ≤ (n:ℝ)^(-(r:ℝ)-1/128) := by
  obtain ⟨b,t,bp,small,tn,low⟩ := low_tilt hr
  have one : 1≤(r:ℝ) := by exact_mod_cast hr
  obtain ⟨e,v,ep,vn,high⟩ := available_tilt (r:ℝ) (1/64) (by positivity) (by norm_num)
  refine ⟨b,t,v,bp,small,tn,vn,?_⟩
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [trimmed_mean hs c A (r-1/32) cp (by linarith only [one]) (1/32) (by norm_num) 2 1,
    trimmed_mean hs c A (r+1/32) cp (by positivity) (1/64) (by norm_num) 0 0,
    loggrow.eventually_ge_atTop (lam/e),eventually_ge_atTop (1:ℕ)] with n l h lg hn
  intro D raw
  constructor
  · apply low n hn; simpa only [one_mul,show (r:ℝ)-1/32-1/32=r-1/16 by ring] using l D raw
  · have cap : (lam:ℝ) ≤ e*Real.log n := by rw [mul_comm,←div_le_iff₀ ep];exact lg
    have pr := high n hn _ lam (by simpa only [zero_mul,Nat.sub_zero,show (r:ℝ)+1/32-1/64=r+1/64 by ring] using h D raw) cap
    convert pr using 2;ring

variable {V : Type} [DecidableEq V]

def lateDeficiency {Q : Finset (Finset V)} (F : Finset (Finset V)) (r lam : ℕ) (S : Finset Q) : Prop :=
  ∃f∈F,(Bulk.Product.star (blockFaces Q r) f∩S).card<lam

theorem late_degree_bound {Q F : Finset (Finset V)} {r d D C n lam : ℕ}
    (host : StarHost Q F r d D C) {Ω : Q→Type} [∀i,Fintype (Ω i)] (L : Law Ω)
    (late : ∀i,Finset (Ω i)) {p v : ℝ} (pn : 0≤p) (vn : v≤0) (endLaw : ∀i,∑o∈late i,L.p i o=p)
    (h : Real.exp ((Real.exp v-1)*((D:ℝ)*p)-v*lam)≤(n:ℝ)^(-(r:ℝ)-1/128)) :
    prob L (fun x=>lateDeficiency F r lam (sampled late x)) ≤ F.card*(n:ℝ)^(-(r:ℝ)-1/128) := by
  apply (prob_cover L F _ (fun f x=>(Bulk.Product.star (blockFaces Q r) f∩sampled late x).card<lam)
    (fun _ h=>h)).trans
  apply (sum_le_sum (g:=fun _=>(n:ℝ)^(-(r:ℝ)-1/128)) ?_).trans_eq (by simp)
  intro f hf
  have s := cylinder_low_stars (z:=(lam:ℝ)) L (∅ : Finset Q) {f} (Bulk.Product.star (blockFaces Q r))
    late late vn pn endLaw (fun e he=>(host.degree e (mem_singleton.mp he ▸ hf)).ge)
    (C:=0) (fun e he g hg ne=>False.elim (ne ((mem_singleton.mp he).trans (mem_singleton.mp hg).symm)))
  simp only [cylinder,notMem_empty,IsEmpty.forall_iff,implies_true,true_and,mem_singleton,
    forall_eq,card_empty,Nat.sub_zero,card_singleton,Nat.sub_self,zero_mul,cylinderMass,prod_empty,
    one_mul,pow_one,mul_assoc] at s
  apply (prob_le_of_imp L _ (fun x=>((Bulk.Product.star (blockFaces Q r) f∩sampled late x).card:ℝ)≤lam) (fun x hx=>Nat.cast_le.mpr (Nat.le_of_lt hx))).trans
  exact s.trans h

/-- Actual sample events at the early and upper rate. -/
structure ArrivalEvents {Q F : Finset (Finset V)} {Ω : Q→Type} [∀i,Fintype (Ω i)] (L : Law Ω)
    (core late : ∀i,Finset (Ω i)) (r s d D n lam : ℕ) (c b : ℝ) : Prop where
  separation : LowEvents L F core late r d D (n^(s-1)) n b (rate s n c (r+1/32)) ((r+1/32)*Real.log n)
  high : prob L (fun x=>lateDeficiency F r lam (sampled late x)) ≤ F.card*(n:ℝ)^(-(r:ℝ)-1/128)

theorem host_arrival_events {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (d lam : ℕ) (c A : ℝ) (cp : 0<c) :
    ∃ b : ℝ, 0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀ᶠ n : ℕ in atTop,∀ D : ℕ,
      (n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D → c*D≤(n:ℝ)^s →
      ∀ {V : Type} [DecidableEq V] {Q F : Finset (Finset V)},StarHost Q F r d D (n^(s-1)) →
      ∀ {Ω : Q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)),
      (∀i,∑o∈core i,L.p i o=rate s n c (r-1/32)) → (∀i,∑o∈late i,L.p i o=rate s n c (r+1/32)) →
      ArrivalEvents (F:=F) L core late r s d D n lam c b := by
  obtain ⟨b,t,v,bp,small,tn,vn,tilts⟩ := arrival_tilts hr hs lam c A cp
  refine ⟨b,bp,small,?_⟩
  filter_upwards [tilts,eventually_ge_atTop (1:ℕ)] with n tilt hn
  intro D lo hi V _ Q F host Ω _ L core late early endLaw
  obtain ⟨x,y⟩ := tilt D lo
  have one : 1≤(r:ℝ) := by exact_mod_cast hr
  have ln : 0≤Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have npos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have xnon : 0≤(r:ℝ)-1/32 := by linarith only [one]
  have upper : D*rate s n c (r+1/32) ≤ ((r:ℝ)+1/32)*Real.log n := by
    rw [rate,←mul_div_assoc,div_le_iff₀ (pow_pos npos s)]
    linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (show 0≤(r:ℝ)+1/32 by positivity) ln)]
  exact ⟨finite_low_events hn host L core late (by unfold rate; positivity) tn (by positivity) early endLaw upper x,
    late_degree_bound host L late (by unfold rate;positivity) vn endLaw y⟩

end DesignThresholds.Process
