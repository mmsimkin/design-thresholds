module

public import DesignThresholds.ArrivalRates

@[expose] public section

/-! Low-face cardinality and both separation tests on common physical
outcomes, with finite error probabilities throughout. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk Bulk.Product Filter
open scoped Classical Topology
variable {E F : Type} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {Ω : E→Type} [∀i,Fintype (Ω i)]

omit [DecidableEq F] in
theorem markov_faces (L : Law Ω) (faces : Finset F) (bad : (∀i,Ω i)→F→Prop)
    (u z : ℝ) (zp : 0<z) (marginal : ∀ f∈faces,prob L (fun x=>bad x f)≤u) :
    prob L (fun x=>z≤((faces.filter (bad x)).card:ℝ)) ≤ faces.card*u/z := by
  rw [le_div_iff₀ zp]
  unfold prob
  rw [sum_mul]
  let w (x : ∀i,Ω i) := ∏i,L.p i (x i)
  have wn (x : ∀i,Ω i) : 0≤w x := prod_nonneg fun i _=>L.nonneg .. 
  have point (x : ∀i,Ω i) : (@ite ℝ (z≤((faces.filter (bad x)).card:ℝ)) (Classical.propDecidable _) (w x) 0)*z ≤
      ∑f∈faces,if bad x f then w x else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    split_ifs with yes
    · rw [mul_comm];exact mul_le_mul_of_nonneg_right yes (wn x)
    · simpa using mul_nonneg (Nat.cast_nonneg _) (wn x)
  apply (sum_le_sum (fun x _=>point x)).trans
  rw [sum_comm]
  exact (sum_le_sum marginal).trans_eq (by simp)

variable {V : Type} [DecidableEq V]
def lowFace {Q : Finset (Finset V)} (r : ℕ) (core : Finset Q) (t₀ : ℕ) (e : Finset V) : Prop :=
  (Product.star (blockFaces Q r) e∩core).card<t₀

/-- One joint-law estimate, with the probabilities written at their
actual cutoffs; no conditioning on a successful separation is needed. -/
structure LowEvents {Q : Finset (Finset V)} {Ω : Q→Type} [∀i,Fintype (Ω i)] (L : Law Ω)
    (faces : Finset (Finset V)) (core late : ∀i,Finset (Ω i)) (r d D C n : ℕ) (b p B : ℝ) : Prop where
  many : prob L (fun x=>(n:ℝ)^(1/4:ℝ) ≤ ((faces.filter
      (lowFace r (sampled core x) ⌈b*Real.log n⌉₊)).card:ℝ)) ≤ faces.card*(n:ℝ)^(-(r:ℝ)+1/8)/(n:ℝ)^(1/4:ℝ)
  path : prob L (fun x=>LowPath (blockFaces Q r) faces (sampled late x)
      (lowFace r (sampled core x) ⌈b*Real.log n⌉₊)) ≤ faces.card*(1+d*(1+B))^2*((n:ℝ)^(-(r:ℝ)+1/8))^2
  overlap : prob L (fun x=>LowOverlap (blockFaces Q r) faces (sampled late x)
      (lowFace r (sampled core x) ⌈b*Real.log n⌉₊)) ≤ faces.card*(D*(d*(C*(p^2*((n:ℝ)^(-(r:ℝ)+1/8))))))

theorem finite_low_events {Q faces : Finset (Finset V)} {r d D C n : ℕ} (hn : 1≤n)
    (host : StarHost Q faces r d D C) {Ω : Q→Type} [∀i,Fintype (Ω i)]
    (L : Law Ω) (core late : ∀i,Finset (Ω i)) {b p₀ p B t : ℝ} (pn : 0≤p₀) (tn : t≤0) (bn : 0≤B)
    (early : ∀i,∑o∈core i,L.p i o=p₀) (endLaw : ∀i,∑o∈late i,L.p i o=p)
    (mean : D*p≤B)
    (localTail : Real.exp ((Real.exp t-1)*(((D-2-C:ℕ):ℝ)*p₀)-t*(b*Real.log n))≤(n:ℝ)^(-(r:ℝ)+1/8)) :
    LowEvents L faces core late r d D C n b p B := by
  let bd := blockFaces Q r
  let lo (x : ∀i,Ω i) := lowFace r (sampled core x) ⌈b*Real.log n⌉₊
  let u := (n:ℝ)^(-(r:ℝ)+1/8)
  have un : 0≤u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have expn : Real.exp t-1≤0 := by linarith only [Real.exp_le_one_iff.mpr tn]
  have common (J : Finset Q) (G : Finset (Finset V)) (few : J.card≤2) (two : G.card≤2) (sub : G⊆faces) :
      prob L (fun x=>cylinder J late x ∧ ∀f∈G,lo x f) ≤ cylinderMass L J late*u^G.card := by
    have bnd := cylinder_low_stars (z:=b*Real.log n) L J G (Product.star bd) late core tn pn early
      (fun f hf=>(host.degree f (sub hf)).ge) (fun f hf g hg=>host.codegree f (sub hf) g (sub hg))
    have card : D-2-C≤D-J.card-(G.card-1)*C := by
      have : (G.card-1)*C≤C := by simpa using Nat.mul_le_mul_right C (show G.card-1≤1 by omega)
      omega
    have one : Real.exp ((Real.exp t-1)*((D-J.card-(G.card-1)*C:ℕ):ℝ)*p₀-t*(b*Real.log n)) ≤ u := by
      apply le_trans _ localTail
      rw [Real.exp_le_exp,mul_assoc]
      exact sub_le_sub_right (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) pn) expn) _
    apply (prob_le_of_imp L _ _ (fun x h=>⟨h.1,fun f hf=>(Nat.lt_ceil.mp (h.2 f hf)).le⟩)).trans bnd |>.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le one _) (prod_nonneg fun i _=>sum_nonneg fun o _=>L.nonneg i o)
  have single (J : Finset Q) (few : J.card≤2) (f) (hf : f∈faces) :
      prob L (fun x=>cylinder J late x ∧ lo x f) ≤ cylinderMass L J late*u := by
    simpa using common J {f} few (by simp) (singleton_subset_iff.mpr hf)
  have pair (J : Finset Q) (few : J.card≤2) (f) (hf : f∈faces) (g) (hg : g∈faces) (ne : f≠g) :
      prob L (fun x=>cylinder J late x ∧ lo x f ∧ lo x g) ≤ cylinderMass L J late*(u^2) := by
    simpa [ne] using common J {f,g} few (card_insert_le .. |>.trans (by simp)) (insert_subset hf (singleton_subset_iff.mpr hg))
  have starMean (f : Finset V) : ∑i∈Product.star bd f,∑o∈late i,L.p i o ≤ B := by
    by_cases hf : f∈faces
    · simpa [endLaw,bd,host.degree f hf] using mean
    · have empty : Product.star bd f=∅ := eq_empty_iff_forall_notMem.mpr fun i hi=>hf (host.support i (mem_filter.mp hi).2)
      simpa [empty] using bn
  refine ⟨markov_faces L faces lo u _ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _)
    (fun f hf=>by simpa [cylinder,cylinderMass] using single ∅ (by simp) f hf),?_,?_⟩
  · exact low_path_probability L bd faces late lo host.width bn (sq_nonneg _) starMean pair
  · exact low_overlap_probability L bd faces late lo un host.width endLaw host.support
      (fun f hf=>(host.degree f hf).le) host.codegree single

end DesignThresholds.Process
