module

public import DesignThresholds.LowStars

@[expose] public section

/-! The two separation obstructions at the late arrival level.  Counting a
path prescribes its distinct physical blocks and retains the core tail on
the remaining coordinates. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk Bulk.Product
open scoped Classical
variable {E F : Type} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {Ω : E→Type} [∀ i,Fintype (Ω i)]

def LowPath (bd : E→Finset F) (faces : Finset F) (S : Finset E) (low : F→Prop) : Prop :=
  ∃ f∈faces, ∃ g∈faces, f≠g ∧ low f ∧ low g ∧ NearTwo bd S f g

def LowOverlap (bd : E→Finset F) (faces : Finset F) (S : Finset E) (low : F→Prop) : Prop :=
  ∃ f∈faces, low f ∧ ∃ i∈S, f∈bd i ∧ ∃ j∈S, j≠i ∧ f∈bd j ∧ ∃ g∈bd i,g≠f ∧ g∈bd j

omit [Fintype E] in
/-- A common low endpoint in two blocks, or two different low endpoints
joined by a pair of blocks, are the only obstructions to distinct use. -/
theorem distinct_sides (bd : E→Finset F) (faces : Finset F) (S : Finset E)
    (low : F→Prop) (path : ¬LowPath bd faces S low) (overlap : ¬LowOverlap bd faces S low)
    {g : F} (notLow : ¬low g) {i j : E} (hi : i∈S) (hj : j∈S) (gi : g∈bd i) (gj : g∈bd j)
    (ei : ∃f∈faces,low f ∧ f∈bd i) (ej : ∃f∈faces,low f ∧ f∈bd j) : i=j := by
  obtain ⟨f,hf,lf,fi⟩ := ei
  obtain ⟨e,he,le,ej⟩ := ej
  by_contra ij
  by_cases eq : e=f
  · subst e
    exact overlap ⟨f,hf,lf,i,hi,fi,j,hj,Ne.symm ij,ej,g,gi,(fun eq=>notLow (eq ▸ lf)),gj⟩
  · exact path ⟨f,hf,e,he,Ne.symm eq,lf,le,g,Or.inr ⟨i,hi,fi,gi⟩,Or.inr ⟨j,hj,gj,ej⟩⟩

variable (L : Law Ω) (bd : E→Finset F) (faces : Finset F) (late : ∀i,Finset (Ω i))
variable (low : (∀i,Ω i)→F→Prop)

/-- A zero/one/two-step path, including a path that repeats a block. -/
theorem low_path_probability {d : ℕ} (width : ∀ i,(bd i).card≤d) {B u : ℝ}
    (bn : 0≤B) (un : 0≤u)
    (starMean : ∀ f, ∑ i∈Product.star bd f,∑ o∈late i,L.p i o ≤ B)
    (pair : ∀ (J : Finset E),J.card≤2 → ∀f∈faces,∀g∈faces,f≠g →
        prob L (fun x => cylinder J late x ∧ low x f ∧ low x g) ≤ cylinderMass L J late*u) :
    prob L (fun x => LowPath bd faces (sampled late x) (low x)) ≤
      faces.card*(1+d*(1+B))^2*u := by
  let C := 1+(d:ℝ)*(1+B)
  have cn : 0≤C := by dsimp [C];positivity
  let tail (f g : F) (x : ∀i,Ω i) := g∈faces ∧ f≠g ∧ low x f ∧ low x g
  have endpoint (f) (hf : f∈faces) (J : Finset E) (few : J.card≤2) (g : F) :
      prob L (fun x => cylinder J late x ∧ tail f g x) ≤ cylinderMass L J late*u := by
    by_cases ok : g∈faces ∧ f≠g
    · exact (prob_le_of_imp L _ _ (fun x h=>⟨h.1,h.2.2.2⟩)).trans (pair J few f hf g ok.1 ok.2)
    · have no x : ¬(cylinder J late x ∧ tail f g x) := fun h=>ok ⟨h.2.1,h.2.2.1⟩
      simp only [prob,ite_eq_right (no _),sum_const_zero]
      exact mul_nonneg (prod_nonneg fun i _=>sum_nonneg fun o _=>L.nonneg i o) un
  let reaches (f : F) (x : ∀i,Ω i) :=
    ∃ g, Near bd (sampled late x) f g ∧ ∃ e, Near bd (sampled late x) g e ∧ tail f e x
  apply (prob_cover L faces _ reaches ?_).trans
  · have per (f) (hf : f∈faces) : prob L (reaches f) ≤ C^2*u := by
      have step (J : Finset E) (g : F) (few : J.card≤1) := path_step L bd late width starMean J few g
        (tail f) un (fun K e hk=>endpoint f hf K (by omega) e)
      have first := path_step L bd late width starMean (∅ : Finset E) (show (∅ : Finset E).card≤1 by simp) f
        (fun g x=>∃ e,Near bd (sampled late x) g e ∧ tail f e x) (mul_nonneg cn un)
        (fun J g h=>by simpa only [Nat.cast_one,C,mul_assoc] using step J g (by simpa using h))
      simpa [reaches,cylinder,cylinderMass,C,pow_two,mul_assoc] using first
    apply (sum_le_sum per).trans_eq
    simp [C,mul_assoc]
  · rintro x ⟨f,hf,g,hg,fg,lf,lg,k,fk,kg⟩
    exact ⟨f,hf,k,fk,g,kg,hg,fg,lf,lg⟩

/-- Count ordered witnesses to an overlap as a root, first block, second
face and second block. Each prescribed physical pair pays exactly two
presence probabilities. -/
theorem low_overlap_probability {d D C : ℕ} {p u : ℝ} (un : 0≤u)
    (width : ∀i,(bd i).card≤d) (physical : ∀i,∑o∈late i,L.p i o=p)
    (support : ∀i,bd i⊆faces) (degree : ∀f∈faces,(Product.star bd f).card≤D)
    (co : ∀f∈faces,∀g∈faces,f≠g → (Product.star bd f∩Product.star bd g).card≤C)
    (one : ∀ (J : Finset E),J.card≤2 → ∀ f∈faces,
        prob L (fun x=>cylinder J late x ∧ low x f) ≤ cylinderMass L J late*u) :
    prob L (fun x=>LowOverlap bd faces (sampled late x) (low x)) ≤
      faces.card*(D*(d*(C*(p^2*u)))) := by
  let bad (f : F) (i j : E) (x : ∀i,Ω i) := cylinder {i,j} late x ∧ low x f
  have single (f) (hf : f∈faces) (i j : E) (ne : j≠i) : prob L (bad f i j) ≤ p^2*u := by
    have a := one {i,j} (card_insert_le .. |>.trans (by simp)) f hf
    simpa [bad,cylinderMass,Ne.symm ne,physical,pow_two] using a
  let S (f g : F) (i : E) := (Product.star bd f∩Product.star bd g).erase i
  let tail (f g : F) (i : E) (x : ∀i,Ω i) := ∃ j∈S f g i,bad f i j x
  have m : 0≤p^2*u := mul_nonneg (sq_nonneg _) un
  have pairs (f) (hf : f∈faces) (g) (hg : g∈faces) (fg : f≠g) (i : E) :
      prob L (tail f g i) ≤ C*(p^2*u) := by
    apply (prob_cover L (S f g i) _ (bad f i) (fun _ h=>h)).trans
    apply (sum_le_sum (fun j hj=>single f hf i j (mem_erase.mp hj).1)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_erase_le ..).trans (co f hf g hg fg))) m
  let fromBlock (f : F) (i : E) (x : ∀i,Ω i) := ∃g∈(bd i).erase f,tail f g i x
  have blocks (f) (hf : f∈faces) (i : E) : prob L (fromBlock f i) ≤ d*(C*(p^2*u)) := by
    apply (prob_cover L ((bd i).erase f) _ (fun g=>tail f g i) (fun _ h=>h)).trans
    apply (sum_le_sum (fun g hg=>pairs f hf g (support i (mem_erase.mp hg).2) (Ne.symm (mem_erase.mp hg).1) i)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_erase_le ..).trans (width i))) (by positivity)
  let root (f : F) (x : ∀i,Ω i) := ∃i∈Product.star bd f,fromBlock f i x
  have per (f) (hf : f∈faces) : prob L (root f) ≤ D*(d*(C*(p^2*u))) := by
    apply (prob_cover L (Product.star bd f) _ (fromBlock f) (fun _ h=>h)).trans
    apply (sum_le_sum (fun i _=>blocks f hf i)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree f hf)) (by positivity)
  apply (prob_cover L faces _ root ?_).trans ((sum_le_sum per).trans_eq (by simp))
  rintro x ⟨f,hf,lf,i,hi,fi,j,hj,ji,fj,g,gi,gf,gj⟩
  refine ⟨f,hf,i,by simpa [Product.star] using fi,g,mem_erase.mpr ⟨gf,gi⟩,j,mem_erase.mpr ⟨ji,?_⟩,?_,lf⟩
  · simpa [Product.star] using And.intro fj gj
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact (mem_filter.mp hi).2
    · obtain rfl := mem_singleton.mp hk; exact (mem_filter.mp hj).2

end DesignThresholds.Process
