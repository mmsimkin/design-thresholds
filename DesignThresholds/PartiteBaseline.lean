module

public import DesignThresholds.PartiteProjection
public import DesignThresholds.PartiteCorrection
public import DesignThresholds.PartiteStrong

@[expose] public section

/-! Positive starting weights on the physical partite block host. The minimum
of the boundary demands agrees with the root demand on every strong completion. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset Switch
open scoped Classical
variable {q r n lam : ℕ}
abbrev Face (q n : ℕ) := Finset (Fin q×Fin n)

def initialWeight (r lam : ℕ) (h : Face q n→ℕ) (Z : Finset (Face q n)) (B : Face q n) : ℕ :=
  if B∈Z then 0 else (insert lam ((B.powersetCard r).image h)).min' (insert_nonempty ..)

theorem initial_ceiling (h : Face q n→ℕ) (Z : Finset (Face q n)) (B : Face q n) : initialWeight r lam h Z B≤lam := by
  unfold initialWeight;split_ifs
  · exact Nat.zero_le _
  · exact min'_le _ _ (mem_insert_self ..)

theorem initial_face (h : Face q n→ℕ) (Z : Finset (Face q n)) {B e : Face q n} (he : e∈B.powersetCard r) :
    initialWeight r lam h Z B≤h e := by
  unfold initialWeight;split_ifs
  · exact Nat.zero_le _
  · exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem h he))

theorem initial_strong {O : Set (Face q n)} {m : Face q n→ℕ} {Y Z : Finset (Face q n)}
    (bounded : ∀f,m f≤lam) {e B : Face q n} (size : e.card=r) (strong : B∈strongBlocks q r e O m lam Y Z) :
    initialWeight r lam (Fractional.residual m Y) Z B=Fractional.residual m Y e := by
  obtain ⟨_,sub,allow,clean⟩ := mem_filter.mp strong
  apply le_antisymm (initial_face _ Z (mem_powersetCard.mpr ⟨sub,size⟩))
  rw [initialWeight,ite_eq_right allow]
  apply le_min'
  intro z hz
  have bound : Fractional.residual m Y e≤lam := (Nat.sub_le ..).trans (bounded e)
  rcases mem_insert.mp hz with eq|im
  · exact eq ▸ bound
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp im
    rcases clean f hf with rfl|⟨_,mass,off⟩
    · exact le_rfl
    · simpa only [Fractional.residual,ite_eq_right off,Nat.sub_zero,mass] using bound

theorem typedPool_full (e : Face q n) : typedPool univ e=star (partite q n q) e := by
  unfold typedPool
  rw [card_univ,Fintype.card_fin,filter_eq_self.mpr (fun B hb => (typed_full hb).1)]

private theorem agree_root (I : Finset (Fin q)) (x y : Fin q→Fin n) :
    graph I x⊆graph univ (I.piecewise x y) := by
  rintro ⟨i,a⟩ hv
  obtain ⟨hi,rfl⟩ := mem_graph.mp hv
  exact mem_graph.mpr ⟨mem_univ _,by simp [piecewise,hi]⟩

private theorem project_le_on_fiber [NeZero n] (I : Finset (Fin q)) (f g : (Fin q→Fin n)→ℝ) (x)
    (le : ∀y,f (I.piecewise x y)≤g (I.piecewise x y)) : project I f x≤project I g x :=
  div_le_div_of_nonneg_right (sum_le_sum (fun y _=>le y)) (Nat.cast_nonneg _)

private theorem strong_mass [NeZero n] {O : Set (Face q n)} {m : Face q n→ℕ} {Y Z : Finset (Face q n)}
    {I : Finset (Fin q)} (rank : I.card=r) (x : Fin q→Fin n) {θ : ℝ}
    (supply : (1-θ)*(n:ℝ)^(q-r) ≤ (strongBlocks q r (graph I x) O m lam Y Z).card) :
    let G := strongBlocks q r (graph I x) O m lam Y Z
    1-θ≤project I (fun y=>if graph univ y∈G then (1:ℝ) else 0) x := by
  intro G
  rw [project_physical (subset_univ I) (fun t=>if t∈G then (1:ℝ) else 0),typedPool_full,card_univ,Fintype.card_fin,rank]
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) _)).mpr
  have sub : G⊆star (partite q n q) (graph I x) := fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
  simpa only [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub] using supply

/-- The same counting argument bounds both the initial row error and the
missing fraction used in every later restricted correction. -/
theorem initial_estimates [NeZero n] {O : Set (Face q n)} {m : Face q n→ℕ} {Y Z : Finset (Face q n)}
    {θ : ℝ} (tn : 0≤θ) (bounded : ∀f,m f≤lam)
    (supply : ∀ (I : Finset (Fin q)),I.card=r → ∀ x : Fin q→Fin n,0<Fractional.residual m Y (graph I x) →
      (1-θ)*(n:ℝ)^(q-r)≤(strongBlocks q r (graph I x) O m lam Y Z).card) :
    let h := Fractional.residual m Y
    let f := fun x : Fin q→Fin n => (initialWeight r lam h Z (graph univ x):ℝ)
    let H := fun x => 0<f x
    ∀ (I : Finset (Fin q)),I.card=r → ∀ x : Fin q→Fin n,
      |(h (graph I x):ℝ)-project I f x|≤θ*lam ∧
      (h (graph I x)=0 → ∀ y,¬H (I.piecewise x y)) ∧
      (h (graph I x)≠0 → project I (missingWeight H) x≤θ) := by
  intro h f H I rank x
  let e := graph I x
  have size : e.card=r := (graph_card ..).trans rank
  have per y : f (I.piecewise x y)≤h e := Nat.cast_le.mpr (initial_face _ Z (mem_powersetCard.mpr ⟨agree_root I x y,size⟩))
  have zero (hz : h e=0) (y) : ¬H (I.piecewise x y) := by simpa only [H,not_lt,hz,Nat.cast_zero] using per y
  have upper := project_le_on_fiber I f (fun _=>(h e:ℝ)) x per
  rw [project_const] at upper
  by_cases hz : h e=0
  · have allzero : project I f x=0 := by
      apply le_antisymm (by simpa only [hz,Nat.cast_zero] using upper)
      exact div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    refine ⟨?_,zero,fun ne => (ne hz).elim⟩
    change |(h e:ℝ)-project I f x|≤_
    rw [hz,Nat.cast_zero,allzero,sub_zero,abs_zero];positivity
  · let G := strongBlocks q r e O m lam Y Z
    let b (y : Fin q→Fin n) : ℝ := if graph univ y∈G then 1 else 0
    have mass : 1-θ≤project I b x := strong_mass rank x (supply I rank x (Nat.pos_of_ne_zero hz))
    have clean y (strong : graph univ y∈G) : f y=h e := by exact congrArg Nat.cast (initial_strong bounded size strong)
    have a (y) : (h e:ℝ)*b y≤f y := by
      by_cases good : graph univ y∈G
      · simp [b,good,clean y good]
      · simp [b,good,f]
    have low := project_le_on_fiber I (fun y=>(h e:ℝ)*b y) f x (fun y => a _)
    have linear : project I (fun y=>(h e:ℝ)*b y) x=(h e:ℝ)*project I b x := by
      unfold project; rw [←mul_sum,mul_div_assoc]
    rw [linear] at low
    have lost := project_le_on_fiber I (missingWeight H) (fun y=>(1:ℝ)-b y) x (fun y => by
      by_cases good : graph univ (I.piecewise x y)∈G
      · have pos : H (I.piecewise x y) := by change 0<f _;rw [clean _ good];exact_mod_cast Nat.pos_of_ne_zero hz
        simp [missingWeight,b,good,pos]
      · by_cases pos : H (I.piecewise x y) <;> simp [missingWeight,b,good,pos])
    rw [project_sub,project_const] at lost
    refine ⟨?_,zero,fun _=>by linarith only [lost,mass]⟩
    change |(h e:ℝ)-project I f x|≤_
    rw [abs_of_nonneg (sub_nonneg.mpr upper)]
    have he : (h e:ℝ)≤lam := Nat.cast_le.mpr ((Nat.sub_le ..).trans (bounded e))
    nlinarith only [mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (h e) (α:=ℝ)),low,mul_le_mul_of_nonneg_left he tn]

end DesignThresholds.Bulk.Partite
