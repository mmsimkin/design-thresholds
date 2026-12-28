module

public import DesignThresholds.DamageHistory
public import DesignThresholds.ReserveCounts

@[expose] public section

/-! Root-ordered physical assignments and the fixed-type historical damage bound of §7. -/
noncomputable section
namespace DesignThresholds.ReservePattern
open Pattern Damage
variable {q r : ℕ} {R : Finset (Fin q)} {V : Type*} [Fintype V] [DecidableEq V]

def oldPos (i : ↥(fixed R)) : ↥(domain R r) := ⟨i, Finset.mem_union_left _ i.prop⟩
def newPos (i : ↥(free R r)) : ↥(domain R r) := ⟨i, Finset.mem_union_right _ i.prop⟩

private def mergeRoot (a : ↥(fixed R) ↪ V) (f : ↥(free R r) → V) (i : ↥(domain R r)) : V :=
  if h : i.val ∈ fixed R then a ⟨_,h⟩ else f ⟨_,(Finset.mem_union.mp i.prop).resolve_left h⟩

omit [Fintype V] [DecidableEq V] in
private theorem merge_old (a : ↥(fixed R) ↪ V) (f : ↥(free R r) → V) (i : ↥(fixed R)) :
    mergeRoot a f (oldPos i) = a i := by simp [mergeRoot,oldPos,i.prop]

omit [Fintype V] [DecidableEq V] in
private theorem merge_new (a : ↥(fixed R) ↪ V) (f : ↥(free R r) → V) (i : ↥(free R r)) :
    mergeRoot a f (newPos i) = f i := by
  have h := Finset.disjoint_left.mp (free_disjoint_fixed R r) i.prop
  simp [mergeRoot,newPos,h]

private theorem cases_position (i : ↥(domain R r)) :
    (∃ j, i = oldPos j) ∨ ∃ j, i = newPos j := by
  rcases Finset.mem_union.mp i.prop with h|h
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · exact .inr ⟨⟨_,h⟩,rfl⟩

omit [Fintype V] in
private theorem merge_face (a : ↥(fixed R) ↪ V) (f : ↥(free R r) → V) (T : Finset (Position q)) :
    (coordinates (domain R r) T).image (mergeRoot a f) = physicalFace R r a f T := by
  have inC {S : Finset (Position q)} (i : S) : i ∈ coordinates S T ↔ i.val ∈ T := by simp [coordinates]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rcases cases_position i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [merge_old]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((inC j).mpr ((inC (oldPos j)).mp hi)))
    · rw [merge_new]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((inC j).mpr ((inC (newPos j)).mp hi)))
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨oldPos j,(inC _).mpr ((inC j).mp hj),merge_old a f j⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨newPos j,(inC _).mpr ((inC j).mp hj),merge_new a f j⟩

/-- Candidate whole assignments with a specified alphabet at each named position. -/
def fullPool (alphabet : ↥(domain R r) → Finset V) :=
  (Fintype.piFinset alphabet).filter Function.Injective

omit [Fintype V] in
/-- Reinterpreting a rooted count as a fiber of full physical assignments neither
forgets the chosen root ordering nor introduces a factorial. Arbitrary position
alphabets cover ordinary and part-preserving placements; H can be the current reserve. -/
theorem ordered_root_count (R : Finset (Fin q)) (r : ℕ) (a : ↥(fixed R) ↪ V)
    (labels : ↥(domain R r) → V) (alphabet : ↥(domain R r) → Finset V)
    (matchRoot : ∀ i, labels (oldPos i) = a i) (allowed : ∀ i, a i ∈ alphabet (oldPos i))
    (H : Finset (Finset V)) :
    let base := coordinates (domain R r) (fixed R)
    (initialWords (fullPool alphabet) (testsShape R r) base labels H).card =
      count (rootedPool R r a (fun i => alphabet (newPos i))) (rootedFaces R r a) H := by
  classical
  intro base
  let pool := rootedPool R r a (fun i => alphabet (newPos i))
  let orig := initialWords (fullPool alphabet) (testsShape R r) base labels H
  have faces (f : ↥(free R r) → V) :
      requirements (testsShape R r) (mergeRoot a f) = rootedFaces R r a f := by
    simp only [requirements, testsShape, Finset.image_image,rootedFaces]
    exact Finset.image_congr (fun T _ => merge_face a f T)
  have baseMem (i : ↥(domain R r)) : i ∈ base ↔ i.val ∈ fixed R := by simp [base,coordinates]
  have off (i : ↥(free R r)) : i.val ∉ fixed R := Finset.disjoint_left.mp (free_disjoint_fixed R r) i.prop
  have mergeInj {f : ↥(free R r) → V} (hf : f ∈ pool) : Function.Injective (mergeRoot a f) := by
    obtain ⟨_,inj,offRoot⟩ := Finset.mem_filter.mp hf
    intro x y eq
    rcases cases_position x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases_position y with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp only [merge_old] at eq
      rw [a.injective eq]
    · simp only [merge_old,merge_new] at eq
      exact (offRoot j (eq ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
    · simp only [merge_old,merge_new] at eq
      exact (offRoot i (eq.symm ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim
    · simp only [merge_new] at eq
      rw [inj eq]
  let proj (w : ↥(domain R r) → V) (i : ↥(free R r)) := w (newPos i)
  have reconstruct (w : ↥(domain R r) → V) (hw : w ∈ orig) : mergeRoot a (proj w) = w := by
    funext i
    rcases cases_position i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [merge_old, ← matchRoot j]
      exact ((Finset.mem_filter.mp hw).2 _ ((baseMem _).mpr j.prop)).symm
    · exact merge_new a (proj w) j
  apply Finset.card_bij' (fun w _ => proj w) (fun f _ => mergeRoot a f)
  · intro w hw
    obtain ⟨inA,inH⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
    obtain ⟨alphabetOK,inj⟩ := Finset.mem_filter.mp inA
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_,?_⟩,?_⟩
    · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp alphabetOK (newPos i)
    · intro i j h
      exact Subtype.ext (congrArg (fun i : ↥(domain R r) => i.val) (inj h))
    · intro i h
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h
      have atOld : w (oldPos j) = a j :=
        ((Finset.mem_filter.mp hw).2 _ ((baseMem _).mpr j.prop)).trans (matchRoot j)
      exact off i ((congrArg Subtype.val (inj (atOld.trans eq))) ▸ j.prop)
    · rw [← faces, reconstruct w hw]
      exact inH
  · intro f hf
    obtain ⟨inPool,inH⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,mergeInj inPool⟩,?_⟩,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      rcases cases_position i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [merge_old]
        exact allowed j
      · rw [merge_new]
        exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp inPool).1 j
    · rw [faces]
      exact inH
    · intro i hi
      let j : ↥(fixed R) := ⟨i.val,(baseMem i).mp hi⟩
      exact (merge_old a f j).trans (matchRoot j).symm
  · exact fun w hw => reconstruct w hw
  · exact fun f _ => funext (merge_new a f)


/-- Physical fixed-type history bound on a single Lemma 9 success outcome. The
ordered rooted counts in the damage test use the same pool and pattern as
the reserve estimate. The number of roots through each tested ridge here is
the number with this type; different r-types can be counted separately. -/
theorem fixed_type_damage (R : Finset (Fin q)) (k : ℕ) (hroot : R.card = k+1)
    (alphabet : (S : Finset (Fin q)) → ↥(domain S (k+1)) → Finset V)
    (a : Finset V → ↥(fixed R) ↪ V) (H defects : Finset (Finset V))
    (ridges : List (Finset V)) (badAt : Fin ridges.length → Finset (Finset V))
    (records retired : ℕ → Finset (Finset V)) (n N : ℕ) {p κ η ambient χ ζ ε : ℝ}
    (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hζ : 0 ≤ ζ)
    (hV : (Fintype.card V:ℝ) ≤ ambient*n)
    (good : ¬ patternCountFailure q (k+1) n N
      (fun S i => alphabet S (newPos i)) (fun S b => ∀ j, b j ∈ alphabet S (oldPos j))
      (fun S => fullPool (alphabet S)) p ε H)
    (persist : Monotone records) (lower : ∀ B ∈ records ridges.length, B.card ≤ k)
    (rank : ∀ B ∈ ridges, B.card = k) (live : ∀ i, Cascade.Survives (records i.val) (ridges.get i))
    (throughRidge : ∀ i, ∀ e ∈ badAt i, ridges.get i ⊆ e ∧ Finset.univ.map (a e) = e ∧
      ∀ j, a e j ∈ alphabet R (oldPos j))
    (many : ∀ i, η*n ≤ ((badAt i).card:ℝ))
    (retireDegree : ∀ i : Fin ridges.length, ∀ B, B.card = k → Cascade.Survives (records i.val) B →
      (((retired i.val).filter (B ⊆ ·)).card:ℝ) ≤ χ*n)
    (defectDegree : ∀ i : Fin ridges.length, ∀ B, B.card = k → Cascade.Survives (records i.val) B →
      ((defects.filter (B ⊆ ·)).card:ℝ) ≤ ζ*n)
    (finalLoad : ∀ B : Finset V, (((records ridges.length).filter (fun C => C.card=B.card+1 ∧ B ⊆ C)).card:ℝ) ≤ 2*κ*n) :
    let u := (q-(k+1))*q.choose (k+1)
    let l := q.choose (k+1)*(q.choose (k+1)-1)
    let m := k+1+u
    let b := (historyPositions ↥(domain R (k+1)) k).card
    ε ≤ p^l/6 →
    l*(Fintype.card V:ℝ)^(u-1)*(χ*n+ζ*n) ≤ p^l*(n:ℝ)^u/12 →
    (∀ i, ∀ e ∈ badAt i, (count (rootedPool R (k+1) (a e) (fun j => alphabet R (newPos j)))
      (rootedFaces R (k+1) (a e)) (survivingReserve H (records i.val) (retired i.val) defects):ℝ) ≤ p^l*(n:ℝ)^u/2) →
    (η/4-2*κ*b*(k:ℝ)^k*ambient^u)*p^l*(n:ℝ)^(u+1)*ridges.toFinset.card ≤ b*(N:ℝ)^((m:ℝ)-1/4) := by
  classical
  intro u l m b eps small damaged
  let r := k+1
  let pat := testsShape R r
  let base := coordinates (domain R r) (fixed R)
  have hfix : (fixed R).Nonempty := Finset.card_pos.mp (by rw [card_fixed,hroot]; omega)
  let j₀ : ↥(fixed R) := ⟨hfix.choose,hfix.choose_spec⟩
  let labels (e : Finset V) (i : ↥(domain R r)) :=
    if hi : i.val ∈ fixed R then a e ⟨i.val,hi⟩ else a e j₀
  have lab (e : Finset V) (i : ↥(fixed R)) : labels e (oldPos i) = a e i := by simp [labels,oldPos,i.prop]
  have cardP : Fintype.card ↥(domain R r) = k+u+1 := by
    rw [Fintype.card_coe,domain,← positions_eq R hroot,card_positions R hroot]
    dsimp [u,r]
    omega
  have imageBase (e : Finset V) : base.image (labels e) = Finset.univ.map (a e) := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have hj : i.val ∈ fixed R := (Finset.mem_filter.mp hi).2
      let j : ↥(fixed R) := ⟨i.val,hj⟩
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,(lab e j).symm⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_image.mpr ⟨oldPos j,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,j.prop⟩,lab e j⟩
  have oldEq : base.image Subtype.val = fixed R := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hj).2
    · intro h
      let j : ↥(fixed R) := ⟨i,h⟩
      exact Finset.mem_image.mpr ⟨oldPos j,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,h⟩,rfl⟩
  have baseCard : base.card = k+1 := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, oldEq,card_fixed,hroot]
  have freeCard : (Finset.univ \ base).card = u := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,cardP,baseCard]
    omega
  have size : pat.card = l := testsShape_card R r hroot
  have shape (T : Finset ↥(domain R r)) (ht : T ∈ pat) : T.card = k+1 ∧ ∃ x ∈ T, x ∉ base := by
    refine ⟨(testsShape_rank R r hroot ht).1,?_⟩
    obtain ⟨T',hT',rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x,hx,hf⟩ := required_uses_free R hT'
    let i : ↥(free R r) := ⟨x,hf⟩
    exact ⟨newPos i,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,hx⟩,
      fun hi => Finset.disjoint_left.mp (free_disjoint_fixed R r) hf (Finset.mem_filter.mp hi).2⟩
  have hR : R ∈ ordinary q r := mem_ordinary.mpr hroot
  have discrepancy : ¬ unrootedFailure R r N (fullPool (alphabet R)) p H :=
    fun h => good (.inr ⟨R,hR,h⟩)
  have bound := damage_history (fullPool (alphabet R)) pat base labels H defects ridges badAt records retired hp
    (Nat.cast_nonneg n) hκ hχ hζ hV cardP (fun _ hw => (Finset.mem_filter.mp hw).2) shape
    discrepancy persist lower rank live (fun i e he => ⟨(throughRidge i e he).1,
      (imageBase e).trans (throughRidge i e he).2.1⟩) many
  have exactCount (i : Fin ridges.length) (e : Finset V) (he : e ∈ badAt i) (U : Finset (Finset V)) :=
    ordered_root_count R r (a e) (labels e) (alphabet R) (lab e) (throughRidge i e he).2.2 U
  have initial (i : Fin ridges.length) (e : Finset V) (he : e ∈ badAt i) :
      5/6*(p^pat.card*(n:ℝ)^u) ≤ ((initialWords (fullPool (alphabet R)) pat base (labels e) H).card:ℝ) := by
    rw [size,exactCount i e he H]
    have noFail : ¬ rootedFailure R r (a e) (fun j => alphabet R (newPos j)) p ε n H :=
      fun h => good (.inl ⟨R,hR,a e,(throughRidge i e he).2.2,h⟩)
    change ¬ ε*(n:ℝ)^u ≤ |(count _ _ H:ℝ)-p^l*(n:ℝ)^u| at noFail
    have lb := (abs_lt.mp (lt_of_not_ge noFail)).1
    linarith only [lb,mul_le_mul_of_nonneg_right eps (pow_nonneg (Nat.cast_nonneg n) u)]
  simpa only [size] using bound initial
    (fun i e he => by rw [size,exactCount i e he]; exact damaged i e he) retireDegree defectDegree
    (by rwa [size,freeCard]) finalLoad

end DesignThresholds.ReservePattern
