module

public import DesignThresholds.PhysicalDamage
public import DesignThresholds.DamageSlices

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DesignThresholds.ReservePattern
variable {q r n : ℕ}

/-- In the partite model the root ordering is forced by the named parts. On
unrelated faces use one label per named part to make the map total. -/
def partiteRootOrder {n : ℕ} (hn : 0 < n) (R : Finset (Fin q)) (e : Finset (Fin q × Fin n)) :
    ↥(fixed R) ↪ Fin q × Fin n := by
  classical
  have parts : (fixed R).image Prod.fst = R := face_parts R R R
  have inj : Set.InjOn (Prod.fst : Position q → Fin q) (↑(fixed R) : Set (Position q)) :=
    Finset.injOn_of_card_image_eq (by rw [parts,card_fixed])
  let label (j : ↥(fixed R)) :=
    if h : ∃ v ∈ e, v.1 = j.val.1 then h.choose else (j.val.1,⟨0,hn⟩)
  have color (j : ↥(fixed R)) : (label j).1 = j.val.1 := by
    dsimp only [label]
    split
    · next h => exact h.choose_spec.2
    · rfl
  exact ⟨label,fun i j eq => Subtype.ext (inj i.prop j.prop ((color i).symm.trans ((congrArg Prod.fst eq).trans (color j))))⟩

theorem partiteRootOrder_part (hn : 0 < n) (R : Finset (Fin q)) (e : Finset (Fin q × Fin n))
    (j : ↥(fixed R)) : (partiteRootOrder hn R e j).1 = j.val.1 := by
  classical
  unfold partiteRootOrder
  dsimp only [Function.Embedding.coeFn_mk]
  split
  · next h => exact h.choose_spec.2
  · rfl

theorem partiteRootOrder_image (hn : 0 < n) (R : Finset (Fin q)) {e : Finset (Fin q × Fin n)}
    (hr : R.card = r) (he : e ∈ partite q n r) (typeEq : e.image Prod.fst = R) :
    Finset.univ.map (partiteRootOrder hn R e) = e := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    have parts : (fixed R).image Prod.fst = R := face_parts R R R
    have ex : ∃ v ∈ e, v.1 = j.val.1 := Finset.mem_image.mp (by
      rw [typeEq]
      exact Finset.subset_of_eq parts (Finset.mem_image_of_mem Prod.fst j.prop))
    unfold partiteRootOrder
    simp only [Function.Embedding.coeFn_mk,dite_eq_left ex]
    exact ex.choose_spec.1
  · simp [card_fixed,hr,(mem_partite.mp he).1]

private def partAlphabet (R : Finset (Fin q)) (r n : ℕ) (i : ↥(domain R r)) : Finset (Fin q × Fin n) :=
  (Finset.univ : Finset (Fin n)).map ⟨(i.val.1, ·),fun _ _ h => congrArg Prod.snd h⟩

private theorem partAlphabet_mem {R : Finset (Fin q)} (i : ↥(domain R r)) (v : Fin q × Fin n) :
    v ∈ partAlphabet R r n i ↔ v.1 = i.val.1 := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst eq).symm
  · intro h
    exact Finset.mem_map.mpr ⟨v.2, Finset.mem_univ _,Prod.ext h.symm rfl⟩

private theorem full_partite (R : Finset (Fin q)) (r n : ℕ) :
    fullPool (partAlphabet R r n) = partitePool R r n := by
  ext w
  simp [fullPool,partitePool,Fintype.mem_piFinset,partAlphabet_mem,and_comm]

/-- Uniform finite upper bound on the number of positional tests of Lemma 10
for each root type with m named variables. -/
def positionBound (m : ℕ) := (2^m)*(2^m)*m

theorem bound_positions {R : Finset (Fin q)} {k : ℕ} (hR : R.card = k+1) :
    (Damage.historyPositions ↥(domain R (k+1)) k).card ≤ positionBound (k+1+(q-(k+1))*q.choose (k+1)) := by
  have sz : Fintype.card ↥(domain R (k+1)) = k+1+(q-(k+1))*q.choose (k+1) := by
    rw [Fintype.card_coe,domain,← positions_eq R hR,card_positions R hR]
  simpa only [positionBound,Fintype.card_prod,Fintype.card_finset,sz] using
    (Finset.card_le_univ (Damage.historyPositions ↥(domain R (k+1)) k))

open Damage Pattern Cascade

/-- The finite damage charge for arbitrary mixtures of partite root types at
the same triggered ridge. The physical state at every test and the final lists
are those of the original history. -/
theorem partite_damage_charge {k q n : ℕ} (hrq : k+1 ≤ q) (hn : 0 < n)
    (H defects : Finset (Finset (Fin q × Fin n))) (ridges : List (Finset (Fin q × Fin n)))
    (badAt : Fin ridges.length → Finset (Finset (Fin q × Fin n)))
    (records retired : ℕ → Finset (Finset (Fin q × Fin n))) {p κ η χ ζ ε : ℝ}
    (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hζ : 0 ≤ ζ)
    (good : ¬ patternCountFailure q (k+1) n (q*n) (fun R => partiteAlphabet R (k+1) n)
      (fun _ a => ∀ i, (a i).1 = i.val.1) (fun R => partitePool R (k+1) n) p ε H)
    (persist : Monotone records) (lower : ∀ B ∈ records ridges.length, B.card ≤ k)
    (rank : ∀ B ∈ ridges, B.card = k) (live : ∀ i, Survives (records i.val) (ridges.get i))
    (through : ∀ i, ∀ e ∈ badAt i, ridges.get i ⊆ e ∧ e ∈ partite q n (k+1))
    (many : ∀ i, η*n ≤ ((badAt i).card:ℝ))
    (retireDegree : ∀ i : Fin ridges.length, ∀ B, B.card = k → Survives (records i.val) B →
      (((retired i.val).filter (B ⊆ ·)).card:ℝ) ≤ χ*n)
    (defectDegree : ∀ i : Fin ridges.length, ∀ B, B.card = k → Survives (records i.val) B →
      ((defects.filter (B ⊆ ·)).card:ℝ) ≤ ζ*n)
    (finalLoad : ∀ B : Finset (Fin q × Fin n),
      (((records ridges.length).filter (fun C => C.card=B.card+1 ∧ B ⊆ C)).card:ℝ) ≤ 2*κ*n) :
    let r := k+1
    let d := q.choose r
    let u := (q-r)*d
    let l := d*(d-1)
    let m := r+u
    let B := positionBound m
    ε ≤ p^l/6 →
    l*((q:ℝ)*n)^(u-1)*(χ*n+ζ*n) ≤ p^l*(n:ℝ)^u/12 →
    (∀ i, ∀ e ∈ badAt i, let R := e.image Prod.fst; let a := partiteRootOrder hn R e
      (count (rootedPool R r a (partiteAlphabet R r n)) (rootedFaces R r a)
        (survivingReserve H (records i.val) (retired i.val) defects):ℝ) ≤ p^l*(n:ℝ)^u/2) →
    (η/d/4-2*κ*B*(k:ℝ)^k*(q:ℝ)^u)*p^l*(n:ℝ)^(u+1)*ridges.toFinset.card ≤
      d*(B*((q:ℝ)*n)^((m:ℝ)-1/4)) := by
  classical
  intro r d u l m B eps small damage
  let types := ordinary q r
  let kind (e : Finset (Fin q × Fin n)) := e.image Prod.fst
  have dc : types.card = d := card_ordinary q r
  have existsType : types.Nonempty := Finset.card_pos.mp (dc ▸ Nat.choose_pos hrq)
  have valid (j) (e) (he : e ∈ badAt j) : kind e ∈ types := mem_ordinary.mpr (mem_partite.mp (through j e he).2).2
  have good' : ¬ patternCountFailure q r n (q*n)
      (fun S i => partAlphabet S r n (newPos i)) (fun S a => ∀ j, a j ∈ partAlphabet S r n (oldPos j))
      (fun S => fullPool (partAlphabet S r n)) p ε H := by
    simpa only [partAlphabet_mem,full_partite] using! good
  rw [← dc]
  apply all_type_damage_charge ridges badAt kind types existsType valid many
  intro R hR times enough
  let sub := TypeSlice.ridges ridges times
  let idx := TypeSlice.originalTime ridges times
  let C := TypeSlice.clock ridges times
  let bad := TypeSlice.roots ridges times badAt kind R
  have ht : R.card = r := mem_ordinary.mp hR
  have atTime (j : Fin sub.length) : C j.val = (idx j).val := TypeSlice.clock_at ..
  have terminal : C sub.length = ridges.length := TypeSlice.clock_terminal ..
  have atRidge (j : Fin sub.length) : sub.get j = ridges.get (idx j) := TypeSlice.ridge_at ..
  have stateFit : (Fintype.card (Fin q × Fin n):ℝ) ≤ (q:ℝ)*n := by simp
  have h := fixed_type_damage R k ht (fun S => partAlphabet S r n) (partiteRootOrder hn R)
    H defects sub bad (records ∘ C) (retired ∘ C) n (q*n) hp hκ hχ hζ stateFit good'
    (persist.comp C.monotone) (by simpa only [Function.comp_apply,terminal] using lower)
    (fun z hz => by obtain ⟨i,_,rfl⟩ := (TypeSlice.mem_ridges ..).mp hz; exact rank _ (ridges.get_mem i))
    (fun j => by simpa only [Function.comp_apply,atTime,atRidge] using live (idx j))
    (fun j e he => by
      obtain ⟨old,typ⟩ := Finset.mem_filter.mp he
      exact ⟨atRidge j ▸ (through (idx j) e old).1,partiteRootOrder_image hn R ht (through (idx j) e old).2 typ,
        fun v => (partAlphabet_mem _ _).mpr (partiteRootOrder_part ..)⟩)
    enough
    (fun j => by simpa only [Function.comp_apply,atTime] using retireDegree (idx j))
    (fun j => by simpa only [Function.comp_apply,atTime] using defectDegree (idx j))
    (by simpa only [Function.comp_apply,terminal] using finalLoad)
    eps (by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,l] using small)
    (fun j e he => by
      obtain ⟨old,typ⟩ := Finset.mem_filter.mp he
      have result := damage (idx j) e old
      change kind e = R at typ
      subst R
      simpa only [Function.comp_apply,atTime] using! result)
  let b := (historyPositions ↥(domain R r) k).card
  have width : (b:ℝ) ≤ B := by exact_mod_cast bound_positions ht
  have errPos : 0 ≤ ((q:ℝ)*n)^((m:ℝ)-1/4) := Real.rpow_nonneg (by positivity) _
  change (_-2*κ*b*(k:ℝ)^k*(q:ℝ)^u)*p^l*(n:ℝ)^(u+1)*sub.toFinset.card ≤ b*_ at h
  simp only [Nat.cast_mul] at h
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right width errPos))
  gcongr

end DesignThresholds.ReservePattern
