module

public import DesignThresholds.BalancedReserve
public import DesignThresholds.NamedThinning

@[expose] public section

/-! The final subreserve tested against the named extension pattern of §7. -/
noncomputable section
namespace DesignThresholds.ReservePattern
open ReserveThinning

private theorem lower_of_close {V : Type*} [DecidableEq V] {r s n : ℕ} {pStar : ℝ}
    {H X Y : Finset (Finset V)} {e : Finset V} (close : Close H X Y r n s pStar e)
    (mean : pStar/(2*(s.factorial:ℝ)^((r+s).choose r))*(n:ℝ)^s ≤
      VariableBernoulli.expect X (inclusion H X r n s) (fun Z => ((central H Z r e).card:ℝ))) :
    2*extensionConstant r s pStar*(n:ℝ)^s ≤ (central H Y r e).card := by
  have factor : pStar/(2*(s.factorial:ℝ)^((r+s).choose r)) =
      4*extensionConstant r s pStar := by unfold extensionConstant; ring
  rw [factor] at mean
  linarith only [(abs_lt.mp close).1,mean]

/-- One subreserve works for all ordered roots whose named pattern has at
least pStar n^(sd)/2 surviving assignments. The root ordering may be chosen
separately for each physical face. -/
theorem ordinary_named_reserve (r s : ℕ) (hs : 0 < s) {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ X ⊆ ordinary n r, ∃ Y ⊆ X,
    ∀ (R : Finset (Fin (r+s))) (_ : R.card = r) (a : ↥(fixed R) ↪ Fin n),
    pStar/2*(n:ℝ)^(s*((r+s).choose r)) ≤
      Pattern.count (rootedPool R r a (ordinaryAlphabet R r n)) (rootedFaces R r a) X →
      2*extensionConstant r s pStar*(n:ℝ)^s ≤ (central (ordinary n (r+s)) Y r (Finset.univ.map a)).card := by
  obtain ⟨N,bound⟩ := ordinary_concentrated_reserve r s hs hp
  refine ⟨max 1 N,?_⟩
  intro n hn X sub
  obtain ⟨Y,hY,good⟩ := bound n (by omega) _ X Finset.Subset.rfl sub
  refine ⟨Y,hY,?_⟩
  intro R hR a count
  have root : Finset.univ.map a ∈ ordinary n r := mem_ordinary.mpr (by simp [card_fixed,hR])
  apply lower_of_close (good _ root)
  simpa only [Nat.add_sub_cancel_left] using expected_named_ordinary hR (by omega : 0 < n) a X
    (pStar := pStar) (by simpa only [Nat.add_sub_cancel_left] using count)

private theorem partite_root {q n r : ℕ} {R : Finset (Fin q)} (hR : R.card = r)
    (a : ↥(fixed R) ↪ Fin q × Fin n) (part : ∀ j, (a j).1 = j.val.1) :
    Finset.univ.map a ∈ partite q n r := by
  apply mem_partite.mpr
  refine ⟨by simp [card_fixed,hR],?_⟩
  have eq : (Finset.univ.map a).image Prod.fst = (fixed R).image Prod.fst := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_image.mpr ⟨j.val,j.prop,(part j).symm⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨a ⟨j,hj⟩,Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,part _⟩
  rw [eq, fixed, face_parts,hR]

/-- Part-respecting named roots and the projections of the same Y, simultaneously
over all incident types and assignments of the common ridge. -/
theorem partite_named_reserve (r s : ℕ) (hr : 0 < r) (hs : 0 < s) {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ X ⊆ partite (r+s) n r, ∃ Y ⊆ X,
    (∀ (R : Finset (Fin (r+s))) (_ : R.card = r) (a : ↥(fixed R) ↪ Fin (r+s) × Fin n),
      (∀ j, (a j).1 = j.val.1) → pStar/2*(n:ℝ)^(s*((r+s).choose r)) ≤
        Pattern.count (rootedPool R r a (partiteAlphabet R r n)) (rootedFaces R r a) X →
        2*extensionConstant r s pStar*(n:ℝ)^s ≤ (central (partite (r+s) n (r+s)) Y r (Finset.univ.map a)).card) ∧
    ∀ I ∈ partite (r+s) n (r-1), ∀ S ∈ ordinary (r+s) r, ∀ T ∈ ordinary (r+s) r,
      I.image Prod.fst ⊆ S → I.image Prod.fst ⊆ T →
        |faceProjection S I Y-faceProjection T I Y| ≤ (2*(r+2:ℝ))*Real.sqrt (n*Real.log n) := by
  obtain ⟨N,bound⟩ := partite_concentrated_reserve r s hr hs hp
  refine ⟨max 1 N,?_⟩
  intro n hn X sub
  obtain ⟨Y,hY,good,balance⟩ := bound n (by omega) _ X Finset.Subset.rfl sub
  refine ⟨Y,hY,?_,balance⟩
  intro R hR a part count
  apply lower_of_close (good _ (partite_root hR a part))
  simpa only [Nat.add_sub_cancel_left] using expected_named_partite hR (by omega : 0 < n) a part X
    (pStar := pStar) (by simpa only [Nat.add_sub_cancel_left] using count)

end DesignThresholds.ReservePattern
