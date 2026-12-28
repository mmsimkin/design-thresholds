module

public import DesignThresholds.ThinningSimultaneous

@[expose] public section

/-! Final balanced subreserve in §7, from undamaged depth-two counts. -/
noncomputable section
namespace DesignThresholds.ReserveThinning
variable {V : Type*} [DecidableEq V]

/-- Coefficient β for the reserve prior to forbidding any further blocks. -/
def extensionConstant (r s : ℕ) (pStar : ℝ) :=
  pStar/(8*(s.factorial:ℝ)^((r+s).choose r))

/-- The same sampled Y works for every root and for any further restrictions
on its ordered placements that still satisfy the undamaged lower count. -/
def Extends (H X Y : Finset (Finset V)) (r n s : ℕ) (pStar : ℝ) (e : Finset V) : Prop :=
  ∀ allowed : OrderedTree H X r s e → Prop,
    pStar/2*(n:ℝ)^(s*((r+s).choose r)) ≤ (assignments H X r s e allowed).card →
    2*extensionConstant r s pStar*(n:ℝ)^s ≤ (central H Y r e).card

/-- The sampled central count at e differs from its actual thinning mean
by less than 2β n^s. -/
def Close (H X Y : Finset (Finset V)) (r n s : ℕ) (pStar : ℝ) (e : Finset V) : Prop :=
  |((central H Y r e).card:ℝ) - VariableBernoulli.expect X (inclusion H X r n s)
    (fun Z => ((central H Z r e).card:ℝ))| < (2*extensionConstant r s pStar)*(n:ℝ)^s

private theorem extends_of_close {H X Y : Finset (Finset V)} {r n s : ℕ} {pStar : ℝ}
    {e : Finset V} (size : ∀ b ∈ H, b.card = r+s) (hn : 0 < n)
    (close : |((central H Y r e).card:ℝ) -
      VariableBernoulli.expect X (inclusion H X r n s) (fun Z => ((central H Z r e).card:ℝ))| <
        (2*extensionConstant r s pStar)*(n:ℝ)^s) : Extends H X Y r n s pStar e := by
  intro allowed undamaged
  have mean := expected_of_undamaged H X r n s e size hn allowed undamaged
  have factor : pStar/(2*(s.factorial:ℝ)^((r+s).choose r)) =
      4*extensionConstant r s pStar := by
    unfold extensionConstant
    ring
  rw [factor] at mean
  linarith only [(abs_lt.mp close).1,mean]

/-- Ordinary case of the final subreserve, for all sufficiently large orders
uniformly in the host, the surviving reserve and the roots. -/
theorem ordinary_concentrated_reserve (r s : ℕ) (hs : 0 < s) {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (H X : Finset (Finset (Fin n))),
    H ⊆ ordinary n (r+s) → X ⊆ ordinary n r → ∃ Y ⊆ X,
      ∀ e ∈ ordinary n r, Close H X Y r n s pStar e := by
  classical
  let d := (r+s).choose r
  let ε := 2*extensionConstant r s pStar
  have hε : 0 < ε := by dsimp [ε,extensionConstant]; positivity
  have hd : 0 < d := Nat.choose_pos (by omega)
  obtain ⟨N,bound⟩ := simultaneous_statistics r 1 d s hd hs hε
  refine ⟨max N 1,?_⟩
  intro n hn H X host faces
  let w := inclusion H X r n s
  let stat (e : Finset (Fin n)) (Y : Finset (Finset (Fin n))) := ((central H Y r e).card:ℝ)
  have rates (f) (hf : f ∈ X) := ordinary_weights (X := X) host (mem_ordinary.mp (faces hf))
  have peak (e) (he : e ∈ ordinary n r) := ordinary_load_bounds (q := r+s) (by omega) host faces he
  obtain ⟨Y,sub,good,_⟩ := bound n (by omega) X w (ordinary n r) ∅ stat (load H X r)
    (fun f hf => (rates f hf).1) (fun f hf => (rates f hf).2)
    (by simpa [card_ordinary] using Nat.choose_le_pow n r) (by simp)
    (fun i _ _ hf _ sub => central_oscillation H X r i hf sub)
    (fun i hi f hf => by simpa using (peak i hi).1 f hf) (fun i hi => by
      have ht := (peak i hi).2
      simp only [Nat.add_sub_cancel_left] at ht
      exact ht.trans (by dsimp [d]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)))
    (by simp)
  exact ⟨Y,sub,good⟩

theorem ordinary_balanced_reserve (r s : ℕ) (hs : 0 < s) {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (H X : Finset (Finset (Fin n))),
    H ⊆ ordinary n (r+s) → X ⊆ ordinary n r → ∃ Y ⊆ X,
      ∀ e ∈ ordinary n r, Extends H X Y r n s pStar e := by
  obtain ⟨N,bound⟩ := ordinary_concentrated_reserve r s hs hp
  refine ⟨max 1 N,?_⟩
  intro n hn H X host faces
  obtain ⟨Y,sub,good⟩ := bound n (by omega) H X host faces
  exact ⟨Y,sub,fun e he => extends_of_close (fun b hb => mem_ordinary.mp (host hb)) (by omega) (good e he)⟩

/-- Excluding up to β n^s further central blocks leaves β n^s
extensions at the root. All exclusions may be charged together. -/
theorem extensions_after_prohibitions {H X Y F : Finset (Finset V)} {r n s : ℕ} {e : Finset V}
    {pStar : ℝ} (good : Extends H X Y r n s pStar e) (allowed : OrderedTree H X r s e → Prop)
    (undamaged : pStar/2*(n:ℝ)^(s*((r+s).choose r)) ≤ (assignments H X r s e allowed).card)
    (cost : ((central H Y r e ∩ F).card:ℝ) ≤ extensionConstant r s pStar*(n:ℝ)^s) :
    extensionConstant r s pStar*(n:ℝ)^s ≤ ((central H Y r e \ F).card:ℝ) := by
  have partition := Finset.card_sdiff_add_card_inter (central H Y r e) F
  have eq := congrArg (fun a : ℕ => (a:ℝ)) partition
  push_cast at eq
  linarith only [eq,cost,good allowed undamaged]

/-- One sampled projection of the indicator of Y at a partial assignment I. -/
def faceProjection {q n : ℕ} (S : Finset (Fin q)) (I : Finset (Fin q × Fin n))
    (Y : Finset (Finset (Fin q × Fin n))) : ℝ :=
  intersectionCount (star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I) Y

/-- Partite case. Every pair of incident r-types at every ridge has
discrepancy at most 2(r+2)sqrt(n log n) on the very same subreserve supplying
the central extensions at all undamaged roots. -/
theorem partite_concentrated_reserve (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (H X : Finset (Finset (Fin (r+s) × Fin n))),
    H ⊆ partite (r+s) n (r+s) → X ⊆ partite (r+s) n r → ∃ Y ⊆ X,
      (∀ e ∈ partite (r+s) n r, Close H X Y r n s pStar e) ∧
      ∀ I ∈ partite (r+s) n (r-1), ∀ S ∈ ordinary (r+s) r, ∀ T ∈ ordinary (r+s) r,
      I.image Prod.fst ⊆ S → I.image Prod.fst ⊆ T →
        |faceProjection S I Y-faceProjection T I Y| ≤ (2*(r+2:ℝ))*Real.sqrt (n*Real.log n) := by
  classical
  let q := r+s
  let d := q.choose r
  let A := d+d*q.choose (r-1)
  let ε := 2*extensionConstant r s pStar
  have hε : 0 < ε := by dsimp [ε,extensionConstant]; positivity
  have hd : 0 < d := Nat.choose_pos (by dsimp [q]; omega)
  obtain ⟨N,bound⟩ := simultaneous_statistics r A d s hd hs hε
  refine ⟨max N 1,?_⟩
  intro n hn H X host faces
  have hn1 : 1 ≤ n := by omega
  let w := inclusion H X r n s
  let stat (e : Finset (Fin q × Fin n)) (Y : Finset (Finset (Fin q × Fin n))) := ((central H Y r e).card:ℝ)
  let pairs := ((ordinary q r) ×ˢ (partite q n (r-1))).filter
    (fun z => z.2.image Prod.fst ⊆ z.1)
  let slice (z : Finset (Fin q) × Finset (Fin q × Fin n)) :=
    star ((partite q n z.1.card).filter (fun t => t.image Prod.fst = z.1)) z.2
  let slices := pairs.image slice
  have rcount : (partite q n r).card ≤ A*n^r := by rw [card_partite]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have scount : slices.card ≤ A*n^r := calc
    _ ≤ pairs.card := Finset.card_image_le
    _ ≤ (ordinary q r).card*(partite q n (r-1)).card := by
      rw [← Finset.card_product]
      exact Finset.card_le_card (Finset.filter_subset ..)
    _ = (d*q.choose (r-1))*n^(r-1) := by rw [card_ordinary,card_partite]; dsimp [d]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hn1 (Nat.sub_le ..))
  have sliceSize (j) (hj : j ∈ slices) : (X.filter (fun f => f ∈ j)).card ≤ n := by
    obtain ⟨⟨S,I⟩,hz,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hz,incident⟩ := Finset.mem_filter.mp hz
    obtain ⟨hS,hI⟩ := Finset.mem_product.mp hz
    obtain ⟨hcard,hproj⟩ := mem_partite.mp hI
    change I.card = r-1 at hcard
    have hi := Finset.injOn_of_card_image_eq (hproj.trans hcard.symm)
    have hSc : S.card = r := mem_ordinary.mp hS
    have sb := projection_load_bound X S I incident hi (by omega)
    simpa only [Finset.card_filter,slice] using sb
  have rates (f) (hf : f ∈ X) : 0 ≤ w f ∧ w f ≤ 1 := by
    simpa [w] using partite_weights host (faces hf)
  have peak (e) (he : e ∈ partite q n r) := partite_load_bounds host faces he
  obtain ⟨Y,sub,good,projs⟩ := bound n (by omega) X w (partite q n r) slices stat (load H X r)
    (fun f hf => (rates f hf).1) (fun f hf => (rates f hf).2) rcount scount
    (fun i _ _ hf _ su => central_oscillation H X r i hf su)
    (fun i hi f hf => by simpa [q] using (peak i hi).1 f hf) (fun i hi => by
      have ht := (peak i hi).2
      change _ ≤ _*n^(r+s-r) at ht
      rw [Nat.add_sub_cancel_left] at ht
      exact ht.trans (by rw [mul_comm]; apply Nat.mul_le_mul_left; exact Nat.sub_le ..)) sliceSize
  refine ⟨Y,sub,good,?_⟩
  intro I hI S hS T hT hsI htI
  let μ := (degree (H.filter (fun t => t.powersetCard r ⊆ X)) I : ℝ)/(n:ℝ)^s
  have close (S) (hS : S ∈ ordinary q r) (inc : I.image Prod.fst ⊆ S) :
      |faceProjection S I Y-μ| < (r+2:ℝ)*Real.sqrt (n*Real.log n) := by
    have h := projs (slice (S,I)) (Finset.mem_image.mpr ⟨(S,I), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS,hI⟩,inc⟩,rfl⟩)
    have mean := expected_projection (X := X) host I S (mem_ordinary.mp hS) inc
    simp only [Nat.add_sub_cancel_left] at mean
    change VariableBernoulli.expect X w (intersectionCount (slice (S,I))) = μ at mean
    rw [mean] at h
    exact h
  have tri := abs_sub_le (faceProjection S I Y) μ (faceProjection T I Y)
  rw [abs_sub_comm μ] at tri
  linarith only [tri,close S hS hsI,close T hT htI]

theorem partite_balanced_reserve (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    {pStar : ℝ} (hp : 0 < pStar) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (H X : Finset (Finset (Fin (r+s) × Fin n))),
    H ⊆ partite (r+s) n (r+s) → X ⊆ partite (r+s) n r → ∃ Y ⊆ X,
      (∀ e ∈ partite (r+s) n r, Extends H X Y r n s pStar e) ∧
      ∀ I ∈ partite (r+s) n (r-1), ∀ S ∈ ordinary (r+s) r, ∀ T ∈ ordinary (r+s) r,
      I.image Prod.fst ⊆ S → I.image Prod.fst ⊆ T →
        |faceProjection S I Y-faceProjection T I Y| ≤ (2*(r+2:ℝ))*Real.sqrt (n*Real.log n) := by
  obtain ⟨N,bound⟩ := partite_concentrated_reserve r s hr hs hp
  refine ⟨max 1 N,?_⟩
  intro n hn H X host faces
  obtain ⟨Y,sub,good,balance⟩ := bound n (by omega) H X host faces
  exact ⟨Y,sub,fun e he => extends_of_close (fun b hb => (mem_partite.mp (host hb)).1) (by omega) (good e he),balance⟩

end DesignThresholds.ReserveThinning
