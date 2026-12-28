module

public import DesignThresholds.BulkEndpoints
public import DesignThresholds.BulkRepair

@[expose] public section

/-! Summing over physical radius-two path prescriptions with repetitions.
A block already demanded by the prefix costs no extra presence probability. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Product
variable {E F : Type*} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {Ω : E → Type*} [∀ i, Fintype (Ω i)] (L : Law Ω)

theorem prob_le_of_imp (A B : (∀ i, Ω i) → Prop) (h : ∀ x, A x → B x) : prob L A ≤ prob L B := by
  simpa using prob_cover L {()} A (fun _ => B) (fun x hx => ⟨(),by simp,h x hx⟩)

theorem prob_le_add (A B T : (∀ i, Ω i) → Prop) (h : ∀ x, T x → A x ∨ B x) :
    prob L T ≤ prob L A + prob L B := by
  have z := prob_cover L (Finset.univ : Finset Bool) T (fun b => if b then A else B)
    (fun x hx => (h x hx).elim (fun a => ⟨true,by simp,by simpa using a⟩)
      (fun b => ⟨false,by simp,by simpa using b⟩))
  simpa [add_comm] using z

/-- The single physical presence probabilities sum to B at each physical face. -/
def star (bd : E → Finset F) (f : F) := Finset.univ.filter (fun i => f ∈ bd i)

def sampled (present : ∀ i, Finset (Ω i)) (x : ∀ i, Ω i) : Finset E :=
  Finset.univ.filter (fun i => x i ∈ present i)

theorem path_step (bd : E → Finset F) (present : ∀ i, Finset (Ω i))
    {d M : ℕ} (width : ∀ i, (bd i).card ≤ d) {B : ℝ}
    (starMean : ∀ f, ∑ i ∈ star bd f, ∑ o ∈ present i, L.p i o ≤ B)
    (J : Finset E) (small : J.card ≤ M) (root : F) (T : F → (∀ i, Ω i) → Prop)
    {K : ℝ} (knon : 0 ≤ K)
    (next : ∀ (P : Finset E) (g : F), P.card ≤ J.card+1 →
      prob L (fun x => cylinder P present x ∧ T g x) ≤ cylinderMass L P present*K) :
    prob L (fun x => cylinder J present x ∧ ∃ g, Near bd (sampled present x) root g ∧ T g x) ≤
      cylinderMass L J present*(1+d*((M:ℝ)+B))*K := by
  classical
  let ρ (i) := ∑ o ∈ present i, L.p i o
  let Q := cylinderMass L J present
  have ρnon (i) : 0 ≤ ρ i := Finset.sum_nonneg (fun o _ => L.nonneg i o)
  have qnon : 0 ≤ Q := Finset.prod_nonneg (fun i _ => ρnon i)
  let ext (i : E) (x : ∀ i, Ω i) := cylinder (insert i J) present x ∧ ∃ g ∈ bd i, T g x
  have split := prob_le_add L (fun x => cylinder J present x ∧ T root x)
    (fun x => ∃ i ∈ star bd root, ext i x)
    (fun x => cylinder J present x ∧ ∃ g, Near bd (sampled present x) root g ∧ T g x) (by
      rintro x ⟨hc,g,close,hg⟩
      rcases close with h | ⟨i,hi,hr,hf⟩
      · exact Or.inl ⟨hc,h ▸ hg⟩
      · right
        refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,?_,g,hf,hg⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (Finset.mem_filter.mp hi).2
        · exact hc j hj)
  have bound (i : E) : prob L (ext i) ≤ (d:ℝ)*(cylinderMass L (insert i J) present*K) := by
    apply (prob_cover L (bd i) (ext i) (fun g x => cylinder (insert i J) present x ∧ T g x)
      (fun x h => by obtain ⟨hc,g,hg,tt⟩ := h; exact ⟨g,hg,hc,tt⟩)).trans
    apply (Finset.sum_le_sum (fun g _ => next (insert i J) g (Finset.card_insert_le ..))).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast width i)
      (mul_nonneg (Finset.prod_nonneg fun j _ => ρnon j) knon)
  have cover := prob_cover L (star bd root) (fun x => ∃ i ∈ star bd root, ext i x) ext (fun _ h => h)
  have estimate : (∑ i ∈ star bd root, cylinderMass L (insert i J) present) ≤ Q*((M:ℝ)+B) := by
    have point (i : E) : cylinderMass L (insert i J) present ≤ Q*((if i ∈ J then 1 else 0)+ρ i) := by
      by_cases h : i ∈ J
      · simp only [Finset.insert_eq_of_mem h,ite_eq_left h]
        change Q ≤ Q*(1+ρ i)
        linarith only [mul_nonneg qnon (ρnon i)]
      · simp only [cylinderMass,Finset.prod_insert h,ite_eq_right h,zero_add,Q,ρ,mul_comm]
        exact le_rfl
    apply (Finset.sum_le_sum (fun i _ => point i)).trans
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ qnon
    apply add_le_add _ (starMean root)
    simp only [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card (show {i ∈ star bd root | i ∈ J} ⊆ J from
      fun i hi => (Finset.mem_filter.mp hi).2)).trans small
  apply split.trans
  apply (add_le_add (next J root (by omega)) (cover.trans (Finset.sum_le_sum (fun i _ => bound i)))).trans
  rw [← Finset.mul_sum,← Finset.sum_mul]
  change Q*K + _ ≤ _
  calc Q*K + (d:ℝ)*((∑ i ∈ star bd root, cylinderMass L (insert i J) present)*K) ≤
      Q*K + d*(Q*((M:ℝ)+B)*K) := by gcongr
       _ = _ := by dsimp [Q]; ring


/-- A partial certificate with the remaining endpoints still to be chosen. -/
private def BallRecord (bd : E → Finset F) (present : ∀ i, Finset (Ω i))
    (bad : (∀ i, Ω i) → F → Prop) (root : F) (ends : Finset F) (n : ℕ) (x : ∀ i, Ω i) : Prop :=
  (∀ f ∈ ends, bad x f) ∧ ∃ R : Finset F, R.card = n ∧ Disjoint R ends ∧
    ∀ f ∈ R, NearTwo bd (sampled present x) root f ∧ bad x f

/-- A cylinder estimate for k specified bad endpoints implies a per-root ball
bound. B controls the physical presence mass incident with a face. -/
theorem ball_of_cylinders (bd : E → Finset F) (present : ∀ i, Finset (Ω i))
    {d k : ℕ} (width : ∀ i, (bd i).card ≤ d) {B : ℝ} (bnon : 0 ≤ B)
    (starMean : ∀ f, ∑ i ∈ star bd f, ∑ o ∈ present i, L.p i o ≤ B)
    (bad : (∀ i, Ω i) → F → Prop) {ε : ℝ} (enon : 0 ≤ ε)
    (endpoint : ∀ (J : Finset E) (ends : Finset F), ends.card = k → J.card ≤ 2*k →
      prob L (fun x => cylinder J present x ∧ ∀ f ∈ ends, bad x f) ≤ cylinderMass L J present*ε)
    (root : F) (faces : Finset F) :
    prob L (fun x => k ≤ (faces.filter (fun f => NearTwo bd (sampled present x) root f ∧ bad x f)).card)
      ≤ (1+d*((2*k:ℕ)+B))^(2*k)*ε := by
  classical
  let C := 1+(d:ℝ)*((2*k:ℕ)+B)
  have cnon : 0 ≤ C := by dsimp [C]; positivity
  have aux (n : ℕ) (ends : Finset F) (J : Finset E)
      (size : ends.card+n=k) (few : J.card ≤ 2*ends.card) :
      prob L (fun x => cylinder J present x ∧ BallRecord bd present bad root ends n x) ≤
        cylinderMass L J present*(C^(2*n)*ε) := by
    induction n generalizing ends J with
    | zero =>
      simp only [Nat.add_zero] at size
      simp only [Nat.mul_zero,pow_zero,one_mul]
      exact (prob_le_of_imp L _ _ (fun _ h => ⟨h.1,h.2.1⟩)).trans
        (endpoint J ends size (by omega))
    | succ n prev =>
      let T (f : F) (x : ∀ i, Ω i) := f ∉ ends ∧ BallRecord bd present bad root (insert f ends) n x
      have expand (x) (h : cylinder J present x ∧ BallRecord bd present bad root ends (n+1) x) :
          cylinder J present x ∧ ∃ g, Near bd (sampled present x) root g ∧ ∃ f,
            Near bd (sampled present x) g f ∧ T f x := by
        obtain ⟨hc,he,R,hr,disj,hR⟩ := h
        obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have fresh := Finset.disjoint_left.mp disj hf
        obtain ⟨⟨g,hg,hgf⟩,hfBad⟩ := hR f hf
        refine ⟨hc,g,hg,f,hgf,fresh,?_,R.erase f,?_,?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | h
          · exact hfBad
          · exact he j h
        · rw [Finset.card_erase_of_mem hf,hr]; omega
        · apply Finset.disjoint_left.mpr
          intro j hj he
          obtain ⟨jne,hjr⟩ := Finset.mem_erase.mp hj
          rcases Finset.mem_insert.mp he with h | h
          · exact jne h
          · exact Finset.disjoint_left.mp disj hjr h
        · exact fun j hj => hR j (Finset.mem_of_mem_erase hj)
      apply (prob_le_of_imp L _ _ expand).trans
      have tail (P : Finset E) (f : F) (hp : P.card ≤ J.card+2) :
          prob L (fun x => cylinder P present x ∧ T f x) ≤ cylinderMass L P present*(C^(2*n)*ε) := by
        by_cases fresh : f ∉ ends
        · apply (prob_le_of_imp L _ (fun x => cylinder P present x ∧ BallRecord bd present bad root (insert f ends) n x) (fun _ h => ⟨h.1,h.2.2⟩)).trans
          apply prev
          · rw [Finset.card_insert_of_notMem fresh]; omega
          · rw [Finset.card_insert_of_notMem fresh]; omega
        · have no (x) : ¬(cylinder P present x ∧ T f x) := fun h => fresh h.2.1
          simp only [prob,ite_eq_right (no _),Finset.sum_const_zero]
          exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o)
            (mul_nonneg (pow_nonneg cnon _) enon)
      have step (P : Finset E) (g : F) (hp : P.card ≤ J.card+1) :
          prob L (fun x => cylinder P present x ∧ ∃ f, Near bd (sampled present x) g f ∧ T f x) ≤
            cylinderMass L P present*(C*(C^(2*n)*ε)) := by
        have z := path_step L bd present width starMean P (show P.card ≤ 2*k by omega) g T
          (mul_nonneg (pow_nonneg cnon _) enon) (fun S f hs => tail S f (by omega))
        simpa only [C,mul_assoc] using z
      have z := path_step L bd present width starMean J (show J.card ≤ 2*k by omega) root
        (fun g x => ∃ f, Near bd (sampled present x) g f ∧ T f x) (mul_nonneg cnon
          (mul_nonneg (pow_nonneg cnon _) enon)) step
      apply z.trans_eq
      change _*C*(C*(C^(2*n)*ε)) = _
      rw [show 2*(n+1)=2*n+2 by omega,pow_add]; ring
  have init (x) (large : k ≤ (faces.filter (fun f => NearTwo bd (sampled present x) root f ∧ bad x f)).card) :
      cylinder (∅ : Finset E) present x ∧ BallRecord bd present bad root ∅ k x := by
    obtain ⟨R,sub,hR⟩ := Finset.exists_subset_card_eq large
    exact ⟨by simp [cylinder],by simp,R,hR,by simp,fun f hf => (Finset.mem_filter.mp (sub hf)).2⟩
  apply (prob_le_of_imp L _ _ init).trans
  simpa [cylinderMass,C] using aux k ∅ ∅ (by simp) (by simp)


/-- Uniform finite bound on the failure of the radius-two scarcity event.
Every bad face supplies one labelled copy with one of three centered
deviations. The choices can depend on all sampled blocks. -/
theorem exceptional_balls {C : Type*} [DecidableEq C] (bd : E → Finset F)
    (present : ∀ i, Finset (Ω i)) {d k lam : ℕ} (hd : 0 < d)
    (width : ∀ i, (bd i).card ≤ d) {B : ℝ} (bnon : 0 ≤ B)
    (starMean : ∀ f, ∑ i ∈ star bd f, ∑ o ∈ present i, L.p i o ≤ B)
    (copies : F → Finset C) (face : C → F) (projects : ∀ f c, c ∈ copies f → face c = f)
    (cap : ∀ f, (copies f).card ≤ lam) (edge : Fin 3 → ∀ i, Ω i → Finset C)
    (edgeWidth : ∀ a i o, (edge a i o).card ≤ d) (sgn : Fin 3 → ℝ)
    (sign : ∀ a, sgn a = 1 ∨ sgn a = -1) {u : ℝ} (hu : 1 ≤ u) (big : 96*d ≤ u^3)
    (means : ∀ f c, c ∈ copies f → ∀ a, degreeMean L (edge a) c ≤ 2*u^4)
    (bad : (∀ i, Ω i) → F → Prop)
    (witness : ∀ x f, bad x f → Exceptional L copies edge sgn u x f)
    (roots faces : Finset F) :
    prob L (fun x => ∃ e ∈ roots, k ≤ (faces.filter (fun f =>
        NearTwo bd (sampled present x) e f ∧ bad x f)).card) ≤
      roots.card*((1+d*((2*k:ℕ)+B))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) := by
  classical
  let ε := ((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d))
  have endpoint (J : Finset E) (ends : Finset F) (h : ends.card=k) (few : J.card ≤ 2*k) :
      prob L (fun x => cylinder J present x ∧ ∀ f ∈ ends, bad x f) ≤ cylinderMass L J present*ε := by
    have tail := endpoints_cylinder L J present ends copies face (fun f _ => projects f) (fun f _ => cap f)
      edge hd edgeWidth (by omega) sgn sign hu big (fun f _ => means f)
    rw [h] at tail
    apply (prob_le_of_imp L _ _ (fun x hx => And.intro hx.1 (fun f hf => witness x f (hx.2 f hf)))).trans
    exact tail.trans_eq (by dsimp [ε]; ring)
  apply (prob_cover L roots _ (fun e x => k ≤ (faces.filter (fun f =>
    NearTwo bd (sampled present x) e f ∧ bad x f)).card) (fun _ h => h)).trans
  apply (Finset.sum_le_sum (fun e (_ : e ∈ roots) => ball_of_cylinders L bd present width bnon
    starMean bad (by dsimp [ε]; positivity) endpoint e faces)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,ε]

end DesignThresholds.Bulk.Product
