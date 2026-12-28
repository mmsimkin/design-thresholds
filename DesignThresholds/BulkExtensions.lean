module

public import DesignThresholds.InitialHoles

@[expose] public section

/-! Rooted ordinary extensions through a complex with local holes. Counting
physical chains divides by exactly s!, preserving the leading coefficient of
the logarithmic main degree. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Extension
open Cascade
variable {V : Type*} [Fintype V] [DecidableEq V]

def layer (records : Finset (Finset V)) (e : Finset V) (j : ℕ) := Finset.univ.filter
  (fun S => e ⊆ S ∧ S.card=e.card+j ∧ Survives records S)

private def fresh (records : Finset (Finset V)) (S : Finset V) :=
  (Finset.univ \ S).filter (fun v => Survives records (insert v S))

/-- Double counting an extension exposes precisely j+1 possible new
vertices of the extended block. -/
private theorem count_step (records : Finset (Finset V)) (e : Finset V) (j : ℕ) :
    ∑ S ∈ layer records e j,(fresh records S).card ≤ (layer records e (j+1)).card*(j+1) := by
  classical
  let cur := layer records e j
  let nxt := layer records e (j+1)
  let f (w : Sigma (fun _ : Finset V => V)) : Sigma (fun _ : Finset V => V) := ⟨insert w.2 w.1,w.2⟩
  have map : Set.MapsTo f (cur.sigma (fresh records)) (nxt.sigma (fun S => S \ e)) := by
    rintro ⟨S,v⟩ hx
    obtain ⟨hs,hv⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_,inside,card,_⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht,live⟩ := Finset.mem_filter.mp hv
    have ne := (Finset.mem_sdiff.mp ht).2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.trans (Finset.subset_insert ..),?_,live⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,fun ve => ne (inside ve)⟩⟩
    change (insert v S).card=e.card+(j+1)
    rw [Finset.card_insert_of_notMem ne,card]; omega
  have inj : Set.InjOn f (cur.sigma (fresh records)) := by
    rintro ⟨S,v⟩ hs ⟨T,w⟩ ht eq
    obtain rfl : v=w := congrArg (fun z => z.2) eq
    have se : insert v S=insert v T := congrArg Sigma.fst eq
    have vs := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).1).2
    have vt := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2).1).2
    have same := congrArg (fun A : Finset V => A.erase v) se
    simp only [Finset.erase_insert vs,Finset.erase_insert vt] at same
    rw [same]
  have m := Finset.card_le_card_of_injOn f map inj
  rw [Finset.card_sigma,Finset.card_sigma] at m
  apply m.trans_eq
  have sizes (S) (h : S∈nxt) : (S \ e).card=j+1 := by
    obtain ⟨_,sub,card,_⟩ := Finset.mem_filter.mp h
    rw [Finset.card_sdiff_of_subset sub,card]; omega
  simp only [Finset.sum_congr rfl sizes,Finset.sum_const,smul_eq_mul,nxt]

/-- Every live root gains at least M^s/s! physical extensions when at most
b records extend any lower set by one vertex and M is the remaining uniform
one-step count. -/
theorem layer_bound (records : Finset (Finset V)) (e : Finset V) (s : ℕ)
    (live : Survives records e) {b M : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ M)
    (load : ∀ T,extensionLoad records T ≤ b)
    (step : M ≤ Fintype.card V-(e.card+s:ℕ)-(2:ℝ)^(e.card+s)*b) :
    M^s ≤ s.factorial*(layer records e s).card := by
  classical
  have size (j : ℕ) (hj : j < s) (S : Finset V) (hl : S∈layer records e j) :
      M ≤ (fresh records S).card := by
    obtain ⟨_,_,sc,sLive⟩ := Finset.mem_filter.mp hl
    let free := Finset.univ \ S
    let lost := free.filter (fun v => ∃ R ∈ records,R ⊆ insert v S)
    have few : (lost.card:ℝ) ≤ 2^S.card*b := deleted_extension_bound records S Finset.univ sLive (fun T _ => load T)
    have add : (fresh records S).card+lost.card=free.card := by
      have z := Finset.card_filter_add_card_filter_not (s := free) (fun v => Survives records (insert v S))
      simpa [fresh,lost,free,Survives] using z
    have all : free.card + S.card = Fintype.card V := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show S.card ≤ e.card+s by omega)) hb
    have a : ((fresh records S).card:ℝ)+lost.card=free.card := by exact_mod_cast add
    have t : (free.card:ℝ)+S.card=Fintype.card V := by exact_mod_cast all
    have sc' : (S.card:ℝ) ≤ (e.card+s:ℕ) := by exact_mod_cast (show S.card ≤ e.card+s by omega)
    linarith only [step,few,a,t,p,sc']
  have aux (j : ℕ) (h : j ≤ s) : M^j ≤ j.factorial*(layer records e j).card := by
    induction j with
    | zero =>
      have mem : e ∈ layer records e 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rfl,by simp,live⟩
      simpa using (show (1:ℝ) ≤ (layer records e 0).card by exact_mod_cast (Finset.card_pos.mpr ⟨e,mem⟩))
    | succ j prev =>
      have per := Finset.sum_le_sum (fun S hs => size j (by omega) S hs)
      simp only [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at per
      have total : ((∑ S ∈ layer records e j,(fresh records S).card:ℕ):ℝ) ≤ (layer records e (j+1)).card*((j:ℝ)+1) := by
        exact_mod_cast count_step records e j
      have old := mul_le_mul_of_nonneg_right (prev (by omega)) hm
      have new := mul_le_mul_of_nonneg_left (per.trans total) (Nat.cast_nonneg j.factorial (α := ℝ))
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      linarith only [old,new]
  exact aux s le_rfl


/-- Nonforbidden extensions at which all other faces are good, have the
full original demand, and lie outside the reserve. -/
def strongBlocks {n : ℕ} (q r : ℕ) (e : Finset (Fin n)) (O : Set (Finset (Fin n)))
    (m : Finset (Fin n) → ℕ) (lam : ℕ) (Y Z : Finset (Finset (Fin n))) :=
  (ordinary n q).filter (fun B => e ⊆ B ∧ B ∉ Z ∧ ∀ f ∈ B.powersetCard r,
    f=e ∨ Robust.GoodFace O f ∧ m f=lam ∧ f∉Y)

/-- Sharp leading coefficient for viable extensions of a given good root,
including defects, reserve faces and forbidden blocks. This holds before
sampling and applies also to the positive support of fractional weights. -/
theorem ordinary_strong_blocks {q r lam n : ℕ} (hrq : r ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    {O : Set (Finset (Fin n))} {m : Finset (Fin n) → ℕ} {Y Z : Finset (Finset (Fin n))}
    (data : Robust.Instance (ordinary n) {Finset.univ} q r lam n δ O m Z)
    (yRank : Y ⊆ ordinary n r) (sparseY : ∀ I ∈ ordinary n (r-1), (degree Y I:ℝ) ≤ δ*n)
    {e : Finset (Fin n)} (he : e ∈ ordinary n r) (root : Robust.GoodFace O e)
    {M : ℝ} (hm : 0 ≤ M) (step : M ≤ n-q-(2:ℝ)^q*(3*(δ*n))) :
    M^(q-r)/(q-r).factorial-δ*(n:ℝ)^(q-r) ≤ (strongBlocks q r e O m lam Y Z).card := by
  classical
  let low := initialHoles (ordinary n) O r
  let bad := Robust.defects O (ordinary n r) m lam
  let top := (bad ∪ Y).erase e
  let records := low ∪ top
  have rank := mem_ordinary.mp he
  have topRank (T) (ht : T∈top) : T.card=r := by
    rcases Finset.mem_union.mp (Finset.mem_erase.mp ht).2 with h | h
    · exact mem_ordinary.mp (Finset.mem_filter.mp h).1
    · exact mem_ordinary.mp (yRank h)
  have live : Survives records e := by
    intro T ht sub
    rcases Finset.mem_union.mp ht with l | t
    · have a := (Finset.mem_filter.mp l).2
      exact a.2.2.1 (root T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
        have sz := a.1; rw [eq,rank] at sz; omega⟩))
    · exact (Finset.mem_erase.mp t).1 (Finset.eq_of_subset_of_card_le sub (by rw [rank,topRank _ t]))
  have lo (T : Finset (Fin n)) : extensionLoad low T ≤ δ*n := by
    have b := initial_hole_load data (fun v => ⟨Finset.univ,Finset.mem_singleton_self _,Finset.mem_univ v⟩) hδ T
    simpa [extensionLoad,low] using b
  have hi (T : Finset (Fin n)) : extensionLoad top T ≤ 2*(δ*n) := by
    let inc := top.filter (fun S => S.card=T.card+1 ∧ T⊆S)
    by_cases h : inc.Nonempty
    · obtain ⟨S,hS⟩ := h
      obtain ⟨inTop,sz,_⟩ := Finset.mem_filter.mp hS
      have rz := topRank _ inTop
      have ht : T∈ordinary n (r-1) := mem_ordinary.mpr (by omega)
      have sub : inc ⊆ bad.filter (T⊆·) ∪ Y.filter (T⊆·) := by
        intro y hy
        obtain ⟨hyt,_,sub⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_union.mpr ((Finset.mem_union.mp (Finset.mem_erase.mp hyt).2).imp
          (fun a => Finset.mem_filter.mpr ⟨a,sub⟩) (fun a => Finset.mem_filter.mpr ⟨a,sub⟩))
      have ct := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      have c : (inc.card:ℝ) ≤ degree bad T+degree Y T := by exact_mod_cast ct
      change (inc.card:ℝ) ≤ _
      linarith only [c,data.sparse T ht,sparseY T ht]
    · change (inc.card:ℝ) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; positivity
  have load (T : Finset (Fin n)) : extensionLoad records T ≤ 3*(δ*n) := by
    have b : extensionLoad records T ≤ extensionLoad low T+extensionLoad top T := by
      dsimp [extensionLoad,records]
      rw [Finset.filter_union]
      exact_mod_cast Finset.card_union_le ..
    linarith only [b,lo T,hi T]
  have qeq : e.card+(q-r)=q := by omega
  have raw := layer_bound records e (q-r) live (by positivity : 0 ≤ 3*(δ*n)) hm load
    (by simpa [qeq] using step)
  let clean := strongBlocks q r e O m lam Y Z
  have sub : layer records e (q-r) ⊆ clean ∪ Z.filter (e⊆·) := by
    intro B hB
    obtain ⟨_,eb,sz,good⟩ := Finset.mem_filter.mp hB
    by_cases z : B ∈ Z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨z,eb⟩)
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨mem_ordinary.mpr (sz.trans qeq),eb,z,?_⟩
    intro f hf
    by_cases old : f=e
    · exact Or.inl old
    right
    obtain ⟨fb,fr⟩ := Finset.mem_powersetCard.mp hf
    have fg : Robust.GoodFace O f := by
      intro t sub
      have sz' := (Finset.card_lt_card sub).trans_eq fr
      apply (initial_survives data.downward sz' (fun _ _ => mem_ordinary.mpr rfl)).mp
      exact fun R hR rt => good R (Finset.mem_union_left _ hR) (rt.trans (sub.1.trans fb))
    have no : f ∉ bad ∪ Y := fun h => good f (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨old,h⟩)) fb
    refine ⟨fg,?_,fun y => no (Finset.mem_union_right _ y)⟩
    by_contra neq
    exact no (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_ordinary.mpr fr,fg,neq⟩))
  have ct := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have c : ((layer records e (q-r)).card:ℝ) ≤ clean.card+degree Z e := by exact_mod_cast ct
  change _ ≤ (clean.card:ℝ)
  have up := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (q-r)) : 0 < ((q-r).factorial:ℝ))).mpr
    (by linarith only [raw] : M^(q-r) ≤ (layer records e (q-r)).card*((q-r).factorial:ℝ))
  linarith only [up,c,data.forbidden_degree e he]


/-- The small-hole tolerance and minimum order may be chosen before the
entire instance and its root. The full 1/s! leading coefficient survives. -/
theorem uniform_strong_blocks {q r : ℕ} (hrq : r ≤ q) {ε : ℝ} (heps : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
    ∀ (lam : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ) (Y Z : Finset (Finset (Fin n))),
    Robust.Instance (ordinary n) {Finset.univ} q r lam n δ O m Z →
    Y ⊆ ordinary n r → (∀ I ∈ ordinary n (r-1), (degree Y I:ℝ) ≤ δ*n) →
    ∀ e ∈ ordinary n r, Robust.GoodFace O e →
      (1-ε)*(n:ℝ)^(q-r)/(q-r).factorial ≤ (strongBlocks q r e O m lam Y Z).card := by
  let s := q-r
  let η := min (1/2:ℝ) (ε/(2*((s:ℝ)+1)))
  have ηp : 0 < η := lt_min (by norm_num) (by positivity)
  have ηhalf : η ≤ 1/2 := min_le_left .. 
  have epaid := (le_div_iff₀ (by positivity : 0 < 2*((s:ℝ)+1))).mp (min_le_right (1/2:ℝ) (ε/(2*((s:ℝ)+1))))
  change η*(2*((s:ℝ)+1)) ≤ ε at epaid
  let δ₀ := min (η/(6*(2:ℝ)^q)) (ε/(2*s.factorial))
  have δp : 0 < δ₀ := lt_min (by positivity) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(q:ℝ)/η)
  refine ⟨δ₀,δp,N,?_⟩
  intro n hn δ hδ hs lam O m Y Z data yr sparse e he root
  have qpay := (div_le_iff₀ ηp).mp (hN.trans (Nat.cast_le.mpr hn))
  have p : δ*(6*(2:ℝ)^q) ≤ η := (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_left ..))
  have dp : δ*(2*s.factorial) ≤ ε := (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right ..))
  have step : (1-η)*n ≤ n-q-(2:ℝ)^q*(3*(δ*n)) := by
    nlinarith only [qpay,mul_le_mul_of_nonneg_right p (Nat.cast_nonneg n (α := ℝ))]
  have lower := ordinary_strong_blocks hrq hδ data yr sparse he root
    (mul_nonneg (by linarith only [ηhalf] : 0 ≤ 1-η) (Nat.cast_nonneg n)) step
  apply le_trans _ lower
  rw [mul_pow]
  change (1-ε)*(n:ℝ)^s/s.factorial ≤ (1-η)^s*(n:ℝ)^s/s.factorial-δ*(n:ℝ)^s
  have b := one_add_mul_le_pow (a := -η) (by linarith only [ηhalf] : -2 ≤ -η) s
  have factor : 1-ε ≤ (1-η)^s-δ*s.factorial := by
    rw [← sub_eq_add_neg] at b
    linarith only [b,dp,epaid,ηp]
  have paid := mul_le_mul_of_nonneg_right factor (pow_nonneg (Nat.cast_nonneg n (α := ℝ)) s)
  field_simp
  linarith only [paid]

end DesignThresholds.Bulk.Extension
