module

public import DesignThresholds.SwitchPlacement
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! Available physical switch placements under the two persistent §6 records. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset
open scoped Classical
variable {q r n : ℕ} {A : Type*} [DecidableEq A] [Zero A] [Fintype A]

/-- Inactive and active occurrences retain separate service identities. -/
def roleBlocks (sw : Pattern q r A) :=
  sw.inactive.disjSum (sw.active.filter fun B => ∀ I,B≠sw.arm I)

abbrev Role (sw : Pattern q r A) := ↥(roleBlocks sw)
def roleBlock {sw : Pattern q r A} (i : Role sw) := i.val.elim id id

theorem role_spec (sw : Pattern q r A) (hr : 0<r) (i : Role sw) :
    roleBlock i∈sw.inactive∪sw.active ∧ ((roleBlock i)∩root q A).card<r := by
  have member : roleBlock i∈sw.inactive ∨ (roleBlock i∈sw.active ∧ ∀ I,roleBlock i≠sw.arm I) := by
    obtain ⟨B,h⟩ := i
    cases B with
    | inl B => exact Or.inl (inl_mem_disjSum.mp h)
    | inr B => exact Or.inr (mem_filter.mp (inr_mem_disjSum.mp h))
  exact ⟨mem_union.mpr (member.imp_right And.left),(sw.role_old_le hr member).trans_lt (by omega)⟩

def available {V : Type*} [DecidableEq V] (sw : Pattern q r A) (g : Fin q ↪ V) (pool : Finset (Fresh q A→V))
    (used : Finset (Finset V)) (support : Role sw → Finset (Finset V)) :=
  pool.filter fun f => (∀ e∈freshFaces q r A,e.image (place g f)∉used) ∧
    ∀ i : Role sw,(roleBlock i).image (place g f)∈support i

/-- Testing loss of support against a single persistent union permits
different supports for opposite states, including coincident block shapes. -/
def lostRoles {V : Type*} [DecidableEq V] (sw : Pattern q r A) (host : Finset (Finset V)) (support : Role sw→Finset (Finset V)) :=
  univ.biUnion fun i => host \ support i

private abbrev Test (sw : Pattern q r A) := ↥(freshFaces q r A) ⊕ Role sw
private def shape (sw : Pattern q r A) : Test sw → Finset (Fin q×A) := Sum.elim Subtype.val roleBlock
private def arity (sw : Pattern q r A) : Test sw → ℕ := Sum.elim (fun _ => r) (fun _ => q)

private theorem test_width {V : Type*} [DecidableEq V] (sw : Pattern q r A) (hr : 0<r) (g : Fin q ↪ V) (i : Test sw) :
    (fixed g (shape sw i)).card<r ∧ (slots (shape sw i)).card = arity sw i-(fixed g (shape sw i)).card := by
  cases i with
  | inl e =>
    change (fixed g e.val).card<r ∧ (slots e.val).card = r-(fixed g e.val).card
    obtain ⟨sized,out⟩ := mem_freshFaces.mp e.property
    have strict : e.val∩root q A ⊂ e.val := Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left,fun eq => out (eq ▸ (inter_subset_right : e.val∩root q A ⊆ root q A))⟩
    exact ⟨(fixed_card g _).trans_lt ((card_lt_card strict).trans_eq sized.1),by rw [slots_card g,sized.1]⟩
  | inr i =>
    have hs := role_spec sw hr i
    exact ⟨(fixed_card g _).trans_lt hs.2,(sw.block_width hr g hs.1).2⟩

/-- A nonoverloaded root retains half its original placement supply,
uniformly over the past and the individual role supports. -/
theorem usable_on (b : ℕ) (sw : Pattern q r A) (hr : 0<r) {c : ℝ} (hc : 0<c) :
    ∃ σ : ℝ, 0<σ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V],∀ n, Fintype.card V≤b*n → ∀ (g : Fin q ↪ V) (pool : Finset (Fresh q A→V))
      (used host : Finset (Finset V)) (support : Role sw → Finset (Finset V)),
    c*(n:ℝ)^Fintype.card (Fresh q A) ≤ pool.card →
    (∀ f∈pool, ∀ i : Role sw, (roleBlock i).image (place g f)∈host) →
    (∀ e∈used,e.card=r) → (∀ B∈host,B.card=q) →
    (∀ S⊆univ.map g,S.card<r → (degree used S:ℝ)≤σ*(n:ℝ)^(r-S.card) ∧
      (degree (lostRoles sw host support) S:ℝ)≤σ*(n:ℝ)^(q-S.card)) →
    c/2*(n:ℝ)^Fintype.card (Fresh q A) ≤ (available sw g pool used support).card := by
  let L : ℝ := ∑ i : Test sw, (((arity sw i)^(slots (shape sw i)).card*b^(Fintype.card (Fresh q A)-(slots (shape sw i)).card):ℕ):ℝ)
  have lp : 0≤L := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let σ := c/(2*(L+1))
  have den : 0<2*(L+1) := mul_pos (by norm_num) (by linarith only [lp])
  have sp : 0<σ := div_pos hc den
  have pay : σ*(2*(L+1))=c := div_mul_cancel₀ _ den.ne'
  have paid : L*σ≤c/2 := by nlinarith only [pay,sp]
  refine ⟨σ,sp,?_⟩
  intro V _ _ n ambient g pool used host support base inHost ur br safe
  let bad : Test sw → Finset (Finset V) := Sum.elim (fun _=>used) (fun _=>lostRoles sw host support)
  have rank (i : Test sw) (F : Finset V) (hf : F∈bad i) : F.card=arity sw i := by
    cases i with
    | inl e => exact ur _ hf
    | inr j =>
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hf
      exact br _ (mem_sdiff.mp hk).1
  have budget (i : Test sw) : (degree (bad i) (fixed g (shape sw i)):ℝ) ≤
      σ*(n:ℝ)^(arity sw i-(fixed g (shape sw i)).card) := by
    have h := safe (fixed g (shape sw i)) (map_subset_map.mpr (subset_univ _)) (test_width sw hr g i).1
    cases i with
    | inl _ => exact h.1
    | inr _ => exact h.2
  have counted := Overload.surviving_placements pool (univ : Finset (Test sw))
    (fun i => fixed g (shape sw i)) (fun i => slots (shape sw i)) bad (arity sw)
    (n:=n) (b:=b) sp.le ambient (fun i _ => rank i) (fun i _ => (test_width sw hr g i).2)
    (fun i _ => budget i) base paid
  apply counted.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro f hf
  obtain ⟨inPool,no⟩ := mem_sdiff.mp hf
  have avoid (i : Test sw) : (shape sw i).image (place g f)∉bad i := by
    intro hit
    exact no (Overload.mem_losses.mpr ⟨inPool,i,mem_univ _,by rwa [←place_image]⟩)
  apply mem_filter.mpr
  refine ⟨inPool,(fun e he => avoid (.inl ⟨e,he⟩)),?_⟩
  intro i
  by_contra missing
  exact avoid (.inr i) (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨inHost f inPool i,missing⟩⟩)

/-- A nonoverloaded root retains half its original placement supply,
uniformly over the past and the individual role supports. -/
theorem usable_placements (sw : Pattern q r A) (hr : 0<r) {c : ℝ} (hc : 0<c) :
    ∃ σ : ℝ, 0<σ ∧ ∀ n (g : Fin q ↪ Fin n) (pool : Finset (Fresh q A→Fin n))
      (used host : Finset (Finset (Fin n))) (support : Role sw → Finset (Finset (Fin n))),
    c*(n:ℝ)^Fintype.card (Fresh q A) ≤ pool.card →
    (∀ f∈pool, ∀ i : Role sw, (roleBlock i).image (place g f)∈host) →
    (∀ e∈used,e.card=r) → (∀ B∈host,B.card=q) →
    (∀ S⊆univ.map g,S.card<r → (degree used S:ℝ)≤σ*(n:ℝ)^(r-S.card) ∧
      (degree (lostRoles sw host support) S:ℝ)≤σ*(n:ℝ)^(q-S.card)) →
    c/2*(n:ℝ)^Fintype.card (Fresh q A) ≤ (available sw g pool used support).card := by
  obtain ⟨σ,sp,works⟩ := usable_on (A:=A) 1 sw hr hc
  exact ⟨σ,sp,fun n => works (V:=Fin n) n (by simp)⟩

end DesignThresholds.Switch
