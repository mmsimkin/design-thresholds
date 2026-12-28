module

public import RefinedAbsorption.Absorber17.Construction
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The anti-clique gadget carries a canonical map to its q parts.
The field construction and both decomposition proofs are imported from
Juan Pablo Traverso Gianini's RefinedAbsorption.Absorber17.AntiClique.
This module verifies the additional part constraints on its witnesses. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption RefinedAbsorption.Absorber17
open scoped Classical
variable {q r : ℕ}

def Rainbow {V : Type*} (part : V→Fin q) (e : Finset V) := Set.InjOn part (e : Set V)

theorem rainbow_map {V W : Type*} {part : V→Fin q} {toPart : W→Fin q} {e : Finset V}
    (ι : V↪W) (preserve : ∀ x,toPart (ι x)=part x) (yes : Rainbow part e) :
    Rainbow toPart (e.map ι) := by
  intro u hu v hv eq
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  rw [preserve,preserve] at eq
  exact congrArg ι (yes hx hy eq)

structure Gadget (q r : ℕ) extends ACAbsorber q r where
  part : T→Fin q
  root_part : ∀ k, part (rv k)=k
  private_part : ∀ I s,part (yv I s)=jf q r I s
  typed : ∀ e∈Rest,Rainbow part e

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def fieldPart : ZV q F → Fin q := Sum.elim Prod.fst (fun p => p.2.1)

theorem field_faces (a : Fin q→F) (e : Finset (ZV q F)) (he : e∈RestZ q r a) :
    Rainbow fieldPart e := by
  have hZ := (mem_sdiff.mp he).1
  rcases mem_union.mp hZ with h | h
  · obtain ⟨f,hf,rfl⟩ := mem_gmap.mp h
    exact rainbow_map (part:=Prod.fst) _ (fun _ => rfl)
      (fun x hx y hy eq => (mem_filter.mp hf).2 x hx y hy eq)
  · obtain ⟨I,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨f,hf,rfl⟩ := mem_gmap.mp hi
    apply rainbow_map (part:=Prod.fst)
    · rintro ⟨i,v⟩
      by_cases z : v=0 <;> simp [gEmb,gfun,fieldPart,z]
    · exact fun x hx y hy eq => (mem_filter.mp (mem_sdiff.mp hf).1).2 x hx y hy eq

/-- Keep the concrete field witnesses of the vendored anti-clique absorber
so that the parts of the private labels are available after gluing. -/
def fieldGadget (hrq : r≤q) (a : Fin q→F) (ha : Function.Injective a) : Gadget q r where
  T := ZV q F
  rv := rvE q F
  yv := yvF r a
  yv_inj := by
    intro I hI J _ s t eq
    simp only [yvF,Sum.inr.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,ht,_⟩ := eq
    exact ⟨rfl,jf_injective hI ht⟩
  yv_ne_rv := fun I _ s i => yvF_ne_rvE I s i
  Rest := RestZ q r a
  rest_dec := ⟨_,RestZ_dec hrq ha⟩
  restAC_dec := RestZ_AC_dec hrq ha
  rest_indep := RestZ_indep hrq ha
  part := fieldPart
  root_part := fun _ => rfl
  private_part := fun _ _ => rfl
  typed := fun e he => field_faces a e he

theorem exists_gadget (hrq : r≤q) : Nonempty (Gadget q r) := by
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (q+1)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fieldGadget hrq (fun i : Fin q => (i.val : ZMod p)) ?_⟩
  intro i j eq
  have h := congrArg ZMod.val eq
  change ((i.val:ZMod p).val)=(j.val:ZMod p).val at h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  exact Fin.ext h

end DesignThresholds.PartiteAbsorber
