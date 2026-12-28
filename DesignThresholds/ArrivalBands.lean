module

public import DesignThresholds.ArrivalOrder

@[expose] public section

/-! A homogeneous finite mark records the independent core and auxiliary bits
and the block's position relative to the early and late arrival cutoffs. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical

inductive Band | early | window | later deriving DecidableEq,Fintype

def Band.index : Band→ℕ | .early=>0 | .window=>1 | .later=>2

abbrev Mark := Bool × Bool × Band

def bitMass (p : ℝ) (b : Bool) := if b then p else 1-p

def markMass (c a m l : ℝ) (z : Mark) : ℝ :=
  if z.1 || z.2.1 then
    if z.2.2=.early then bitMass c z.1*bitMass a z.2.1 else 0
  else match z.2.2 with
    | .early=>m-(c+a-c*a)
    | .window=>l-m
    | .later=>1-l

theorem mark_nonneg {c a m l : ℝ} (cp : 0≤c) (cu : c≤1) (ap : 0≤a) (au : a≤1)
    (room : c+a-c*a≤m) (late : m≤l) (lu : l≤1) (z : Mark) : 0≤markMass c a m l z := by
  rcases z with ⟨(_|_),(_|_),(_|_|_)⟩ <;> simp [markMass,bitMass] <;> first | positivity | linarith | exact mul_nonneg cp (sub_nonneg.mpr au) | exact mul_nonneg (sub_nonneg.mpr cu) ap

theorem band_sum (v : Band→ℝ) : ∑ i,v i=v .early+v .window+v .later := by
  have all : (univ : Finset Band)={.early,.window,.later} := by ext i;cases i <;> decide
  rw [all];simp [add_assoc]

theorem joint_bits (c a m l : ℝ) (b d : Bool) :
    ∑ t : Band,markMass c a m l (b,d,t)=bitMass c b*bitMass a d := by
  rw [band_sum];cases b <;> cases d <;> (simp [markMass,bitMass];try ring)

theorem mark_total (c a m l : ℝ) : ∑ z : Mark,markMass c a m l z=1 := by
  simp only [Fintype.sum_prod_type,joint_bits]
  simp [bitMass]
  ring

theorem band_masses (c a m l : ℝ) :
    (∑ z : Mark,if z.2.2=.early then markMass c a m l z else 0)=m ∧
    (∑ z : Mark,if z.2.2≠.later then markMass c a m l z else 0)=l := by
  constructor <;> simp [Fintype.sum_prod_type,band_sum,markMass,bitMass] <;> ring

theorem bits_early {c a m l : ℝ} {z : Mark} (mass : markMass c a m l z ≠0)
    (hit : z.1=true ∨ z.2.1=true) : z.2.2=.early := by
  by_contra no
  rcases hit with h|h <;> simp [markMass,h,no] at mass

end DesignThresholds.Process.Arrival
