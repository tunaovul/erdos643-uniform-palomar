module

public import Erdos643Exact.FitCheck

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer lower bounds on the hits on a pair in a degree interval. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

def target4 (n : ℕ) := fastChoose (n-1) 3 + (n-1)/4

def rest4 (n w : ℕ) :=
  let u := n-3-w
  (if 8 ≤ u then target4 u else fastChoose u 4) +
    (fastChoose (n-3+1) 4-fastChoose u 4)/(w+1)

def force4 (n h : ℕ) :=
  let v := n-1
  let d := h-1
  let a := fastChoose (v-3-d) 3
  fastChoose (v-3) 3-a-(fastChoose (v-2) 3-a)/(d+1)

def cost4 (n w : ℕ) :=
  let N := n-3
  let u := N-w
  u*fastChoose N 3/(w+1) + fastChoose u 3*4 +
    w*max (fastChoose u 2+N) (9*(u+1))

def bothMin (n hi i : ℕ) :=
  max (target4 n - target4 (n-2)) (target4 n+i-(hi+rest4 n i))

def starMin (n lo h : ℕ) := lo + force4 n h - fastChoose (n-3) 3

def outMin (n hi w : ℕ) :=
  max (target4 n-(hi+rest4 n w)) ((3*target4 n+(n-1)/4+3-(3*hi+cost4 n w))/4)

lemma target4_eq (n : ℕ) : target4 n = bound n 4 := by rw [target4,fastChoose_eq]; rfl

lemma rest4_eq (n w : ℕ) : rest4 n w = avoidCap n w := by
  simp only [rest4,avoidCap,insideCap,target4_eq,fastChoose_eq]

lemma force4_eq (n h : ℕ) : force4 n h = forced (n-1) (h-1) := by
  simp only [force4,forced,fastChoose_eq]

lemma cost4_eq (n w : ℕ) : cost4 n w = incCost n w := by
  norm_num [cost4,incCost,linkCost,fastChoose_eq]

lemma Possible.minima (a : Possible n lo hi w h P Q) :
    bothMin n hi (max w h) ≤ P+Q ∧ starMin n lo h ≤ P ∧ outMin n hi w ≤ Q := by
  simp only [bothMin,starMin,outMin,target4_eq,rest4_eq,cost4_eq,force4_eq,fastChoose_eq]
  obtain ⟨_,_,b,_,c,d,e,f⟩ := a
  omega

def peakOK (n lo u : ℕ) :=
  scan (fun i => decide (fastChoose (n-1) 3 < lo+force4 n (u+1+i))) (n-3-u)

lemma Possible.cap (a : Possible n lo hi w h P Q) (g : peakOK n lo u = true) : h ≤ u := by
  have m := a.right
  by_contra! e
  have f := scan_ok g (i := h-(u+1)) (by omega)
  rw [show u+1+(h-(u+1))=h by omega,decide_eq_true_eq,force4_eq,fastChoose_eq] at f
  exact f.not_ge a.cost

end Furedi.Small.Four
