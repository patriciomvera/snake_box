import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 7527082313574408159256) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 1107970730014720014) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 16376070200) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 918820090991370268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 7896071240443822080028) (lf 7046766601) (lf 7046766601)) (node (lf 119310502125705) (lf 127553751547984) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 1099005863433928740) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 112155421147203) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 963869282075574312) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412305) (lf 8707745983091911983112) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753998954686) (lf 1153049061244076102) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 100615582834835) (lf 7084360451406527102992) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 7379562420672666271798) (lf 35737953443865) (lf 35737953443865)) (node (lf 729113) (lf 118757188632596) (lf 729113) (lf 729113)) (lf 3506497))) (node (node (node (lf 1335443) (lf 711647910458277904) (lf 1335443) (lf 1335443)) (node (lf 999903581552459918) (lf 918817892102406168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5167980613) (lf 1071941933532561430) (lf 5167980613) (lf 5167980613)) (node (lf 7047258181) (lf 16376184902) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 86866653634590) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15906152589) (lf 918821190502776862) (lf 15906152589) (lf 15906152589)) (node (lf 5302214667) (lf 78074452492296) (lf 5302214667) (lf 5302214667)) (node (lf 909393) (lf 1099005863568146470) (lf 909393) (lf 909393))) (node (node (lf 5435957261) (lf 6420151563962208682000) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 963882476215304232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1089988771729391762) (lf 78074720927756) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3211529) (lf 8707908156658962727000) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 8265006115321614434320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 1008911876090347584) (lf 516147) (lf 516147)) (node (lf 680011) (lf 118757322850326) (lf 680011) (lf 680011)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 1008913528579162128) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 783712100156768284) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 1999003) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 130857453863016) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 107214061289518) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943849737030778894) (lf 7896017198347805163550) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 9127460872) (lf 130305886871749) (lf 130305886871749)) (node (lf 134706416615604) (lf 1098997068682952760) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161207443) (lf 7526974222785304559632) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 140746884251660) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440925)) (node (node (lf 10330573028832560988180) (lf 7526974227183351070744) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 828747552714588168) (lf 4362575925) (lf 4362575925)) (node (lf 123160135041180) (lf 972859988790345750) (lf 123160135041180) (lf 123160135041180)) (lf 3539285))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 6715425576528734748700) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 882806692436803640) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 918839882200670272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362412049) (lf 8265060166213724373022) (lf 4362412049) (lf 4362412049)) (node (lf 61028331806735) (lf 747672310303211528) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986683961) (lf 1062957271447371844) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516071190661) (lf 819734300642836496) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 7379517383576880857140) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 8707601871202370748430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309863)) (node (node (lf 972878684850667656) (lf 864774695634141208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 85221547048972) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 101166210285606) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 990895282651873420) (lf 7084369463003828371480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 828747553519894548) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 13153992772) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 963856087936163868) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736874783047434250) (lf 7896107269240841109532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595131529) (lf 135250333057104) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 8560118003799113007142) (lf 15906676941) (lf 15906676941))) (node (node (lf 783705509597364358) (lf 1008918477656555596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573461) (lf 918834384642424872) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 8560181037701221892104) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248813248) (lf 134154914824272) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171548823) (lf 7896017190651223769104) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 17181081620) (lf 123709622509769) (lf 123709622509769)) (lf 3195205))) (node (node (node (lf 872488965) (lf 783715955024183312) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 1008889885857792024) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 12349300792) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 15570108496) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 95668450738216) (lf 9597722763) (lf 9597722763)) (node (lf 129753781928076) (lf 6641611579735509680158) (lf 129753781928076) (lf 129753781928076)) (node (lf 1053954476615417994) (lf 81372987424776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 860241) (lf 8560172056890246201400) (lf 860241) (lf 860241))) (node (node (lf 79724123619464) (lf 7379382255796850196496) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 1008923970718318632) (lf 65424767508519) (lf 65424767508519)) (node (lf 1531272257321074708) (lf 107761535320076) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3522827) (lf 140753864687704) (lf 3522827) (lf 3522827))) (node (node (lf 7896026205551422750854) (lf 918813494055895056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 963880277192065096) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 16375791638) (lf 1810635) (lf 1810635)) (lf 3539277))) (node (node (node (lf 13221798021) (lf 107212584583192) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 918820090991149084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 882795697320525860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 130857722298476) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 864790088998453300) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384938639) (lf 7527091324072197799966) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 130851011411976) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 1099005864776106040) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496403) (lf 711647908646338576) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 7896071250339426730030) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748167) (lf 6051207674188580175886) (lf 119311441748167) (lf 119311441748167)) (lf 3408159)) (node (node (lf 101715094462613) (lf 711652306692849688) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 972862740790706184) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 91270471270436) (lf 6510338079) (lf 6510338079)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 85766403588124) (lf 11208351879) (lf 11208351879)) (node (lf 7046766631) (lf 810733700068573212) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745221) (lf 891820488761327684) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 7305739405685070168100) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863553039) (lf 963875879145463872) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 810743593928343592) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8781397851398063046664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 206716105588792) (lf 1098997069488259140) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 810731505810817156) (lf 79170072018960) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558569) (lf 7379562419573154644020) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 8781478919489890746382) (lf 6510288983) (lf 6510288983)) (lf 3391797)) (node (node (lf 253979) (lf 1008889885857480728) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 698139315632504846) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 129753513033766) (lf 141302345490649) (lf 141302345490649)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 8264961083723387158552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1071941933398343700) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 16376168516) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 89620801191966) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 8265060165114212745244) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 1071975468972752984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 8560181054193896308774) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 117653516173379) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 105558351282216) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 1062924286098538504) (lf 5436416017) (lf 5436416017)) (node (lf 3350935) (lf 1071984262045827152) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 7527091316375616405520) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 8265105215404137693238) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866687688) (lf 134150351355924) (lf 123159866687688) (lf 123159866687688)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 864770297789153296) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 6641539521041959993372) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 13288824902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 16509747280) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 112163272884264) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 7527055295275178770462) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 675614716265152520) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 8781541992974418231352) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 8264825971336519286800) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 7527082325669036064814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 135249326424076) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 1108019664321953896) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 1008885487811280912) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 1008918473160114252) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 7305649325995941199894) (lf 1826971) (lf 1826971)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 6641611578635998052380) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 828753601303609382) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 16376512622) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 1008905283517022260) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 7527136360068471586846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 6125057697579801018376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 135805995245751) (lf 140753864425528) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3556974613) (lf 7084261372214724771856) (lf 3556974613) (lf 3556974613)) (node (lf 135801968320663) (lf 8265042160611307880494) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9530114062) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 119309428007063) (lf 7084261376612771282968) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559197) (lf 698139315498287116) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 11006509092) (lf 15101321431) (lf 15101321431)) (lf 3391835))) (node (node (node (lf 13356032135) (lf 810733699330375708) (lf 13356032135) (lf 13356032135)) (node (lf 3825541157) (lf 7379517370382741323804) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852041) (lf 1071964473856475204) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638249672) (lf 7305793448880598712356) (lf 15638249672) (lf 15638249672))) (node (node (lf 43433863667727) (lf 918844288233209928) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 918829986595848232) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644899552838074382) (lf 828737103596027912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 25502253116) (lf 1044943972181082182) (lf 25502253116) (lf 25502253116))) (node (node (lf 30238650343447) (lf 6715398548333900709904) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 8265006135112823734324) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 1071934784022380558) (lf 6510288983) (lf 6510288983)) (lf 3424567)) (node (node (lf 1269907) (lf 7379481339386699038744) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 747682759824424974) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 17181229094) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 105014031999119) (lf 7896071238244798824472) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 828747553654112278) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 118760544075846) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 819741998096760862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906201765) (lf 810734797835272222) (lf 15906201765) (lf 15906201765)) (node (lf 1663051) (lf 1108013062084804712) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 140748629082150) (lf 7449976913) (lf 7449976913))) (node (node (lf 1140973577) (lf 1008923977362178134) (lf 1140973577) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 109956397858856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712787) (lf 8781695088973470040072) (lf 712787) (lf 712787)) (node (lf 3514795) (lf 1071986461069115472) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 7379562399781945344016) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 8265042170506912530496) (lf 105565532897432) (lf 105565532897432)) (node (lf 123159866572952) (lf 90170020102166) (lf 123159866572952) (lf 123159866572952)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 107212048023568) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 7526983236581629083676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 14496784472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 130856380121176) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 819750800632234030) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468943) (lf 7084360459103108497438) (lf 7449468943) (lf 7449468943)) (node (lf 12249124497688531386436) (lf 91268592222216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1108019665060905138) (lf 1071957873766563896) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10134659219) (lf 6641530507245635469328) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 47834326425623) (lf 828739302619283468) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 31337759285257) (lf 6641530511643681980440) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 698139315229851656) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 828744800177422358) (lf 999920077649821850) (lf 999920077649821850)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 83568118489112) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 7527055294175667142684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 972868789379727398) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 2097396) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 100060793061411) (lf 10537246853) (lf 10537246853)) (node (lf 385065) (lf 900806792127774750) (lf 385065) (lf 385065)) (node (lf 44535523139599) (lf 8707601867903835865096) (lf 44535523139599) (lf 44535523139599)) (node (lf 135805189939383) (lf 8707755023276515573828) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190675) (lf 7895918111459421437968) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 963865983540903982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 135249460641806) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 119309428007049) (lf 8264852997332330070040) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 747682759690207244) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 130852890460196) (lf 14967038111) (lf 14967038111)) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 864780749122306076) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 8264961085922410414108) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 1071965573368102982) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 8560181053094384680996) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 963880277192015939) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 819754091852234792) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 7305793433487435923464) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249001663) (lf 8560262136579375169606) (lf 17249001663) (lf 17249001663))) (node (node (lf 47830836371463) (lf 783705505234534416) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362543157) (lf 8265042163909842763828) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 675621313334919188) (lf 794713) (lf 794713)) (lf 3506491)) (node (node (lf 1279038238836817932) (lf 8264925054926368129048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564831) (lf 85221681266702) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 118759604551736) (lf 843877) (lf 843877)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 846763051944411276) (lf 810731501045317656) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 140747891392526) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 135252279214136) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 918841536836894748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 8265006121918684200988) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 129749620490267) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 9076843009546522525732) (lf 893035) (lf 893035))) (node (node (lf 96217938911367) (lf 112163272900684) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 1008905279020367912) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465169) (lf 9076680864566774104072) (lf 5436465169) (lf 5436465169)) (node (lf 140753462083774) (lf 1044953867785797712) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 118207768879251) (lf 7379508356586416799760) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543145) (lf 7527136373262611120182) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 127553281785876) (lf 6510288969) (lf 6510288969)) (lf 3522881))) (node (node (node (lf 1597587) (lf 878288798419763216) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 7896125281440327368728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 134150821691414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 107212987547678) (lf 1006739467) (lf 1006739467)) (node (lf 15906349197) (lf 86866653413406) (lf 15906349197) (lf 15906349197)) (node (lf 15772262603) (lf 6051171642093026263048) (lf 15772262603) (lf 15772262603)) (node (lf 7315726417) (lf 9076843010646034153510) (lf 7315726417) (lf 7315726417))) (node (node (lf 5435957257) (lf 6641512492847125954576) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 1008918473160097832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5570600981) (lf 666609716033650700) (lf 5570600981) (lf 5570600981)) (node (lf 3227913) (lf 1099005866923589720) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551489900690) (lf 7527172381168909221904) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516123) (lf 8265105220901695832128) (lf 516123) (lf 516123)) (node (lf 1558297153620230170) (lf 127553416003606) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3440973))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 810733698323644444) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 16510050422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 16376463464) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731940491) (lf 963865983540813870) (lf 9731940491) (lf 9731940491)) (node (lf 96218744414351) (lf 8264952079822667284510) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 118756383326216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443539636) (lf 1153040264211398712) (lf 16443539636) (lf 16443539636))) (node (node (lf 14161436819) (lf 702640711941718032) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 7379562416274619760686) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 8707836057283482812428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 10330573028832560988168) (lf 702645109988229144) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575901) (lf 882790748243132424) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1044917583902015510) (lf 1826911) (lf 1826911)) (lf 3359063))) (node (node (node (lf 11208302727) (lf 711654507528044572) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7084360458003596869660) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 101165472284728) (lf 48933703852101) (lf 48933703852101)) (node (lf 860261) (lf 8707610890496253411364) (lf 860261) (lf 860261))) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 963857187447881758) (lf 532521) (lf 532521)) (node (lf 43435743043599) (lf 7969741112153366380552) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047159865) (lf 134153572581444) (lf 7047159865) (lf 7047159865))) (node (node (lf 99516339626117) (lf 864770297587630096) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 7527091336166825705524) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 8781388847497343172622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326247)) (node (node (lf 972878684850651272) (lf 900803493189976088) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 1044920335097200652) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818520) (lf 11140726822) (lf 193520556818520) (lf 193520556818520)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 7527091320773662916632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 891797948303196180) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 118760409858116) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 963877533110681628) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433771) (lf 8265042150715703230492) (lf 1433771) (lf 1433771)) (node (lf 128107668906121) (lf 17181139024) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233612) (lf 8707691956389057855526) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 783713206245908618) (lf 1008918473160097859) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103916265447589) (lf 1008906378532012072) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 1153030365385375752) (lf 5436448785) (lf 5436448785)) (node (lf 3162371) (lf 1108004263508508752) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834823) (lf 8264952072126085890064) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 8265042165009354391606) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 7305649324896429572116) (lf 123709622509721) (lf 123709622509721)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 878297594512916496) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 8265105198911463276568) (lf 417827) (lf 417827)) (node (lf 1026932878649893058) (lf 13153894427) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 15838576720) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 98966985670696) (lf 11476770955) (lf 11476770955)) (node (lf 129754989936780) (lf 6715398556030482104350) (lf 129754989936780) (lf 129754989936780)) (node (lf 1679437) (lf 666607517010395144) (lf 1679437) (lf 1679437)) (node (lf 1657385143260479568) (lf 8707746009480191049784) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9731948684) (lf 7526956208386795044880) (lf 9731948684) (lf 9731948684)) (node (lf 65424633159703) (lf 6715425586424339398702) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922882973716) (lf 9395896332) (lf 186922882973716) (lf 186922882973716)) (node (lf 3178765) (lf 8781713156148537688168) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 7896125277042280857616) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1008916274136858696) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 135249997512726) (lf 1810587) (lf 1810587)) (lf 3359055))) (node (node (node (lf 1105927) (lf 783709902542848024) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 85767141785628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 891802890870751259) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 16376496236) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472331) (lf 98961281417251) (lf 13758472331) (lf 13758472331)) (node (lf 855780147877691534) (lf 819741998834958366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 16375676936) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798700558169410289718) (lf 1153049060304551992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15944596496389) (lf 6420178585559972954128) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 90169483231246) (lf 119311441748119) (lf 119311441748119)) (lf 3440927)) (node (node (lf 119307280507029) (lf 6420178589958019465240) (lf 119307280507029) (lf 119307280507029)) (node (lf 499741) (lf 1044920334828765192) (lf 499741) (lf 499741)) (node (lf 6376054863) (lf 101166076067876) (lf 6376054863) (lf 6376054863)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 107212853018652) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 7896017197248293535772) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 107762542051396) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108541542600) (lf 8560118002699601379364) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603750411) (lf 1008911876090257472) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 819750793317302312) (lf 3691421747) (lf 3691421747)) (node (lf 100949364581849158054887438) (lf 1098969577670623240) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1693418338057388088) (lf 8707908145663846449220) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 810733704834072708) (lf 963849490866176016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558553) (lf 7527136372163099492404) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401673) (lf 7969876223440722624526) (lf 5973401673) (lf 5973401673)) (lf 3424565)) (node (node (lf 221195) (lf 6641611576436974796824) (lf 221195) (lf 221195)) (node (lf 12953575583) (lf 698140415144149006) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 130853024677926) (lf 141302345474265) (lf 141302345474265)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 7379562404179991855128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 10403102742) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 135253084520516) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 878297595452440606) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 963856087936253980) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 140751984590875) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 972868784883367974) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 117660831105102) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 963875879145439272) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 140746615816200) (lf 6510223377) (lf 6510223377)) (node (lf 3416479) (lf 134155988697168) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532435) (lf 819734302253563920) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 7527172407557188288576) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687640) (lf 1098997066267033620) (lf 123159866687640) (lf 123159866687640)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 918813493921603600) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 6715326497336932417564) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 655387) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 2097232) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 13086867496) (lf 13624500363) (lf 13624500363)) (node (lf 4228243495) (lf 783713201815928862) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 7969669054559328321544) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 972878680488017976) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 5829873768000938803216) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 810743595673223214) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 17181016076) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162383) (lf 140753864818792) (lf 3162383) (lf 3162383))) (node (node (lf 31337759301641) (lf 8265105194513416765456) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 8265105227498765598796) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 8560027923010472411158) (lf 1728715) (lf 1728715)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 900827138058944536) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 6715398554930970476572) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 882796796832153638) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 135255903092846) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537279629) (lf 1008905279020490804) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 864777995108745246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 6789140484234552836104) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 891820483728162884) (lf 16577781975) (lf 16577781975))) (node (node (lf 3557007381) (lf 7379409277394614468624) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 918829986730311726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 127552879132686) (lf 135804250415255) (lf 135804250415255)) (lf 3195173)) (node (node (lf 101715094446217) (lf 7526983234382605828120) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548469) (lf 698140415009931276) (lf 1548469) (lf 1548469)) (node (lf 1843423) (lf 118758262374436) (lf 1843423) (lf 1843423)) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 819740898585133084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 7527091322972686172188) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 108862053679174) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638233288) (lf 7969876235535350530084) (lf 15638233288) (lf 15638233288))) (node (node (lf 81604190059559036492267526) (lf 109962102161480) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 95662746484776) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 8560117987306438590472) (lf 44535523156041) (lf 44535523156041)) (node (lf 3113020) (lf 1062958370958999622) (lf 3113020) (lf 3113020))) (node (node (lf 47830836387863) (lf 7084333429808762830864) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 7527172400960118521908) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 134149948702734) (lf 53332287348761) (lf 53332287348761)) (lf 3506487)) (node (node (lf 1269899) (lf 7527055291976643887128) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 828747553117241358) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 107764488110136) (lf 140752589668572) (lf 140752589668572)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 684626310546522128) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 8265006119719660945432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 891797948437413910) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 127556637229126) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 864777994370547742) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906201741) (lf 819741997224230942) (lf 15906201741) (lf 15906201741)) (node (lf 5302231115) (lf 140753058881640) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 8560262118987189125158) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 5756068777307456864272) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 963880277192015912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1099005861554880520) (lf 16309215443) (lf 16309215443)) (node (lf 3547567) (lf 134156257165392) (lf 3547567) (lf 3547567))) (node (node (lf 118209782210711) (lf 7527136352371890192400) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 918839882334961728) (lf 105565532881048) (lf 105565532881048)) (node (lf 778323) (lf 101165136543766) (lf 778323) (lf 778323)) (lf 3375433))) (node (node (node (lf 11074084997) (lf 963849490866135056) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 711654508266242076) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821732469624815622) (lf 15570526312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 16376332376) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 864786796906020910) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841409253391) (lf 7379508364282998194206) (lf 25841409253391) (lf 25841409253391)) (node (lf 12248998395249496195084) (lf 101164197019656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443654372) (lf 134152767275064) (lf 16443654372) (lf 16443654372))) (node (node (lf 12013707411) (lf 6715317483540607893520) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7379517380278345973806) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 8707691942095406694412) (lf 52232641372183) (lf 52232641372183)) (lf 3424537)) (node (node (lf 48929945329673) (lf 6715317487938654404632) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 10402988040) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8560117995003019984918) (lf 15101305037) (lf 15101305037)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 83568118751256) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 783712102304301084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 1044926383417786406) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 6789149506826970382372) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 1008913531129298998) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362461201) (lf 8265042151815214858270) (lf 4362461201) (lf 4362461201)) (node (lf 61028331806791) (lf 8781388844198808289288) (lf 61028331806791) (lf 61028331806791)) (node (lf 1112522164304265398) (lf 1098987173883461700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 8264852992934283558928) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 1008901980485697582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 17181032462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 828746454143238280) (lf 783709901133512728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 828747552983023628) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 16375906340) (lf 1826975) (lf 1826975)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 864776894858919964) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7379562406379015110684) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 134153706717211) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 9076689887159191650340) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 963880284506996808) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 864790088797028392) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 882780299124572168) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248936159) (lf 1098997069622476870) (lf 17248936159) (lf 17248936159))) (node (node (lf 47832447049751) (lf 7895990169053459496976) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638497305) (lf 918833285265195060) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288921) (lf 101165002326036) (lf 6510288921) (lf 6510288921)) (lf 3350935)) (node (node (lf 1279055281468424212) (lf 6715425574329711493144) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581121) (lf 972862741193359374) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 127555697705016) (lf 843843) (lf 843843)) (lf 3277175))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 7896017195049270280216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 10403086356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 17181376568) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 85767142006812) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 130852286480464) (lf 128107668906181) (lf 128107668906181)) (node (lf 893005) (lf 7305739406784581795878) (lf 893005) (lf 893005))) (node (node (lf 6420178585566483398790) (lf 963882476215304259) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025331) (lf 864791188308672552) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 891787498379329544) (lf 5436448841) (lf 5436448841)) (node (lf 135255903944894) (lf 1062968266563715152) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 87421443301511) (lf 7527082309176361648144) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 864791189248278582) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 129752305074196) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 89619861667856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 8265060162915189489688) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 11007123492) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 17181491270) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 963857187447791646) (lf 2885787659) (lf 2885787659)) (node (lf 103365502861452) (lf 963857187447570462) (lf 103365502861452) (lf 103365502861452)) (node (lf 13758980235) (lf 6124958618387998687240) (lf 13758980235) (lf 13758980235)) (node (lf 893033) (lf 7305793459875714990136) (lf 893033) (lf 893033))) (node (node (lf 79724190736521) (lf 6715299469142098378768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 117653516173352) (lf 1499191) (lf 1499191)) (node (lf 5973254165) (lf 90169349013516) (lf 5973254165) (lf 5973254165)) (node (lf 3293449) (lf 9076843038133824847960) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 900799095546380304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417819) (lf 918844280381472840) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 129752439291926) (lf 1827037) (lf 1827037)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 878287699444989976) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 819740897712603164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 2097307) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 135255500439656) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 819754099167117364) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 7084369466302363254814) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 127552476479496) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 7895909104260166680592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 7527136368864564609070) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 1153040261258608652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522845)) (node (node (lf 10330573028832560971784) (lf 7895909108658213191704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532541) (lf 891797947497889800) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1098997066401251350) (lf 6510338135) (lf 6510338135)) (lf 3408215))) (node (node (node (lf 13355786375) (lf 878288799225069596) (lf 13355786375) (lf 13355786375)) (node (lf 3825541159) (lf 7379508363183486566428) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874309) (lf 1044936279022436408) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 8781397866791225835556) (lf 860233) (lf 860233))) (node (node (lf 25840603766799) (lf 105558351282211) (lf 25840603766799) (lf 25840603766799)) (node (lf 335889) (lf 1008893184392675358) (lf 335889) (lf 335889)) (node (lf 61028197523471) (lf 8560036922513145774088) (lf 61028197523471) (lf 61028197523471)) (node (lf 206716105719896) (lf 8560262135479863541828) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 702645114753925252) (lf 900799095143464976) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772813337) (lf 819754093462863924) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 8560036925811680657422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309867)) (node (node (lf 1269787) (lf 83568118530072) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1071941932861472780) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 118758396592166) (lf 193520556818512) (lf 193520556818512)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 819738700300075032) (lf 1302559) (lf 1302559)) (node (lf 140750441906360) (lf 85222083919892) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 1008892084880957468) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400971) (lf 918820091125661724) (lf 1400971) (lf 1400971)) (node (lf 1044953874296258756) (lf 1044953867785797659) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 8781478932684030279718) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 1008918479804039244) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447573) (lf 900825483422728232) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 972852292208951304) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 140751984590928) (lf 3195139) (lf 3195139))) (node (node (lf 118207768879239) (lf 7084369458605781860368) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 918834384776822838) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 972858889278717972) (lf 119311441666201) (lf 119311441666201)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 711654505716105244) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 13154607172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 15972810832) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 105564055535656) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877562298508) (lf 7084333437505344225310) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535388921869) (lf 82472499068936) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 891813886658396216) (lf 1990771) (lf 1990771))) (node (node (lf 9731948680) (lf 684626313432203280) (lf 9731948680) (lf 9731948680)) (node (lf 93694038668630720082395158) (lf 7084360467899201519662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 186922480205844) (lf 127552744914956) (lf 186922480205844) (lf 186922480205844)) (node (lf 3195149) (lf 1099008067020619880) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 8265060158517142978576) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 8265105225299742343240) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 17181098006) (lf 1827027) (lf 1827027)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 810737553325326360) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 963856087935942684) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 1044925283906158628) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 135255768875116) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 963869287243235380) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 8264961087021922041886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629901) (lf 135249057988616) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880279) (lf 8781713129760258621496) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 6641539514444890226704) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 7527172397661583638574) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 91268994875406) (lf 122610110881943) (lf 122610110881943)) (lf 3473695)) (node (node (lf 101715094462601) (lf 6641539518842936737816) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 1071941932593037320) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 107763145932836) (lf 6376054815) (lf 6376054815)) (lf 3539287))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 8264952078723155656732) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 972885282054144068) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249700) (lf 8707691955289546227748) (lf 15638249700) (lf 15638249700))) (node (node (lf 43432789794827) (lf 1008913531800387648) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282405043) (lf 864786790262095912) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 7231952413996934955016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 206715166064696) (lf 1099005865581412420) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 810733705035423876) (lf 1008885487810969616) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362543159) (lf 864790089736650804) (lf 4362543159) (lf 4362543159)) (node (lf 729175) (lf 972855590743834638) (lf 729175) (lf 729175)) (lf 3522869)) (node (node (lf 1286299) (lf 6715398552731947221016) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 10403037198) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 16375922726) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 7527136356769936703512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 738675561106538518) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 17181474884) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 810737553727979550) (lf 110511187435657) (lf 110511187435657)) (node (lf 15771984011) (lf 8265105201110486532124) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258696) (lf 1071984265065775208) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407344877742) (lf 1044926379995037734) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973581) (lf 123151745400899) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460757) (lf 1008911876090232872) (lf 134702859460757) (lf 134702859460757)) (node (lf 101553310987325458780586000) (lf 8560262102494514708488) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3449251) (lf 1108013059601662032) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 7896026197850478526480) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992472) (lf 900825483825446976) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311374549144) (lf 8707908119275567382548) (lf 119311374549144) (lf 119311374549144)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 79170071978000) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 7084261378811794538524) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1269840) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 127557845188696) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 123158389325864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154436111) (lf 7895990176750040891422) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 8559964864919107715080) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 1044936275599687736) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 702640709391581200) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 7896017207143898185774) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 7305649320498383061004) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 140753864867950) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 1008923970718318670) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 747680006884605974) (lf 1728667) (lf 1728667)) (lf 3178833))) (node (node (node (lf 1543626759) (lf 918817891968114712) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531652258) (lf 7084333436405832597532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 891803996086911014) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 17181818990) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 1008913530995081268) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362461225) (lf 7896071241543333707806) (lf 4362461225) (lf 4362461225)) (node (lf 1062970472097464460) (lf 7969732104954111623176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781943) (lf 7969885260326791331908) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556941829) (lf 7526983229984559317008) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925158) (lf 7896125293534955274286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 130851414065166) (lf 118211661586583) (lf 118211661586583)) (lf 3309861)) (node (node (lf 119307280490633) (lf 711652309242986520) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 10403020812) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 127554355527716) (lf 15101321375) (lf 15101321375)) (lf 3473755))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 819740899323330588) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745161) (lf 972886381565771846) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 8560172045895129923620) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723237347941498886) (lf 109956397858883) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308953267) (lf 963865983540641832) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 8707691939896383438856) (lf 53331750412365) (lf 53331750412365)) (node (lf 25502253116) (lf 134153706799174) (lf 25502253116) (lf 25502253116))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542185) (lf 900818886755680308) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401625) (lf 8560262105793049591822) (lf 5973401625) (lf 5973401625)) (lf 3522871)) (node (node (lf 1286173) (lf 783709903281045528) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668568) (lf 108863999754296) (lf 140752589668568) (lf 140752589668568)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 684626312694005776) (lf 1335435) (lf 1335435)) (node (lf 999886538786652302) (lf 900803493592891416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 85222218137622) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 129755660517446) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 918821190502998046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684927117) (lf 864777994169024542) (lf 12684927117) (lf 12684927117)) (node (lf 5167996939) (lf 76974940848136) (lf 5167996939) (lf 5167996939)) (node (lf 7449944145) (lf 8707908129171172032550) (lf 7449944145) (lf 7449944145))) (node (node (lf 1140957193) (lf 5829855753602429288464) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 1008916274136809512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9076842994153359736840) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 140753326932048) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145159) (lf 864770298527350800) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 7896125303430559924288) (lf 516157) (lf 516157)) (node (lf 778315) (lf 108861718052886) (lf 778315) (lf 778315)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 963849490866397200) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 7895918118056491204636) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 15838961772) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 17181638744) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797105876965343236) (lf 918829986596020270) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 7527082316872943042590) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386380) (lf 107761266884616) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 134706416615604) (lf 1107986671322398776) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161191059) (lf 7084252365015470014480) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 7527091332868290822190) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 7969876222341210996748) (lf 65426780905495) (lf 65426780905495)) (lf 3375389)) (node (node (lf 48932092846101) (lf 7084252369413516525592) (lf 48932092846101) (lf 48932092846101)) (node (lf 855787295240175770) (lf 738675560167014408) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101304989) (lf 882787995705966614) (lf 15101304989) (lf 15101304989)) (lf 3424597))) (node (node (node (lf 4765048839) (lf 107212584894488) (lf 4765048839) (lf 4765048839)) (node (lf 2751782949) (lf 7895990175650529263644) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 1071947981182058534) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 7305658340891777351716) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 900825483422752832) (lf 13758472325) (lf 13758472325)) (node (lf 532527) (lf 918821190637289502) (lf 532527) (lf 532527)) (node (lf 44535523106831) (lf 1098968478158979080) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986815065) (lf 972885277557784644) (lf 7986815065) (lf 7986815065))) (node (node (lf 86321931657349) (lf 783705503087001616) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 8265105211006091182126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 6125057700878335901710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227943)) (node (node (lf 972861642219094152) (lf 810731499300388888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 882790748511567884) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 135250937036836) (lf 1843297) (lf 1843297)) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 900805692213452828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 7527136358968959959068) (lf 3825541129) (lf 3825541129)) (node (lf 110514274869385) (lf 1107994370387132486) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 8560262117887677497380) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387271) (lf 1008916274136809539) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363464596172608782372) (lf 918833285130780712) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465225) (lf 7969876220142187741192) (lf 5436465225) (lf 5436465225)) (node (lf 17248936127) (lf 8707908146763358076998) (lf 17248936127) (lf 17248936127))) (node (node (lf 84023517546404981246148614) (lf 8264925050528321617936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 7896125296833490157620) (lf 3825639465) (lf 3825639465)) (node (lf 729161) (lf 108861583835156) (lf 729161) (lf 729161)) (lf 3375425)) (node (node (lf 1279055281468424204) (lf 7084360455804573614104) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702584) (lf 1044920335231418382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 129754720993336) (lf 843811) (lf 843811)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 8264952076524132401176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 108864805060676) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 107212853329948) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3154468875) (lf 900805692616146972) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 16375832656) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 828753596270444582) (lf 15906726093) (lf 15906726093))) (node (node (lf 711647915559436422) (lf 963882483530252364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322573477) (lf 900819985864507432) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 7969885227341442498568) (lf 6510223437) (lf 6510223437)) (node (lf 17248821441) (lf 1071975465952673872) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985504407) (lf 810727102998806544) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 7896071254737473241142) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 16375775252) (lf 5973286937) (lf 5973286937)) (lf 3178821))) (node (node (node (lf 1089541) (lf 107212047712272) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 963853888912998424) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 11141341222) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 14496235600) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 1008893184392585246) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 129754989936804) (lf 1008893184392364062) (lf 129754989936804) (lf 129754989936804)) (node (lf 15772246155) (lf 8559928836122088685576) (lf 15772246155) (lf 15772246155)) (node (lf 893009) (lf 882806687403638840) (lf 893009) (lf 893009))) (node (node (lf 79724123619464) (lf 7084234350616960499728) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 123151745400872) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922882973764) (lf 101164465455116) (lf 186922882973764) (lf 186922882973764)) (node (lf 3326217) (lf 1108019663248212056) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551489900678) (lf 8265042144118633463824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 8265060189303468556360) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 130851950936086) (lf 1810643) (lf 1810643)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 711652308504789016) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 864776894657396764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 747687708499165220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 17181769832) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 864790095440904244) (lf 10537246859) (lf 10537246859)) (node (lf 131404458746023) (lf 7379517371482252951582) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 129751499767816) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986896951) (lf 8781695115361749106744) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 8264843985735028801552) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 864786791201767470) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 8707908114877520871436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359007)) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 85221278613512) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 8707908120375079010326) (lf 6510338127) (lf 6510338127)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 89620666974236) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 7527082315773431414812) (lf 2751782921) (lf 2751782921)) (node (lf 44535120437257) (lf 1071957876786708536) (lf 44535120437257) (lf 44535120437257)) (node (lf 860201) (lf 1098969579549671460) (lf 860201) (lf 860201))) (node (node (lf 43432789811215) (lf 105558351306816) (lf 43432789811215) (lf 43432789811215)) (node (lf 532497) (lf 8265105202209998159902) (lf 532497) (lf 532497)) (node (lf 100949364644900102929465414) (lf 8707610875103090622472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 206716105719864) (lf 8707836088069808390212) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 810733705035423890) (lf 918813493921382416) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 828740402130911246) (lf 1777753) (lf 1777753)) (lf 3457327)) (node (node (lf 237595) (lf 963853888912687128) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 134150821609484) (lf 12953575607) (lf 12953575607)) (node (lf 193520556769360) (lf 127554489745446) (lf 193520556769360) (lf 193520556769360)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 10551816850382935736334) (lf 7896026202248525037592) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 1044920335634071572) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 1008913529384468508) (lf 84122371432581) (lf 84122371432581)) (node (lf 1925291) (lf 7896125283639350624284) (lf 1925291) (lf 1925291)) (node (lf 972888033719779464) (lf 1044953871208480856) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449731119) (lf 8560172046994641551398) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 117653516173347) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 918839882200645672) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 1044909887320621064) (lf 53331750363153) (lf 53331750363153)) (node (lf 3219847) (lf 1062977062656868432) (lf 3219847) (lf 3219847))) (node (node (lf 118209782161559) (lf 7379517363785671557136) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 7896125297933001785398) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 1044916484390387732) (lf 123709622395033) (lf 123709622395033)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 6420178592157042720796) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 13288128539) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1998928) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 109964249595944) (lf 11476787339) (lf 11476787339)) (node (lf 129754989887628) (lf 7379481342685233922078) (lf 129754989887628) (lf 129754989887628)) (node (lf 59928551710789) (lf 7231799291609604079624) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8560181064089500958776) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731932296) (lf 7895891089861657165840) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922882859028) (lf 129751768203276) (lf 186922882859028) (lf 186922882859028)) (node (lf 3244301) (lf 1153051262549065832) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301653) (lf 963849490866487312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 963882476215320652) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 6125057705276382412822) (lf 1827019) (lf 1827019)) (lf 3440975))) (node (node (node (lf 1543577607) (lf 819738699561877528) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 1008892084880736284) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1071946881670430756) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 17181802604) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940485) (lf 963869282075697204) (lf 9731940485) (lf 9731940485)) (node (lf 1071952929991475342) (lf 7379562407478526738462) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 17180983304) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880247) (lf 1108019661100728376) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 6715326490739862650896) (lf 1946361877) (lf 1946361877)) (node (lf 135802505322663) (lf 7896107279136445759534) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 101164599672846) (lf 135804250415303) (lf 135804250415303)) (lf 3522847)) (node (node (lf 119307280507017) (lf 6715326495137909162008) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581245) (lf 698136016963354636) (lf 1581245) (lf 1581245)) (node (lf 6375989279) (lf 108862657576996) (lf 6375989279) (lf 6375989279)) (lf 3359067))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 7084369465202851627036) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 1044942876092203076) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 8781478931584518651940) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794823) (lf 918844280247222339) (lf 43432789794823) (lf 43432789794823)) (node (lf 12148170899) (lf 900815587817930792) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929432590) (lf 7305739390291907379208) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 3113068) (lf 972886377069412422) (lf 3113068) (lf 3113068))) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 7896071253637961613364) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973401625) (lf 1044913185855504398) (lf 5973401625) (lf 5973401625)) (lf 3359031)) (node (node (lf 1302683) (lf 7084333434206809341976) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 738675560569667598) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 135251071254566) (lf 123709958095064) (lf 123709958095064)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 864774696573861912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 747682760361295894) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 13288210502) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 810734798842003486) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11476967565) (lf 783713199668396062) (lf 11476967565) (lf 11476967565)) (node (lf 1044953874296242312) (lf 134155989114984) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976937) (lf 1107976775717748774) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361898509) (lf 1008923970718318659) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 918844280247222312) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 8707908112678497615880) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 140753058463824) (lf 3482023) (lf 3482023))) (node (node (lf 100615985488007) (lf 8264961079325340647440) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 7896107289032050409536) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 1099005862360186900) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 79170072240144) (lf 9463472261) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 7379409283991684235292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834058006599) (lf 14496235547) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 129756868477016) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 810743593928343587) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8264925058224903012382) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 90169080578056) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 1062950674377605176) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 6420169578360718196752) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 8264952088618760306734) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 7231952416195958210572) (lf 65426915254295) (lf 65426915254295)) (lf 3244303)) (node (node (lf 48932092846103) (lf 6420169582758764707864) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 698134917183275016) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 8560036930209727168534) (lf 1663131) (lf 1663131)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 7379481341585722294300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 91269867634726) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 16510779510) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758505101) (lf 864791188510081078) (lf 13758505101) (lf 13758505101)) (node (lf 3154452497) (lf 8265006123018195828766) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472097415308) (lf 8560027915313891016712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577650871) (lf 8560181070686570725444) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 711647911196475408) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 8265060175009817395246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 16375726094) (lf 135804116164759) (lf 135804116164759)) (lf 3326245)) (node (node (lf 119309428007061) (lf 7895918115857467949080) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548445) (lf 738675560435449868) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 129753378816036) (lf 1827031) (lf 1827031)) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 864776894657355804) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 7896026204447548293148) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 1044943975603830854) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 7969885242734605287460) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 109964249645128) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 1008901980485435432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 8781478916191355863048) (lf 5436465229) (lf 5436465229)) (node (lf 17249001711) (lf 140750776565830) (lf 17249001711) (lf 17249001711))) (node (node (lf 30238650327059) (lf 7527055287578597376016) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 7896107282434980642868) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 82473304375316) (lf 6510288969) (lf 6510288969)) (lf 3359035)) (node (node (lf 33537050976269) (lf 7895990173451506008088) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 891797947900542990) (lf 1564847) (lf 1564847)) (node (lf 140752589652184) (lf 12348686392) (lf 140752589652184) (lf 140752589652184)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 878287698908119056) (lf 1597579) (lf 1597579)) (node (lf 999903581552459926) (lf 8265042148516679974936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 1044920335768289302) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 130855172161606) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609030) (lf 918841536971112478) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906349221) (lf 900806791724859422) (lf 15906349221) (lf 15906349221)) (node (lf 7181295691) (lf 630578719991365640) (lf 7181295691) (lf 7181295691)) (node (lf 909417) (lf 8781695105466144456742) (lf 909417) (lf 909417))) (node (node (lf 44531361882121) (lf 684626310882066448) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 112155421147176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 1153049057083326472) (lf 16309182611) (lf 16309182611)) (node (lf 3178761) (lf 17181868112) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 7896071233846752313360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499739) (lf 963875879145553984) (lf 499739) (lf 499739)) (node (lf 778267) (lf 10066984982) (lf 778267) (lf 778267)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 1008885487811190800) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 8264852999531353325596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 15973179502) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 129757942218856) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474236461060) (lf 95662746656814) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 61026049777679) (lf 810734799580200990) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 108860778528776) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443654324) (lf 8560262128882793775160) (lf 16443654324) (lf 16443654324))) (node (node (lf 12013723795) (lf 7379400270195359711248) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 819750794927980590) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 972854491232206860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391773)) (node (node (lf 48932092846089) (lf 7379400274593406222360) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 8560172038198548529174) (lf 14832738461) (lf 14832738461)) (lf 3473749))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 8264925057125391384604) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 1107976778201088038) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7969741127546529169444) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758603405) (lf 918839888039215168) (lf 13758603405) (lf 13758603405)) (node (lf 385041) (lf 7896125284738862252062) (lf 385041) (lf 385041)) (node (lf 52232238784527) (lf 6789149491433807593480) (lf 52232238784527) (lf 52232238784527)) (node (lf 7986815033) (lf 1044942872669454404) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339658901) (lf 810727101253877776) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 8560027918612425900046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260711)) (node (node (lf 972878684850667668) (lf 819738698689347608) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592287) (lf 891797947766325260) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 17181212708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 900827138327379996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046897705) (lf 864776895597117468) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906183) (lf 118757658394704) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071986469458493610) (lf 8707908128071660404772) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96217938927759) (lf 1008916280780783688) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363464596172608782356) (lf 98961281417256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510223439) (lf 8560172030501967134728) (lf 6510223439) (lf 6510223439)) (node (lf 16577847519) (lf 1099005865715630150) (lf 16577847519) (lf 16577847519))) (node (node (lf 87421443301523) (lf 6715425569931664982032) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 963869282075787316) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 9932767252) (lf 5973286937) (lf 5973286937)) (lf 3408193)) (node (node (lf 10478020865789331144716) (lf 7379508360984463310872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197744825) (lf 1071941932995690510) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 130854232637496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p30851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110a843c62d0cd506fe1f98700834f069c6bd81bb1bf1069e0dc81bf1b01068e0d380150345421684290871baa09dc6fd508784f60a0c6e55085998a32ec13c8cb686c70dec1b183751411420e1c3838313f91b0e3618d811bf206bc6d046c38d8635ec0db8d768d8706f40d88d9a8d7f1b0c30286be9ebf006c0648f5ea10316ec26b433f9f9e41f219cc33f06720ef212dc3f107ea096a83fc5bd20fb174c2f7507b87de0d4a83cc139034141d62819074a0ef3ad475c86971d6d41d6074868f1ae12ec628185130a162ec2839cf131e121b8c75d5071827205a27c1c1ef1f0616e2837c7070be941b61f48fd09f9f105c2dd84328bef0f3c1f68408843f3f3c10f45f58bee16942fa477190021dc2835c4170c6e10ca834c2a7055e0a34070420983da0822833c5d50bdd419605480e0a0c707cc0f680e0a0c302a4083505f84620a34012504580a6411282ec3290491416e1f48402a0b3005c30e4f278c9610e620884389d9f3b3c3718f26a0af104402e843aa0ab0bb41de5053875e0eec1525051808e0592827c22f0cb21872826c7590e3d412e0a0854b0a41412632c806304ad1d4e0408753208f202439047b5a0561ed2822c4110872410e04087918f22201c38f5041802a006c083503f85160b2a81ec527207720443dec8010f79405e20b8487007a10c2621c5dd0e110c1e318868b060e132c37b901720761b0c1d783bb18861b7c15283110d52318a81dc631206230ea81cc4850cd540c6326866c899b292c27f8a4e860f18c434584cd0d660c1c1459030a06f171c2ef503587ba0ff2406c3c307f91ffe40886e90e2b1c543ff4713901a1c4c3fe90338cce1bb2818c6bb0c1a1a52817c6ed0ffa40b6389880d0ddd108e2078422a057201c3c846fd8dfa379c12e8dd48dfb09d41348dc88d6716ac2db84d0860f133437e8631060e40aa11bc225046d0c1e318829f077a1acc18386bca0570a941e986c28d63018404c44cd8df618c434584c5099a1ac435d860d0cda4082814c2cb0d29409e497892502f62472812c3c90de1408e326866aa04330d43548c3aa03f310c61c86dd18754076207862108ca108a80dc69505160ef280cc6310d75405e31884c1098e1bec358c5b90d621aea80ac6b10b7134866908121022a3542690cd21023634aa809c13902c940462ed83f90e053d6e1f88f5aa01f175c36b8700a01b07a41f181710425402e0f483e501e20852804c7e50fce1e02803c1ef043d10362e9870702db0fb438141678a8602ee3e3874a800b059c006816c8007001400184b30175102e116803b0c720c4411f40a1881a0ea4205409f8142002404f470f808e10b2386c0070e1e1c32802c67b0951155e2ab85b8889701bc225473b90021cea225c4190ab2196c225500387ee1c12800c62d08553ffe31182369ffb08bc1a082589ff708bc32982569e2b18ac3364f0b85ea0ef275ec2ed06a93ace7858eb31d6a1b7475e4f0b9e163c0c3708f149e171b8c36f8f0a9ff3006c0d04ff7827206927fac417045a01240124ff388f63f927f8c633098e10ca7f7c28b05493fb65ff85b89fd718ec024842e8f1b1f6c3c64fe990121d4a7f3c36113b93f963288fdc8eaf04ec1de47118e221d5a05ac1f301693f8e0588106888b10642224fdd8832111a7e9c4191fb91b0618386390d661b0238dc74f0bca1c6c3f447479fa61d1a7f0c7170e993f7e12d86590cba1c127eec65f088d3f6e32e82589fb308bc12d4fd7827e067a7eac139033d1d0e2de87428f571eac7e9c8190fb93f4614582d09f9f04fc1de4fcd8cb63f2e20c844a9f933edc2f24fc78832197c2254fb183da3ec27e2c22f0cbe096a7e1c3d108111cbe3fc872e9f5f07b47d74fc190321eaa7dfc6af0d753ef62dd84d08edb1c6c3b64fbb90121e227dcc65f04b11f0e40c87c28f631cfc3ef47178e2e1ec27dbcf4f0fbd3ed63e1881910151f2e3f387ca8f8f1c543e34fb38f961f9c3b94fb18b7e3ebe1e882089f5b1e343ed87549f570f3c7c64f438b7e3d0a7d4c1ef03e6041a086c2e702193e9e1e486f29f4b1dac40088109f470a2c16646738c9e19aa338c6710c0219ca7d0ce011c761b8c7214f9f854a0ef411a82e905f93e7638c88149f3702dc3408f8c8fe71c5c3f94f999e9e3e527cbc3cf08053e561e386f29f270e3c7a34f9181b608227c7c23104660ef27c6c28b05553e2e25285b8931f0b9c4c74f8980be026c00581068e3b1c743b7832e9edb0f6c7b64f879ece0ff27c2c77f0e7f203c39f4221820608827c1c141043d1da640787689f03106c20e85b89eff15b47bec5190a553dee28c85429ef30c047b44f7785ca2c327bac2e712513dce173893e9ee30bb47b44f6f87be3db61fe8f6b9ece1bca7b4c28b07a60ef20fdc1e703f53d9e7a7877e9ecb0e141bc89fe9ec70f547b0c15f040d3d7e104820507aa05a27aec2eb065d3d6e0f78187043d3d66315866a9eaf18dc2184f558ea21d664038758821b0b744ba410b8216004c08647838e361e0a3b3c7f50ecd3d4e09c80249ea307bc1104f4f901e20327a6c05f020d3d2e3be8f4990321d1a7a3c3cd08053d161e982a69e8707b406f874387ae082238cc7190e853d0627f8f3f8b8e179279ec6130c1607bc10f8189030e1b6a103c1ed040d3cee0f383c303f53ce60f485c907be084a79bc4a3099d) (ReplayFast.packedGroup 6 0xe73b800d00c2374485591070342069404f8dcd00060d441a081350d52357a09ac4dd1cf239ec36f8e68800704441068039006e00f40138dd11a96137426c84df1cf2312c69a8e711b163974051840f203a089c02b87870f16001c399872f026e04d400180f303ee0aec15e82c69b9b441c0308e77001a06940d083f11ba200f401b8fff1a4b37447a885a50b5e13445d28dcd09663492883d0ab1ba239dc01e80371ffe045e0478117134a352c26e8dce822f352c08b8d249fff01847ff50ab80c211127ffc4451ffe39e42328e709cef018473b809d039a372a84bc057056a19041234e77a12e39da850c797216939de73b8dd0a13318a43354e7780c211146e98d4b1cee373c26e8ba90a66377458c835104ca372280ec4b320393ffe22c844f1ce93f7e32582b50ec71d8c793442f8c6610ba7c8cdd508b2373a73bcdd308ae373a739c0c100492066897864b056a1d8a407c3f1101317547a848078e0e0282400c5bd04091d7607a875d048d1d8e3cc8763048d1fee13f82651cc11fe632c82568feb1fd473b844f1ce51fd623184571ce11fb632884488fd73e0488643078cea0c1a3f3c22f1fbd1f9602691068fb7014485547d980ba42823ebc41121311f561128ffe841f07a4107421583d208523c2c5bf1f2108e6112823883fb079c0fe41ff83ce07fa0fcc1e703f1085e0f48216842707a4109421183d20842125c2270495091611382448877104421d4247844e091a110c3f50441029e3c280a68eeb1e143ba474f8f0a1d3a3a2c7850e891ca63f387288f4f1f9c3f2477b8fce1e9a393c77b0e4d1cc63ed87308f4b1fd43d2479d8fea1e723b5c8010ed51c2e407870a8f43203c3d0476590321d923b7c8190edd1f4e3f687fa8f6f1fe43db472d90121cb2003c807000d17fe3f585fe8b471f642d147d18fa6168a3e7c7d50b451d963e785a28e531f5c2d1470b8fa2168a144c7650511029e39480a6800f1c2c003512f8c96017426e8438a25b195c22150f380b243ca895c5bd20cd42360ec908ca16b017485a434f88be0d3a191c4190645096e117825aa09308bc824504b883a412a793c05d1e4d401620d9004a017173c805470f882e1c3a894c3e91f2d3fc620b8ff0a003105c8004ffd80da3ff23a1c1ed0e8505160f8814484af08bc12b4255845e0952254c41b0951080e0f68202840b07b4102420b83da082a11fc22d047d094e1178252885b105c2164433882e10ca224c41908910bde11982f68a431074290421d83de0872111c1ef0445086e0f7821aa24f0f2c379442f882e10ba215c41708550d460368350a1ff196c87f50b380da42ca807c3f3201d3f160388fc49fd7105c7f55125876e0ecc1aa5123804a183c12b512182fe009288fc0f700490abe18483bc85530aa41d682ae874f01947e542c78b460e9c16387d6a23b0a8c1de511b80ca153e32b8fdc86b7120420c854f06b5434e31990d29ee317542cb477987de3dc2163c7e70ef10966031822f2092196416282c704b1446617c8168a22f018c86347638ef61d8a88ac4a509a9096612c9113866a0ef2888c03d090e425a7edc097001604221a8c22f06a23f6a887c22f0686197412a4f5f8b7e3d7a863c22f218d422632d90888f77203c3dd510da02a16e40a085209f8f01c47e34249844e0922885c113010144263188fbea13f089c84f51078c8242aa882c06b1f95431e32e90c6a20719d434551018ca211347ee50ff883201bc2ac8448888f106403284468e67201c39950dd83a2437287ec1d500720272856c62d215943ee226866aa1f3174c2f9477790321ddc1d350398c5a40e287bc3d3064142ae11382672155432632790c8a1eb122c33850f38c86139421c50f18c261a52877c4190ca2120c2234fb9845e3ee2876c039012d43ae861855a8863105c21850e981ea1cdc3ca50e78cda43963018694a1c70edc16550c9a1921b6a870c64f1e29437e1d682caa1a7105c02190d2a1bb154c86dc34503450c36189839a86070c3418183bc810f089c043417d826605f2308c60f0c22009286cc3370779435e1588108a14310441959099216a1e5e8508796a1ab1064314804308f6434e265842ea1a3132426185b8a153154c0d2434f80a642a21a4c349069e0ef2867c6510cd94336328847b210d432e2428670a1931814336505d8c5219b2043c64920b902161fb83bc800302140008086a18f0d0c12c50c58cea1a527fbc1c91fed42b620b90aca187193c33645638ac61a2a860c629216d411e39f87488f13411c3c450bf844e19241958248a17b194485dc41908fe111a856c047215942e631590b78ca619b285ac2270c960922859c6531ff942c61178258a15f0fe42ed8700a15b121421850ab856a091a854c4110c8e14cc21d50a787f242962ed90069eaf002400c8f56a1471b6c32a840ca1431f6c3b0454d8b5e133a2a5c54d0a9616e284fc2b7048d158e30986ba8ac315842d685629fa701c47e9509d8c6e405a84dc4171ead423e195908ea133191c29e843a8e4b1f6c3925097839e018404e435b8cb60194224435986b20ec41ad508f844e423a84ac3ed1f251d763ae87378ff21cda849c00d0012067a848c0090341423e320805b0491110e20c84428e731fb439c508d8916027a191c06b088d0c7e19183ab063d422e2e885ee9f7301c47dc50898a9e)) (q (ReplayFast.packedGroup 6 0x1bd291bc6d7246d2d861bc836d16c1449689282cca49b06340f0524b87ee1c0a924cf4f224d491e2de8f62a48b035410252438ba2162c2f7523b87da1c1c91d42558cba0952920c0b7040548fe17483bca47b13fc4d251f18b7a0f4410383ed0e0e174c8f88406a4770f341c78406a47301a41295213a426204291bc18f06ad48d62e985f0a46713fc543523182be080a917c3e91f2548b63ff9126a4571c1c87c5227816e489a914c06d04a53e967d282fca44f051c101522585d60d9c17e52238af2177a910c0d51f61487e2c086e8a43b051c295521b8af214aa90cc49b0979485e28c856d0a8548562e98704a4271ef4295507b849a41ea908c6850de939a61f38e68a41f1e9c401520d80c2026a905c3d701a6080c0ab815d0112417c8f052098b7617ba902c0cf2409481e14583f705a148160618024a4070bb418e52018f7a1264293841f09a147fe31984308e531ca440a51fd8eda1f028fdc3f71ed1469e37491a70de547e637a877b8ef612e28fbc0d7025d47d624d84b8a3e7199c37551f183ae17c28f7c2eb23b30f248ec477187c617340bd86c9042e0cbc3b8874aa3db196412a51eb8b7a081a8f4c06905a1478e1eb91e2a3cf093407e82caa3cb1d143e051e38b7a466a8f0c0d304060aac152815d23b5477e2e780f1042d477615291db8c6a08fa8ecc2ff0ed6204437951b1879e46c28ebc5d10b1617c28eac49b09d9474e26c84d4a3a3199c37351cf80d200928c9c6052325473602f810ea39720548e4c7a70bbd4696095812f054a017c8d251c786261afa8e2c5d51eb546b61fa91aca38715c42f351c18cb6110a878c3cf21e146fe0a681faa37b3d3c7d351bb864246e61db82a6a36f0ecc15350f187da1c1c20450a3a146195487851b587da101a8d9c7bd0a4d46c61f48408a35f16f46a541ff82a607fa8d6c0ff101146ae38383ed1f8546a63298254a34f1c5440851a5807602728d1c65b088d1dee3bd8814a34320448cfc7150dd9467640987a50979466e0698208a3330a948cbc28f0d15465631886bd2327184c3454f4787ce0e247a34faf8b7a3eba8c8c5bd0411463e0378444a28f189c8a3518d838e41e28c5c92d124203c448e4f5380ce3d4a8c4c64b048d461e8a3811d0ea5461609d82f69f2301a47c851838ba61c022a7c06b0a9d39de0348e76a2d71834878463b8c7645aa8c0c761089a1c940405163808a458a7ffc6271ffd45fe2ec8f50a2fb18bc818511f8c76012488f517b84ae1de485851798f8a14fa8bbc043085945d623c8430a2e718ec0248432a2e30f9c7c9510b80520134885516f808a0c5c8a2516d862208fa8b5c049086145a63138236a2cf011c84d5165884614643e7c4bd0f4a1f3a84fc645213d458e3179161861e08fa8afc6270845045e3138116a2bb18bc336411f8c8600a408f84db2089456e251867ea2b30bb41ab515781024134123466f8ca211fc337515580da44c28a9c33d0731454632f8256a29f18bc85b514d800e1cae39580bc8d63073c358514b889e015a8a4c03b01353f6602f812501523f628a3c033046d451631c823ea28716942af514187a63e3289fc0d709a544f60c18144a27701840e6809ca27300ec0319130a26f16b42f7513580c2025a899c4f5125944c6329862f223f42c412b8779047d446631d823ea21b018c04b510780ca120c04d50f380ca43ba874c03d0912026a86bc05f012d42ae0af83d5203b16fc1034fff806a446411c4fdf8c8209bc12344d78e120ffc38244d389a616a426b47638c96017415b84db0ec53f66325805d0eb2435c1234f9185923dc632c8fd89cf704e488f90789cef0b243fc4e69871a100a732c4ab0d1539761f384049bb7178c6ecc70b0fbd016602c90f3057243a26ebc2ed0631373632e825685270a4c30e4003800637446e686531e2a376a6e7c2b912f1358e305868a9ac30fac20440039ba2000c35486a70d42357c6b08db11ac5000e6e880030d5239846e886a70d42398c6d88e648007374400186a70d4237646d88dd69b5f19348624003800611346d78dd100ae09a46ea4daf800636bc6e88dcd8d5237526d8c629206136be2418dce9b33199c4a44d8b8cce27926a4c3f3077934d639f8f3a960f0cdc0d248198cae3f2a02bc05710310af61fc81f78bb63d4209bc5bb099d000e15e800300c6027c04e80370255000e33881f71abe000c6a48137057a2c1a0fbcdd1000604dc15d8d35057a1bf40fb4b078cce07de58381f713c534d66d884dd1a69278e4f18b1b02e62a7a583c9e3163605d458347ed80c6027215ecdd1057a1aa43f642bd857a0aec09b867103b237446e784dd1b962c6413f8dd49a970f441034d359b5e015c6d88db304d23f7a692c2ef0289312e4c3837913392ea61178659216200943fdc2f302891fd63fd8e6b04d2396a3f6c6711abd1e1e2fc8422857b0af46a544df8bb6087226cc5af0bdd0af615d82bc858f175410e42bd9ba204dc0018dcf09ba2ea46e78dd30a6a366215dc065088907de1f8821a826f19c46e8813700ca3e4209bcdd1088a3e4209ac4a50169045e25984228007000c08b80611cee00340d281a107e204d401b803d1ba2352c26e8d248007000c03087ed1b9d045e09a806100061fb473b8037022e374209ac06100061fb473b803d001a37443fa81cf034206941f88f711ea1) (ReplayFast.packedGroup 6 0x16dc2d584d111620b8c471472f817e194c94d472797fa0ad462d466f988e0ad45f745f983e207cc20b803d0049047e1dd83b5250902fe1d783bb054a30d40f981f11fea16dc2d584d1045a01f401d8025017e2f540f981f1045a00ec0128ff5185a12cc22788f11162309c1348265187630a424591631872149460240bf883230c203ec3bb076a07cc0f7866f00fa2f1c63992a7017e321408f82cd18ae043c15b812917f213944bc411fa55a19bc08f8653017e0eec1da825718060b4205fd289255a19bc6d8811e80fb01f405f872709ee17e2393c1f103e64ad47fa92b68bf302fc33785f917be116c953807d09564a24956811f0c521c9c321910317c91c9e02990450872099c139827d0f322f645eb8bdb0e4e458c859807f17a206b45e945f9a55a19bc08f807d096617e494486a11b6231c22fcc3bb03e20ebc0f992bc817f01f41dd81f1075e07cc5db84b3257a2f0a03ed289255a19bc08f807d1b62324203ed289255a19bc08f862900fa113422d86a1204631e203ed2a725124ab4337811f0c5201f45ef80bf04ce42dc5ec40bf80a607c40f980bf17ae3fd495b8bdd01021c847dd84230d4217e45f2904509ba4a5c5e7407d80fa02fe1d783bb046a0a9203ec3bb075e0a9494492ad0cde047c31485b703e216ac0f98ff509a201f40f981f1045a07b405f8a4911620094022823b1772302a05fc267216e315203ec5b70b5607cc0f88ff509a200a495392ad0cde047c029807d0f261e543cc872d0f6e1c9c94c80bf010201fc133827d03561cbc26d814f25462dcc6038e7717d11cbe0f981f11fea08b40f78515174a2b74481848f0b9200942b385e3047649643ef8b7b073a1cfc8df407d8b6e16ac0f981f11fea134495392ad0cde047c944872f04fa16dc2d584d125124ab4337811f0c52259c094807d0cd91cbe02981f303e23fd4014872f0f1643045e48f2708721e1c6294bc989b613746d885b7077616c41da85ab0b6a07cc0f782cd25151e2e8b180530f1e1c9c040807f04ce43040d581f103de301c0d681bb182e316486e81a118be14c432392a48e5f014c0f981f11fea00a46308bc904ce3144608872100fe30243c5872f25322fcc73b86a118cd30260d581f303e23fd463081ef084617e495292a30a6230240d081ad183130467dd872d08464a642fc8bf3087239dc26d8c66979307cc0f8822d03da29244588025008a08ec6048bb982a62bf25b9cc4f18ce458c608411f97c62f2c6408c77254e2ee422d85b703e207b42d581f3023e31341168ff509a2124454288f1004a011411d8c0f02a62dca08fcbb900a6116c01481f303de09cc08f8081230e325439085f90e5a4a645fe9283021e0b2462d4bb980a6116c01481f103e612cc6378ff5189a09cc8c385f909ee4112337d2ad18764a24314866f0cbe19b2337c66f2556194420c81f103e6414c1168ff5004a2f0c0229099177211fc5e44c918d422f325e4c525179119be94492ab0c5207c40f98c9104ce09f45de8c511fea458c3378ff398a6301c2928c5899234a9c955928919222f6402890bb1fe64adc040871f0eb2427c6d88be4a17732445f084671fe62f72648d2ab2202324284cd0992511324695392ab25123fcc6d88029083207c40f992bf045a009402290bb00a2020438f8759213e31c46088525217a324285dd2bf03e607c420c822d004a01143288c53180e149485d8c58a57f00a495f8c5718a6311c8a38fad022d4afe014805101021c8438f8fe90eb2427c627914718e13fce7f992aba55a0eec0f883af03e62f8c5e58c8118b64aac63792bd9fea0a92955c05104ce047401484b308ce0204390871f1f761d6421185f90fb6091c9558bfca577049c4ae4c6584fa319295cc64f0e094a161669284a56f00a40178bdca56b00b40148bd6a08718a4811434f80a6410c1a74c9b8dee326a959d2b308da11cc63552b3978e11945e152b1809e3032957c69f18f14ab63548c34a5570ac494252a98d3e3212953c123023a2f82601c12f1f510166051811509ca0162600cc030dee3002952c05308754a8e0f881ed008a0592950c675209d4a7e0f881ed02c94a7611d82a4a5374174944461183e207cc308407d87760ed40f981ef0c9a194c166810e809f013c0d6807ca533028c08a80bca52f014c0f981ef021e0b245ec82670c964a0a94ac44d08e6153c63b5293a52631cc2388c74a527116c22f8c7ea5231a9c6e8528f83e607bc164810ea51b172492c417d809e06b40be528b821e3fb2944c3af07760aaa891c22f22454a1e94382b9056a3172943c5b70b6216ac2da8bf1056e3fb2942c1f303de043a814c3bb076a40a2941c1f303de043c7d482b10222455a826d04d01014a061ef83fca4ff49f42448bbd977a09741398bbe977b311c1338bbca4fb49f413a8269188d49f6626825d18b549ee0b98210a4f3197c038911ea4ef19ec2dc5275846208bc16552738326066401252718b321582937c4170836133a363c6c70dd149b61f885d90336401a935c497091e19447e5526987e2061c10d526789d2499638b87c8a4c717640c49006a4c30fc40cb821aa4bf039c280821524bb1d1c2f3525b8b6616bc2af5259842a495e3a385e2a4ab19dc2545253870e40ca928c5190ade14aa169c06b0ac90b3e16983b3059d48c61ea9230a49f14643b247298e52))) (q (q (ReplayFast.packedGroup 6 0x1f5202cc05902464aa202cc00100e64abc03f8c3d00a602043908fe90d3e1f5402c47238b9618843548423093645921dcc2a11ba1021e2658c6a80e730f4016869f00b30a84627400180b2000403e83bb076a01a4166807503de2f6a000cc3d0cea01f402c806700d217f403f8073010e000463b8c5b183e1f646288c98800317f402c807300fa012c004879900fe0ee43b0872501020004014802b03564a7c5e843b980fe17f402c8073010e30f433a807d00ce01a462883b918aa306c8478c7c877301f402c806700d201fc3548c57183a1f64644408780fa01a402582b1010e31dc62a83b91fbd021e03e804b0f32021c5f18c5b0052192c8ab408780fa012c3cc86a9010d0ee603e804b0f321d84392808100522f52043cbe118ae00a48268fde80e73044640846118e501662fe905300b231dc5fb807f17be30f439b910b0e421cb401480a30c6a1e641dc92ae80b3414c2fe807d00961e6403f805908c218fc03980870052020482287210e3e1cb481587d70e461a7c5ff472380da2fac34686a90e451f5e03e806d187a18d43cc80a309ba13943918c21077319d41dc472380961f5c6428c890dee322a043c63f08c201fc5e787230e3e40ac21c84dd17c101ce230807f00e600a45e78bd900ae2f82039c07500fa01cc31f846100961e6403f85b70b6216ac2da81ef01021c7c3ac902b087614c43ed8bf1213e42d47f6832503463004040871f0eb20d3c0438bfb03a22fca3edc46100fa012c3cc807f01021c7c3ac863f00fe118482284dd212e315a3cac6210845016603e804b0f3201fc5f18bfd00521e54040871f0eb2016460f806d18b6192c3ed405997fa2f8c03e879500b232543cc804b00fe00a4040871f20561f5c64d8c988f2b116c640473788e631ca39ac4e5208903ce5fc8c1d17c2315c391802901460ad40794723a2162f522fec07d076a01ac1dd807105961e6403a807f0bfa4a1c95d46459f921bd22fec3b500fa01ac1dd80710596212461e40f598ae0ad45fc407f987a2ef462f88b101ea0a8403e8071177a317c07a82a100fa2f94458806900da0eec2d883b50b6a0a0463b8c1f17fa17f403f8c8705a232542b28c99057231822fecc7709ba32021dcce65017903d61408273189901fe33a8bbd077216d4458865917ca3ff4140827318ee2ff460f8c4d0822014c08c8635054201f45f18019001200a4051904f047e0c3c1888c0f0d7206b4099910f056203d439a87370e5a1c343ca8723253217f4322807f095631bc2268fea97cb0a046324bbd992217e45de82a1177601f4036806f00ce36c45f28ff31e4e099c62a4ff384ce2fc2793c07d00ce0ed403683bb05961e642729287024e25e2648cbbd054201f42fc83bb076a07bc82e86510ca6193403982cd17b52ef62fc90c11779321e1dd83b5221e47a48634c6d8c5236c4633d0c30e09318e36b835c98bf17e45dd4c298cb24312609c18f03bd19ce0e380968bf319cc2fc90c1184d17e62fc8265185119ce2fc8c2904fe30ea2fcc5f903b219cc60990c72182407a611cfa9182b049403e4c138ce617e447186710126184482e46738bf2023403188e30c5236c433983b50b621c122fcc5f91826018c0308c1704ba30542058c22982717e40f881ef00fa00dc04e86110542318c60981a1033e0d1462f4c63a4fa3ff460a8275183d317e2d885b50906122c2ad45f98bf22f26004803700f91cbe0f881f30e5d1d760f881f30c2a185c01245f98eba17e45e4805f00c6019493e90f502de16c42da8c5e979317e43ae816f0b6216d404e809700fa04945e4927d0906122c62fc55d253e3fcc12e8002979318440b783bb03e216c41da85b503e608bc8638257004a0b4420c8565000609d46d88c3a8bf31d745e4809d0bf208bc93f4bc98c6605bc1dd85b1076a16d402f806300ca0b2c93f927d1b6219cc2b2800304ba4a1c62b8bf118aa317c5e48c618a7a2d62628c6550d291ede24486708ebb0a8403e805f00ca0ed41dd806305961e640f68c511b621d74943808b126e24844bc8bd30f6d314603e806311c51d761dd83af234a027a3a9c63922d903ce079871e8e670eec1d781ed03e6038402082a68c8b115421c45fb83e207cc11780710049138631380350ea608da15fc62f219d0916130808082ef0afc32284e10eb903ce11387330eb2091c12280f30bf605dc0034c478b1e162c2214c198c223f72608c45b25293026004810e980f01a40874c05990a427c62b4c0387961bd25f2c26718b92f767a583fc97b704bc0854bd796322bbc0788a9e97a72edc5e4c4e109ba31e25dcc07122a12ede2db85b10b5616d45fc8fed09b62fda5d2c4dd15e52dce1408c3a91c730ec1348c269163099c1408c5a915f03f434a48498cae43123ccc07d17aa045408e8bed00be2eea3c3c0350c4e1e648a340bf8f0e02fc229846918e91e1e6348c6f08ba31b205fc0bf18ed1cbe3038609004902fe2288c8e80fb4a24397878700fa36c4640407d80fa02fc11785f90f0e31ac5f0872f03e207cc73b8bf9022a414c01d8025083231cc229884904fe318c2058c86909307b44358827115e025442487b7829e4a8c60647999f5a108a3c5c45908ca31a2397c72f0f0e321434f8c808f0f01f405f822f0bf24a240f881f320a618d401d823f0c2200948588f470f0e30b42598bd48f0f) (ReplayFast.packedGroup 6 0x11345e4807d0c22434c7ee811f985a30e42288c3081e702fc026807f01e62f240f881f3023e009420c83b91165047e1da822f24ea22a461382b517d903ce1dd85b1076a16d40f780650116018c03080890596157457789e30bf902fe5e4807f187a07c40f980bf089a047c03e9063054212ac26581e5045e009461180f3104d079608f807d03de418408f807d179230f415080bf089a418c26581f3095601fc1dd81f1076a0b2c07981e50cde20a4415802483cb01fc05f844d187a2f2408f807d20c612ac26587110c7e120c3208c6e81e7079431f80f2823f02fc2268bc9009a01fc61e85b10b6a0194031808d00be01842ae811f0f32418c15084cb0e22000a08fc3b507760b2c0f7895d123e25244b581730bf902fe03f804d017e01f43cc83b500c60eec02f82cb12ba047c0328727062e25922fecc17056a2faa18bc0f508b211bc63a411f817e01fc61e904300fa017c1da806307760b2c9438316817f2f240268c3d0b6216d415090d30bfa1844025806500c6017c030855d00061c4405f864d023d1c4683184ab00fe18fc38845fd987a2f2486985fd013518fe313863e8bfb2f248318c3d0d0e012c032806300be40a408f404d8bfa0134032848117923062391c0d70d1501360008bbb009a1c8c61e8bc90e5a01f48698735186230d439b84dd18462fb239bc1f103e623cc47b80248e6b1e2c639845318d51cb6026872d0d5231ca396c05f17da01fc391804d076a018c1dd805f059607bc5eb8c3d08a6116463587258c66405a026c04d18751c8e026807f03e207cc22685fd17924ab463b8c810e461c9462d822f004a308c39a8bfc8e4b1c8c02b8c2317f91c8e031805f18b6015c5fe471198d231ac629805717e919063548c6a8c7f00d439b45fd80022eea1dccc35186213745f6404d800219c4245848500fe1904026864d07710c5e3cc895c823f01fc18b8c3d0542047a18bc5b70b6216ac2da8c5d18e2321463c914b1fd9047e94383bb076a0b3408f80f303ca013c3a88759213e301408d8bf083cb31ac08d8bf481e7374408d8bee809f00d48b4404d978a2f1c5e68bc3177e113c3b14001987a0134000804f0ca61c8a027cc3d000201342269043009a18fc94981e501e60adc02741e598aa116c62b404f987a013431f80f307760ed4166844d000201d403f871121a642b403e87990096047c094806703ca1d84392804f005200ac5e841e5a13e301422d8c54809f079422d8c0b009e306a0f2d2b11839047e0f7810b12f22f4c5db84e518e503ce63c845b190901ce0358fa8809b013418b8c30809b03cc08f800100fe30f420c85fb21aa17f40268fa9022201cc616841903e607c4012822d09c23092026c419023e17ec0f28051009a2fc20f2c3b50832047c2fd83bb059607cc0f885fd004a08b43ae80f3000230f486a865100fe1a540f245fd81e6000461e90d50832047c2fd807f07760ed4025806b059617f415081e48bfb194486241e583ca17f43508c6b180a00bc82645fd989e138463840f38bfa01fc08f831700fa1e64079872d009630f4000862900ea2f7c01480810e3e1d643c7806918aa427c8818c788f1f1e641dd83b517ee04a46d88c7917a60b446e740f38096006463985fb00de01ac079472d8d6600043c790cd062e000461e90430e591e3e3598317000230f423d8db10e5b1a8463c4317823e07c40f6872d005200ac3c792b517a205ac18b8be68f1f1cb40168c25054230f2396c7d7000201fc320805307760ed40f782cd0e5a042c08880810e3e1d643c7472d8f2610d40f29045176e2f4c3968c5683cb048c0f247d7987a36c400047d5803241623cac075025d1e4e321864b18b91e3e61f909f184d1cde2118fad046d1cd626e88b28e4718a487d411f8002047c320c6530771047e391863f001201f461e80010c5201fc320800900fa010c6298c5508aa009c62e811f0c862fc408c87348e4718fc004807d187a0004314807f0e461cdc320c6750c811cde12080270012047c3968bf717f21d8c5ff472d80a2090408c80810e3e1d64815909f180a44bc63c4723801201f402187118e2211542338c728e2331a422d8c6a8c830374345463f800219441dcd05d1879016602c8923029e24e202cc15302a2246a000c075187a000402c844d21a64acc61d4087845a010401240599876000461e86a900b200b41dc40598d52016403f80870c7e012c035872318ad18fe04386a900b218fc62b80510c821c42391cbf9023241343f2471180fe30f41dd83b510924a0c165463f8d524aa2043c6a900b2021c9548071251e079608c8bf8810f01fc02c84190bf6000402086a9010e1c847f487d51ba1021e0388081010e4a3c9544087809a2fe2041c151047101ce0288c2680b3000461e805900e6009c017802d0106132c616408385423124319843280e701fc61e81ed03e6020c35481e50222038404382a10f1e01cc6e841e58d5201fc61e8c7300a602043908fbb03ca021e2558795010d079603f805301021c847f48fbb187a19d405b82a10faa079462486330d15020e020803f001201fc06780831fd21f5461240838e2207c40f787210f2602040418119035630c431f843b0a623ea40d08be9035a2faa388c1f303de014c028804d18aa2fdc164810483cb01fc0f280530c7e0204822871f20561c8c21d40738e22)) (q (ReplayFast.packedGroup 6 0x9441fb8be497ff0f2c1da4bf78502099c7444be585ce09441f68bfe84a32fec128918918a608bc8a8828b07a6456c5f2860f0cb23b042fe82a5061e080a5f2d18922a20a2c12890bb0712314c6108b73a162018c5d88cc102323542128cbe52312314c8a883d302222dcc32c825120da41847c6868117ed2dce8a88be5022246241c48c53051642c461d801900c646347d69031209e2dcc5dd4be5a2a23ea46294bcb9ffa308410d4bc197ca2f2c13f8bc09f5307bc145904d0ef245ec610806d09bd314e8c48389071e45d48a8828b05963e8c1e981110d221a4c7d4801900ce466c629823d0dfa41741534c539f4640c44718c52a3372a9c58589e9164e05c42818d9ea31b002400983d3047a0a9c152868901c13eb65538b0b149e2c9c1f183cb17ea3eb43a44fa985160f4c0838fa920c2007c152823d209d45d68c4915105160b2c080810303de3e8c1e9904d1d823da47c78bef0602417437e88b522ea456c0125189a25245428c3c2ed06a545d614583d3116a293c8278c5518293f7e1e58fdea2db15d4376516985320ef28a8c2df22a1459612e8cb6a2bf401c0338f50a2b70f4c0b180d90405455e04b914b0072080a8a8c2e515ed452e01b8096a28f01840cf4c67a062319a89ac3b705490ab6314862b055944be02f809b00160412885d09322694406880827704d63722880ccb904be32da87dd0fb04da09ac66250fb9bce0a0c65c50bd9c6e38e434b8e349fe7090c85e4c15879607d460a8f9d1fe53f6e02f8fdaa1cb01840d250dd806e0a922b1c23d0ac543560318dcca19f0b441658659218f018c85850bd86e237827b8c0631ee1413e1fb904ea1770f4c80e80df061e0a92856c3f51ed1427e06c82a49ef715bc7bd509984aa3f14129806d0ac1425e1ed836b07f9423e3848e04a1130bbc09c8318a0c70edc19050598dae1c12829c18903bd400e3499002a09f1a4c3488c5298df1994376464187e60e2c17681870c820d5c32e8c6ea09b0fdc34982cd205319745f447e787f2176c3f3502383a2401a80fc3df17e93ffe0c6843f0ac13fd61198c569fe748445914f6187a60fd49188f61018e03642d282211d8200927f6c4b71d4d3f7e37a8f9d11653eb67a7873f11661bd405b868122813de614783bc9ebf061489041f787f2038c0fb4f2783c648340ef4ecf87ca0852760c1f105de3da264ac3cb192a07ea62ec10318b9399638490ae9b9f16048d34c9b81ca0f945ea4c6f8c82061c637825699331dd440b4c959f3a449a648cf510152303a644c06d04ad321e2ed8f5a990b17042dc4c819ea202bc6074c7f8d760c7263ec15b02c6009263cc5cf201931de1c2836d142131d61c1836d16152f761ef838517ba19ba639c383070a27a2638c675054d31be03484de8fcf1f9c03481f698d318048724c65877a0a3c34a4293876e0eb41dd829298c328ac0bd89d898bf0edc1d6831a98bb04040124c5b82b200925c8d0071f060692566ca11172205cc5664c5985e21ae262bc2ef00493156344823d054d314e1e98f691f1e0bc430e4c4f87ee07da626cf9d0de92f7e36a8bde9893056c0124c3f874e002401e8fcb092930ee1668c2105a1309e021849685273e3c14983bc984b0f7c1ed8acc98473d3c2634c2180d242c260fc01f021130761de83010549306e17883bc9833181430086da855b0ab41904c1795ee2c9c8058aa697df0f4c5f74c1596460ed45274c1197ba4032607d0071ea2019c0844c0b812e1242602c0430865300600d81a497ff0b7c5a54bfd98a242ba5fdc2e705ca2c521d3c497074e12325fcc06304a52fde14583d300023de41524bf581ce173c10a4bf3a15e31448084bf184760aa25f7c2a717d70c041de4be98bb60fe43824be787a616fc06f820b17c70c3c1544be18d2618725efc6cf0c392f6e1c18b0297b313e490c4bd7851e456a5eac5cd04292f4e1ef821497a30f5c06f82aa979f05c41074bcd87e20ef25e4c17b0b9a084a5e2c5b3099d2f0e1458f44855b0edc1564bbf87aa081a5dbc72d24152e962e3925e869f117c1a74b0780163d7a4f1c3f3246d25e627a921891e7173493d4117878e46fa019c033022d07ae09f8b06814f07ac053428984520a22459c3cb03f922c601a915e909301748c4482980c24632413c3d723351f9602391748fb709a484b47d7883242223c9c3eb10111e3e76786df0dba3b023c2c1ed0f0908860f7822082ef18dc0bb45fb883217ea3c5c3eb24c51d8628385e48ebb0f1c2c285e30f6246fa39bc14f0e6b0f2c0fd41bf8ba606fa396c0d324611c9e38490108e2317142f1416782ce084a337c5cd02e6084a2d1c49b0b4519060c383f106a517f616682d10152473a2b1c3d323720c6a263c3c50de50ee62df8208876b02e40fe43338982131c2dc433186660e84198425b84b6401a18bc5cb0a32499c2a041e59fd23ffa0bbc047086503d60308139038e0692043c1f103e6021a079c6310ac502fe0048fdc809b019c087400180022eec05f804d0147017c60a404d876a0eec61e804d01e6079403182cb00ca01fc0518c7517f6316415a8ba518fd028e61e804d017e03cc0f2806300c2019408885b10b6a01342ae83b507760b2c226807f187a047c86980a318e603d460e853515e9028e025844d00fe30f422b846f17ee2f7c62a8c770146410c0bb8c7883cb) (q (ReplayFast.packedGroup 6 0x4d1282dc3cd20b54d361db82ed18754d2e2368edc979b07bc5e65349a4921f7a9a3c04308613b5676a8ee508aa3be29a2c231054d4d0e2298d069dab11842368ed4a6831a04000513d8a3a44f299fc58314ad4cf6315862f06354cee3168430a67315ec2b48a18a66f0f1494053358b921c6c108533381a2009289ec2ef2279495e2e4925704214cc64b88bc912f54cbe08c811b19814cb65f483f921fe401a995c3d306393fb67f68eb698b700fc62d4eef9dde3c0c2308d0ca62b0fcc38251bb87a646ea7e4c633085530163198c049d130ec41d483209cd700e41904e5fa62a0e0c1b68a9a9cb717247e44d4987520c62671c06522911d1e3a3821299a7172492b821297d70c2c5f54cd185da3522141cc191f7d09de4ef836d13c109ae135828304ee098c13d8cd0850709ac141826d19a109de669826f1cb509ae1358ce304be09dc6684ce39d120984679426b9cd639841358cd699ab4cac66a826304f6338a66accd504de397a995ce7d1a2a098474d5329993a34ac08e8cc0993b04840918c9ca0d311243068520a0c718bc315906905520a9c01f9062a64f06242c6855ca30f019c03491869f1f0f540f68c579f1e315c1de532580ca04b2991c2b9056a37aa990c60d0c021aea98fd321263e0b6c1708a96a643252c4a882d512914c7e55682d715390ee606a83b8a63b131c1e28f86a63717241ef93198bca1d1c10a531787ca4a3298aca9d06e22b1292cc5c907be49628dccda1198606b46c04c7f87020dac4b046af863a1abc8dc8c7ea6271614375531186da2492987c5c50a7d4c161b9898c9803004c60042178b9a05ec10b52ff855601148ed4c6187961cfc7a788b30dea02dc97f42fb97f60fb47e182fa866b0ef419a82ca959b318456641058d261b6a00bc017020a1872945c067034131869458c609a4703640ae820286970d2c9824c9f993e34fc0dd8d22a39f002c8e7530d839a401a985c00b0012041a984d2af21c91f5601d8096820b1f5400f8104a60f175c9255305827e1ad635a82f685f70b9417d41ff878e07fa981c1e703d228fa80ec3d7203909060b88240a60341ec04b52e98ce2391a973c06d1fad4b7e1e286f485ff054417f4e598d7e3962962cf4f24213c7e78e91951e3d0bee17d8bfaa2430f1c96f4f9f854a19d431a868a982f08d417e401d8cca38a200bc01d002e041260ac01b002a042217dcc17079e0bec5278aa7258a293c1288b0307da4ba217dcc1705160fb41e7825103de176c7c78a4f160622d417d8b0b06ce30547cf91290442401c06e80cb22420e5a17dc2511606293c1f683cf182e0a2c0f783bd05d2176c7ad8f9713d20d7c0a682fa982f4b9c60b8a4ea5cf2bdc9738b0b07c209445818b0b05d6176c52783ed200e05bc1b38f9523b2202c0a6876f13d20cbc3c586c916514b9e2ed8a4f04a22c0c7ad92e69f3f0f247cf82ab0ed61a044089024a5ff1a0415452bb87964aea97ecf9b0efd4bee35b851d05ed4a0e97d928316e14bee1bc836717114be617582fca5ef0fbc7d152f59a4e04846fb52f380360382978c15123b14bbe1e49210a5db4b0c7ce8fa6a5d70ddc63b8116a5d33e5c1c692e7a56227a2972c49b09f213b217dc3c705f607ea971c0e711e541661f99058a5c31a3c276528386da2d9a111c3f104450cb61db928284830f8c3b78f49065a083c12080e305952c1e5838740a5bf3e643bf92dd86f20ff296dd011215e3cf4628471d8e3a202a60bc25116063e544058f49182d4b6631a92cea5af093416552d585163e3415392d380824b46317823ea59f00ec11f46bd8c5619b430686bca59b1a0426952b1a5623e52965c73105114b260a982fea58f194c61052c596163e6c3a49267164d4b0e1e3815303f54b060a991d8a57f0f6c1fe4f9b87961cfc7a78f9a85f71d043a2876b102e0bec37a8235257b1a0415352bb97fe3e749084bc987c62f227cdc8b31f361bd295cc25523da1c1295bc17f05ed4ad60249118a5670a143bb440587d21012958c8150e32045a957c00d002a025a956c2ab054e4aae0209144a17742ec6fd52a98b5e1342953c041007e0c625f0c69117c14a8e3649216a53f4184035805f09214a6e0048164a5330b44166806920c122c622688b0a527199c94986f2a52f18ac35d92958c1a19b2949c58123414a3e317862b063d4a2e0ba817115cd4a26309860b0db520163ba8804a5071bdc9415287846208bc16652858bae1c12941c2c506a949fe0cb8191004949f691b927b80da0b2a933c3e317e9497e01f8041063d48de16882cb241b1964858520b998a32e41318cb6a3d30fe464851cf80120422855c5db181d312628e85b8960f1cec0e0478587aa07b42df90ab0f0a2c1c6248bbe921324244868024a37f202c37951b9863218e418e4bcd85da2f328d3c03902c946962e58fc10f8613b42d08542a3373d9c893452f829e1604297518d87d63d428c4c14f192945d61c381c2844717640cd8222a1f71b2428c856d02f6150a66fc3eb1f25334666f8cd104f233925fbd0fb17ee32ea7c2c64d257131de7c283fc82cf1b2428c85cd02cd2f9663b8be5162945a61e19151829e07ea85dc2631bc141ee02f80630595062e0c5907a98e731cc58a83871435427e1e9830122d13eb60a792509f530f4c11d909e98a70f4c11d90dc97cb0dc41c38a1084a3) (ReplayFast.packedGroup 6 0x14aa486d35726aa33ca45ac02300220f5c45a48ed81aa134245ac0d3111f05a41014841823e223c30a8607108222d4910868b121a23b290cc4f7243123b630386190d76392a45ac8b511d94f161fd8708916b0b8c45a53c38b7e035410553c187ee3e8a72ec3891cb94efe8d084c6a77b1a545f450a9804600641a290a8a777183c30c86db27730fe493153b78bb616e2922c5bf24894d5e9ab846108da3a929dac45519894ece733826719b9210642082e511694ec604a81e2a58b4b143ef53ab878a425a9cfc2ed07120f9c1a951018f62179a445c845111605cc4324de1a5ca3f0439e45f1a20237822d8c5b10be14c9e083906c8d6707b43594f2d8e0e48d278dcf1b0d523cb2966c2eb258149be6d58da0a2ff17442ae503f8d160aa27cec5d70ab93b5e1f5917e8c4b0fa481f42378c4a08da76ac5a5040d389676a845f08ea11ac76b4e1188a2117467f490d8d0a2432620c4691a111d1e2e483e30e8d221e08f8886986319b4246491387ea3d42484c4ff110d107608f86150c0e10742dd85bd0d16220c3428e2b11ab13dc443441d883a23ea3fec5bb24dd1ace2de88fa883b181c30c86bb1881047e20c84170d66244c3fe841d023e30c42278856883b235420d841d11fe17a42f585b891ff106447f939c91ab1ff420c8e251212114442b8e3c8ffb1ff420c84171c2a381c616845711aa382a489c6b30832105c48988ff1c22381c706845d1f3a44c69a485e69f3b384420b84191c0e1acc47f8e0d08ba382c2308cbd089a0064008809d082e07646f9827f11693846359891311fe38447c0c4531c51384630386190d76106471049138d66244c48cc419082e246470384591c19246622784651c35244e47f86b29213106420b8e15089e3892483c14f1b0123fe226860f0c0e19aa46dc3792501227e47f87348ef71dec601485d8fe61aaa359c6b30c0e186435d8e2e90af30d446a8e3290a71acc429885d113e215c20b92cc913f227c46d87df0e7e3d3c45984b71805236e359885310bb179c2f285c30b9217142e38419083a228c489858510b9215e35988532692215a44fc6b30ff92176993885c90af17942e18419083a179c2f291c30b0a17244838857264e227a3fec4171c111ace35987fc91ab17ac2f48f8090c30f2c90847fd8c0e186435d84171c2110261e684088d673e7442992490fbe1ff430386190d764eac9d685670796105c3799189102a1c6445980b712121acc46a858d10c2178c2e3885c91ab32540a392ed275a159c20c80190022105c9cf93b111aa246424886610dda1b941af86c50d920c7c46d913107e63af29cfd39f0bc524262b380230032004400f890910ae1c442c68906a7574eb42c793ab2312215a9d8d2ed23124ec404a8860a75716ec9d553b19082094446a53af896a383a9d6c419082e123430786070cd94e7e2e385c51225240e27f850712053e7625984b11fbd23fe7ce8c0291ef13fc47b485390a6181c30c8417224e205438c87350d764e7c71d48f1828e3252429c567275a23c442983cb0c2a181c3458685271630f447f88fb0bd6393a47dc5d31f01214e9d888fb10a64eba9d8c5cb11ed214e2c5918910a54eb69d693ab0b764ebe47f85c711ed4eb620b93ab0b7623fc96685e2a757106c20b926f09a21a0405b8fdea227149464a4c27806e309a19dc33b222519e633a867905a14ea6521814f13b94e9e0e690e4a74b374c1398cc2a74700f484d478789661e1a9ced39d1c6a389c22c8e189b5736ac6ce85371c4536ae29a85331b554e866c3939f8a4a38427f5c0d71fd54e769ce8e2908ba385a9cec46f08ae386a9cdc27504e237ea9ccc2711d694e5e3338665163949e602485fb24f14e563ef8f409f0f0f2c7c38c028ce701843395161808a45829c9cc9126514e4609c81cb03494e3e2a8918ea293018c8a4538d8e8a2ffa12dc34104b54e2e28386850c894e261e88202a70f482c13d826f1b912c1e0a78b0722a14c662e49318a70b17243225383879e3e6a9c0c36d257d4dfe0a787350f624d9a955c5d507d6401a188c311255531961e98f6918c94df606a84d28133017c04c4245805a09129bdc05104ce020282bc64b20ad37866e58de104c232ea4d1c50d0a26268a9bcc06304ad4a6e00a929aa6ef16142f3537582e20f8c6695373a692177a966c7df0e7e3d3c4598c03016e4b32823c735208e084a9b8c7ff098d12be2bc85190b8a488c3ee87df0f763d3c29386f30dde0e7c2578764a6df0fd42ed82bd200e05fc62e480387fa40242f347cb8f96200a9b6c65108854dae34f86eaa6d349b449d52dd87824b729b3c5c50ae2178a909d2131f4d4d960348ffaa1f7173487d421787c6085a9b1c3cf1ac14d861dd80010d020ebc1555287805a37422fed2870bf91ca61e28728a3c30f5c8f04e7b80ce39ea9aec3c326b94d7e13a825d1d29158e315856299fb33f42328d14a6bb31dc0fe513d82b244f29a3c62d268d4d6e0729316a6b30f7c337480d87be2032998d33112953b3e0728ece889301bc22447478e8e1792997c5c90e7a1cfc7a487df042a046c2f24c0589963012650c3510ab519fe9978ca10246354214ac2950cfd4d5e676845319dd4d5675484551d5d4d0e76a8cfd268634529a9c3b107520c6a695c4b71a554d4609e8164a69f09741398ce08583090c1605345845a))))) (q (q (q (ReplayFast.packedGroup 6 0x18729a7c5730e211ac6872800d0d61481695591410f2519be92892050cdd183e145860ea6670a2c7e8860f85963e3430782a4a65f16041c28b06a64f174c38383ed0e014bae2ea8220a5af3d2479c52a587824baa950c5d510120044803527f870a0f147a5527387860e1463bcc7722a148d62de9234a4d3054c9aa52058f7a1d2a8d1c34117f10a7e14c829f07791e4632592a50f224dea8c3c093011a00928a0c0a9007e0042891cf5122330ea410450a980d61112848c6750cae187282fd319073a19127c1c3f91f05413e1e286f31feb3d9c9d54f8f8a3217142a04f618b7617ca7a9ccd10db502b633b80ad095100460088f529ebf00449b74f3f80223fd262bc01118ad39ee0088f8e98b7004462d4c7d802231f2739c01124fd39560088f5e97c300445f0478580221e1262ec01118b93766008904e852700441494d4380223d825efc01117bd17f600885fc810f00440434d3f80224a8269ec01124e534d60089204976f00445db4d2f802239ea5d4c0111751307e008905e8c3b004430e402580220092605ce3f0d3238a25f1c51924252e9601e842c84a737341ab82529213202c8124903a346157245ac653218d0916028824491172be41b68afa910f12c4584487f8a023cfa43ac3df07864cbc0fe486d86ee3d2a435c01107de0a2c17687791d8207cc9b092a7004a461c96b486587da4a121d6c3b7075a0c62422c04922824462420c011018a4cca41cc011019a39ca40fc81f13c20de44ee481f86fe0e1457d461582a24ea2307c0110c6a4a8203ec011010e01f2303c00d212112de30384b71a7e12c469e44b7896a12dc76e46079e0a350c2598ee689cb139466282671bcd139614082691971107629e8e1888330f0c9c0434981fe49a208fc7bd0f45028e3ef85130bcd008e69a87de803f0f041bb83fc8033176420d4011883a004438480a30c1e181c3368e550d3e391a00bc5d70ab5004600c83ed002e185430786070022008c7c9866d047e1bf443580d3244240fa00cc3ed1072210400c801f0b92047c432401f87da006408f801f10c9047e00b86150c0e034c91088ff116a4e243458be2803f007c41c88410bca1f747a483ed0032028c422858526ea106407183490bae1c1436b811f10e91066051906d1bb10d2699a811f1115007e00b88391082240c910890880330fac00b83cf080620e442080a327b62fa42ed8c0b200e42a400f80170c2a181c910868b0031007e051888710da211434785851c7100661f58017079e100c30380d3271245841544017802e00641a44017802e3d0c40f4017802e0d247a18019879e18543038019003e0af4084868b10fe44a21a4c0a3003e0064083906d107221049eb84191aa238b42728e16802f005c15e80a3002e07bc5f483490032307a1a4c3cf0146183c00c828b23960d2485840178146006400f93271072005c420886d108a2194443858507ca2e92451c3e71a5d208e1c48ebc8c3316143594017802e008e051860f00460fa414588571875008e01180190022007c89140179816028c8e5886d0146472c30a860f0c0e186400b882301464d3c6aa482390460394451534f8d1e221a8e5c3e91f4542ee06982a49e3305c43a34e5d902a1e9c9bb4d2f87124562672cce51cda09f466c4ce584e209cc67a4c3183d60ef23fac7f504e242ea605c0a317d2176c9dd49199f4e15c48e5481f823e207a484c11f1211244e2c285e291f70f4473448f784e23742460cf190d3e3c3a449c27119e120e6051840c89a3035c268482b9e861a2a411c8231056039c449482381e203a441144e589ca228c46080e5107123b69a78dd091ab14640a89212910709cc12e827519c921fe1f581ef0c0e004414582a717de08fa12cc3cf04b1215e1c6912890a716942b247fd879a3972359d101022d106e07f8912882f12cc2588d2e8147047c359884101464f5c359884101461ff4484841b082e23b23fec6b31082240c05146b381461acc3fe811f11aa220a3fec7fd0c2a181c340868b0b76000447d40a38146214c61886150c0e1a2c47b86b307ae0fb430a860f0d2a07b414583bd10fe16643038857181521fe01186191cd23e4c17b485787ae034c10182a922c223fa429c0a30d6619aa051c857014619ae3848e32814721fc1fb8857275a183c3038419082e19ac051866d0921028e1e7828b0c0e0044429812501460a948948beb047d214e1e78c3504b119ae420860f0c0e19ac48c885290ff1854307869490a7214c43f486b823e21aa42bc85711ed302e307860708320064008841718154eb608f881f05ca21aa695ce091a5638aa605c66d1815096631282592251415e1ce92109863106c20b85bf01be1342476c5bf11d923fe1e8840291ef415c30786070832105c618841d108223fc47b50578c1e181c71393ad0cd638a471986dd0dee38c23cbc79720ad4f6e07f82bc9f030f149084f4ba6b23d2c94049199232106420b8e091f02385a422c11f10894f660b98d9ea7af13fc28988389bb3221c805886d823e21b24d1c507134517866ec85e0a7ab1e943f153d3816e25e23d5c7ab0bbd402680483fca7a313d42f253bb9eb64eea9ccc2752731219608f8864a79f177c9e6d1bd0fbd4f2e2f087b1022d4f261f985db200e42bc1a280a0a78f0fb41de5357a41e1bb28cec4f7093646729aad2c323ca) (ReplayFast.packedGroup 6 0x3c46d4617801e185a118c00f04613e3e00791409c07003c7014f83801e461a7afc00f21213d1600793549dab003c9bd4e73801e4ea272bc00f2541395600793f49ca7003c902486b801e21aa41cc00f1071210600788408023003c0084e45801e3d7a62dc00f18b531f60078c7c9c63003c7394e23801e39525f0c00f17c11e16007878498bb003c62e4d43801e350a5efc00f17bd34f60078d3c9a6b003c69a4d2f801e34ba30ec00f0c39009600780249c27016c85f475380921d4a708c5a5200d37be2c185c709f64f3a6eec5bd248535c6364804e9ab30f541dc4d338cce3a7468b82611cfd34c627f93849a531e9c7a04417882e34a2666c6851f0d32866958417275d30a61e98cd08fdb412c2dc41139ab6044c69947879f7232823b1c58921151d4611d8f3e8067113c01946b19daa401a02bc0b7024d013e027805680a3073c358404f80a237bc027862f1c6240c472986990cda393430690191cad091e3168432809f013c6ee424583b21fb211bc2c91851014685c8e56809f0144666804f1c46019471886a921de3912028c2451c2608dc1228e1300a20974718812309c1091602b804f219a388a11bc4671c61013e0278237199a116c7184237809e08dc709844f1c6108de027844d00ae00f499d404f846e013c66642379c6200b402b864b00ba09743b181231ca6091432687210e3e3fa43ac8237048e393415890c480af39143548e30809f38c402786a91c89013e12e80571ab2017c3c38d311fb204943a8804f21d2384a3c3c25d0ec6394c3c38e1309121aa4722864d04ba1e1c8438e128fff1ffc7d34d55843a086c2d2911897af003400481a491e300ec3f648db83e234d49b048d1822e1ec49a74357a7b60d5a378c5c70b8a2c921abc3ef24ea0a2c165824d27ea23445eb8357145a4bb454c435787de49d414582cb049a23c446d9361077a0efc9fa8fd111a21bc457f8a430b9e0f7c6aa880b1e92084c0b783570dee39626aad2111806355457e46f187be0de494093fd0efe3d3c90886f1149235563408d4d85524ad42694bd787de49d414582cb049a23c446d9361077a0f3c9fa88d115f64bb452348db87de49d414582cb049a23c469a81f1077a0f3c1df80cf0186035c05b93f511a2236c5eb8e7309bd2f5e5168bd71541236e46d868515fa4bb45244ba983022ea246dcd4d1fbe29245219211102e1e0c46d4d4d961e291c5ebc6851fbd2e469cc8dd091e30fbc1d582f305ea34d499948df9e164cca468c3d310d523363a48f491e9e1f7496f86a70bc9231e1e1877d0efe3d2439f8f39036207ea196c3f30659231639691e0917715a47c748b98bb63e0a0b3c3e302cd21b61e0886c915b054c7bf48a983de42b2411c45f1c2119ce01c8672880b0f3c20244c587ce208a149c3b3052502b626280ac90f318bc96748438d0e2f5a417d15f17210cd61f78334904b0ec49a6472387964b2235cc5db2659158e31485628c2f175c9aa87008c130bd435c42338e12403a118d0a526de0af2116d0090bc5003e00783cf268a1a04000823104664f1a007c00f045a0b7417188a8845b003c45d82d91159003e118822d001e210c39188ab10f22094340860901ae0a9460183d3102a231c38c93fa8c13209430b86090d1520961168231115621e41548f45016e035c4598745102e237a391c82f05ca22b2007c22d04622094455872307a6003a412c2e305ce2092455c3d721751c8e30b8609046208b41528723268922569918d55056e3532433c5c92682144c38d484387d24bba416c58b20a5186e0e88398863303c434784f71ae108be0e681d90abd00861e98318801f003c43383c3004223442638815102e1e9c3c19367270e4e0446685c9118a08bc44a4021a5da219a007c82d10ce210c4168609001e008430d8233045a059435d90f6905b20b443346db8db642ba416c8ab105a4c72448c4371df120b61ef882d05c62242416c3dd07b6471415e88b901fe0b9c41648ab86be0e0c1bc88ab07a623c2421c843192916c62d585b091e308cc11688f10631501e2b6937090cf0b8c4334f6f878a0de47b75405898e500e7db9366a5e316242fa4f679ece0e84978540185d64bc29ffc5c920194ff68cd83fc98ef15d436486e882cf05ec0b34c63878631da117c3f1045e08cc0cd8c62a767171c2f153878af2178a583c5c9122521be2c08b06908721bc42153418b923b3a426c84d27654bbe1188233079e4d149a083bc920f15ec483484d84e609746754843909a054c42148df918e4bbc46f51d38b76474a905d3872416379c1308dd49ecf3e9c7b3801e90df053c0a8886ea7f74b0c43c41138226333a9fcc6c5242d4fde66484db197d4fd61f7828b05a207b41eb83bd05e60bd430780c701b200929f9c4f723a94fc63289104a47b143491e53ef8af24dca9f6c51309fe24b29f5c4ff0a0e28829f4c2d11a7e0b2a9f3c4ff0c894f967dc91caa7c7264c27a8990a7c309444d34cf99c2233e29bdc61d2122193424640e1802600240704f5d82f60d9c36483e31eb9059e2b681669c07004c004937a863b0bb41c5831c9bf3380c6fc86dd1bf54f7e2ea8f60a7bb0fd44044de19bc20ed29ebc43709dd4eee0b9857319a54eb61fa80ff04354ea61fa92a0a6f7175472a80fb04394dbe07b8010a40b0f442de9191240a081a9aac6d30d9a)) (q (ReplayFast.packedGroup 6 0x14b623b88a709ea22821dcd11908ee105420883b9111a14b443143b988ee0ee429f88a6877314c423b8415082621542c983b9186e17146ed43b988ee234c1ea84770822104c128883f214e0ee415e891502de242c07184f7062d14fe2e2853f0bc51d0623b91e111d514fe3cd87de8a5b17142f187dd0f861504279c16f214d12fe121833088ef14b423b84bf0f3a13cc44488510fa113ce40e84f30a5a11dc25f840d264e1a34362853f0e82212c428d1f10b29212e296840d0d1a13cc40e93270d8a14fc3ce88848e831e743a09140903b1e743a084bf0ace1f442b5923510f91f463ce874108ee48d444447418e0e14b2279c52d0e0e11dc25f84f311f217d42b3852d264e48ac36285bd10fa079c47787c089e714b491585bd0b761d042fa85670a5a13cc3e885cb264e1b143e047d18b76141448044f388ee241427989108e83079c44084f30e8114b6296881d10a212fc20887d103ce07a443d889b248e1ae435f8c7a8fa314b423b88e9097e23742b587d11136429c0b788bd0a891f4623b852d11d212fc46e856b0fa12076296847711d2207443d81e7029e103c25f88dd0ad6105429487b9082622f43b2481d909611dc29688e9097e23742b5840f082a104440e889b214e05bc29487b90f86150445ec5cb11cd212e2de852d028e05445df88c8903b11dc296911911d114fe20a84110826172c27392650a7d1f0620a8411109511de23b879d903a159c9aa4477897e1e7423b887d09fa22123dfc5bb24551e7640e8567097e11dc43e91870f7e1e743e04477a35611da3e0c40f08221f023cdc7bb230d11de23b852d097e237427e88e688ef14b4473852d08ee226c40e84bf11ba0fe435c866511e911de296881d0ace162c42884bf11ba17442e78411082611dc3cd8f491f82403427388d70d1a416240ed06f0a5a12fc46e86650afa103c208881c8e83079c4424545882a10442a2452d8a5a39cc3a082e723c620ca296ce730e8214b417388328a5b39cc3a0852d113a46b416e88bc8a5b39cc3a0852d110139ce2e985bb23c2159c2f748f58ba6103c2088ed311ea3bc235cc2bd0a9e1ae247acf85207123be2e588f488ef103c208866509fa11da05dc17b179202ec2a048c38086426a45fc54f0ac122661eb8743018e081c06c8e7290ab103c20a903d1f4d212e8569178903b382c71a90cd1c311d063a0881c823f12e408f8526903b103c20991b28f83199423b477b8b7a0f5c3a180c7040e03641fc8e568e8312fc28284f711e914b625f852d0d0a23bc48081e9082a104420985cf09fa1c2c3d6869b09cd14b60f4841508261ca42e788f51202103c20985050ef512fe29684bf0e8247842b68581114a226440e47418e82174c1fc82bd214e457c07180f710aa1f042b391e10a591f063a0841b0a5a44ac904884b012a388c935804727620d7c3e081e7078640d445f88c30b964b7a81ac3c3233640d242ac2bd01c61d042e9841b0b124ee4904884b8a5a104420991e1098e1604405884b10aa216c7e0868f09ee13aa8d9c3c50d0a47e23a0c52d05ce1d0244cc4c725da462440b8897108e1e0c20c8899107b0bb41c589e2903b218c6ee88468f8322242b691e08e8312fc410852d23c216042b6881d277220f22a2d0ad0f8a1502296c52d0a8a159c8374545a6aa12fc2a287411042478c43147418a5a394c8d993628a5b1514418852d23c621ea296c545106212fc44d840f082a4624428858f012a449c40887bd0a5a051c29381dd0ada4d122a2c5450e821f0443d85d324124d3447047418a8a1f0443d840f082a159c2c7874110a11f0625f8545113616f489587630ace163c15e90a711d2214446a88c907aa2efc7c791908a8b12fc207841508221c1c99386c50f8248ac2fa85bd0ace16244318889255605bc2a287c317ff1ee429347c1a64e1b1438384bf245617d42dd85670b122ffc0b790a7113a461c9c687c097ff461c20a84110f721f043e187450a8a2ffc48247418e821cda9aac40f082a40f4893534d881e104c2859204a68b06244745141a46a221225fc4bf228217d288cc5cd03d21054209856f0e16446283fc385266d12fe25f918920fd49d63428904a2331f1488c507f897e41fc2e792cf24e94cce2de85eea59f0f7c999507fa2824b3c83f91b2a6670e1498e52a18d023eaa2f6c5bb0bd912fe25f92a0a65b16ec83e52a1a54245042fa81e90ba617bc2de92df079646ca950d141254217d2991d32309ee140c41953239202142c41b44bf878a45042078413259e170c2e7920910b62404908868510261e9425f84b9016e142c41b92ef812a04ba96fc415082646fe3b291bea59f07a420a84130eca202c26352c98dae1582950c5cf24eb1c1c47351b38e0e21ea3a0d1b30e814816342877aa3c3103c20a903d098d1f462e687d0a30f103c20a8526a28316248a085cf0b9a24428a0c567227707a43e8c40f082a104c8d987d0a233105420881730a8144061e69054a1df0a5c5f550bf8ca6187285dc585142d3d9e1bc8f66a1733e9c51850ad882610543854645879619122bdc57b1f4e484c40a859b0f4e244a7b6c36d06e60d9c4fe4ca1878a3db220bcca1082d42962ea90919c62401a845c7370af64402843cbd72275414e9f08b78a0130f5c104485d90ba204a7ecc12522953f4631886770c39236e13a8238801f) (q (ReplayFast.packedGroup 6 0x144c713483b98363d4a41bc3c9271520ce1b58c108243171c571411590ea0454090931a90633e9c53548219f361f7a40ec2df15691f362c293748f9316149464785a79a2c1a3bdc5812342449a398c3f527ba401c0bf8c5c8b3f16f48c88207007e14b61f890a50152202225cd15b246202a471142898b9e1a3c078900b1fc24fca121c52d12b2090c4cf84b9125e0fe4398859f03de0f143bd828912891dee3e4877a84871dec383852d12b2394c4a287310b860f3c121477b8e6226cc2e389ae8e6314b44ac878513661cc43bd89448f9314b43bd89588e6314b44ac81ef03ce0f2c3e4899f07f212e4497828985ba25ec1c292b113121de47b4899505d210641ed877d0efe3e1c9ae87770e7e1a1434180a505121cd4398803101791f2629689590f0a26cc2ea83cf0e0e090e8d8824312f51f061c2822c8f0b26bc3c28f410fbe3d0c7a789ab0d0a1bba3d1c6f31f6e4e1a3c2c945135e3d0427f87df0c8a1cfc34088b3016e25ac3c282e3133d1e167d582d912f51c5e7a0852f9f321f7a296c52f0e2e26cc3c2852d21e2267a3c2c785133e0b8c4b547858e0e1e148d8897a8f0b251438383cf0ba6090a38bc7170f0a251238bc83b0e2e267c1ef88cd1e7208544d780551e8203b43cec1330fbd1c5e38b897b079e3e6c3cdc7df270d1e167a1938713561dd63ef868520591d0607581338e7e3d3c0994717935e14fe1f284ff080f03c498c424387da1c044b582b1080e443c6f88243132a0e341c4892f25622622099c0a307961cd40fe9211026600c48a6452f8b9e26ba296cf6f1312491c967892e8a5346f43bf44b98bb63d6c25c899489e70db498e44b987460d86611877e81470d842bc80a28897196c22540a3a6aa028a23bc6d71145112e7e5844b082b01ac26f44138f8a3d42207c3f30d9e1c121dcc1ef0b710e96175836725810d86051847706c20fe41d2891724c6462442f43a588ee0e9448a436188ee229c48a85cf0146104c20a81e70eca202c23b8361098e23aa1d2c5cb0146104c20a81e70eca202c893436181460f2c23b840f06c2217c8a891e50a5d0d8605183cb08ee103c20a8c9525da1bcc0a388d310220e3c12887bd107e149c2b3857d276223f2051c47706c20e94475836108ee0fb4051858110be0ee47c988d2877311dc1b080a30ada245c2c0885f2772229c0f48415082614fa1d2c47706c2028c2b689170b02217c9dc88a703d2105420984f3098d0cbe1f585d9065e3b5a06dc3c12701032606480db004908c61fc823086c315e405140bb86c23282051c3a50176028a197cf8f200d028e23b80a3122e478447483ed077222942ed915f230e21543de88cf10221e1493a86ee814714a41dc8529014612e485382bd065e02a4208c0d91a790cbe15e80e3082247848c388310f723ec47e0883726460cba208d0a70332064c15e88390f8a10449c4820307aa478442a88c88823103c208804702c61afc77485511db512e625c91e1113512e6410840f0826488444e852d0d0a1e8c25c40a38a52461c3dd80a28a8b1b14732453f9f4e13ce40584f30ec914a623b91870f7a204437786851e86242a279c5cf122912ee28e819302b634921d2c477111a0e9443183b98b9220721d2c885074a11dc27f888c874b11dc44685e70fba3f0415e80e3065e22121d1c3c527010cbe20884130b8e13a218bc4ff0bbd02ee23b841508220ee418b888d0b8a02ec43185db214e3d6c0b788730a8212ec3e683a3074a1dd4364832f06e221a205dc317017621ec1f681e908ee22342e283b9082a104c25d816f02f621cc1c687c10eca1b1440591591f4e21c225dc31708ee22342e2854481770c5c23b888d0b8a13cc05d887307e60f7c20a841119a6178c3ce816f0fba0d7c3e1930f0d8a12ea279c31710c611dc18b888d0b8a10542088413214e0af4442816f01c615043e4871709fe13a225dd15906f221c218bc3b91e8613cc3cd83170a7e17143a088330a52103c20984ba8e83171420784130e82238428484bb8bbe1f7c3d083d7248212ea3a0c5c50bc6178661187de8a7f1d0418bc79b08ee103c2099389016e0c5c41f890b0f46211c25d43178f360c5c41984af0a5313d441b43178a520c5c2808900862f171420a8413062e178444e43179a96169420884130a7e0fac7a8816f01c60c5c48045298b8a14a49c4484789f224523cdc15f08ee22040ae840f082a104420985c51bb630dc615884f185d17860f485e08a5314242078413016e1e6a279c3b9108e216c0a3840f082a14a43dc87c301a6057c23b84f31103215446944f382be055c0ae8147082222ec0b784f310fb1f146aa485b81a621461eb82028f471e8c3de9186909f11e421648478b9a44ea3e2c0fb01ee0092279c4152426225a05dc415082202ea10dc3f518ba086a278ce23214d0ee61dc847710be104420a84f10d8a4c3c3e387e10b8a177c27f885a89e314c4279884f0f8a05bc0d183f909e11f1623b885f0b8a105420887c50a8205ec42844f388ee217c2e283f309e213cc40e88468f8b105420987c50e1607a4428d0a7108d13c623b885f0b8a105420884130a8215143e481e90e2e211c2ed8be91ea21a3407184f110b5212e07d9260903b105420981e91bb51e761e2879c8fa3500c7d3479d882a104c11683a31bb51e6e2f193d5097514fe1f58e111a95) (ReplayFast.packedGroup 6 0x1b1c37486ed0d8a18f45f4868d09da4b9433185a1093e17fc29585270f1a05542114d8994fe166e961873f0fbe15e42f1859b24d124fe1738b6d0a0206644648a628a1f1b5c82c850f0ac119ae36b83588a1f1a3421a84ee89f70664287866b1332260449e899d09f6171c49f466b8a1e48f40cc850f0cd617241ef85e50fd21e0c96e85c907be260c49c858307862a1e116838312bd24fe29785e48cd724fc0cc850f0cd615e429785e6927f0664287866b130625342c185e70fd21e0c20c926d12fd19ae49c8933127e250c1e083790b06171c11683db26d1143e0cc8d890cd614042878b9515b204545434f6d95724b0c51a4f6981ca2d1a739c0dd1345362628993b924da39ca335c5dd0cd535361cd8e049a87154c8534d2b800a016493683951a4a35ea624d26d14dd30de00280591b1130ae55c857b13a1304606e8d4c976b00f421749b393662ed422993b4976b386c2368cbe9367381c7068461197926a60f88c48934726cc0658024922b13fc28389a8833334ac0cc420b932a24542f187dd0fbe1fa47a48f4f0f062ed4105836d266d26562e485c712ad082e4b9900b133906660cc820b1e86268c2c68c2b18222654004843f011a091e24a8247091d30462c6913d0bae169c2ae843f182130c614782aa985744f40c68c10841706649dc8d430af2082a042c28b0109264e1ef92dc8417264c2e485e30fbe3d3c2638c2a82bb0f5c40e8c1f02ba082a4d1c5dd1e86268c3354993986e25424b8ccf104ce3a1a48ac993131a25c448a894e985f1804219491581e249620cccd4307ae06647a185790bba1c2448a8c310cd6403c617817127c53d4e3848e3c833306648534f39a622249a782c38526091b363668ed305ee3de47a24ec38b8e4fca0ccc16f1a860f5c2bc81991e8630c62ee8709122a403c66983df186106662ee81990aa639920cccf050332066c0c983f90af20f5c0f685dd1d86058c60f83bd06121c247944ec3872a34943848ec29da718047694f0588222142769c6050c060bdc80d4ecf9346389a739cd25072a37da72dc67b1c8b02c42544ddba01e376c692cd2516bf3db45af4df198a21c0a692cf6d1a4937860ce81950049376e80783951c0935562e48adc9a871774289866a9a5717741194d25870a27ee1bc89fa9a47171c3d14ca19cee2eca5afca0906fe2d7a645c373160931ee17b860d216130de4a780bb129930c64a8899b131a267427a8746985f44cc4954c2b9f4e26024cac3d702be44f44ca4c238b4e450a608c81d24612ed62638950925b24b42bd898697670bb41ae4ae38d121a1c30e49b39366009255ad2d1256a124a208c0c7082115ee0a8857a9367307c09a49af8b5202d24d5cfd30a9e3e8a4cfc0c70b3b06342ce499584162076063881c93130f5c2d3851d2012081c06c816892f70ecc8af8c1e92d717641fa8f51200e064c62e49598a0214245cd49458b1a3ffa12ad1ed04aa2192497c68d0d8a219248bcc6d25a924564aa84bd8af212f22cec183004912f628386850dde204440988150f7a1e943d385df0b3a166c25e9227243524463f0837d0cce467a482c58d12091c4e1be87129217307c1de4905804a3e0c92649018b8e4f4247ec2a5055218a48cb48f9818e02d42d4900891eb0d94a0048d38af24a32466c015001205a245ecbe1253122362bc8581145521ee1d092c090d30e1443d481d81b200923c9c68f27e513e627c90f104860b9c44644f9848621a427c88cd0f26090c40e88bd245e0f3c46948bda45e0fa41e78e69080607bc14585db214e41341de930d02fe3ff417b86050cda23d42728f9b272a2c9240ec24305be23e227cc81d176a090c3c988cd1e862ecc27c82df117a2d7240ec2430f262334289881d117b48bc35f8e2e903b207445e88cc903b090c289881d0b9217943ee8f491d9e23e61728af491eb2a4c4188fb710fd1ac60bf81570d61233612182e70486233416f82e7169123be46b8e4491d700f40f148e981c24182473d195255923862c7920891bb109c26948d787ae348a064c0c91f6104862e4812091a7144c4698f9b0fbe21fc2f285c915c5234e51e8e5b106123364698ba30486144c7a188cc91a72e8c1218513173a1a144698ad50b92417c0738b9e91a7090c5ce8ba325762a043c98b9f0b8e4e2c6a183c916dd233e333837d0dd9233654088c98af244c238dc5c90e364d0245ec3cf0f26429c0bf83eb0bb6457c15e8c8703de229c25c8c1f19220ef49c491850d6a184e3068613277922ee0af81de914f057406c9388914b027c1354899828a009243ac5bd1131028e5ef90ae800f028c00345ff814617fa386c0a30e191e4e43a8792912f0f7c1ee8ab4908f0f5c2cf4793907e090c4238a19112e46ac4e283cf05161e4c4eb8f9b0e921c1c9938405144e140c9338c8b0672283a3c9c28b079e0fa40f787932556040c6189128912f211c12182df13ed211e44b884691430fa41e7828b21b244a220bc4171a5522762e780e71bc1211e8c488470485225e41f91ab112d226e246865b074d225e121888d85ca2c4a444c581110b3c140798f088e1f45dc387880091030f542cf487b940a0dd44f3487585ce090a439cec10ef20692438c5c7152520fe121883f10d30b9459448638d7e38ea42fc5c7144d21562bc884f8b26389a423c2e5149920fe12185790b26)))) (q (q (ReplayFast.packedGroup 6 0x38a41348de283f32fb45dd85d702aa0fb402d857916e613947b68f85090a2454336905d1e86134c317862b016e324445e89952376178c0a387dd0fbe3d2439f81f90b412fb60aa805b079e278a5ddc671013e13925b9cde51c7a09747c2915d1ba5278e48f9189126a26ae7a184bd12cd26960b7847692eb1ad448548bd9e86016c02cc059114300146c3487b92ea269429f89528d971b2c34a47d98d1e3b0a3e9d01d01be21ea380c6a51e391b3638086cd0e051e662e391d48edb307c152471b8c620c82365c28f18e1016e02d86ad8bee0552182c28b0dee0bdc30785b50779016e0aa871b00b60c1417a878b05160f3c35691cb00d2418443b818910c91ab638d815500b60c1417a82c9245e1e2c1f4828b079e175c37b930b1ac6032c2ce860f0b6a1db41c683588c1f15942af858d13550bd6312906d07d20f3c356838d049a278c17a82f31ce6183a356c3e920da189432c828b0d5a2b8c28d92371f72063432446ada0da189491783e905160f3c7d582a701ba032c2ce92371f7208fc00a86490b6a3b4a182c71b060a055442b805a860b055438d873300b648bc3c583e905160f3c2ee876d060a4c2c6b19065018e4a64830859d00d619262eb86f70ac90c1683686250cb22dca08cc625049a3952039c00d18f5016e0aa871b07d20f3c2eb80731e8e245c81081550e3601cc2ee805b0bae41647a383e9079e44a448b926d05163c2c81e833517c2109494f887680e7016c2eb81550e360fa414583cf2252096418281f30b6a07c43cc929901ba1bdc012907b177604645f6807300ce1592182c3cf07d244a412c828b060a2fbc5f58c1b0d1222f41524305872e44a212cc28b03de25ac06e8c1d072d016e0aa85d70e360fa414583cf0bba144c399805b20b21b5c8808f0b17c221dc894825924da40f4450804f06764184035844d1b3e245c6f1907b1c2e13943ec424b85920d6202dc155079e1c6c39980850a260a2c15885312252436412c90411fae367c86e804f10ca0b246f1805b06561924125875f0fa61b2c356830505ed43761f486f70da630ea7ebc0671fad096683682590cfd436689483cf010a42b4182c3051c5d42b61e78fa48e6700043cc86810e6540f6894828b079e0ce44508335067649c42a791caa07303a455150098faa1bf2690c6d709892c665dc90990fb7063c9644797952e4ffc575471b82aa1c6c08585d907d61e2c7ed93928e37055438d85130f2d15362d2854c8f2f0f3c690867f006e1f6c6f182651bee0ffc3cb47db80c62fe473480968f2f30d412e82691ba238a431790ef047d1c6e28981551dae2c641e785311aa2348433f871b1cd22fe46f182b520111c6e226871b2296389c03180650916378c70b8e290f2e1f6a81acbf717721252816c3b7028a307a80dc5a70b4a1572618d0c51861402657980e7152d1c6e2c2871a9fff175c82c4fe1892a123c31690309f6318b48614f6d9982099c6f14b1982aa2c6408583eb0bb23db49c94fa587d61e2c9368f87872e100a58cc1550cfe027c3c586710a2638a4172866515de2c6429f8a9e9edb44bc3c5809e9ed31a7c7164c3198621a52788cfa714a1182628d860892e30aac43b868a8c131b44304419fa12603840cf45578bb207bc5f485c10aad24fe4b8827d127d38f671a82691bc9067e979819e9b8300f48354d899ba2362413c825f1d29362675a82631d0d358e14583cf23ba3eaa0d3c1a7195232ec0de8cc29a8718046b14d2b8b6a1db262ac54f27c93126145907b013600ec86e467987d20a2c1e78fab10ee19e434548c191822f1634d86a51e211d5e0f88756950f4664154495981ca03a44ea493f84ca338247ccd8d1a1a06b46e0471b93b61c6c4e4487b854a458443bc2ab0c6a0a923d8cf0b15c51db697d83bc8ed3009440e80b48cc70a3447c45ff9f4a4092105c47508d233ea0ccc76d0fd1055610581990f6217fc62181550ed231142eb8663249517fe10581990bfe1ec649e899d0f3713fc46445ff9886082c3cd85790bfe38f23cdc10b0d8e356a3b4cc4304162564719473792261ec439b46e982163544363c6c71ed22b4a363c0e701d22ab2295c48d007a1252105cc4304164c1c1058c4302aa311429586639bb20a2c1e98c548c7b169c5e245a1928624dc8058932841716841738c430ace403c10585ff9a8642ba2d0cc430af238f2297c579247a389a295c2e70bba1c2448a8e3283131bdc0c4450f8ea20a92274cd3d214d0f062cc8e268313210c7a24155833205540c48981127a1c5c4ce42ff8b8e126c27a84e8831306640aa82ff0b8e062438b83c10af20de49c3822d0fbe1f841d087690e2a0bf43768275126913ee7d3849f9f6e3d020c4c19902aa0bfc2e38939078606244a683df0af22a1a0c4c155033224e427d82ff0b8e1764695858d03124e1c3ee87e91f821e0c20c897f057a038c2e384ff0a1d0bfe4a1898725861cfc3bf8c4b10f64b720aac93f05ce13ec0cc81550a56140424f85670b1a179c3ee87df1e921cfc3b48f6d17ea0e741d092c3137a0dfc17f449f893e171c2808a3501ce21fc98c93350fba0f8c0b785d71f82143c537452b95a629fc96185c90e7e1e6a0aac93f05ce06646c48155093f14bc43f415583320b9c49f8d890b8e140427d92230af21f743ef87e11f821eec38a844d057a038c624887706ce) (ReplayFast.packedGroup 6 0xf3c2748fa504760a9454389950c0230c42ab419d8aee4f3a0aac3d101a622ac97f9388823b016408e8155033a27cc5a985c709fe4ddc3ee87df1e923d3c17f8b3d0782403455843c187da175c8038ed703261f147a78fa716620a5411d8c6114b10bfe36b8fff1f4e3484598419d823a05540ce82ff13a628847a087df1dae0fac2ec900703261f147a78fa714020a5411d8c6113810bfe0aa811d033a0bfc1e085850b8e0fac2f187e10e2a1f7c7a787a30dde0efc20186a506be1bb21e0c2d915410bfe56e857b23122dec14a8a8c833b0f940ce93eb080e28820cec3e50f921614583937519a61f7c5c6816f1e9e1b5c0ce42b589fe2b72159c75d147107e6598811714b106764518fa716f50476283805902aa0acc1e08155033a047415a83eb0bb2401c76b80f71a7a024493681ef089a04442ee87e703ee17042678585004e3b5c07185310bce330c6f281f90fba1e445798fc105fd0ad651783cb177504760aa811d05670f4425e411d8af20ad40ce83c1089a04440aa85310bba175c1f682b303de3b5c07b87e7200e34f401380910b8204742678de519861e4470c44cf8aa6152c802886485670fb42eb85e70fbe3d3c7ec825516e61e5c15942b5833a05549368fff0af2179c3ee87df1e8e3f047a78fd70d1a0ad476142b98f3248420cec579057217242f287dd1e9208341e08155033a175c1f68255099e2dcc2d0879789163db2267c79713b506760aa82b91ffe1a342e485e50fbe3d3c3ee8fc1099e126c76184e701c610d481e819d032a416441c812aa0b31b5c7ff81551a4219f281ed00f0dae3ffc45186490cfa169c28e83d10412352c4668838899f20dc7a38b3285730f9498c903d0572133a823c39711fd40f61f293191ffe0ad6071812d056a41246f144cf81c6133a7ebcfa7157d1e661e58fd6878315e41e041af835e12a2159c7df1e9e16846f18fd90f320acc15a93188f331f7c7a787dd1e921e5c3cc4d2187da0e246909159201319646444fd990c228b27ebc3c91461133e15a84ce9f6f0adc6f1467d90c23c421e0c5dd078106be33e83bc804706bc01147d387ae1f4a3b4cc1f0ed101ce00480729dab07348434bc58a263b5245ec8bd213124563538bc491b7144c48a48bb871e22ea311c62311b53dc61f3910091ab0fc4852456f8ade23521a3c34725cd3d4602c84f89e3b017c7ec473382221cca60ed12905160fa49b083cf18393b562e4905e8ceb19d476a4c7786e631da30ac1ab0c2921ae1e9886a9ce70f741ed8b3c992310644da49af8b0a0e141ef8e7282ab32440aa89af05ba2d4a739c3c5045939561e287c18b0a1f02495ca210a0224aa0aac4ff02a938f61e1822c9923141c0aa4c7b829a411a3e4c0f10f9126be0aa880389fe141c5cd45558f0641fa0aac55502aa26bc63d83df100531ee2e485e50fd21e0c99b838313b52bae1718aea98e30b8c4ed4b1985ba2ac20aac55502aa26bc58c4bbba716171c5594b1985c62a5a4d7c2dd0aa92656146828f095115560aa8555155a17242f289ef0b0a1f8438a89ef24a62bb22aac15510ae17943ee8f490a36402c2aa48578b8e1724569451b85b22a72267c12d1c5a3dc46f14155899e055428d8b530b8e17842f2451b85ba0552267c1550a36133c16e8a5b211627d2401c3c50b0a0e14401479990c226da267c5c727a21f747e084cf0fd21e0c3ef8f4f05ba07dc43093ab14a507de46489b682ab1e640fb90bb0bce1f7c7a78fa702aa2db228dc1ef0bba146a3ccc1f7173629fc85d86cd8bce0f2c96241f783ee2d1416c8b0e8c1f3e9c53144e9819e030c27444cf8bb24164111868d099d07de2e385dd0e1240449e8868d03ed155616c8b1083ef1f747e081f70f31055614a81548a37146c0aa452f9a7a401a28dd0a7032617641fc829524da0f5c38486cc8977131c7db8900852b176425d8295019a03043e28d3d04390a562ec84bb02c621f469e87c50529133e0718798860b0f5c25e416387aa058c10142f586da27b214acf51076626bc891424b894e0a5208ec5d9087a15542ac85b917d219ec34a405b823a32ea02cc15500b2016c8d842218bae416436b824a80b7055402c822110ae055402c8221245e1e2c1f4828b079e175c02d82f5261641046b180cb2532167437b83050a36183a02dc05b02aa0f3c02c922f0516239c48a8e2e8443016c110899502aa016458c852f0af20f3c4f185e30fc61fcc5dd8c710b5616dc0008c3920421a0424284ce98e30fa482d838905162fbc86e86891bb221925ddc15500b20fa482d83890516016c48a8c3517d62fbc86e8dd10d02219413a82598d1a1aaa110c15500b22c6482d838907d20a2c02d83cf0bb225ac1108259209a314c85889151eda278a58cc05b125b1afc49684ff1c5d26ae80484e490f71e3c791405982aa175c02c878b00b626ac43d858d16320fb42bc8b7290f719c491e887b0cd238a24d5c3cf13562eea5f6c3cb27152eee4a489350d5b0f2c2e487a280b3016435648bd9772443c1a085608b334d7c6e841c5807a10ca02cc059038914be2ee85990a5d01665dc805b02aa175c12a90590dae1964644864911461afc4c4805883f337941338cc2838b2fb40aa83ed0bae016c1e7857908062dcc1af81f900ea3f6c8468ed7132a178c3f0873b0b4224549f684ff1e8607140a789428b43)) (q (ReplayFast.packedGroup 6 0x4dd40ba8a9d06de0e646cd42b987a60cd42ee83ed057207b419b82430ae6101c2ed82bd22b6429c8af8593180200444398e7b04061f9c14b8de51ba609744f14407848615cc2e285e30fc61fcc3ef87a10fba3d240f683ed07a6141c203933105163b0482d8beb17de3ea415286810bfa02dc34689791ba21aac13a8968880f15cc2e285e30fc21c54463894f0d920dcc6cc9312866f0fb41e983350bba034c47f82030af2164c1898e3a85730fb41e983350572090c2e285730bc61f7c7a7833703de101c145905b209a22a45f58bef054a236c4128db101c215dc8588598880f0cd415c8337048615cc2e285e30fbe3d3c3f385770bb60fb4203915f135515de4308934880f0f4c7c2905d20c619b219bc2430ae617142f187df1e9e170c430893285730fb41e98335057217142b985e30fba1f7c3f08fc11e9e1cec19b81ef0bb64f6c3f382bd214e100c8af80e302de0d7c0f581c31ef201d420384e510c229043ec8a4a880f176c7c290c927790cde15c833503460cdc0ba8406866f15cc2e285e30fbe3d3c19b90572775101e2838d9e866f218451942b9866a0ae49ed833685730cd42bb8585080e1f743ef8fc11e9e0ae43a3886115251d1e15e80e30fb115de19a8337866e15dc51e46f196c63482359c2d915f519f619a867d0de10cde2e48746824317740908337095b1de462285570e110cde0908335066e1acc46f85c50ae6178c3ef84ad0e1725cc16c8962895b034c2b985190b8a0cd42ee85930e12324c6a2870b095a12ba46fc2431692377c56a933915fd1ace19b8121066a19e42b985c50bc61f7c7a782ed07a60fcc2ee86b303de3de4393c7270e122ff2359c8610d6520c63e284de8ebb0f4c5e6828d07e60bb40f78f79047a08ec5ef8e3117d2328426f46b394aa231c51a467996920b6458945c38b8a4eec1ce938a866f3d1c09042b990c22972090c33702420ae42e185c50ae6178c3ee8f490c1e20dc4c0460f91be038c07f88f31855170e19a857b16dd0ae63ae892c82430cd409086b30ae617142f187df1e9e183a090c337066a048415c93db15810ae62b985c50bc61f7c1e78d550ae617142f187df1e9e1f747a4828b079e0fcc15c88f301c60b2c33c824d1a6a003c17980848243090c41885c308360482418c9130fbe3d3c4184337866e2e7c3cb4bed9c62429a5cfc35f16ff0fcc7cb4337860a0cda33ec5730bba19f257fd31701e22e7a378c5dd111a19f62c98862866f0cd433e83370de22b062e285730bc61f7c7a787d110c224e2378c67d0ae617142f187dd1f821f7c7a787e10e761bc4307c8610c1d1bc62ed83f3079e0af4853884b0806038c0b7819106820d140e18d3517d201d4618868d1f0a3b0c2728fa715fd0cde12183370d672a045b7858516c61aca19bc5db03de0fcc1e782bd214e212c20180f703220cdc1a083451c6234d47bc8be90d2a18047c28a87007613943788837160119f6560867d0b8a15cc2f187df1e9e0ae233ec5c50ae6178c46387df1e9e19f2560cac10242244a560c7dd0fbe3d2439f8ac117da13d45bf4bed8b921614630900b16ff2a4c08b8b7e90632fb44184f198caa20ea70ac2911775377e06983d722b6080c425815b183e2f326edc75702d118660ba86189b17093c8e54d559e9e3e6c7d389388a8705d436485429a432b5478c8b8698f70fac06988272712169447f915f1fee401a53bd27b10e51d1e53b81710a0e1d1a53bcbed14ed318659a93cb14b92b0651e811715812dee07f927d27592d8e27a8b9e918f0f949dd44cf8b8e355219ac0590032133a159c5c91ca908b61ed83df159104769ba8b8280470f0c2e483df118e178c116802319a5006602c811d0f220cd415989c1023a00644e985c9079e4fac41085e48c3301dc1b781c285670474159801900b10ace02c811d0f220acc2c28335056a4dd46308585066a0ad42e485e30fbe3d3c08e84ff151a3e542ab8b7a8567047419a861914722b749bb85c70fbe34841594619866a04742e485e50fba1f7c7a4900d18f629cc30c8b631a430f347cd4c7b8aae3d3c9c18fa714cd318627f8b8c8c9328e408b8abc85670acc55e433580b20cd42ec841b02390cd619a805889c30f149c54335866a133e270811c866b016432484cf023a1e444da89d5079e1a14601800110261e948948979066a02dc8948c1d072d0cd6042828b07ee3ffc19a8f0b05e603f41e0c3c117c1192602c811d099e13842e4811d27d617943f187f30fbe1e4463d8c610bee416c1fb8ec10f420a2c60e80b7019e34d42fe80fd0d1a1a4c3128ffd1f7219242da8bef0d0225e46c586aa98c317242f287df079e318263dd3eb0bca1f7c1e7811d0aae31867cd883713712eee1f7905496e70f5c0698f8d0d160f5c14580d310ed22ae14588aa944303e407e8024932b3d3c7c048df87de07b41eb828b01a6237a463c3c3132a231c940873d036e4b5a4cacf3b0786231c0de92808f930e6472f8e0489c3177438483f70bae0a2c0888c451bb6492c1e98ec11bb221dc11e8d35054e377c025907b0c5218cc6678e471c2a09cc23684e08f3300dc04e4797903e0dec841479185161b340aa475d9e8e0a2c0aa46cd81a630722d0c17107c631ea2bbc5850a0e1b322abc38920b5133e3ba8585080f141c2f343c19a6a21da17fced707da175c80381930f8a) (q (ReplayFast.packedGroup 6 0x4564804870492b305640b080248ddb0b8c16e8af68dcf14642b6926884571bb429b86e6845308a41158776925b0f34050c3970141247e4ac89f501ce272a434c9b502f626ea3ffc3c9079626e23f1c0a9021d1e4628c91be8edf08ec012471b8b96131c7da92168de3396c5f446498b96493a31fc519243914be2ec852e86d327ec1b48fe68c334bf499b4099a61602620adc3d5177e056c41c82088c1f41b494c930b1ac5170e5ef87048a8f0bb419044eb809e38ec36e8e42866f1a8472043319dbe3c0c2358d0e85ff3f74191932485eb0e6c5dd839885af0b9c4f042b9a686389467c422d937a054c4fe4221903e0df4841420f85ea27ba0fdc2dd05b227820b1c1fb02c624c417289e882c7083c0b181fb0f2227e416c89e8841f07ec512868502c6271c95d893100022184408876b10163f047ef80b7079608844fc820f13b20af417f8a2901c628ac2e58792841f0f2c3428fdf016e2184408876b0002083c110c3ed079e100c1af828b010a307415282e9182e281a107c9f9051228a20fdd0f102c507e654383b70e35058e0b181f905c627a20fcc16303f2083c110822d23c627047b78a0103f60f4c7cd886b0efe0d7c99b422d93a646b40fd4221a3c627045058215878a466c9c0420f82c607e4116820f042a46b417189c8841f07e4107821585ba31c2107c3df078a1a1490880011016205c17187791e921e0c1fe835f06ae038c107821502de17341108868845b058c0fc83c52422205c3c182dd045a0ae49c089ec857346b44e792bf06d22722116c2e3102e1e0c99b836d13bd07ee16e89f283f30b9c0e1c2e3123d058e50d8a150d0a058c4de88612576202c40989271f821e943f981c313a20fe48d6880913de038c50b868f093613dc3c991f50d5613ac2e5841f0cc210d42298a191426162424641c3942a0f2c43088150e3207ec40987a510161a140f38a170b9e126c27b91f50a461d920b1d1e3124e0b944f0411d824204740e185dd066a20fc0b1934f0fc21fa439d878303f215cc9d5899b0c322c3a0fccb8313220b8458441c38cfa0f341f685dd066a047441f857302c604840e185db03f20af485386f122be164c6008bd70022113473d8f3f27120a5c1908dd3261241ac9d2863f1c1507e62ee8335023a20fc090816303f24d3c3f0873b0ae608b44a08619149108b608e85dd066a4dfc41f41f9a69e1f7c7a7873f14e626444598c03016e1a047d58b3d05ae2c220e1c5dd066a047441f8163024207e42b985c526ea070a0fcc1f90ae6183a0e1c1f915921b241b98f7b0f96487a08ec16302420cd40e1822d06620ae408e4331971e413c5ce422d83860cdc33e41c382c6048419a81c3066208b49a787e10e2a31da116c12102c6070c19a867d066204742b985c5170629cc1c28e3d0b8639ca08ec5730b8a04741e2822d0f810cc65c78a8f173a16141b983db0c9238f20e1c11102c6048419a87e30ffe176c20d82bd214e038c0b7892d06e604840b18573125a4d3c3f087150e761f743e1876f0b8a070c0e0802b0d920cc42a393130c961184137904515e213fc34791a4925b2cf416c8b088fff0cd409081630fc64d3c3ef8f4f0ae61ffc9ba912714711ffe9a787df1e9e1cfc5648a731806231c4598681167a02dc7d547e3971e16149ba8adf0bb6106c5aa82d91641183e564899124ae039c5c644cf8d921ffa0fcc17502e62b2208ec11d15a1058e0fc84cf0cfa0cd40b18ddf09f215cc2ee860e8f03144c4bb460f8e121f8a0b1c4cf03f207b415e83d10cfa0bb41c48f71015e2fb49538162899f183c09084cf0f022b4446fc3c50f451e0609084cf066a183c3c093bb073a1e8a3c0c9af1739183e0fc860f0e4f0fcc1c488fe8c1f0cd409081f90f0224b4307856f1579183e9a787dd1e9207e409093590e4e183c5cd92e313351e064968b9d15be2df41ef801f0f021e9c46f492d92f24d3c3ee8f49125a231c47980e30fa20464598497995be1e145be492d8fa22af218bc8150f4e0c5a46dc2e3149119262e38bae83f3048419a81f90c924d3c3ee8f49125a29f49ac8a3903de236c16e877914b124b619a812103f24dfc3244727a6b2231c5a246498bba2e74547802315be4ac45be81ef0ef230a4147872683f3048419a892d269e1f7c3dd864903f214240a38f7e83f30cd4090892d269e1f7c7a7873f11b6045c4598c03016e1a047d581f905b22bf2324c335024224b4324937f1472231c2ab8a588c930cd4090892d269e1f7c7a7873f0c924eec463839d03f225e40fe80b725421bd24bcc12111b524b65478baf0b0a171c489d3490bc5237e7a08bae91b71f44533484f82ea05cc56248258b8a0f7472a47e391b6164c78642b987ae034c15c412182420fec19a85dd0af2164c7a947d985c62bd22e1c3f903de170a3a3c5db07f23202378c3350bba165c7674679851a30a46004509879e1d741c48dd68243142409045fd866a13e22bbc07722e914260888f510ae6142419a85dd109d0ed61ce83b4880f05d40b9894e8573429c15e8bd71a5e080a090c1210cfa0ae419a840709f226342b9937512a207bc1fc85db214e457c6008873181d101e20383f903de0cd42bb85c3851603fc53b84de8aef0cd42c286790b8a178c3f0871518ee2ce416c8b04880f0cd40d186f10ae60e642038ac5160a05cc1c38d9a880f) (ReplayFast.packedGroup 6 0x1e0a489eb0b0a19f4255820f00322aa445b814b166a05cc58392570fbe1f8439f873b056604449108a5116661cd445980ef01da001a159c14913d6006455481730b0a25bc2bb8ae8829705244f5867d041e006455485c90a623d44910873714a1052600c820f02920acc0a58579136e00644e585c91225052e1e69221097a27ca0a4c2b3023a12fc9108542800f05240a580070e55150e2e4858526ea178c3ef854324921e8c1ce93bb19a6269452e4543a312294a25fd221231228ba159c2b3023a17f44f982b78b8a1dd43b042b3856601647a885e10b8a12fc49082b7136d12fe25f82b300b217847a88173160e1f7c3f0873b249224dc2bb8a40897f0acc7a885c500b217844a58a2f056f144c9b942b380b23d4480e85e10b8a051c2f187df0f763df214cc39d0de5083e00c85dd0e12083c14c89cb0b92237a14cc299078a0e1482787a3263a2aac80785c5112d0a661ef82b2841f15e44f78aed10ae178c1c3866726ad07de27f8ab283830a6414b84d280330064853820f056e0704596878b166a321c59586c902de15c459985c709fe177c3ee87c3242d070666f87c0831315c46548b3280330adc1078019031227ac25f82b7041e00640c489eb165a48848c48a508313062419a811d13e627dc9f584ae831307dc1f583cd1ab2429c0b781891e8e100c1af81c113ea276c4fb885f13da17842a141c18bc219e467f87e10e76053c0e0467994b6290452e8a530b8e150e27f86670d92177c284d20f0dd507de4f78d592312295200cc2b7003227ac0fb84bf82422cc20fbc2b7003225bc28989eb26ee1f7c7a78f43224e3c4200cc4bf056e14244908513003207da284c5dd00b220fc2e2857300324d3c3ee87df0f861eec9bf85191efa150c0a3850914a512fe15b820f0cf22cb215bc4bf07f2176c15b82bd214e457c07b817f1c46241e04787ab9a6a04ba35bc841025d1ace2ed83f9057a13a646e842718da124215bc2b7057a038c27483350cfa280c42f8a0514024fac3478ec30ae21eaa274c2b709d20b644ee44e9856e13a425f9221215a216c2ee80050b26241a274c2b7041e1aca25fc2b709d2016416f824312be321c853897f02de15c425f46b18bb60fe40f788d707ae1ac47ad915f23d225ec4ba8203077a2fa48b5918485ef1adc17b44e9856e13a416f892312724dfc7a8485b85b2290a274c85b09d2248a42dc05909f213a47a18a010e23144c25744e99e8619f215bc3f9056e3e4c3e0444b889620645f442b78bb60fe40f78679214e457c1e9818909d23d1c20181eb1ef20ada32ac5db07f243243888be8856f1f9c2ee85790b26379415b8e390d2a4c8471d44bf8cce12fa274c18907a61774384865483130f4c15e80f707f20cd467e84e90a5e08ec1a982a50d120edc0c48be922d61aec1908805807204ba25fc6c906e212fc40286ea90770dc48f947119f0a439a00cc3cd0bb60fe40f782bd0032429c8af8747182a3dc40d246798bb60fe40f790a70cf2303a32ac3f903de40448578c510caa0a3c41d467980b219e200cc019065f16fc6a5832f0411083e10782dd05c62ba227ac36d19b9061642d882711ae055c2d48184841f33ac16e820f0e222bac67c864114b2294c1b693b9057a429c52e8a5b01c605bc2e285710d9213d42ef87dd0fc2469438a936a95d7083c08e89f3097627d2388c20f0e2219049dc8d050fd21e0c20c8aea9a0b4d9c5aa890116b11c4619a811d0bc227dc38887df0fc21fa439f87150f063cec20c83d3028e27b43ae8dd706be40cc4ed490d8ce22432107c20f07f61f062ee89c0841f356410789b7078a1f0452e85c50f451f061e2822314a60f6c3e085c714b517862c2857113ed083e10785790bc233fa107c22307f6177438490af0d8a46242bc820f245933fe2f187110b8e2d6267ec0d707a642bc80886551861328627a85de91bb03ec3e2884111b9217e2e2885e84470fe41118fff0dae066c6504135851a04d267ccf6324620334060821c99d70164a0284f899bb1b24a034ca98a0240da649c03f0072049a640c3e523bd226604781d3113109be1378d5c98ef1a8c6fd4c718b7e209a115c6670455318607680550265316e1f8909084f309e466e8e8104de399a5f8c20b17e106a60068009035109e613c826304f633aa13ccea104c2346a136cc5b04da09e412f8e9c84db39fc1368e6298b73b1473682631d15082e62d820b0661316e231846f08e233fa615ce37198e06ec6c24c1780ce3fe40264c099b0235dc0da8ca897fb343c777845d1a092fc667e8d0c97b701bc0d04b9f801630225c7c091011600925bec13920a10d4e0678bf084a7094c1a94b7b8dda2d2c16c8b1496df013c6c086dd1b052bf60d58afc843b388c2d385a5200e08741d880fb0f8a316c0a24b639352210257fcb0305d62c2a262c38905da4cf433690b70c9e1312437c17106e621ba57ec575111920ce1ed883295e313f49eb4adf915a47f4391440fa2d6103a560c37917b50b161de82c506b92af6871835c951f0ec4178c3b705e24fa253bc49b16b5278e3b489c090fb0a2c46247698516278a0c2c0d30f8a21f40c28768944b0a2c7c682a525b2049a50ac6c906e205ec87d8fb3097d27ee0ff91e51159278e1a483f516f5270638489aa935f022401249ab8bb60fe496d479381e21e4a4bcc3f31d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf141788a390a024e2a0cec5c90bba15a40ce8b9d1726163438486bf0af23ca23b9c5c90ae21dcc7ae419d8a1a067223bc38b08ed247e1f79124923b172c57844c5879a13122f0c5e124710b5619a82d48417159c1054073847601ca320d3eb02c5177e06785de865f0f4419743498692190248dc3cf1cd10bde0038b3682670be4099412185f2048209ac14305ed032e065813481db0be4076411d8356047248bc3f7122d1ba608886e88dcb1da400c45838b061b9246fc8df157507860f081e2922712f455046e58cca1434372892f0d55243e0968f8f025d1336266891891cb13fc55f48dfa5da28da46cc16b03b5234e2c18a649193001c29f8b6c916f0b7400348978b8e32821aec3f306b9061e0c392b690e7171448c893890e3196c882483f8a2620fa3b9d1c90ee521a63e884f890b30b8c4af485586fa4742267c571099d20fe27f8986899f0d9c26745698ad22f8a412c2eb15bd208e2e2887090374f6c00c47e98d9247ca3e9c4a9190903f606280fc8f9315c49ad47c18a1a48ca375ca6f0bc62a0231fc68100020cca280c5c7147512b628080e7263111de176818b12b20abe0f98e1482970c54157410384fe09f468740dd85f204cc2ee84ad05f204cc08a80dd05160fdc178833527d6217c0818b730c161a4461d410382961bac06e81030bca1f743f48f490f0611dc31f8bc905c6277a0a5c3350dd603740a587bb85c6279a375c11505f204cc36680dd07a6040c178833527d6217c2f287dd0fbe3d247a786eb056e2f244dd886114151bae7cd89c48c7f32444e74115822a037437580590cf9045617c81330f7604543bc8c431889045606e8f5102061eec02c81a31e861f046d6863f10d2409c3ee8f4908ee04543e447c198861eee7a880dd07a60be4099828b02060fa482d855723621f4c60e92990c7e1bdc3ee87df009e3d243dd8bc91f3626ea3ddc6c9139d037617c81330bba12b406e42f187ee3b041e980d705e24d8404240dd85f204cc2ee80dd0e120fdc760811d07a6040c622808505e23d4402c81a31b5a05cc3e442f187a60a2c06b80c50bbe0aac43b82f10049037617c813307ee3b0408e828b0206177482d87d3183a035c06e80cb1ea201640128573034641ec0b2859323711e761f7824d17650a461278bb2818b0a4407c84a5018a02d207ecb8f025a04bc07e884085e303f417845619f72431c32e85608f03431c09647758d261b4c4324741a0824a2a203c407204d07960f2875a85734d0c15c8e2510463102388d1730e211cee22d8ef88e5709f41408dfa8e4f00ec7354711808e0c82375c507125519f62ee88548cf32f5c8534103a14e040c15e45fd8d8a48b2081c5fd0a620be4099810307ea07bc43946458bb646322fec2f902664f6c7a845e1859240a461045df85160f4c94e44bf80de112a1f2d189128505e62b880548293247c8c54133800e048409984bf0bc200640bc872702920f941c482ed079a15e4669816f273e228c357929b1b9905260a482b682f3171431f87dd0fbe3d242ef85fd07ca326c1098bd51036246c0bc87408bfb49244da45df87120bb41e685c50af24d9c3ee87df1e921eec2ef83e5042605bc7be88a3028e1aba2efc91d0bbe17f22f0c5e1097e04cc1e68121000e006433c82b707ca15e43228cd302f612f450542b7856e274a33cc4bf026604840038019244205241f286448bc7178c5e446458af24d9c66987df249221a20a4d2210b8a05244da45fd8e22274a2f0c4bf0242001c00c85e10bf918fe9f691c28bfb0b7c48e45e18bc2178e7a487dd26cd17865e493411249177e48e85130ae2179c3ef901d0f7618fa25fc121000e0064463811d0ae64d3c3ef87e10f761c5492484bf24a628b225fd01d028e4942099c121000e006409982dd13a214fc50b4133904a04cc463937f146911de4e88bc9141104ce7a1811c8243001c00c813308ee425425f85c9079a177c25581210a0e1a1432284bd1389177e25f82d50a7e3d4408885e10bbe243c02a45e19526488427c45df8bba223225fc2d9154911de0999095026612fc02c8007066a488408885df01e215e41f28cd302de11dc2f093751386216402a45e191b2015453a45df87ca234a25fc133212a12fa2bbc08f135d150e12a8ff283c33e3c0f044bf8266001c00c8059097e0b644e444bfa3120cd491082d914590b5608e8a22856704bc095805f0139062609591cd025d03ae06b82a880ab0f942e48cd3251a178c02a80eb0f39052e08e8a188267001c0c48f5102960b742bc8132841f14fc53f4133800e0f942e4811103ee083c669928d0bc6015407587df11ca04ca107ca7f03ef402c27f925c831300640c480068297052c6ac872d023a286416a89e683130b7428d414b8e5a356419a4007803203b455485c9000e29440a4c3cb0f45001e0768019155205240a58007079e39a459583e301a62edc09380e311a5052e07680191552172446f8b2c829303b44b78f51029229449a48188829303b47a18711166103be283878081db001c84a8019000e03b407785790b92178c3ef8f4f098e449c52a40ed8e5a03bc0a4814b0b92178c3ef924901da29520a4c0ef0292052e2b88f50829317242f187df1e9e131c37786851e862d12077c0ef029228bc0fb88c882930f540af93c3097a2ac2077caad05ce252a076c2e7126d) (ReplayFast.packedGroup 6 0x441470b419d80aa0c1441f818700b213e42e285e50fbe06661e78f9b05ca290a0c3c05909f20f3c4a689230bc6470c4bf87df11f63e6c439417985160f3c7d593610f6103be145860e80ab03bc0d5811d0266061c91081790032001c02a8a310a7e29a202ac1110b0a066455f88cb00a9066629f819c82f309540cc80ef023a061c91081ab026605e48568a931046161418b8fa682f30954077811d030e48840bc82d58f0a28ea0bcc4ff02f1095695880ee8333061c077811d244223442b985c50bba0efc2664187830e066400380ef035604cc16f82551ea1066607781990a2605e20ccc5851f4e20543d38b072766255a0bcce5d1f4d03be2ee80ef00320be40bc82d500e63d0c0cc90ad138a217c51384ff111a4dca16ac0ef030f0c1400c417981de006417c83cf07da007464390a702fe176c8af82bd03de1d1c8e783bd12ea184c0c340ef81de05e40038fa7102a34a44fa417981de04cc0bc82d5139905e67d388150f4e3d044ea85c9270d03be00e805909f217140bc8f43095e001c0778918895f0fb425788671e860f3c16c8912895f3d0c00e805909f20f3c7c987d1097a26120bcc179066a001a1dfc7131f4d05e616f801d02f224cc29f894282f3007402c84f902f20b644a44335803a0c1602c886882f3007429f883502f10b5629f8a02856f25343e6897e84ab231c4a6422f80c20682107c14f045907fe93284ee8333206c00e819903fe133c50641ff8a62429c25f82bd01ee1714039801d032238c448c850d143a2e3c35941998b8a13fc48c418591721482039c01d023a0cd403985c9030a0b5406e88371409061608e801d01ba061400e80dd00e6172408e938b077e12f43ff41858fa22802039c01d00e6047419a82b713ad01ce9ed801d023a01cc19a885f030a20dc16a4185803a0474320833510be2462039c1330032273200ec0730d5a007404a822f041e48bc3b4818500e6066455f85c727dd0666117820f003a02543b4818522520d7c12a891b00e607fc18285c705d60662182cacb15362b242bc89111201083e117876900e6083c1828ab905e2215c40193ee860b083c117876900e60f0c18283d305e203b425792fd083112be56584bb15910ad61718aa4845f08bc10780070dca0ad41f68f9303390c166918abe856b083c00386e5116e146a12ac0d725dd07fe9668aca8333488c0cc8722830b141c09780d70569007600e818500e609541e7922f03fe2dd47cd939483ff095491780731f2a205438c81ff016e04bc0478d6284b31bdc2af425584aa01cc12c8305172a2da47a083d310410c162e4807307861e8a12cc25500e63dbc38b8b9484ab1da40398ad91e821f7c7a78f951f360f4c55d4185830a08be3568072841f166c0394185803a06141e783ed0806083c55782d9153d083e15e90a701f605fc0e687aa830b00740c286e5000e0b745674185803a17744e08acf030a2aba00ec6710a1a00720cec2d9153106161ee81218a524b72076c38b10d501ce0398bb701a604ba039c07301da246c0908a5305b22912090c185024203b40ce8fa7099e202c7e082d9041e17243c98a4a833b04841b382eb030a12ac17c807301da246c1e78f110792133c342880b1022204c52e85ff0e2a1fcc3c58583046a28bc52b81e907c6025452082550eee213414288e6830b0484076891b033a061409080ed079e0bac1f083c91f4e133c40588110ed6489411a82d91492083c06b81e925660a92107ca2d0f1629320c2c12100e603b448d8a5314b23e9c1b380d710224bbc38a933f18de295a090c073000e03b41f68f9310b501ce076891b079e0a2c894887d07d20d7c0398185024229d4342820f000248fa090c1850a0e01cc09080ed079e246c894835f10fa0a2c1758773041e141c1f48a4b15263e9c34286670eea204c61d87f304b1083e1e48fa70d0a17fc40982350f4a4f4c152418580e603b448d887d030a06765398a7501ae37bc9778a70830b01cc09080ed10fa0f8c0c284fb151906161e7887d245e035c9778a250f82038c98c412181da0f3c48d912906be21f43b4922f146628b451d83c91f4e133c6f791ef102228f451b81470ed61dd42eb80950b1a077497c89171ffa220a039c0ed079e246c89491b106be0fa443e8769245e0a2c5188a61148629a42e4866709fe01cc5338685093600041de8135024229ac3ba85d71876245c34686f70d5608bc3f787f10fee3f043d087a709ce47d49d98435083e159c24988d2824315c43648509112d01ce43e891b245e2984894876914620d7c1f483cf23620a2c06b8fab26c24bbc51282a51ac60ef4532867118aa038c96c92b5001a0ba409a807305721dc435a91cb03a229ac37d856481db03b40c280d30e5a21f41eb82031e86051c090820f0b92232441b819c841f2ae45688857106d048607680d31e8621f409088b7041e141c98d80e30255083e16e84fb16a504860768f4310fa06141828b1881db03b409084fb14fd048607684e1146a1724531820f14fa141c3b087df0f424e2c342839d2632038c28084af024114061e9828b240e000453f8dd9243202dc43b420f94c60bc4107800689c317744f140ed81da3dbc07684e10bba270416e8a2e89c31da427d8a3a81db03b428085c909c11406280856985c6290a280c8b705e2236a076c6e51462140416e80ec8a03)) (q (ReplayFast.packedGroup 6 0x13a0c6cbf10416063419884671dc90636239934a8307001c5608b7106fa2c5208ec00717320de45bc40ef8176229c01184f90f160f5c08e828b07d223ec8d88d2b1ac6031c2ce818301de175c12c4183804613e42c582b6823b008c27c8ddd0239057677f8eed08a23c8a08ec2c5042e0a6435f802309f21b5c2eb80bb07da4ae445383d703da17dc47f86f706be06344ba815d02ae060c2ae81dd090604720c6c007031a094404681dd109a051c58591ef16050b1601184f9056f163414cc6bf05310abe0c681d500ca081c2d38852842f02ec453802309f21e2c35f82990b1a251410b8157004a042c3314299800e4e5c3388e4284a310fc0468ab4842f235c1eb82070406267c611415d87ae169c28e815d1a55062e003897d135a256c18c89b0823b04747214187965e47bc59d411d8d3e394205dc0bb022f16f4011924309f102ee0bc80071316008c27c8233132e02ec4d04023823a491c1ea8117051623bc0118186823b062c8d58f430316045c43a811d042e0b9c4c3894d130a0f1424d8250842f085c5b542558baa1cc208ec11d031509462e681e90f21062e003818b131607de00382e51605062e0fb811703160f441f481ed051623bc894835f077a0ba407783c90d221bcc408876b05fa08d4153882b1da60054820923683ef23ec0c5cf43000e1c2417d89ad0d0a26c427b8f1e820b1c240824117831646ac0fb82e70316491c08b82171e862daa10bc5bd07ae081c0a38f7f0f7a1a1440886ee83ef062c923811713020f140c585bd07ae081c0a3819d8de615b481d8f7c8317001c08b818b05ee06644be418b83160fe40ce8f930d6106760c582bd214e12e4003818b022e321c5b3928319ba2dc20ccc00704a1062e08b818b030e001c5b38ac3142a2c0a0c5c00707e606640c588fb16e106661eb815f05da0e2c18e86af06aa4c8464491588317001c16d898a830f001c128895b02ce265a08bc2f90d62045a0bcc00717f5045e08e8117000e0fec38482fb05ba25f2099c00701ce03945ad4117822e04762de8133028e0f5c1034117800e045c5a58ab703d2173428c8fa70266202c3b281471a9616fc53b8b56822f001c08b811d1f4e15b44088715119e2a9a08ec00705f61c24072811c826714642b69212823b3e9c40588111e921c5410b88fb000e2c2c2b688ce822f001c7d3856d10221c54467896c820b001c17d89a081bb001c5d0407380da189202cc28b07a6143c454405581ae3eaa011c1ed177500766f0855e800f001c01183f71d8203740518055003a016414583d30bba0414039800700460fdc76080dd014600747a8936705ce1f747a481151792045a08ac2e312c101ce003802307ee3b0406e80a300aa007402c828b07a61774039810583de306c3848e65020a4042039c0550046037400e8f51000e0fdc76080a300e64d9c3f08715022a2b1472f8a9d0ae21fa208ac0dd003a01649a486ea81ff2b4451a92bb12a1028e1e9838b055e11dc1768dd703161dba039c02300aa037400e8f510b8a001c0f68f430ef2200c2f287dd1e9201cc5688ad32716126c1cf864880e72f244c68b83170a039c3428bc480470474003807300460fdc07f84df05160b2c036923701fe0d0417183568047047400e80a3022a01cc0998023146223948454023804615a2099c9b90f36280a08ec07305ce028c42c4115822a3d447a180730b8a028c1e2938b05ce2612039c007014601540398ab90bb6106c051805513022db443f87df1e9e04748938a62823b028c02a80731572001c4c08f430146015408e8b6b13fa4aec4778a6280e7028c02a85c90266007403989fd18e21cdc5314133814601542e489810a2617943ef8f4f16da0a64256401989321922003c0a3000e0b740518007003201540bc801d02662ae44fe858503ee2db20bcc0a3000e006402a817905be25420bccf510146001c3e4805512e614fc4ce412187ee1b5c1628ffe822f0b8c4a440a38af6028c18281159e8601ca051c305066a04543e8807301ae0f2402a85dd1f4e3dbc0908379017620441ec83a10ed60bf411a82a90e121a24343861713ae028c507411580aa4bb44de405580aa045400e807327b648841e780d705160bc4155868102f2045c0c381991f3628c43e68a6083331d243ef8f41157e4ffc5b24187939a280c2e487ff27cd045e0c38055022a01cc06b828b079e0aac340922127b6045c1e486f5093e0b5208bc055022a01cc06b828b079e0aac34083c7189a045a0c3c055022a01cc06b817926c20f3c1f6828b077a0ba4152823505561a04910801d030e26ec1b383c90bfd061e08a801d00e601549ed80d705160f3c155868102f24d841f683bd05d20a9411a83c7030e0d9c1e385fe830f283469889ce82f30fb40bc86931b15045602a83ed00b204542ed81870aae48bc760918d0cf231720c3c05909f20c1402a8115107e19f41e781ef010a0a2c82685db07da321c853912917960d2c0e6891709ca013c3648af8822b01540c3922f0229061e182883f00b213e40c385730bce1f7c3ee8f49023a01540ce8f430331067602c84f9079e253415b88f31f36038c08c8938830f0c1441f805909f201541458187033a09544e68a0301ce2f14340868517a2280212ac305107e015402c83ed11fe3f0c2b880ef1c4e1a4c37b81d103b2013c6cf867f0a7a) (ReplayFast.packedGroup 6 0xcd420883bb0b760b6c1df882f27221264922855309ea294a2a9c3c503ce1e421ddc0e30b96058c2a993f3077615bc2638b31102222043de8fad14b1154e0b785cb0f5a1ebc39f8f4f0f8e45a47bd86c517d245ac72d85531f0229622a9c5d503de16f43f6912a88230af4071811f235a12a42084335866a499448e441188222d32254c59505b510469f989950f590c765f486c50e3507fe8d681ff168e49b45a485cb063a16ec2de8b4514aa126c1d7c1e707961e4218ec1ff0baa0fc4803819124da46b45a48b47081e148440480f7023e07bc2dc836f168a12a433b831c86df0fc440485d5200e49b416d83bf0b2907fe85391ad03fe42bc5f985f50aa64a220ffc1ff235a2ce408f89ef0baa0fe45a3915f06e616041b785eb02b62954916877b0d9219945a4858916850dbe8d6811f13de160416d8b450d0a13dc44241ffa35a2ce4596811f235a23d44f7411fa35a26ac38381ff023e4ee48e285d5075e23841b783ba875f2d0c27a8b3a86df0cbc25583af063b1a1428c831d10161bba18ec5cb09ee126c641876483ff047c853817f057a03dc2bb93b91c0647148d685d516b22d3c470858f20de49ac5aa8b49083e13dc1b7411fa14e05fc15e80f70aee4ee4701811f03fe1adc18e432f968e13d459f431da35a083418e843716a907fe08f90a702de0af407193b9235a083419793df20220c745aa868d09fa172c0ff8334865f46b485393b9097e47143838e1709fa0cbc5a343bb967a13d45a243af87f2350c8628be91e7a3064345411fa35a4ee42828685084247144d5870706de2d245a3857d0a32126c08f436f8d0a3e0440987a523ea0cbe59f84f516b10c360a78162843f04940f0421b9c021af46fd419783a60c32066c07d07760ebc95e8000815f02bc077850c815f1c8c47a860e80e702bc039878b065e058c9368e53019a1c8c294836f0dca1604333902e819b0fac039878b24da0a5482340af87d601cc2ec9007015e0f4420882030222064c3c58ed71ca6473c0cc8168815f0fac03985d9200e10444b59329007200dc9c4407387d6033427c8023015e01cc8538c01215501ce05783eb07a244a4145819701b2087c10d881d18ba01ca0cbc2090fde16948af40afa14e0af40c88197015e20749c440c99bfa331c0dc8d84815f065c06684f90046064406481631ca60f443f480af18f91b9634286e4819b31ec1f583d1019a080c10485a51eb6463480388051a5d033606680c117d91fbe10182091fee38423f4c59315fa218a10fc3eb07a207b410f83eb07a216943ab8d4a81e31bd40788730800f1fa400387e903320e0c29447e983061f860cc86ea8fbf1cdc35683710af51f76176802302be0f5427c8dd70d5e063c609835903b616348a440af815e2f323e8c5c702e616123e6c6b1244a13423d3c3d3077a315c3a880cf0f4d1f2e342889e82bb05743e047c9922a230435086a91e550ab61e982ac8f83133c3d8c2d90a351eae11f903e8f4f0eac89a46d9839a2262148c3ef0db20a423d1c6c5264d1e86729841a800f001c560479b800e2bfa376c0070dd91e4e0038b7a82c7001c0b1478f800e414a3c2c007272d1dd60038acc8ee7001c9814771800e4a0a3b7c00717c91d860038c728e8f001c6124737800e31d2398c00713b11c8e00389968e2f001c4be4713800e2ada37ac00713f1145600385148dd7001c4d046e5800e26b236ec00716811b4e0038a788d6b001c5b346b1800e2e2a356c00717111aae0038bac8d0f001c5d1467d800e2b6a33cc007147d19ae0038ae08cc7001c56b4641800e256a30bc0071435184e0038b988c1f001c4c545ff800e281a2f3c00716e117960038a2a8bc7001c50845dd800e271a2e4c007143d171e00389e88b8b001c59445bf800e2c0a2cdc00715ed16160038aa68b07001c585457b800e2c522bcc007150515ce0038a8a8ae3001c5484569800e29b22afc007128d155e0038a4e8a7f001c5914529800e25b228dc0071639144e0038b268a1f001c4d8450d800e24c2284c00716ad141e0038a5e8a03001c5ae44ff800e2d6a27dc007145113be0038ae489d3001c5d544e7800e2e9a270c007134d13460038b78899f001c5a844cda6423d6225ec39b103e12ee30a8d7a8973002400a888e895f01bc0308490895b45cc248449f9c8e1aa4719441d85163e7c7c6441b8b7a3d8c05d401d8dae00721f4c6bf1dd10f663699002878f16242e89208877f03dc25f83f9032238c45c784e887431b242b692170f9620ea1cfc62922050d2e8d68bf280b7016c69343358b9614642b584370a810cc62de8bbe84273184109431d96a646b456e42db8b76419a162c06b10310ad600382c506f20b6c15a8a951f2a278c40b8ae70f06203215ac2c505b60ad48d682dd0fb10ad618e8f9506f2205c3c1880d05690c761718a4c863336ac20e804e862f025433842db858a0b6c3738305800e0b8c52742db858a1b9c16d42fd90221ef445642db858a0b6c17dd0a702fe380c15e89070f890b6e7b790b9102215b438a88cf14590b561ef931c858b0b141718b00858b001c16282d513c62b0a16ac3df03064c72162c6bf0ada38bc71d86a90d421a9c2c78e431ca2410c72542b78b761342125c6f704963d1214cc18f1ffe1b5c45f42598dae0e4a128c87b0f1e3b243708f30842f063c335420b8dba))) (q (q (ReplayFast.packedGroup 6 0x155a0c5d2b102bf0b942e340af815e059a063c3cf25aa36c431484f080ab057c063805505ca059a0afc0c70aae4bb42df815d818e01540cc816680ab425402a815787da3e5a02ac91b018e0d7c02a8157011e076404a86710f0a062c0af92b5081608fc300844702b9062e2ab879b258216fa0afc157012a19c448d805517f21bf20abc055018e04bc05b80d702ae0b6428384ff095214220abc557026b144c254853e80ab17dc1ff891b018e0f3c145815702be062c02a82ab255a033c11f860118761bec96a80cf047e180c06181db03e204d404241db851608fc3008c3b1da600043528c9683170a84097415f85160a9415380c301ae1a046a180011876021437d8691026b04d43e941578516246c2cb40c78bee0f3c7a188a7018e209c5db887d01a6246c39685a70b4a080c093815701d20ffc0eb81c9118a0a3c60f806b0aba1eac6348c190e0903a61f688fe818f229c0398f430bee0f3c077802302be48c41c7922f09f2031c89e859d120a009445d81db055e017c37b86710f0a062c5d880e91add059e0b386eb0bb619041ef821b800e4c720b3c55f02ce1c8c1e6821b0c1d0f360b38f470e45086e17c92b10a1a0e3410d852882cf157c387855f0bb619041e583cd05620c9443781670a1a090c1c785430a510f362af83cd0dba1c3e1d2860e8dbb48bc38b43cd8abe176c320850d2562183c1e687171f36143c3a48c788bb7176c29482e30dd5176e2af83cb0bb6143429486d9870e4a4a35cc6f712f1176e2ed8f5b0e461e2c12186b919be183a35cc6c91f2a204438a88550a511ade03589592375177e53f82e3149502d6178828b07ee0f4c2ef8ec1144202d4007907b0259003e00787a689df429c03382bc8267161480f851281d304cc38980e909dd02ce05983bc8d670f8c0f48777050a0902346cf490efa264a33bc38b0fb9165e867808f024a358a278d0b72395117e04486d88803117c34686770e1e341a1e0c7072361087e2c792ef012a087c096433ba36244a41f78401051613c400780851e160cec17983c105990df600286bf02a2361a10dc66706fa086a280d39b1baa09fc6e544f187de479a1f0c3ef1579083e107815114c50dd60de8df4857305fc08241f987a60aa40fc82a482ff4f6c0bf8792840b17fc1ba85c682ff1adc28082bd01c64f6c03985570a260f2c1f08c6902fe14fc881921109ee126c4058fc105724b842e585c482ff4f6c63485010d6e144c34780730aae0af407b903109e21acc0bf82950d721e142e3858709fa1b7434082050b8a165c44846dd90ba300a359c3eb0bb6457c8538091084e1acc24b8551089513c61e590a71c6234f427885830b8a171c36483731b9d1ace00686b287c30fac1f08f968d67024435943e18d6e2fa436280730aae0f2c28090a702de0d7c1a2858307c21b741c78dcf0b8d1b762c185bf0f361c747ca46b785b214069ed859b0cce1b741f583cf08060d7c9ed80730a0e0bdc7d28f950d6e1404408891b0e2a45b437a46dd87d60f3c201838927b61adc17b83eb0b3601cc28383cb079e100c1af8f9325261bd235bd3db07d60f3c201835f0dba01cc96685068d3b3e0440987a50d0a13dc8fa849b102a1c640f38f3b0a461ca2344c581205d09ee83b827b1d9a1a8c763427ba0ee09ec34e8ec484f71a6483b426f8d121ada131c263194e35941308d5e84c709bc6528263194509be13d826e8e3719ec26a470f8d1a116468a46b7884a4202346c45f0cee11bc22b8d088cef11cc238873a8bb32f7c1aa445f97fa3bbc23a845f1de1170e24082ba8b53369c71c81b71bfd16462d391368aff0e14645454787a6151a190c32105da0e622bec763086115de1cc8c2907350d8e1b4836313f9154e1f985c2897b001425e452f9b4a331c0d68d8489b3462452344b39d563adc2598d3a898f302426381ad03763682263ccc3036232b2254c685233a2182253cbb926ca1252210c289172910463c292e887d315ec16e859a86db19c41b643bf8b5213621ddcc2324850ece2dd92a924110cbe1978b4286db1c243c28e46816b0a3406180b5094e25c21a9c64917fd0cd62e983b305160a3c6f8918286631c1c80742fb87aa464419882bd1f1e429a15cc2bd01ee0fe4102852e82ff05fc9dc82fb0b2105fe14a86b9214e05fc15e80f70aee13c49dc8c8727b6195415c831d808604ba14ac295030e0c7408f832f85b22c3218ec29505ba047a14ac7b127b6133a050c4090141061e8d68707030e26ac936892d1ac108161e783531f49061e38391ad279207fa08fc18726c6047a0ffc40d21464c9a0c3c707023f0c740ff811f065e061c8d68b4f09522d5421089f70afe429c0b785d507f2457c2ca833514ba16f40ad870f07d1061e0ff831d065e047c8d6926d030e27b44f8857d06da131c33291a0830f49b40ff831d065e429c0b7811f235a0cd40c38a5714a615fc332836b277d061e2ea91ad07f249b415e80f70a5e429c0c986b922be16f414a88391a4a0e541028147008e00e44868186866b0f0c997432f823e46b419787630b1216ec2de81632312296c52c84f70d0a2222197c11f235a27dc1c283c525262bd218ec1ff023e46b418e89f50ade0cbc2638b33102222043de8fad14b50c760ff90a702de0cd4346831c866b07fc853816f057a038c2ea83f922be172c298811f235a) (ReplayFast.packedGroup 6 0x1a8475a421384ee084a1bdc6a91c5d0dc669a876c86c302c4095432f91f20cbc0d881bb19610d5e00d8015021d0cde0678fef173d0cbe6c68d79036a32aa0c6c18d092e007a174c20505c6185214cc01f0ce2063214ac505003d0a3e354869f1d710a2633383871d9509de3548f68846b12d47f64223843638ac3548e3e84371a943538e2884270cdc714420f886e007a102c1ab041d0796811839882cf2114154415d82ba0e1c1c18371141105762bf8276823b3c1479c407b80f6007a086c37b040a185a074c4950802007a057c4b31a6e12c469c40a5892226cc00f40a38332001e05280a301d20294051850d021a088c57e80af000e1bac2a29370821b02bc00386eb05aa1902074c67702cd02be05180a50712059c3ee80af09f2059c05180a507120f540f68cd1201e1b5c7ff85d7065a25e2057c16700e619042868575014602941c483e705da0f540f680af0f723df40a392030d5e4c8475e88a30ef23222057c51902e617340f48f490f861d94479854109c6143a052c0a50dd61c8c1ed821a814b1c8c0518167014a14341b980af0a52199c2c0902f0d022f9c37240af81d2059a052c15d0147183c05181670dd602ec7b3850c8147059c057860f014623ec28640a387920dfc949852880ef161c00fc0a5003e01dc08680a309520e945b480a5003e07944cc80b5065d028e052801f01462e5c03b811d02190796052801f1eed04761ec92ed142620f45b440a3803e02945ca85cb0146126c03b83af0219028e052801f00ee04345ca85cb023a0794459873d0e8a3d243e18817014612a45e48acf214e05bc95140a3814a007c3098077021a0fcc8e28acf20162d0c7ca8b691d82028a0f2c01f014a2e4c30985d32412007c0528b93014a007c2b380b7172a184c2dd8077021a0f2c0f3828f0de5047600f80a5142601dc1ec40db8f7e058a052d0f1014902f693392490e9102e605c8bd8814b02942e480bd09c20a5433e80db095204743a485732019047603b810d0e7e3d3c4598c03016e1a047d587c081b702f403b810d09c20a5433e833b099e49243a4900b09d102f605285c900ee043408892b10f1d029605e923b014a396205ec411014b1c1c02a40779e8601dc273801f0c2601cc33e80bd00ee007c30980a505f21b343c740bd899e0a2427440a580ee134400f861309ce1a1481288110ed60f2405284e10f820cec3e682351155029603b82e50a3501de8d5801f00ee2d0c16f801f00ee2d0c05e8b9280ef007c03b91e3133101de00f8b9310ea2b3c0f482b1014a16f40f681110836142c0b18b9501ce173c24d85d31aa2026403b8fe30b72145c2d187650e9e202c82b8bf480ef0f5c2de8015001201a40358743040e38ac6608de31c2e434c1508077109238240f28dd0817b131c2108ace814b0294383801f0d0a2e4a052c5bd21f1007e00f850880631df43bf8f490149007e1738031023a02f400f91e312a5007e08e80bd07f60f7c8f184eb12520f141b09281003e425c1af898310d612a205ec0bd0efe13c401880db016a237a06dc10d07864a0405a8f65016a0d7c08e83fb056a162c5b0838305320d5a05ec10d1e9e300c340873f116602dc20b40a58b9e0f7c1098bd280630ac408e81ef235a0b9c43a810d078a079c06d89830ef222a425482e907b610643be877f0eee1cfc7a788b30e6a3e046018031014a1a0c96580bc81b704747cc877f01b612a48e292b112510f762cf839119750d263408697181504761fd85430abe0474267876910fa19f408683df224213441e980ed0e6e186208ec3dd023a0d2427984a8823b0f741fd811d26390d262af84e90e5a0d2408692490cfa1d24805455f8b920f1414a867d0abe165c9e2900e8b2f172425483c5052a19f441985738b9e13a22afcbdd0d55150e0bc84e0882f150c269841705c62c5a2a1c63b0551131e14a89988703131c0b1437b8a860e041bd85e68a8715ec1bb85be82a305442ee81530bfd05460a8814f0ad1144e6dd86a91b7113fe38387fc85e314d4710410d8ae604348788a7a821b3dcc17884a90ae613fc8e2810d0ae60bc425484ff0dae162c0c783ba89ff0bc425489bf070a13fc93682d5146d13fe4df8a8924fe0a5451b42f18a861dfc7a782f11f4e2992178c4ff150a0bc4289454389fe2a1406d82dd14ca0bc452b44ff9f02205c16e878314ae036c05a8a64821b12a408683fb09d613fc15a80ed0a11144e16e8a568a130b741718aee89ff0b9c278c2e312c913ae8f1841a821b04341718a9e821b13ac08684f120fe1df47a4935923c62a22278d1e3137d043627c8f75078a3d2c436835f05ce0434435898289d70f1427584f91eea3d2c1c082e712c913ae275816301ae4d8416e89f10ef23dbc4ff44eb89d61d249ac82e3163513ae1ef92a5078a1cfc45980b7070a3d2c5bb93610ef20b745a744a989d62e0427884ff09522b1a27fc29509e3263c5c084eba1e21ac2254c3df263a2d8416e80b516750f668c48a7a879b1aa479742af855e175c1a0806d117a0f6485843518d7e13aa157cfc721660f3424a82af068201b490683512452013c20586ab0d921ac2205c3f724290f361a081cd274e468c0d193db255d0abe8598341089a3b54200428f8a32202c40892010c9107de3c981db83b6015437a41db87920dfc949859a831701540fb818b05ca)) (q (ReplayFast.packedGroup 6 0x32ea08dc11b017a4bd478e8d4e86d30e646fb812319750d8e6fa8df708b632ea170c36316be0b841b443f585ce145205ec05105ee0fd41bb82e505ce2c445238a9d017a2c1228dc4691979145e338845089a319c4074449381ca0b843634429809e37e437086df1c690fd687882f780aa05e2080c1010b1e044417b80a307ea0b9c2f343f58202163c088858d00460bdc27c82e70dce15e217bc1010b1e0152080c2f700aa040217bc101100e04442c58023020201440ec870707e9008e01184f8857338a42368e088203040415c82f719950fd62e98111265219fc2f985bb11d10bde15c81231c5d0ae60bc93210b1604040288f5908864ca4088867f014a3d5c8304101857209541e9811102010ae602881110d7e0ae47c48d568573046c717410187ee3122028c0510202095608882e702650406878810083b7076c17b405180a2040617380550571014612a800d27ba04041fa926325d6175422580510b1e3e0c2498c670852123a249d0f1238a0fd493180510b1e4f740808255001a3e0c975844b0926010c02381e300b20e4a028c67125d60fd493190f1238a112c9ee85e102021754803825509a20a2c028805918a6010c05240518ce2044427c83930a36159c02884e50a2e1464445926906f2291a28dc451008e23aa28bccbb00ea016c6fa804308aa37ca28ac2e51539143e850843a821302a4830896b021111ae3da846a88df002421843fd9c1a0ff471a445d857642a4096445782f2001a224cdff199206cc6d343c39a363c4c22d8efe86a3053c0ce42f18a3a007210ac657089107365dc91a917f20292060c58b056902ee06080bb0e0e07642fa80ba8183030422e81d903a60e946c18e35074a149472193a31c1903fe9d08e3a8183025422e83c3018202ec0e681d905e20f1c85380ff042a0e2c36b8350842b115c10a82e71265115e4a78a3325762b22178c09508ba0f0c0e681d909f20bc402790a706a20e2c3648a9b05c62b12178c1cd214e076422b850d012a0f0c05d81d905e2306494483930ba64824345846f0df22fbc145931e8a1b07cc0f88f8288df0f4c2e985b1066a11bc1fb931e88df3c6438142f18716025427c81cd03b21afc178445d817607340ec8671012a120c2c8917f09f20c6487082f19c760bc46d443c388ba0f0c05d81d9174a16ec2f785d30175117622e83c30ce1117622e83c303b20aec228445d878602ec0e681d906d9114622e8e1b1c6a1144706445f88be11942348e2688bf382c2378e0887fb0ff4714445d88be11742348e0688bf38642298e0a88af11f4241889a878702541e184f9018202ec0ec85d308be115c904850d0a1e144617189668a1f0f7c1af8ccc8a1b48240f4899b133a218440585098936192222fc0bb03b2174c90480c10a1a0b9c28443c3818202ec1af845f07861436173815287870f1c1e18509a57614221dac3b517e914261728b0e87870f0c7b5880c88bf02ec04a83c708be14244b3896312d2173c34e450988be025405d83c706be0b8c4cd899d093613dc90286850cce444c817445f812a030422bc93505c624f2226c44d08ae3b8c2288f0888af115c2278ee8889b3bec76d83fd1de90db62e8859112060eea0a9c2e5148d030605d841b03a616f410383ab10020764060859108bd04ce38582e505be2bb205dc1cd089a0e2c1c6836d012a04cc00380bb05c2179a05dc44d07160e341b68095017614242bc81530dce13e20a9c38b071a025405d857903b2074c3ed86d721e6054c5b7450986da02540e6844d07160e3409982e1000d04ce00385bf0af6429c2c2868d02650db6226838d06d9113602a844c8a0b3a4412e8e7889fb3a3c12e8e74889b1134003809506d9113602a8111089a13f402a839289fb04443f0444d87f6001c0cc839281031134040446b889a1452211c44d084510ee226843a8873113421c401f88d6007a236c46d003d11a6234801e89e713f400f44f18a22007a233c467003d1196232801e88e311c400f44e98ad6007a230c461003d117622e801e88b7116c00f445988b2007a22bc457003d115622a801e88a7114c00f445188a2007a227c44f003d11d623a801e88e711cc00f446f88de007a1c1c669003d0a3e14783828777162c1dd44e787e6176225cc07302f100762eb801c845b0f5c25c4205840a08b2271c48520010ab631782ac89c306ac3cb42b587f60ad20e5c1cb16f9134608887a086ef044420d4187830e05fa08fc11f02fd0da61bb836b15f10d8e1b4836313c1118e15d936d03190ff6231801e84530b8c2df40318ee61d1c1fe877d0452134401885e3254a1b4a018c2eb0061134639892a50cf100c63be86b309f600c42ee40dd8cc6179c06e86ad0c2e15e42e785a0899f179c35692cd0af107de0fb82f6898f2e7c1ab8164896b37dc63b8dfc85a7019c16944a99d5a1a8475844978b0a01543988667070e125c33c8581205e1a147a1866a892f015439883870cce1dea18cc31924dd06be0d785b881cb039481c8a9681cb03940738af280f301e400f44958c121b4480a925b094a3782248cfcf0af910de32f80710ba23f2a210cdd104e633c220cc01f0cca391a20bc06121ca203c0d041a783c6069c0b1433780ce307a022c045066e324a1c0c1dd070110469ce801e8803003400a809c87b334d4510812a874b199400f43839d8e) (q (ReplayFast.packedGroup 6 0xa9e0ab8109000e1c240c18e050ec20f343ef41838e12060c35e8ed0818f0a2c1e780c723960a9c11e9030854b350c82e4217842e32e412e8cb70c5e40c4129ccc90d42330210bc27304ce372431790311bd61a846f141c58fea4b645fb419999b2099c73141798dfa238c877415f807a0c72078c10901e1046678e82a48213042417b815e8213066408481ab0fd10426084811905ca161208cc111080504260bc819902120b7c0ed4109838a1b5c7ff85d70222066410681ab042e0f447a189890232107498582d30211085e0cc81ab042d07160d58199038a085e1be8414838b06ac0cc817907da411a0d7c37f06e61ad20bfc46b087102c605880a91f79053631981c4823b14748bf4089a01e063c0a6858b035e047438483e702fe022419d82531cd105fe0a6858b02fd06be1c68708823b05342c58671023a085c7e987850785066e27884f3189505fe17b8006829b1f6c0c78fd30dae0d641c683bb0e11047641e86be81df04744aa814d130a14444cd80ef1282001c91d8163079605fc4378990829b05344cd8379023a0b544aa414d800e05348d58940829b001c0a6899107921bcc40887bd115a0cc4121414d800e0bac1b391ab2582250208ec14d132249b412181af130a066c0b18007023a266c039894106fe15d425c414d835e26140cd816306ca0bac08e899b00e625040a691d8835f066c0b18007023a266c0398941079605fc2758990833704740d7899a823b001c08e8991238a058c0cd898505f614b44a0419b800e04744c891c502c6429c0cd856f09f104761fc811d02c6498c27a84f8823b0f6c08e836b18c504764a083db07f60c94003841b023a4c72296d2b1130a07bc3bc82dd12ed06be00383f924c6008c4a091c5132213e41e7923b035e26141af882489ff063c83844eb86e61e8c6e744b98bfa4c9a1f1c3e3179d0d4e28c84e906a50eae2e089a884a70eac12941898ae20622107c20f1df10f363968104858f164c16383cc87bb04141c9439180d60292163c56d111909f63888432835f1c1c8da417f89fe001a059c0b3035d03be8d5800681473d0c039827d09d609f40bf80a301dd09f613e82c702fe028a163c2fb04fb01cc02884b900e60b1c1ee800704fa258c43a82dd12b909f603980d904fa09cc29683910e564b446e543dd81a612e2163c4b901a6058c0398007058e0f5c42383dd18fe2d7a25cc7430af212e4003457982fe20042de85d5224603dc8c883a9100a395a2b9c39b08cd0b1e16380610ce6452c40042c78baa0b1c803805f0752455a099c2e3026515c62dd9114899313245b1402d805a09cc04044538ae2114c77e844f1e1d114e23284531de515c67758ed908b23b822b5c3a9236d141630082fe88ab330422a8e16869702d41e99361025e04ac668805f051a0d2c3ae810e86970f4c9b08cd1051a04bc17683f31ef2174c154856b11aa0d2c3938631060e154a27ec4fd089e14122b5c3d326c23344146812f0256017c05a810e8ad32b540b88b868acf163c9f8848e823f0b7408f432186420e6a2afccbd08ca3312233c5670abe119c2328cf28acf3a9c678846d1d69157e67684731d51155e2338e0c8a8b370c2338dbe82b716f40ad43759afa0dd470c45439626291c4fd8afa8a8330e4616801f07f914a66d98cb504c236da28dc6710509141e78784671a2d12ee232846d1a2112ce89691c10e09117e2e88fb90f0e45fa059c0b30b7108d66e89287006a33ea057c4b3046a02ba0cec19d175d115e2ea83f11012401c0c888dc85730ae466043fd998a146c66142918522043a182d177174a04ba17ec45f07f90a1614282fd1c1a113c70d42fd88ca1164703410588ae041418282fd046602d415a42fd8dda041608284bb0bce062c1198f9505fa1a1a25dc0b50f250c163b082ab0e123532155c793048302d4051418b83160c142bc418b8316001c0bf84bb0da601542ee8373079e062c003867907da14a4283828b016a15a417582ab04822422294c2d90aad062e0cc818a89f70f3c7c344bf9d6a3a9c2298eac897712ec2ab84bf09f51456252818885571a0434282ab01ae15c227dc0550bb912fe1e486d889773d1c2b4444b82fe46242254493a442034c47e444b8da605c433c4415a31215a2201d3b9000e12e405181518d7e054445043cd8d7e05440028d92858312fc20a844a83f707ec08f42859c2e38242298e2884570e9471440f182fe001a06dc0db02c603c400380a3079a124a078c3ed079e13ec2f28163244205fc2ee87310456178c3ba80f10bfe3e5464c8f5c81e305fc39883e302c6035c05a86f501e21a3c64087490e9a3d3c3b38c030d020aac14282c10b8d08ae1e7822b1e8e17fa115c33b0dea05fc3988163244217747ca880b10223d2438a8c8108060d7c11585c689273d0c2ee43cd83ea062a1b4cc1702590b8629a8e2685af1a9c1e6425585160fbc3bc8dda83c30ea486f416789b613746b4411b87de0a2c83d405185ca0142080c16709a50146028811b0201048e00284ba823709540f780bd05ce15ec08d92b10ef22bea08dc87502a5040617282d6817b048c08083f7051602f408890cf21ae314c05e82e107221afc08d8eba820302f408881231fb60af424980bd073205740808d66824702f40ae8368820302f40ae839902363274091867f02020782091c12302ba) (ReplayFast.packedGroup 6 0x1a103c5d5000d07ee383800683f317d400341f78be6001a0f6c5ef000d076e2f58006835f16f4003417f8b76001a093c007024e482404a8ba50a2d049e87980072412025418282fc823f077c05d81dc81e3001c0b187bf00e203c42798a17023e27547b78a03016a0b744fa40f180e2049c1154071800e058c1e380db03f2001c0b1932d024e127c0038163024e084c0fb83c70406076c07886f7009e14f40f6800702c6049c10983c70406076c37b804f0c8e01c41838ded00ba0dec0038163024e084c0fd83c70406076c25581111c5205fc26e81af182e354a0fdc36f000d07de0038163024e084c1e3820303b6036c0aa8f610dee07ec02740f1800e058c1e380db024e084c0fb80f102aa3d8437b804f0406076c0fdc53d03da07ec0d142038b860626162812c81e3001c0b1812708ae127c0d780f1031107de003816301ae474a0d7c007024e058c10983c701fa0bcc1f780db204201c437b835502f31de41cd4071800e049c0b185bb00e2162406d8fc702f206bc2f482132042196437b804f03b607dc22b82030a7a07b40368347069a0d040d084b5028249dc34a832d077a0f4c110420381b607e63dd8a1883ef058c0938213046e035c09541ed9b3e1aa46d141db9c361aa470b41af824e127a0c5c22107360a3a0bcc12702f1060e16b87011e2d05e610986591f221e020aac5d3000d01c6093807104250546205800680e301c40458091024e058c32c87f9241a0314012815105e20e9a0a8c071011602440b187f9018a00940f88659084a447c5f0800703e2147c2e98163066603aa09ac0070cb216ec69f871b0c3901c6003812702c616ec0c680e9084e109421b865f1f8e01c42fd813502a212549064151800e16ec7af861d0cf6132426a4135800e3f1c21b812702c616ec3e484cb098204a44d48a211ffe3f12016c8b10f1200b2093c1630ce203c4082411789b6190c0bf410d800e174409780d1025a029424884cb0986180430187c9115e1322084d0c1059d0416003812f091612241d940f181ae058a06cc007007e3e3c09c84170ec616f480940d3800e174432e865f0ac9031e8f5800680af001c8f1811700ae233400383d7051616f41fb82090eae2072030c0651031015e00383d723d5015627b89688027001c1eb85bd0026081a022c4f1052a03ba018c743000d004e003801301b21d0a009c00707ae07b48f1811704a900468d58007802201540d5815100260fcc0088055035603c4084800707ae034c018833b11fe4e240ed8155045a471c1db80570dae3ffc3fc835d008a13fa02bc055035603c483c859315fa371416c87d10b8900c6009801100aa06ac38482330d7e164c57e8f288027004402a81ab035e004c1ca908e80270fb402a81ab09f6004615580c7048200c4084800707da015c7a381572452004405b80d3031605e409a401180ae01540d580f10212001c7a39093018e004c08281f900223f540308126820b0424003936101e20fb402b8f4702ae01540d581a30bae1024063801304820f4c11e830f06024e247bc8f4509ae401402681270756451a06ec6fb0d71015e084800700aa0374069818b016e3d1c22580570d4a3f7a06ec109000e0fb4078849704820f4c7a3815701ba080c41391c7061e169495c805500621bf42c181711b51037608480071e8e031c12083d300aa112c02b86a50d3e36946d38d431861031e12087930212001c910818b2312015202bc0311b45004e120879302ae0f4c08480070026002c00d837103e60a341f68bea80ab01540b18057021231c4003405580ae3d0c063805700aa0424003872d00621c2435f8f330d3e3cd2063c0570212001c43e872d07ae034c61888d718d2182c3d540558212015c003922100aa058a02bc05702a2015c0848007016a171c16c86f480af015408282ab00ae03c43a387712639015e1558771099d00c608480070062015c018865301ba0424003833b229e0f3c36580dd098a04240038031229e0f3c24980c71ffe0b1a06ec0c701ba060c086908e8307037401886530ac619b206ec79301ba00c4329914f20ba2f0a06ec39b018f042400380dd018e0cec0c1838b10fa0f720c1c0dd018e0424003833b079a042400380dd018e0cec0c140c7818e037401886530f2645c447d838d04ae322400a800911b1037608480070062015e45a92c7025900c602b80f10212001c0188879007618bc1e980dd00aa3d1c1f68f97218619c4818866d18ce0c048b18865011618442d681a3205a0ef206ec05700620aac43c4031842e00c408280570212001c018867101220f3c045837106763d1c0fb80f106ae225432686ca806300c402a83cf00ae03c4084800707da3e5c33890f5072e120c048808b06e203742eb851d18da15742ad8fd521c246ea06ec0f101b61dd40d18afd1b4100c610b8057018e062c0788109000e1dbc1e5879307ee02d406e80310451085e084800707ae034c7a188fc818f042418b800680af085c15380c700ae0424003922106be198429f82a50d0a0b4c1c7868902c50b4e35e8e4a80af031c10b8055031603c40848007079616142e392b10b7e3d1c2c182d3101620547a4871907c622cc071805685a70424003921105a9031e063821707d1031e10b82d305d60bdc063870885ef0b4c72742eb8212001c34282d5a3ee14fa169cdb12781))))) (q (q (q (ReplayFast.packedGroup 6 0x8241cd80c885ff0b6410b820903f6061c29791b106d10b9610480f085b3122c35f8f1a854f47dc15342ab84120dea153ce1d00a600ac0a3817d054e058c15580810a5e032413390b31bd10aae0be81630556085c0a3871f0eb204b429780c91c5642cc3508de91c92099c4248e5b216a0ac41928c17040e086441781db26c6186a155c14718550a9e0be820925de123c3168043063905f60be8cc708b638aa0bece1d0ce205f425d850682fb0aac1d282a71fa60b64172817d0c7634ca0becfd31d3a30f417f8279271e1f5c6e38e4d0656384c3ad875f1fd21ce41368531045a15240be90d10c7636546a38e7f0fca00a430f860104723f7417c88cc85ff3c842388f0e85cb0b647f2800926750b661d286711dd50aae707842d00123f74300842a854f0e9468090cd1a2d09b6222826d088509e611482ab088a09b6300846e84bf121c5d240af9e0211cc6854047808e0dec057416187362ecc1cc40e58fb22d2203bc17f22ed011e338804700ee0632023c45101ca011c6b68f030a9e09e2023c18d01ca0584092833f008d05866ba84651ad5011e023816081cb19c422880e508ba08b433884510cae097c1788d432179039633880e504d909e634f8f0684db038c096425f81c604b403bc39700ee03c200fc3fd003e11b423a8e0a84a30e9464b422f844215ca0c8ce3f1c56116470e40f586e21f141174039905203d401c818587e20644209414b84f2150a05fc94b259e25ca058ccb1195e119465a4047817e0114058804702962ed428d414b9c2e11546608e0908c2138c71440ad815a0d8492a40bf8ce202c405f8284816302c40228fc90296019433882b88297350c7ee40478ce2011c0a58fc9013e0632023cfc908a2011c231414b9f92350c33882ff08a1007e00f83fc824f16cc8c9818481cb111c228401f9c6a007c70640bf82be10ba057d00108562e942168601017e03a2055c2a7066a039412883a5024e08a4330848d0c4208b40f685ab008e07e405d8eb320e6156435f8fbf03be0be44ac8639062a374412f80351b1208e43aa878d084602bc05586f90295049e114822d062e011c09b81270cce01561d9850b00a9094607282a7045202ec1288047017609b43518eaa84db08a402386e30d463b9a128cea70dc63b72057c4b70dc602ba072c2a701ca0944706425f845202ec0ef856108ee4352128d0f3045208b419682a70ab6438476d40e5845208b4153832d07560394241855b21c23882072c25f04521234049822d03da16ac18b8047026e02ec093826d05b2077c2ac80e504a2451436091fa81cb042c07280ef076a38a2072cd5305ca0392136c22904be45bc05d8fa084bf097c0c786d706ad097e0238229091a08b418b813703f20cb405d8127071e0ca42ac825f1e1e3ad46c48e951b860c9c3428b0884bf0eec1db825f04da39846d984b1064e03bc2818b8c87771bdc13d425f876e097c13686f70d323a7a1dbc3b3076b12c471f43b381de140c58f432984520cb41c78047045a07b405d8c23038e0ecc19485251b050ca675f8e7d1d363c94790825f0652221a1d9cf030a4a363a1d5c229062e0a9c0238137045a049c28b90f3008a38a219ac2a7045201940468516862b0c5435f42a7854e08b4114812703ba02ec6fa42a78f6e08b4114812703ba386c371822d0452049c0ee82f11b823bea0eec03d00ca11f404d41618d521a9c790415982c219448ae867102c2194411481f9008e19b478a856302b246ea0ccc19904e609746734161845208b4196855b1f6208a40b081dd251e02ec125c48f053107761168229065a156c0fc913d008e092c3388f83091d0586114822d02c20cb42ae81c703ba123c33841dd8c5a0cd20ebc17f03e63e2a05cc0b90f3e1ea47a487450769074e0e980ef0a062e6a0e9c50b09ee2672023c2a702fe0a9415381d7008e08a40c681d3038e0d5c88481dc860708a417d41dd84523e820ebc1d7054e05fc07941d783ae02ec11481df054e05fc0a682a503ba123422641dd8ab209420ebc229054e05fc0ee81e3031e075c8b98633060603a42ac83ab01e6440c744928487570a9c0bf8633180a45cc1c983cf150d0c0e0eb82a70c6605fc7e48229065a08b423d90ea83af08a4153817f054a0632023c0471fe1072697780a9025905660e4822d03ae0cb42ae843f02b2058415385ab06ae1be460f8302872f055409340b19a860bfa003c0b1000d047608e800686970d2c003415b82b6001a1c7c45f000d0dfe2b3800681830304003437d9e5a001a1bdd32d000d0de621b800686ef106c0034373878e001a1b8c417000d0db61b68006826f04dc003436f8bda001a1b5c7bf000d0d9e6ee800686cb0f04003421f843e001a1abc3bb000d0d1e9998006867f0ecc00343358922001a199d2f1000d09be137800686630cd4003432d8b22001a18ec33f000d0c5e1df800685fb475c00341ff83fe001a17dd06f000d0b6e16d800685ef0ddc00342b7856e001a178d209000d0bae3b1800685b320b400342d79c06001a16ad327000d0b4e9ef8006858f43c400342c5a35e001a0dfc1bf000d0aae6238006854f490c0034295a456001a146cfaf000d095e83e800684ab478c0034241a256001a11ed067000d08de206800684673ef4003422d8ba2001a115c5e9000d08a62c58006842f162400342098b1e) (ReplayFast.packedGroup 6 0x5de191806b052105ae08f81598fae0b5208fc09d0ce2023421a8047023e052e055809e823f027414c408981120fbc0b0411d808e04ca046cfd3057647048c780c1008e023427c40c1811e1652046c19d19aa023429b846908ea340a04ed0cd0c763f4c90580650129026e04e801d013502560ee847d007a007404e4055a3ee0a92022c1c7008900760478397025a011c977809501d206346138055016e072419681ff04ae05fc8b9906b0182047400e8fc7056a052a08ec08f03fe095c0bf80c10726087a060c08f008e4bbc1cb812d012a03a40c68c27039241ac8b98c050d6d0256060808f072e011c04a811f25de00fc09680d727e2091a060c08f012a087c0ff835702b2096204ac08f043e07fc04a818f02b20e4a04ad297011e087c04a838b008e4bbc1cb812d1f1e095c0bf8215054a06a48dd82bf048d02560478397025a019c10f8047039207fc1c98181004a057c1bf408f818208240478229015e09b415c408f839e0252046ccd50a5214dc68e8ea304c23a0a022c19b0556023404780950336024c02281d501763e842148283011e066c04a80bb012601140ea8fa103be10a40bb808d0daa0762046c1ff011e02540cd8093008a075405d81df1f4210a41bb850d011a097c0558435062a04740b583090df2242a0ecc19b012a0e9a0ead107065a367c7ce82e109f101160478044833702541b6867106c5025611482090576146c11482090576023c12f81d903aa1edc84e872504d60aec3db81ff09f2064431d831f012a013c37b827b0692066c71640958a7a3882047c39703b20254338808e84bf0bf40fc82090606097c1c6867106d10e362e181f886d307e4104828485fb08a405582fd086a406a181c17f02aa07da0ffc15706ca0e3418181fe86cf0e9471784cd1c510d8e15d841086c3057c3e2433582fe0df2186c6052529087e10f804684ab095427c42fb9d0a099c67740fda6a2005a021c04304120eaa021c043042e4d1c07e4043980a010c242859481fb085c17d40438086165407e8637061a3e3c096430d8a8e068a021c04303de081c0968f8f0f8a0504868906b237503f63038433030608ac1b480fd03e20504868406f825e06ac2ca806f01ae12b2037c1ab03460bb40378bdb20f2006c14b800f067a4cac9908fca85f716542a880a5071e45da02ac1af01aa0bac02a42d78c2a365c3548d90843b30fc7f883a6842b4bbc104839703920b5c10e81e382be49aa0ceccd5042a11d42944073808e078c01e8f2680ab30bc8824045808a0674186819d09ee0cd402a819d09ee142c4ab80730022074a039cf810aaa205a02ac07303a60b8c02a407385f6058c0ce84f700e60cd628583e485f7067417d8044861b058c17dc20905f60cd20cec045061a074c0778503002207ec54681f907960672186c2e701dd067610b8209061a067219ac50b066a074a1a9c36700450cd607784f705c625a2170c2e11c2d0ae615c83350abd0a3623381b30abe33020c2c3f1030a401a13cc52121a109ae6ce8da308b2367a128c3eb034508566598caf08d232d20e8cd430cd901a60348106839704f4660400d801a05541f981cb0aa243fc10a870483970d8488880af874a38a470d845b198900361b09111001a1544057800d0aa208a41288361222209e484d835303a20d84888863b051a09ac0e5831e86a7076c14a861a84f3076c006822904a20d8431d909303de152c15484c11f9109ae35f839483a305741b1400d84a20ecc1b091110c76107c1da800d093209e47ab9167213618dc42885950352074499484f9077248341358969126a079c1a943b99f7e2fa213cc59506c2444413c8394876f1bc415e43b586c205fc0ed842d085606a430286010db500361b0800d213606a40f782070fd500361b08251222200343028633209613542168155077206a2006c431001a00240d481ef040e16e48348395874a0f0a128c361008645dc46184310c0a412c128839487670d84888812f0757010c2188605209645dc09680670e5e0e560aa90d0871f130c116812d00ce132213ac59904ea13f423284591ce10d869c78284816302c42a2846d08e636f219ac2b908e6155a195c62f055102be19a80af0656116c68f43359e2e3bdc2308d128657116405743278732057419384be865304b409580650f3104361cd84e102190c9e1cc815d02190c165878b2124fe2a8217fcb11154649fc592427584ea13f216ccf550c4506e65898173153904360dc844f08ca3aba047c1d5011e0b6431d909b23fe043216cc2090452117414242a782be10c20dccea908b23a92086c31f00ed0306104867080ef03240dc80770d4e05f203bc0c903720b643e4812d0a9e0294064863b05b21f240dc810d045204bc0968305016e01dc06a8e77018223b414a8542821b0b643e480c90372165409683050a9e04320dcc2a70372032416c845322361f2216cc0c90ce10a9e3db87c9019206e488d819083731a9c0648671054d032610480c9058e1a9c0dc42a78d4a38a2100c255000906e61cd82211bed04f66bf81b91bed04ee088847f054d032672780c90412233400282d9025e20e409d813d040203540d78c3d045607ec17f839507e602ca17fc2090192001416c812f01aa04b461e822b119a20e409e81af0b72396c1728217007e34bc71586a10891032617282ff05b2)) (q (ReplayFast.packedGroup 6 0x14c08b80368013006c001801f004a01ec85b86291ff6005400480850c5a04cc03b824a810b0bb4947933d07aa059203dc0730006007c052807b025e04ca03dc4cb0f9101ce001801f1fc200f46348155042e1fe48188135002a02945e0827880b3006c001802500b20884039803d0cb201ec63490c5206203740c1407b804a006c02c886b044101ce03986a1127e040c8a788f680e709c413f826519b634648a78ce880b3000c67880590d4233da02cccf10d5233cc6d886a719e900f65fb917d0be1006e012815d0006006c01e8003003e00947f080591b6240c424280c926fa18ac3178c6926a64a3c62f85f125360b2491b40598006007c0528bf7084a035c09a403d806e016401e828e80b31a8449f403da29e1a84210403799ee0a0413982671d8e39bc8a78e8c803700940ae8003003e04cc05e82e3133a263401b801b095100de4ce8003003e00944938fe1042e13e42e581750741006e147801b127e453c210401b82ce4b1c9e0400382fe009401b801b013e4abc0018fdb05d60dc426f401b806e081c0018025003e05fc11e803d042e024402c801b18b62fe48538069052a0e62034c17f047a085c0488059027e121c24587f501ae018e0f7812b09a6086414f405981ea20c201ec4010ce20034418803d050900de1bd8007000605fc14a8132800f00940018037000e121c06b803b8a2a08ca003c0c1000d00de0bf822d03da43d401b82170006007c1428725202e31a43e44037845a0bc2003c047013d000e003836b000600f40128073006e026c159803b00c63fac3fa403b807a1004023809b056609145108f5701aa07848d3863b064100de001848706f5001e001803d004a027c88690d7084a2f84167400382fe0a54042803b003e0094039848d042e05fc001854d09a600dc78e914b189e443416784af000e021c1f040078732057427c80bd080e144a001c085004a01cc001800b00d23c7402f800700b201ea034c02500e6000c005808503c201a41cc82ed0112025c80c87268113009401d8073000601a41cc82cf001605fc257879d0dee1bfc0fb406980060b3c01280730fea18d45f0400b87360712001c5f9004a02140058069004a00ec00f8073091a0214031839b042e1f549cd800280d3018c87687d500d20c7c1d6863127d22a3c6a440698ef20e62005c025010a018c8a582330b5e443400590ed0faa01cc0348e77058602240468399049e096a046c31f209a3f42044c025031502161b5803b003e0094039848d042e4f6c04282e302ba0e640d180f10a26213c2b440858076022c06680c5171e0fbc1798085053e44fa042c02500e61bf406b802500e602140a882c9025502160789117010a1bdc1444085870e0a3a01dc01f004a01cc04f8401008e0ecc060822d007623c4031884121fa134c11985b30aca034c88b8fd1218e2e4418f80f10676043201dc025003e01cc13a803b010a026a043c6f703ed02161b2811b064d01ce3db8073051602143148bc3182203ac2b59300810b01cc5f08843217e0a2c7d182cf07520462039c03b0c5e022430e864d0ca60b3c78e90d700be041404d404582aa319a012c0250ce200740398025010a22d4643806321d201ec049865326f20fbc022828b15c6032c4d182d10c7a2ea2042c073004a007404781ff02fe04cc14586710a1a122411e807b03c20b2c1d8808480f7001c7a64073803e01cc012808f049618b4213831c80e719c4012c08f003e0094246852b084a023c18e4025803e009402280bb011e01cc2284025811e03a200fc087004a007c04e807b003e021c012808d013b120417883790df9023617883792415021e00f86510cda11fc23d86290a9a0bc203dc2171f8e482a012c025003e11e41bd4025803e023403d809d0c0210f42209161010e1a04150807f046616cc2528025031a02ec01d8097171e4b6416d82ef028a427c19e81a2804b180421e8441010e458432d808f004904062a98398804b0a8411984a50b661a0403f82d507360e6411d909f067a1fec0124087a2c205fc269854d026e18f402081ed010e129411f808f004a0c04877814501570cf41288398813b007c044808d00f605fc30e863509a6153409b829d0b6e07b40478217220a02747e381c10c4a0bd204ec01f011a022430e863501121a543e4408982fe0222046c17f0ca211ec317861d0113128c79b82a1046501ee00f8089011a035c03d903508fa0cfa03dc08d003a022400f80d702022b8c32f8bf7062e01ea046c08906d6007c21a817f011a019423e87d5015608f47e3806102660b3c0038106811b02240c6927917ed022600f8481042e3f1c5fb407b80ca11f415b87d4803f007c0bf815906f9007e03d80890ce202747e9801f003a011c1d980c1045a15240eb8bf7045e0e6493681808113019401d809a803f01ec338809d1fa6338c044801f011e1f5c9c7835902ba119a00fc09d0ce201ec671801e811302248e0912d0182054408e408980f6338c338809d0112023c00f408980f6338c338809d01124e3c00f408980f60e6c18583010732338c338809d01121504090811c81130e6c18083991fa61f5c1ae407b8ce202747e98435011a047c04787d7271e05ac0c7814b114a0e640b0808907e2042c1318149070601ec4418cd6831f15249c7808f045a3f4c3fa8399073649b40eb81818652) (q (ReplayFast.packedGroup 6 0x7ec1cc8df68053016c00e806e800f003402d822b00ca122c0488029042e0614003835f16fe367c714827f070a06e2003c00d00b6001c00e8027005a00d46fb839b05da122c71486a504ee0fcc715829f060e43da01ac0071bee065c7174007801a016c048822b030a00747a3833b01924b6400382010069001e006848b0b324de430680071a8500d61628f4700ca00740298122805300a46fb801d001a00a4021821700b608ac01c8065006a01b40928851009201be0fd815c809301dc7a3804880db007400680290086085c02d822b00720194245808b006a01b403784e102b601de1c284d880df3d1c1f388ff0d7e0b5a036c15d0c8a068a021c065121e072a01ac029004e003401a8dd11722122c44940358052003410b8027005a007401a80430122121c07a813f1c5209fc1348e8700da068c1a6829f0d4a3ada036d3db008a0732021c10319e100d60068217003a122c49f806d22aa3fec9ed86068053003410b8027005a385c00e8029091642cc0558035008623b201ac01d001a085c055848b005a00d4021c12f21de4b4a01ac01d001a085c055848b216633842428cfb1ba208d409782e5025a3e3c65580350eb642d4192839903f6021201ac6271fd2020a014c00d1c2e00a41728dd1042e0074055804100b6024424380f50272010c0d1832506821664029839b1c12378c71482f9006a0b6485a405387120b14024c6150d7e3642021c22b008a07ec0f24041804e3302014c00d042e009c016801d015600a4097805b0116024424380f50456076c0f5829f09a60504064830b016500b600681f303e22e3c5e34029862238ba013ce17001a01d403d8059004e00a4096812f005a0104052806f180a07bc10c80c921de010a020c075025a019c097800d042e0074859804125a601f487783ff22a5010603a812f025a378c325822700ce02dc0718053001a0074088928711da020403b87210e3e0c943ac902b034a212421d84390262172c38684a1050e029c3d98fb709d900b60168d9e805300b46cf807b00ea03a412580271c2e0164014801d005707ec1cc4029855e01d4192833d068a01240209287005200ac8b18c9f181a43bc95a4049868a0cf4157862d11da4ad4024875300fe16d40a090ef17d60cdc094407f98b2000c2194027804e07e2020c11100ee3a4c1a78e96804f01ec0168e1700fe021c03a812f025a367c10c8de3010a0c940228027008223b403b4085803a02841cc407f801a01fc242807b005a385c00e8795010e02241cc8325011a36f46da8085005e01da046c01d07320c941cd800d090a0cf474c808d04ce01de029800d022201da046d287005e31ac8774089801a085c03a8d9f025a46c400e8c16810f00b403d807f216636b2042c2671b6901fe006821700b201ec0168e1700a601d400e8111014a01fc6d68f17034601bc14083250682350474c802900ed01fe00e820702be06149b1839880df003460280c9042e01bc021407b803a03c40168d9f00ea04b40978f8f027900b60168059036637da03bd181216900b603d802d04e6374403281ad00ed01ee01682731ba205bc03a801d01d2458c19791f702c500b60169287005601de00e8d7f061e0802032c2e5001900b60168059803a03c2016c1b51c4e01d4016812e807f40ac3ac864b00b100b60d68e171afe02dc006821700a6044404087211fd2007401f8065019200140b48681180a0a8412a8131186638246e8853b0a7200b4112870d093a1f3a032c00d05f20c4c1878dd10c4608e43138f13090a3b8a023c6330639005600a80c302550056095812d001a2e3c02d8015054202b4079829b054607ec0f8800d025a016c11581db091600742bb85b902860c6c0c54015825a003424587c8801b19c400a800d025a02942a7823700ed0036023800d214e007403d832900ca0d6c2a7809b02a22e7a03dc015050901de00a8047001a02c400e80f1051a0304052812f025a02a4117839924da05da00ac67100ee057c8ff801480ef141415340738c7e350a02fc55921b5016e02d81f880b30164124405b807a122c24f405982ea10ea01ec671083100de0ff80da804b017c1c8401f845a085c1b7401584360642004c2c9180d000e0018015003e00f4074824b0c5a00dc01281551fc219b4004860b020100f60018015003e134201bc335002b0dac00a800309ca00dc012800907360e6401e80590ef204ca02cc0cd049a04ca022c207030900f600191f6806f0054001801f015d006e0aa9314802b00dc338836b004a00241cc801b00060fcc0228629002a0d0c02740378ce20dac012800907360e6417690cb006e1b140aa83f31f0a3194382401b8c5e19b4327867100b2006c01e82d50011006e317866d0c9e19c402c8003054204bc03f82d5003604ca02cc6810c5e432c338866d09a6193c01b829705aa00942bb8008807b18bc001802500fe05f424284d320620a5c11b8576806f16dc5de81368037009400481790731005647686a70331002602c801b0006007c004803d002a093c12680cd006e453c82e805a807b000c00f803d0cb209340668037007a36c48a7805b99ca09cc9484037814a447c842401587de2fdc2f8891f059a18bc32782928013016400d8003004a007c255807300122fdc2f8862f0cda182c00a82ed09cd00562f8893f17ee0884969805b05f6) (ReplayFast.packedGroup 6 0x2e003810a8013053c337839d06a1001e0038213001a002c0038015001218a40848125020a0742005c0070056094a003c01b002a00ac00486810002003400e86931b62331424f808b03f6001c005812b05421bf4280917b0735002e0038009001a36c424f81fb003600ac662808b002a0fdc3408001003a03e416486fd004a002a003c0170042001c004800d1b62127c0fd801b00563314048808b1c3600541fb801d00e20ac43408001001e00d426e84f71aa60c1407c82c9024a0dec6f38d2d0e4a2124706875b1f7600cc6ea91db004b1d4414f401b80361aa4003401b802e006c010c0610311006e00a80171f8e0b3c4388150802b0024006801b004a18a4861804f003a03c4245808b1ff6120c0108015002e003c0138829182e068c0d083750256225417982a106aa0ea41f39089018e039417485331b01009e00e8009001a006c01280f10906001c2458021002a1a842d440258012006c1098021801e43140aa8d4305e2035c392803a803700ac004812d025e330401486a1199236bc6028024802b00540fd802b00b6333a00ac021065a005400b8009001a00741cc8325004e00a400d80611b5e4314246815500e5006e0048681002a008400e839b07320c94013815b005a04ac05b802f0036443c44a402f9fbe2902016c00f002e0054010801d07320c94013802d006a00bc40c8fcd003500be007801d002e305c0fc800706321bdc01786a11c3d00be26d802e806b0bfc4f2402f9b4e14d471c402d95ea0b745894029801e04b43f1812e804f00ac004800d0096022c0968cc3004e129c0358cad197232fc29a80288043005400b802b0012003c00682e5005a0bfc010812d025e02a4602810f004a01ac6d893f68043007400a80090d0200043928021053615da010c017001e003417282ff005600b401d84f706090056004801d00420e641cd801505420d2a00ac00d005e022c0ad848b001e007437e904926f2183499080030a8e131c00a402f80560024007812d025e02a41508c07005d008600b8009001a05541bd81ed00420a9410e402fa2ca32e2010c60d0006350a00bc00d042e08b41a383730012003c00e8021002e04b401384c70701005e004800d042e0cb401782170c52120c8618016805f0034010800906e6350c8628212804300240068373232600740b18217045a0d1c1b2802f004e053401a8675073e18d405a8021097900d60068009042e00bc01383731a86022c04883d9032a431c9e0402f801a0bac1b98365003a058c199821718461bdc01783810d8600d497b8398805f003410b801d045a0d1c05a800480570024015807500a900ae03a812f001200ac602818c805701d4096800f025e02a40048c05004a043c0068217014a080c7e68150804f04b409780a9001e01347c7800d004e0dcc0d38c05055e06341cf93c0804f04b40078067001a0074303804724d500260138009005e1a9c71b40278072016401381b5005e1a9c6d24027804e00ac0174039804e0164004812f025a3e3c61586a7005f009c097812d0012389c6608059036a06ec6cf8f8f1afd009e0048317001a00740458027025600bc0038e27012a04dc0b180391bee00fc6cf81b11afe471c717403f801a001c2418e29001e007402f820a8073003400e81b7037a367c06c8d7e806b0abc88b8c22805f007407880090d4e160471b4027844604940068483000e009c195903080130024111402d801a001c2408cc08013003423f8007004e0034245847f000e0024015c6a7198d0026006848b025a04bc054800f001211fc00386a7001a122c097812d090a11fc17281111c1e37a470e813b005e099c02e8d8501023e3c38f803f1b49009e35086a71c91008628082af0df9003e00780d7001a003c013804505a607ec8538373003a13bc0d2813f27b61f9c11882db00ca028c097848702ba0e6403180690042048a013c00d01220344097400f830e00ac01381db00b604bc00780cf0089003e015802703b6016c096812f214e086407d80f7001a085c00e81ef034a04fc01680c90662003a016c29b2239009e853802d003a4f6c00682bd01ee009c048815d073234f41608655091a10cc0a68c6904f5009e15e83f927b6009c09782c10ab23e3c0c9928506c231a48b586bb01fd00b6006884b008a49b404881e2805708f4006802d00560322016c02d117200b41e982ef040e07bc2d983f9016500b600682eb003a00b427790a7057a0edc0d280f70f8a39141a286cf171e180c35d925f025d00b600682eb047a4f6c10381ef003a13bc85393b72096103c0d2402b801a0bac05681ef024e4eda013c24b001a0b6c0af8246800f00b46cf800700b2009c0158df6805b009c02c8007008200d40168df6806b0034048801d006a0904809403582720034048808b003a451c83c822d068e1b5c07e402d9c4e06f46bf402b836e389a013c035001a001c01580e900b614ac2468027005a00740fd839b07320bb400d83f3063a18046324035801a001c01580e900b614ac24686f7063a18cc3e4402b8056001c713402b8082016c00e802b1ba218bc861903103f6006c1cc402b8072385c01a805d001a010402d801d04ba00a4192802a807315d402c40359bc60034020808b004e00b400e88b52272194c7fd905d06762f0c1cd40298c96143a003c0271982007402d80070052)))) (q (q (ReplayFast.packedGroup 5 0x44011800f168d003633883a5009638a2004c00d2312058a001c0030012058c01783df24e500be001802f03ea08340fd8029006100be0178b9a8063083400580030012058c0fa8039006200fc0b88dad007600f201fc02f171900f602180448063058c807803502e600c46d64039801600fc6ad4031837e0d140ab4029866200a416a83ed079e101420e803d007200c419c92368013008c001802f002d000e1bd836b011e01540018217001200d2001c36b06f6023c02b804b0005015e04780558046285a000c1530001014e05c800080a302f4000404f87ea0002026c0510001001e0038740809713c4000404980f20002023c0070131011608980008087001c88540418dd2000201fc6c7000100f639980008077001c0cf4039800e23a201ac00709f100ce44e80008063001c070402fa5760002016cbf5000100ae83a8000805305540b6402781ce0002011c2e70001006e2818000801f0b7c00040038002001c03c809f1981000600081fb07da10240038001002207ec0ff8c368003001c0008003133a003c121802302c600a401380a3003624f2014c007000603bc00086850f3e202c90c8861016e00c449e4027800e00044a881e90006267400782430a1203ba011c0070002267400782430b96000c077849b00460ebc49e400f800e000c0778001133a126c0e9800f127a2184902880b0f96001c0f3800301de126c000814f0a46249c3b293b90b9e2542007c007000603bc0008685133a1bbc40987a5243202dc0184001800e00a4001802702c60e1407783c51f02205440b87190f0600048b4893b01464a044a74001800e000c0778f81102a1c64342800105ba0b8c013816307f645a401589370146003a015c0070ef2015c49a4029800e000c013816301de3fd47c040278052001c0138c87022900a60038027277213d41214027800e000c0778f81102e1e0c17183a305ba009c0148f6f12bd00a60038948804f001c01380ed12b9009e00389608007055417880070006023c0e1800700060f147a191890db224d2001c00706d62674001802589e60d9a001c373000500660aa83a50ce213a4259820e8007001c121836b0006023c493801b1e8624f2001c00702aa0dac4b18003133a0c343068667048605fc01283a7083e15b428c8c8f191a3c8c293901500321ee2012c4e90886083a010c1fb0079007600f803c80370f2c1a8401783fe003200ac00706a5003e00380be800b001410286bf1b0d003600380ef05ee29f41e59127102a1c640fe80b725da2dac64a8147011e2c3c333800d1c6a390c88980f31c1a45cc154400d87a605540479297055a319c07f83b104f9) (ReplayFast.packedGroup 3 0x60ff80008027058c4de8373006d002e10680030026002c013801b1aa1004e009801503f600740fd8011041a00a200ad2cf00220002009c0350356004a008c015004a0954008801382e6004c00cc003004e08346cf80071aa1004e00d80028023095400880150006009c2e78013005e08443a580310f8e4fe2009c25500060fcc00980c10031004e00a81630022008c00980df04de00aa018c0231ae22822017c17302f6008c504402b8006006c013820d001627bc6b9802b22d61aea012c003035e0bac012400f808e3302001c003001e00bc4e181ff0bbd00be001800f058e4b3c53f400f8022003c0098050801f)) (q (ReplayFast.packedGroup 2 0x5c0bf808f04ad0016006800b0002000c0fa820d02c6006c1b98005186a010401a8779005e0062009c003003638ca008c0010006014c34d80010006009c2e7803327e60e743d9874f0059002e0ff803702c607ec00f80208003008c009800b0022000401089bc8003008c00880008027008c00580110026) (q (ReplayFast.packedGroup 1 0x6ac013820d0002001c001801b000a06ac013820d0092003c6a8400786e6354401a800727b1000600981fb000200149678011001100160118011000a) (ReplayFast.packedGroup 0 0xb1c000804d009d0006001801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30851 : (runProg 6 (evenMask 217) (s30851,get4 s30851 0) p30851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h86 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,Z4982,Z714,Z714⟩,⟨Z1645,Z6162,Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z4155,Z164,Z164⟩,⟨(R u24 Z1008 24),Z5142,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,(R Z6606 u104 104),Z1853,Z1853⟩,⟨Z2734,(R Z7554 u58 58),Z2734,Z2734⟩⟩,⟨⟨Z340,(R Z4591 u103 103),Z340,Z340⟩,⟨Z1335,(R Z5346 u84 84),Z1335,Z1335⟩,⟨Z2039,Z6843,Z2039,Z2039⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7786 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z541,Z4827,Z541,Z541⟩,⟨Z1430,Z5653,Z1430,Z1430⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z7195 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R Z5021 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u42 Z1723 42),Z6278,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2525 49),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4223 u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u86 Z1140 86),(R Z5199 u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u45 Z1886 45),(R (R Z6733 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7620 u58 58),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u24 Z369 24),Z4737,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1358,(R Z5384 u84 84),Z1358,Z1358⟩,⟨(R Z2133 u106 106),(R (R Z6886 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3352,Z7818,Z3352,Z3352⟩⟩,⟨⟨Z560,Z4854,Z560,Z560⟩,⟨(R u29 Z1473 29),(R Z5727 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z5074 u84 84),Z936,Z936⟩,⟨Z1801,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1801,Z1801⟩,⟨(R u49 Z2579 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,(R Z4392 u103 103),Z275,Z275⟩,⟨Z1174,Z5241,Z1174,Z1174⟩,⟨Z1956,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1956,Z1956⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7715 u58 58),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨Z2211,(R (R Z7015 u64 64) u104 104),Z2211,Z2211⟩,Z3454⟩,⟨⟨(R Z588 u16 16),Z4912,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z5986,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7370 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5115,Z992,Z992⟩,⟨Z1828,Z6494,Z1828,Z1828⟩,⟨Z2628,Z7495,Z2628,Z2628⟩⟩,⟨⟨Z295,Z4519,Z295,Z295⟩,⟨(R u24 Z1218 24),Z5280,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1987,(R Z6810 u104 104),Z1987,Z1987⟩,⟨(R u60 Z3062 60),(R Z7743 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z499,(R Z4787 u84 84),Z499,Z499⟩,⟨Z1414,Z5588,Z1414,Z1414⟩,⟨Z2239,Z7090,Z2239,Z2239⟩,Z3505⟩,⟨⟨(R Z616 u80 80),(R Z4941 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R Z6070 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7412 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4991,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6190,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z4167,Z172,Z172⟩,⟨(R Z1065 u22 22),Z5151,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1860,(R Z6622 u104 104),Z1860,Z1860⟩,⟨(R u86 Z2779 86),Z7582,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z349 u103 103),Z4602,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1343,(R Z5354 u84 84),Z1343,Z1343⟩,⟨Z2045,Z6850,Z2045,Z2045⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7800 u58 58) u104 104),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z545,Z4832,Z545,Z545⟩,⟨Z1440,Z5658,Z1440,Z1440⟩,⟨Z2273,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5031 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R (R Z6306 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 Z1144 86) u88 88),Z5222,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z6749 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7691,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4741,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,(R Z5403 u84 84),Z1369,Z1369⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6936 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3370,(R (R Z7831 u58 58) u64 64),Z3370,Z3370⟩⟩,⟨⟨Z564,(R Z4868 u103 103),Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5762 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4060 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z5079 u84 84),Z960,Z960⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z4427,Z282,Z282⟩,⟨Z1193,Z5249,Z1193,Z1193⟩,⟨Z1968,(R (R Z6789 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u60 Z3009 60),(R Z7720 u58 58),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z460,(R Z4768 u84 84),Z460,Z460⟩,⟨Z1401,Z5536,Z1401,Z1401⟩,⟨Z2217,Z7054,Z2217,Z2217⟩,Z3462⟩,⟨⟨Z594,(R Z4921 u84 84),Z594,Z594⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6002,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4127 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z996 24),(R Z5119 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1832,Z6534,Z1832,Z1832⟩,⟨(R u60 Z2648 60),Z7513,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z310,Z4531,Z310,Z310⟩,⟨Z1254,(R Z5327 u84 84),Z1254,Z1254⟩,⟨Z1999,Z6814,Z1999,Z1999⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7751 u58 58),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4791 u84 84) u103 103),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1418,Z5598,Z1418,Z1418⟩,⟨(R u42 Z2243 42),Z7124,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4947 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z6102,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,(R (R Z7418 u16 16) u80 80),Z2467,Z2467⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4997,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,(R Z4190 u84 84),Z180,Z180⟩,⟨(R u93 Z1082 93),Z5160,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z6638,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2828 127),Z7599,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z353,(R Z4627 u103 103),Z353,Z353⟩,⟨Z1348,(R (R Z5365 u84 84) u103 103),Z1348,Z1348⟩,⟨(R u56 Z2049 56),(R Z6858 u104 104),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3328,(R Z7804 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z550,Z4840,Z550,Z550⟩,⟨(R Z1460 u84 84),Z5693,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7269 u58 58) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4007,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5060,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u106 106),(R (R Z6314 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2553 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4280 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z5226,Z1148,Z1148⟩,⟨Z1936,(R Z6771 u104 104),Z1936,Z1936⟩,⟨(R u113 Z2927 113),Z7701,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4746,Z406,Z406⟩,⟨Z1384,Z5512,Z1384,Z1384⟩,⟨Z2189,(R (R Z6944 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3378,(R Z7840 u58 58),Z3378,Z3378⟩⟩,⟨⟨Z569,(R Z4878 u103 103),Z569,Z569⟩,⟨(R u93 Z1489 93),(R Z5791 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z7311,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z5102,Z981,Z981⟩,⟨Z1820,Z6406,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z4450,Z286,Z286⟩,⟨(R Z1198 u88 88),Z5259,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),Z6793,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3041,(R (R Z7731 u58 58) u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u42 Z475 42),Z4773,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1406,Z5546,Z1406,Z1406⟩,⟨Z2224,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2224,Z2224⟩,Z3488⟩,⟨⟨Z601,Z4926,Z601,Z601⟩,⟨(R u93 Z1529 93),Z6034,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1000 24),Z5128,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1836,Z6554,Z1836,Z1836⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7522,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4556,Z320,Z320⟩,⟨(R u93 Z1287 93),(R Z5331 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2003,(R Z6831 u104 104),Z2003,Z2003⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7770 u104 104),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z518,Z4814,Z518,Z518⟩,⟨(R u60 Z1422 60),Z5603,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2248 60),(R Z7148 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4969,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z6118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z767,Z5006,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6250,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z4207,Z189,Z189⟩,⟨(R u86 Z1128 86),(R Z5195 u84 84),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1871,Z6666,Z1871,Z1871⟩,⟨(R u56 Z2843 56),(R (R Z7611 u64 64) u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4676,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1354,(R (R Z5374 u84 84) u103 103),Z1354,Z1354⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6870,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z3337,(R Z7808 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z556,Z4849,Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),Z5712,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7293 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4020 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z5064,Z907,Z907⟩,⟨Z1788,(R (R Z6322 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u113 Z2557 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z4374,Z262,Z262⟩,⟨(R u24 Z1158 24),Z5236,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1945 u46 46),(R (R Z6780 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2942 u125 125),(R Z7708 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z4755,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5521,Z1390,Z1390⟩,⟨Z2204,(R Z6984 u104 104),Z2204,Z2204⟩,Z3427⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨(R u93 Z1494 93),Z5962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7345 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4089 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u84 84),Z5106,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1824,Z6422,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4481 u103 103),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5269 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1981,Z6801,Z1981,Z1981⟩,⟨Z3045,Z7736,Z3045,Z3045⟩⟩,⟨⟨Z488,Z4778,Z488,Z488⟩,⟨Z1410,(R Z5560 u103 103),Z1410,Z1410⟩,⟨Z2235,(R (R Z7080 u16 16) u80 80),Z2235,Z2235⟩,Z3498⟩,⟨⟨Z611,Z4932,Z611,Z611⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3741⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,⟨Z1004,Z5133,Z1004,Z1004⟩,⟨Z1846,Z6586,Z1846,Z1846⟩,⟨(R u113 Z2714 113),Z7533,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4567,Z329,Z329⟩,⟨Z1307,(R Z5340 u84 84),Z1307,Z1307⟩,⟨Z2034,Z6839,Z2034,Z2034⟩,⟨(R u127 Z3244 127),Z7776,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z530,(R Z4818 u103 103),Z530,Z530⟩,⟨(R u60 Z1426 60),Z5612,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7180 u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3595⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4974,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6138 u104 104),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2490 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z718 u80 80),(R Z4983 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6166 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z4156,Z165,Z165⟩,⟨Z1009,Z5143,Z1009,Z1009⟩,⟨Z1854,(R Z6609 u104 104),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7555,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z343,(R Z4592 u103 103),Z343,Z343⟩,⟨Z1336,(R Z5347 u84 84),Z1336,Z1336⟩,⟨(R u56 Z2040 56),Z6846,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7797 u104 104),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z542,Z4828,Z542,Z542⟩,⟨(R u60 Z1431 60),Z5654,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,Z5023,Z776,Z776⟩,⟨Z1735,(R Z6282 u58 58),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4224 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1141 86),(R (R Z5200 u84 84) u103 103),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u109 Z1905 109),Z6734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2852 56),Z7621,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4738,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1359,(R Z5385 u84 84),Z1359,Z1359⟩,⟨(R u42 Z2145 42),(R Z6909 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3353,(R Z7820 u58 58),Z3353,Z3353⟩⟩,⟨⟨Z561,Z4859,Z561,Z561⟩,⟨(R u29 Z1475 29),Z5738,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7301 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R Z5075 u84 84),Z941,Z941⟩,⟨(R Z1812 u103 103),(R (R Z6342 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4399,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1186,Z5242,Z1186,Z1186⟩,⟨Z1957,(R (R Z6786 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7717 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4760 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5532,Z1395,Z1395⟩,⟨Z2212,Z7017,Z2212,Z2212⟩,Z3456⟩,⟨⟨(R Z590 u16 16),(R Z4913 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1503 29),Z5990,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z7371 u104 104),Z2382,Z2382⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5116,Z993,Z993⟩,⟨Z1829,(R Z6502 u104 104),Z1829,Z1829⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7496,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z300,Z4520,Z300,Z300⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5286 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1990,Z6811,Z1990,Z1990⟩,⟨(R u60 Z3072 60),(R (R Z7745 u58 58) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z502,(R Z4788 u84 84),Z502,Z502⟩,⟨Z1415,Z5589,Z1415,Z1415⟩,⟨Z2240,Z7091,Z2240,Z2240⟩,Z3506⟩,⟨⟨(R Z617 u80 80),(R Z4942 u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z6078,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,Z4993,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),Z6198,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z4168,Z174,Z174⟩,⟨(R u93 (R u86 Z1070 86) 93),Z5152,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1864,(R (R Z6626 u64 64) u104 104),Z1864,Z1864⟩,⟨(R (R Z2781 u120 120) u126 126),Z7583,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4603,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1344,(R Z5358 u84 84),Z1344,Z1344⟩,⟨(R u56 Z2046 56),(R Z6855 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3317,(R Z7801 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z546,Z4833,Z546,Z546⟩,⟨Z1442,Z5667,Z1442,Z1442⟩,⟨Z2275,Z7206,Z2275,Z2275⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3996,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5042,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u106 106),(R (R Z6309 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 Z1145 86) u88 88),Z5223,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z1924,(R Z6756 u104 104),Z1924,Z1924⟩,⟨(R (R u56 Z2861 56) u64 64),Z7692,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4742,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5509,Z1380,Z1380⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3372,Z7833,Z3372,Z3372⟩⟩,⟨⟨Z565,Z4870,Z565,Z565⟩,⟨(R u93 Z1485 93),(R Z5763 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z4067,Z88,Z88⟩,⟨Z962,(R (R Z5080 u84 84) u103 103),Z962,Z962⟩,⟨(R Z1817 u103 103),Z6365,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4437 u103 103),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1195 u88 88),(R Z5250 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1969,Z1969⟩,⟨(R Z3025 u63 63),(R Z7722 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z470,Z4770,Z470,Z470⟩,⟨Z1402,Z5537,Z1402,Z1402⟩,⟨Z2219,(R (R Z7068 u16 16) u80 80),Z2219,Z2219⟩,Z3463⟩,⟨⟨Z595,Z4923,Z595,Z595⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6006,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2393 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4128 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z5121,Z997,Z997⟩,⟨Z1833,(R Z6538 u104 104),Z1833,Z1833⟩,⟨(R (R Z2675 u120 120) u124 124),Z7516,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z314,Z4535,Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z5328 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2000,(R Z6815 u58 58),Z2000,Z2000⟩,⟨(R (R u60 Z3077 60) u64 64),Z7754,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4793 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1419,Z5599,Z1419,Z1419⟩,⟨(R u42 Z2244 42),Z7130,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4966,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1582 93),Z6106,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,(R (R Z7419 u16 16) u80 80),Z2473,Z2473⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z5002,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z4200,Z182,Z182⟩,⟨(R u93 Z1083 93),(R Z5166 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,(R Z6649 u64 64),Z1868,Z1868⟩,⟨(R u127 Z2831 127),(R Z7605 u104 104),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z354,(R Z4628 u103 103),Z354,Z354⟩,⟨Z1349,(R Z5367 u84 84),Z1349,Z1349⟩,⟨(R u56 Z2050 56),(R (R Z6862 u64 64) u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3331,(R (R Z7805 u58 58) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z551,(R Z4841 u103 103),Z551,Z551⟩,⟨(R (R Z1461 u84 84) u124 124),Z5708,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7275 u58 58),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5061,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),(R (R (R Z6317 u16 16) u80 80) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4284 u84 84) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1153 24),(R Z5227 u103 103),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1937,Z6772,Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z7705 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4751,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5513 u103 103),Z1385,Z1385⟩,⟨Z2197,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2197,Z2197⟩,⟨Z3382,(R (R Z7841 u58 58) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z573,Z4889,Z573,Z573⟩,⟨(R u93 Z1490 93),Z5802,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z7314,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u84 84),Z5103,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z6410,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4451,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1199 u88 88),(R Z5260 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),Z6795,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3042 127),(R Z7733 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4774,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1407,(R Z5551 u103 103),Z1407,Z1407⟩,⟨Z2225,(R (R Z7076 u16 16) u80 80),Z2225,Z2225⟩,Z3489⟩,⟨⟨Z605,Z4928,Z605,Z605⟩,⟨(R u93 (R u86 Z1531 86) 93),Z6038,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3737⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,⟨(R u24 Z1001 24),Z5129,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,(R Z6570 u104 104),Z1837,Z1837⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7524,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z321,(R Z4558 u103 103),Z321,Z321⟩,⟨(R u93 Z1292 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2031,Z6833,Z2031,Z2031⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7771 u104 104),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,Z4815,Z519,Z519⟩,⟨(R u60 Z1423 60),Z5608,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2249,(R (R Z7149 u58 58) u104 104),Z2249,Z2249⟩,Z3578⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4970,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6126,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7434 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3973,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z5007,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6258,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4211,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1131 86),(R Z5196 u84 84),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u45 Z1873 45),(R Z6670 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7612,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z363 24),Z4733,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1355,(R Z5376 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R Z6871 u58 58),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3339,(R (R Z7809 u58 58) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z557,Z4850,Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5717 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z926 86),(R Z5065 u103 103),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1789,(R (R Z6326 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,Z4378,Z269,Z269⟩,⟨Z1160,Z5237,Z1160,Z1160⟩,⟨(R Z1946 u46 46),(R (R Z6782 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7709 u58 58) u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5522,Z1391,Z1391⟩,⟨Z2207,Z6987,Z2207,Z2207⟩,Z3434⟩,⟨⟨Z580,Z4909,Z580,Z580⟩,⟨(R u93 Z1496 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z7347,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4091 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,(R Z5107 u103 103),Z988,Z988⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z7490,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z4496,Z291,Z291⟩,⟨(R u24 Z1209 24),Z5272,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1983,Z6802,Z1983,Z1983⟩,⟨(R Z3049 u124 124),(R Z7738 u58 58),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z491,Z4779,Z491,Z491⟩,⟨Z1411,(R Z5561 u103 103),Z1411,Z1411⟩,⟨Z2236,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2236,Z2236⟩,Z3500⟩,⟨⟨(R Z612 u80 80),(R Z4938 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),Z6058,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3756⟩⟩,⟨⟨⟨Z161,Z4147,Z161,Z161⟩,⟨Z1005,Z5138,Z1005,Z1005⟩,⟨Z1847,(R Z6589 u58 58),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z7537,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z4568,Z331,Z331⟩,⟨Z1328,(R Z5341 u84 84),Z1328,Z1328⟩,⟨Z2035,(R Z6840 u104 104),Z2035,Z2035⟩,⟨(R u127 Z3245 127),(R Z7779 u58 58),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z531,Z4820,Z531,Z531⟩,⟨Z1427,(R Z5617 u103 103),Z1427,Z1427⟩,⟨(R u42 Z2255 42),(R (R Z7191 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3613⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4979,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1606,Z6142,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z4985,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z6174 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2508 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,(R Z4159 u103 103),Z166,Z166⟩,⟨Z1042,Z5148,Z1042,Z1042⟩,⟨Z1858,(R Z6614 u104 104),Z1858,Z1858⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7579,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z347,Z4599,Z347,Z347⟩,⟨Z1337,(R Z5352 u84 84),Z1337,Z1337⟩,⟨(R u56 Z2042 56),(R Z6848 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7798 u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z543,Z4829,Z543,Z543⟩,⟨(R u60 Z1432 60),(R Z5655 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2261 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,(R (R Z6294 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4231,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 Z1142 86) u88 88),(R Z5202 u84 84),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R u109 Z1906 109),Z6735,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7688,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z380,Z4739,Z380,Z380⟩,⟨Z1360,(R (R Z5391 u84 84) u103 103),Z1360,Z1360⟩,⟨(R u42 Z2151 42),(R (R Z6932 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3357,Z7821,Z3357,Z3357⟩⟩,⟨⟨Z562,(R Z4860 u103 103),Z562,Z562⟩,⟨(R u29 Z1478 29),(R Z5753 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2313 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,(R Z5076 u84 84),Z957,Z957⟩,⟨(R Z1813 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z4422,Z277,Z277⟩,⟨Z1187,Z5247,Z1187,Z1187⟩,⟨Z1960,(R (R Z6787 u16 16) u80 80),Z1960,Z1960⟩,⟨Z2999,Z7718,Z2999,Z2999⟩⟩,⟨⟨Z455,Z4762,Z455,Z455⟩,⟨Z1396,Z5533,Z1396,Z1396⟩,⟨Z2213,(R Z7021 u64 64),Z2213,Z2213⟩,Z3458⟩,⟨⟨(R Z591 u16 16),Z4915,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5994,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),(R Z7380 u58 58),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z994 24),Z5117,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1830,Z6510,Z1830,Z1830⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7497,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z308,(R Z4521 u103 103),Z308,Z308⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5287 u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1996,Z6812,Z1996,Z1996⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),Z7748,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4789 u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1416,(R Z5590 u103 103),Z1416,Z1416⟩,⟨Z2241,Z7101,Z2241,Z2241⟩,Z3524⟩,⟨⟨Z618,(R (R Z4944 u84 84) u103 103),Z618,Z618⟩,⟨(R u29 Z1567 29),Z6086,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7416 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R Z4994 u103 103),Z724,Z724⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6202 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z4171,Z176,Z176⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z5157 u103 103),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R Z1865 u104 104),Z6629,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,Z7584,Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),Z4604,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1345,(R Z5363 u84 84),Z1345,Z1345⟩,⟨(R u56 Z2047 56),(R Z6856 u104 104),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3319,(R (R Z7802 u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z547,Z4838,Z547,Z547⟩,⟨Z1445,(R Z5672 u103 103),Z1445,Z1445⟩,⟨Z2277,(R Z7265 u104 104),Z2277,Z2277⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5057 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z6310 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2551 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4270 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1146 86),Z5224,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1928,(R (R Z6764 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2893,(R Z7697 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4743 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R Z6940 u16 16) u80 80),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3373,(R Z7834 u58 58),Z3373,Z3373⟩⟩,⟨⟨Z567,Z4871,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5774,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4070,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R Z5082 u84 84),Z979,Z979⟩,⟨Z1818,Z6378,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,Z4446,Z284,Z284⟩,⟨(R Z1196 u88 88),Z5253,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1970,(R (R Z6791 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u127 Z3037 127),Z7723,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z471,Z4771,Z471,Z471⟩,⟨Z1403,Z5542,Z1403,Z1403⟩,⟨Z2222,(R (R Z7069 u16 16) u80 80),Z2222,Z2222⟩,Z3464⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨(R u93 Z1527 93),Z6014,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z5122,Z998,Z998⟩,⟨Z1834,Z6542,Z1834,Z1834⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7517,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z315,Z4536,Z315,Z315⟩,⟨(R u93 Z1281 93),(R Z5329 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,Z6829,Z2001,Z2001⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R Z7756 u58 58),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4794 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1420 60),(R Z5600 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7145 u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3570⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4967,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6110 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2482 u104 104),(R (R (R Z7420 u16 16) u58 58) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z5003,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6238,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z4202,Z185,Z185⟩,⟨(R u93 Z1088 93),Z5178,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u104 104),Z6658,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7606 u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4631 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1352,(R Z5368 u84 84),Z1352,Z1352⟩,⟨Z2052,Z6863,Z2052,Z2052⟩,⟨Z3333,(R Z7806 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z554,Z4843,Z554,Z554⟩,⟨(R Z1462 u124 124),(R Z5709 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7278,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4017 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z5062,Z883,Z883⟩,⟨Z1765,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R Z4296 u84 84),Z244,Z244⟩,⟨(R u24 Z1154 24),Z5229,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1940,Z6773,Z1940,Z1940⟩,⟨(R u113 Z2934 113),(R Z7706 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4752 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5515,Z1388,Z1388⟩,⟨Z2198,Z6950,Z2198,Z2198⟩,⟨Z3384,(R (R Z7850 u58 58) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨(R u93 Z1491 93),(R Z5823 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z7324 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4087,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u84 84),Z5104,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z288,Z4452,Z288,Z288⟩,⟨(R u24 Z1206 24),Z5262,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1974 u104 104),Z6799,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3043 127),Z7734,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u42 Z479 42),Z4775,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1408,Z5553,Z1408,Z1408⟩,⟨Z2230,(R (R Z7078 u16 16) u80 80),Z2230,Z2230⟩,Z3495⟩,⟨⟨Z606,(R Z4929 u103 103),Z606,Z606⟩,⟨(R u93 Z1532 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3738⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,⟨(R u24 Z1002 24),(R Z5130 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1838,Z6574,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z7525,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z323,(R Z4559 u103 103),Z323,Z323⟩,⟨(R u93 Z1293 93),(R Z5334 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,Z6834,Z2032,Z2032⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7773 u58 58) u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z522,Z4816,Z522,Z522⟩,⟨Z1424,(R Z5609 u103 103),Z1424,Z1424⟩,⟨(R u60 Z2252 60),Z7152,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3579⟩,⟨⟨Z671,(R Z4971 u103 103),Z671,Z671⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7435 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R Z5013 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6262 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4219,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u86 Z1138 86),(R Z5197 u84 84),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u45 Z1880 45),(R (R Z6716 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2846 56),Z7618,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u24 Z365 24),Z4734,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1356,(R Z5377 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z6872,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3341,(R (R Z7811 u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z558,(R Z4851 u103 103),Z558,Z558⟩,⟨(R u29 Z1468 29),Z5719,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z927 86),Z5067,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1799,(R (R Z6330 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4387,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1165,Z5238,Z1165,Z1165⟩,⟨(R Z1948 u46 46),(R (R Z6783 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7710 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4757,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5523,Z1392,Z1392⟩,⟨Z2209,Z6994,Z2209,Z2209⟩,Z3451⟩,⟨⟨Z581,Z4910,Z581,Z581⟩,⟨(R (R u93 Z1499 93) u125 125),Z5974,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2359 109),(R Z7354 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4092 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z990 24),Z5109,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1826,Z6434,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7492,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u86 Z292 86),Z4515,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5277 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1984,(R Z6803 u58 58),Z1984,Z1984⟩,⟨(R u60 Z3060 60),(R Z7741 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z496,(R Z4785 u84 84),Z496,Z496⟩,⟨Z1412,Z5572,Z1412,Z1412⟩,⟨Z2237,Z7082,Z2237,Z2237⟩,Z3501⟩,⟨⟨(R Z613 u80 80),(R Z4939 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),Z6062,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z7409 u16 16) u80 80),Z2435,Z2435⟩,Z3758⟩⟩,⟨⟨⟨Z162,Z4151,Z162,Z162⟩,⟨(R u24 Z1006 24),Z5139,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1848,Z6594,Z1848,Z1848⟩,⟨(R u113 Z2726 113),Z7546,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z332,Z4571,Z332,Z332⟩,⟨(R Z1329 u58 58),(R Z5343 u84 84),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u56 Z2036 56),Z6841,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 Z3246 127),Z7782,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z536,Z4821,Z536,Z536⟩,⟨(R u60 Z1428 60),Z5619,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z7193 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3614⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4980,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6146,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4986,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z6182,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z167,(R Z4160 u103 103),Z167,Z167⟩,⟨(R u29 Z1056 29),(R Z5149 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,(R (R Z6618 u58 58) u104 104),Z1859,Z1859⟩,⟨(R u86 Z2770 86),(R Z7580 u104 104),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R Z348 u103 103),Z4600,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1342,(R Z5353 u84 84),Z1342,Z1342⟩,⟨(R u56 Z2044 56),Z6849,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3300 127),(R Z7799 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z544,(R Z4830 u103 103),Z544,Z544⟩,⟨(R u60 Z1433 60),Z5657,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2262 60),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z3988 u84 84),Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5030 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R (R Z6298 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z218,Z4235,Z218,Z218⟩,⟨(R (R u86 Z1143 86) u88 88),(R Z5203 u84 84),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨(R u109 Z1917 109),Z6742,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7689 u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4740,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,(R (R Z5392 u84 84) u103 103),Z1368,Z1368⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6935 u16 16) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3359,(R Z7830 u58 58),Z3359,Z3359⟩⟩,⟨⟨Z563,Z4863,Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),Z5756,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R Z5077 u84 84),Z959,Z959⟩,⟨(R Z1814 u103 103),Z6350,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4426,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1192,Z5248,Z1192,Z1192⟩,⟨Z1967,(R (R Z6788 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z3003 60),Z7719,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z459,Z4763,Z459,Z459⟩,⟨Z1400,(R Z5534 u103 103),Z1400,Z1400⟩,⟨Z2214,Z7022,Z2214,Z2214⟩,Z3460⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨(R u29 Z1506 29),(R Z5998 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z7383,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4126 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z995 24),Z5118,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1831,Z6518,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7498 u58 58),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z309,(R Z4523 u103 103),Z309,Z309⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5298,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1998,Z6813,Z1998,Z1998⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z7749,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4790 u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1417 60),Z5593,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R Z7120 u104 104),Z2242,Z2242⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4946 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),(R Z6090 u58 58),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z745 u16 16),Z4996,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6210,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z4172,Z178,Z178⟩,⟨(R u93 (R u86 Z1077 86) 93),Z5159,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R Z1866 u104 104),Z6630,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2797 56),Z7591,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4625 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5364 u84 84),Z1347,Z1347⟩,⟨Z2048,(R Z6857 u104 104),Z2048,Z2048⟩,⟨Z3320,(R Z7803 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z548,Z4839,Z548,Z548⟩,⟨Z1451,Z5674,Z1451,Z1451⟩,⟨Z2286,(R Z7266 u104 104),Z2286,Z2286⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5059,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R (R Z6313 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4276 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u86 Z1147 86) u88 88),Z5225,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z1930,Z6769,Z1930,Z1930⟩,⟨(R u113 Z2921 113),Z7699,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4745,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z6941 u16 16) u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3375,(R Z7836 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z568,(R Z4877 u103 103),Z568,Z568⟩,⟨(R u93 Z1487 93),(R Z5790 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z7307,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R Z5083 u84 84),Z980,Z980⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4447,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1197 u88 88),Z5258,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3038 127),(R Z7730 u58 58),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4772,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1404,Z5545,Z1404,Z1404⟩,⟨Z2223,(R (R Z7071 u16 16) u80 80),Z2223,Z2223⟩,Z3467⟩,⟨⟨Z600,Z4925,Z600,Z600⟩,⟨(R u93 (R u86 Z1528 86) 93),Z6030,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u45 Z2397 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z5127,Z999,Z999⟩,⟨Z1835,Z6546,Z1835,Z1835⟩,⟨(R (R Z2678 u84 84) u124 124),Z7518,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z318,Z4555,Z318,Z318⟩,⟨(R u93 Z1286 93),(R Z5330 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2002,Z6830,Z2002,Z2002⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7769 u104 104),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨Z1421,Z5602,Z1421,Z1421⟩,⟨(R u42 Z2246 42),(R Z7146 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4968,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z6114,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7421 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z750,(R Z5004 u103 103),Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4203,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u86 Z1127 86),(R Z5194 u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1870 u104 104),(R Z6662 u58 58),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2841 56),(R Z7610 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z357,Z4675,Z357,Z357⟩,⟨Z1353,(R Z5373 u84 84),Z1353,Z1353⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,⟨Z3335,(R (R Z7807 u64 64) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z555,Z4844,Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),Z5711,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),(R Z7280 u58 58),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4019 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z906 u22 22),Z5063,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1770,(R (R Z6321 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4369,Z247,Z247⟩,⟨(R u24 Z1155 24),Z5230,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,(R (R Z6779 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2939 113),(R Z7707 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4754,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5516,Z1389,Z1389⟩,⟨Z2199,Z6982,Z2199,Z2199⟩,Z3385⟩,⟨⟨Z575,Z4907,Z575,Z575⟩,⟨(R u93 Z1493 93),Z5954,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z7326,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u84 84),Z5105,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,(R Z6418 u104 104),Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u86 Z289 86),Z4471,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u24 Z1207 24),Z5263,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1976 u104 104),Z6800,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3044 127),Z7735,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z486,(R Z4776 u103 103),Z486,Z486⟩,⟨Z1409,Z5554,Z1409,Z1409⟩,⟨Z2231,(R (R (R Z7079 u16 16) u58 58) u80 80),Z2231,Z2231⟩,Z3496⟩,⟨⟨Z607,Z4931,Z607,Z607⟩,⟨(R u93 (R u86 Z1534 86) 93),Z6046,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3739⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,⟨Z1003,Z5132,Z1003,Z1003⟩,⟨Z1839,Z6578,Z1839,Z1839⟩,⟨(R u113 Z2713 113),Z7532,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R Z4560 u103 103),Z328,Z328⟩,⟨Z1304,(R Z5335 u84 84),Z1304,Z1304⟩,⟨(R u56 Z2033 56),Z6835,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 Z3242 127),(R (R Z7775 u64 64) u104 104),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z524,Z4817,Z524,Z524⟩,⟨Z1425,Z5611,Z1425,Z1425⟩,⟨(R u42 Z2253 42),(R (R Z7173 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3589⟩,⟨⟨Z688,Z4973,Z688,Z688⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6134,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z5016,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨Z2522,(R (R Z7457 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z192 u84 84),Z4220,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u86 Z1139 86),(R Z5198 u84 84),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u45 Z1885 45),(R Z6723 u104 104),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7619,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z366,(R Z4735 u84 84),Z366,Z366⟩,⟨Z1357,(R (R Z5382 u84 84) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R Z6873 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3351,(R (R (R Z7816 u58 58) u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z559,Z4853,Z559,Z559⟩,⟨(R u29 Z1471 29),(R Z5726 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z5068,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1800,(R (R Z6334 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4391 u103 103),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1167,(R Z5239 u103 103),Z1167,Z1167⟩,⟨(R Z1949 u46 46),(R (R Z6784 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7712,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5524 u103 103),Z1393,Z1393⟩,⟨Z2210,(R Z7009 u104 104),Z2210,Z2210⟩,Z3452⟩,⟨⟨Z585,Z4911,Z585,Z585⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z7356,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5110,Z991,Z991⟩,⟨Z1827,Z6442,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7494,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u86 Z293 86),Z4518,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5279,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1986,Z6807,Z1986,Z1986⟩,⟨(R u60 Z3061 60),(R Z7742 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z497,(R Z4786 u84 84),Z497,Z497⟩,⟨Z1413,Z5587,Z1413,Z1413⟩,⟨Z2238,Z7089,Z2238,Z2238⟩,Z3503⟩,⟨⟨(R Z614 u80 80),(R Z4940 u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),Z6066,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨Z163,Z4152,Z163,Z163⟩,⟨(R u24 Z1007 24),(R Z5140 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1852,(R Z6602 u104 104),Z1852,Z1852⟩,⟨(R Z2731 u125 125),Z7552,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z334,Z4572,Z334,Z334⟩,⟨(R Z1330 u58 58),(R (R Z5344 u84 84) u103 103),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u56 Z2038 56),Z6842,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3254 127),(R Z7784 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z539,Z4826,Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5626 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2257 42),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3615⟩,⟨⟨(R Z696 u46 46),Z4981,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1639,Z6154,Z1639,Z1639⟩,⟨(R u49 Z2505 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30851 ok30851)
