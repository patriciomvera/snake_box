import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1868289 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107875993) (lf 1657386792527921200) (lf 133052584837166)) (node (lf 14161436819) (lf 1630279) (lf 3449251) (lf 126458467762266)) (node (lf 12953264273) (lf 1080987069898653840) (lf 3162467) (lf 12953264273)) (node (lf 97318524510351) (lf 193520556802136) (lf 138548666662936) (lf 97318524510351))) (node (node (lf 10134610055) (lf 68723570810909) (lf 16443662547) (lf 136351656640566)) (node (lf 100615985488007) (lf 15638143177) (lf 3162411) (lf 133056342933606)) (node (lf 1482925) (lf 16443416787) (lf 3506545) (lf 1482925)) (node (lf 106114751783081) (lf 1908965) (lf 100066161770526) (lf 106114751783081))) (node (node (lf 13624270987) (lf 450607) (lf 1990887) (lf 12885450816)) (node (lf 87421711769747) (lf 6241755211) (lf 3375433) (lf 87421711769747)) (node (lf 1384489) (lf 1558296054712647706) (lf 3441021) (lf 1384489)) (node (lf 1482805) (lf 66528037642313) (lf 11677319203) (lf 1482805))) (node (node (lf 96217938911367) (lf 1630403) (lf 1711436585662906428) (lf 15033983072)) (node (lf 10671546511) (lf 183623811153934) (lf 3424599) (lf 10671546511)) (node (lf 1053936882281627786) (lf 53332555767837) (lf 131951059927056) (lf 1053936882281627786)) (node (lf 12416639127) (lf 62129722712141) (lf 16241279011) (lf 12416639127)))) (node (node (node (lf 1597575) (lf 9150418326558640242840) (lf 132507057660081) (lf 105565330604086)) (node (lf 46731190542357) (lf 6912925767) (lf 3522833) (lf 15033213024)) (node (lf 319523) (lf 63227757764691) (lf 3408231) (lf 319523)) (node (lf 96768768688270) (lf 15101305041) (lf 10469457948) (lf 96768768688270))) (node (node (lf 22541666230281) (lf 139101174472885) (lf 66528306159669) (lf 1597498)) (node (lf 13745439023113) (lf 1663051) (lf 3211577) (lf 136355683172466)) (node (lf 1368103) (lf 1540279456911474710) (lf 3252619) (lf 1368103)) (node (lf 132503030849681) (lf 1612345848116297798) (lf 13087522846) (lf 132503030849681))) (node (node (lf 15944059559947) (lf 1581121) (lf 1892535) (lf 123158187999296)) (node (lf 120407194820747) (lf 7315529805) (lf 3342667) (lf 120407194820747)) (node (lf 7046897705) (lf 121510733373595) (lf 85771570872336) (lf 7046897705)) (node (lf 16443154611) (lf 9150666052579048063144) (lf 475171) (lf 16443154611))) (node (node (lf 9346855575561) (lf 630857) (lf 139104597410012) (lf 16107724912)) (node (lf 10671595665) (lf 7583965261) (lf 3359067) (lf 10671595665)) (node (lf 7315267629) (lf 105180088500219139439820828) (lf 10939990040) (lf 7315267629)) (node (lf 1515577) (lf 62129722466349) (lf 11677417518) (lf 1515577)))) (node (node (node (lf 1335443) (lf 11584825526706189451290) (lf 132506722107568) (lf 119858981978166)) (node (lf 1237015) (lf 1035945575462789314) (lf 3178789) (lf 133055940280416)) (node (lf 1368227) (lf 63227757748243) (lf 3359083) (lf 1368227)) (node (lf 35737416605713) (lf 106993846205060452603936802) (lf 123155772080156) (lf 35737416605713))) (node (node (lf 900812294652559497) (lf 1135011022027194524) (lf 139104933028021) (lf 827450)) (node (lf 10330573028832560971784) (lf 7181393995) (lf 3162431) (lf 10330573028832560971784)) (node (lf 127005338443943) (lf 53332287348761) (lf 3449251) (lf 127005338443943)) (node (lf 132504104607913) (lf 15504007335) (lf 10604027934) (lf 132504104607913))) (node (node (lf 1171471) (lf 12953559225) (lf 1693419988130136120) (lf 128655746220096)) (node (lf 10478164980977407000588) (lf 14832738507) (lf 3440975) (lf 10478164980977407000588)) (node (lf 15637749927) (lf 120960977551514) (lf 100065222246416) (lf 15637749927)) (node (lf 12685058197) (lf 1630362445917470762) (lf 1597603) (lf 12685058197))) (node (node (lf 7674638247921714299016) (lf 1679555) (lf 3162371) (lf 123159664394326)) (node (lf 12953313433) (lf 6510223377) (lf 3318163) (lf 12953313433)) (node (lf 11611234445) (lf 139103322218709) (lf 105563317338136) (lf 11611234445)) (node (lf 66524279021593) (lf 132507057873069) (lf 117659421818926) (lf 66524279021593)))) (node (node (node (lf 4764803079) (lf 33539064504349) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 47832447000599) (lf 14027399367) (lf 3326245) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 8929206032956583854226) (lf 3375473) (lf 10773348927599370633250)) (node (lf 91880723694654925561987088) (lf 860261) (lf 138548935098396) (lf 91880723694654925561987088))) (node (node (lf 5033385995) (lf 532511) (lf 2040051) (lf 16107044922)) (node (lf 1269787) (lf 129207314768011) (lf 3178821) (lf 1269787)) (node (lf 127005875364007) (lf 9150593986187843240088) (lf 3219847) (lf 127005875364007)) (node (lf 92484965266054652776169490) (lf 62129454243881) (lf 131951999451166) (lf 92484965266054652776169490))) (node (node (lf 81604190059559036492267526) (lf 581699) (lf 1121530463204868280) (lf 138551351017536)) (node (lf 14832345243) (lf 14027432077) (lf 3342675) (lf 14832345243)) (node (lf 90067113590792198824411146) (lf 53332555817037) (lf 117657408552976) (lf 90067113590792198824411146)) (node (lf 31339772796951) (lf 129758144512170) (lf 15033720928) (lf 31339772796951))) (node (node (lf 12013723795) (lf 1876169) (lf 3260675) (lf 133055269191766)) (node (lf 15101075615) (lf 62128917192721) (lf 3473761) (lf 15101075615)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 15369175064) (lf 15906349229)) (node (lf 136901614297269) (lf 8855504637150434525356) (lf 15369355310) (lf 136901614297269))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 1657386792527724592) (lf 136351119769646)) (node (lf 7748434236364146507923) (lf 5839069255) (lf 3482023) (lf 131956025983066)) (node (lf 15101075609) (lf 1080987069898621072) (lf 3309923) (lf 15101075609)) (node (lf 97318524477583) (lf 193520556802128) (lf 86871887822876) (lf 97318524477583))) (node (node (lf 11208351879) (lf 68723570745373) (lf 2007157) (lf 138550679928886)) (node (lf 118209782210711) (lf 14564270217) (lf 3211569) (lf 136354877866086)) (node (lf 1876141) (lf 16443482325) (lf 3359091) (lf 1876141)) (node (lf 132503030849705) (lf 1941733) (lf 10603675678) (lf 132503030849705))) (node (node (lf 11476885643) (lf 450591) (lf 1990871) (lf 13087801408)) (node (lf 87421711769739) (lf 7315497035) (lf 3424585) (lf 87421711769739)) (node (lf 3825541159) (lf 1558296054712582170) (lf 3506557) (lf 3825541159)) (node (lf 7852204085) (lf 66528037642281) (lf 11678277678) (lf 7852204085))) (node (node (lf 711647915559436422) (lf 1663171) (lf 1711436585126035516) (lf 1876163)) (node (lf 87421577519247) (lf 183623811121166) (lf 3473751) (lf 87421577519247)) (node (lf 1417261) (lf 68725987057741) (lf 136349106503696) (lf 1417261)) (node (lf 12282388647) (lf 68726792478765) (lf 16643981347) (lf 12282388647)))) (node (node (node (lf 1204363) (lf 4094124083) (lf 132506990739664) (lf 12214362166)) (node (lf 99516071190675) (lf 5839052807) (lf 3277079) (lf 15369764960)) (node (lf 352291) (lf 63227623530515) (lf 3424615) (lf 352291)) (node (lf 96768768655502) (lf 15101272273) (lf 105563585773596) (lf 96768768655502))) (node (node (lf 40133852274697) (lf 106115557073053) (lf 68727329415253) (lf 14362001466)) (node (lf 31337759301641) (lf 6107537483) (lf 3359035) (lf 138555109113976)) (node (lf 88858040197222780681601030) (lf 1540279456911376406) (lf 3375481) (lf 88858040197222780681601030)) (node (lf 106114751766673) (lf 1612345848116297766) (lf 117658348077086) (lf 106114751766673))) (node (node (lf 24740957921293) (lf 4362575929) (lf 1761463) (lf 12885729344)) (node (lf 981870491076804746) (lf 7315496973) (lf 3457357) (lf 981870491076804746)) (node (lf 11879653543) (lf 120410684874907) (lf 86871082516496) (lf 11879653543)) (node (lf 12685090997) (lf 9150634525732254580904) (lf 1335354) (lf 12685090997))) (node (node (lf 10035389073414974177288) (lf 696393) (lf 139104597409980) (lf 16643981379)) (node (lf 12953313437) (lf 5436448785) (lf 3391835) (lf 12953313437)) (node (lf 7315365933) (lf 139103322218715) (lf 95667712540696) (lf 7315365933)) (node (lf 66524279136281) (lf 110016824868412175078228012) (lf 105564793733166) (lf 66524279136281)))) (node (node (node (lf 1597587) (lf 1548349) (lf 1990771) (lf 123157516910646)) (node (lf 47830433718291) (lf 1035945575395639430) (lf 3195173) (lf 136354475212896)) (node (lf 1400995) (lf 102158438020455122562727954) (lf 3457387) (lf 1400995)) (node (lf 62125695672337) (lf 106994141370980030466244642) (lf 126454307012636) (lf 62125695672337))) (node (node (lf 1138699) (lf 532539) (lf 139104664330421) (lf 1876026)) (node (lf 12416393367) (lf 6107521035) (lf 3350935) (lf 12416393367)) (node (lf 100616656707719) (lf 66526426882073) (lf 3506553) (lf 100616656707719)) (node (lf 132504104607889) (lf 1908841) (lf 15369224222) (lf 132504104607889))) (node (node (lf 1140973579) (lf 12953559217) (lf 1693419987324829752) (lf 131954281152576)) (node (lf 10478164998020038606868) (lf 15906480331) (lf 3457359) (lf 10478164998020038606868)) (node (lf 12416589993) (lf 120410617757850) (lf 9664151568) (lf 12416589993)) (node (lf 16443220149) (lf 1630361895557480490) (lf 14362001443) (lf 16443220149))) (node (node (lf 1204243) (lf 1745091) (lf 3187075) (lf 14362124374)) (node (lf 15100797081) (lf 7583965201) (lf 3375457) (lf 15100797081)) (node (lf 15906218155) (lf 139103322218701) (lf 13087473688) (lf 15906218155)) (node (lf 94298575369917379513745432) (lf 139104127639725) (lf 119858445107246) (lf 94298575369917379513745432)))) (node (node (node (lf 1543626759) (lf 33539064438813) (lf 1666395641519816754) (lf 128655075131446)) (node (lf 84022336846697872777953286) (lf 15638012103) (lf 3162407) (lf 16108003440)) (node (lf 1482915) (lf 102762974726248130400632852) (lf 3441009) (lf 1482915)) (node (lf 106114751783085) (lf 893029) (lf 10603487262) (lf 106114751783085))) (node (node (lf 11476770955) (lf 483383) (lf 2040039) (lf 16241279034)) (node (lf 50029859676187) (lf 981896882577490058) (lf 3227973) (lf 50029859676187)) (node (lf 127005338427527) (lf 9150593986187843141784) (lf 3375485) (lf 127005338427527)) (node (lf 100617462112403) (lf 66527500755017) (lf 133051511095326) (lf 100617462112403))) (node (node (lf 96216999387275) (lf 614467) (lf 2072701) (lf 14362001475)) (node (lf 1302559) (lf 15906611405) (lf 3391829) (lf 1302559)) (node (lf 129204361732267) (lf 68725987057755) (lf 123154966773776) (lf 129204361732267)) (node (lf 11437233557518980268054) (lf 129207784521898) (lf 15436374118) (lf 11437233557518980268054))) (node (node (lf 14161207443) (lf 1745101) (lf 3293443) (lf 136353804124246)) (node (lf 12953297049) (lf 132506252353741) (lf 3490145) (lf 12953297049)) (node (lf 8707709976289488486540) (lf 9298167940976408625308) (lf 126454038577176) (lf 8707709976289488486540)) (node (lf 106115288719529) (lf 9298226494919463764140) (lf 126455514972206) (lf 106115288719529))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 1657386792259289136) (lf 138550143057966)) (node (lf 15944596496403) (lf 6912811079) (lf 3547567) (lf 136354072559706)) (node (lf 15101075601) (lf 1728595) (lf 3342691) (lf 15101075601)) (node (lf 96218744414351) (lf 193520556769360) (lf 95667980976156) (lf 96218744414351))) (node (node (lf 7305658333200028598407) (lf 95507501207548606221221916) (lf 68727597867123) (lf 12885426234)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 3162419) (lf 138553901154406)) (node (lf 1876149) (lf 1761367) (lf 3391859) (lf 1876149)) (node (lf 106114751783057) (lf 2007269) (lf 105563719991326) (lf 106114751783057))) (node (node (lf 13624369291) (lf 385055) (lf 1990839) (lf 117660629778496)) (node (lf 120407194837147) (lf 5167996941) (lf 3457353) (lf 120407194837147)) (node (lf 7046766631) (lf 1558295504352788506) (lf 3383707) (lf 7046766631)) (node (lf 4094074901) (lf 136905372803273) (lf 12214255651) (lf 4094074901))) (node (node (lf 783705509597364358) (lf 1728707) (lf 139104664527037) (lf 15436636262)) (node (lf 87421510402190) (lf 183623408467982) (lf 3490135) (lf 87421510402190)) (node (lf 4094009387) (lf 53332555702301) (lf 138548129792016) (lf 4094009387)) (node (lf 12282290327) (lf 68727060930637) (lf 16644333688) (lf 12282290327)))) (node (node (node (lf 1335435) (lf 4094124059) (lf 132506990739632) (lf 13087719478)) (node (lf 99516339626131) (lf 6912794631) (lf 3522841) (lf 126458870415456)) (node (lf 417827) (lf 63228026216531) (lf 3457383) (lf 417827)) (node (lf 96218677297294) (lf 123709823844560) (lf 117658213859356) (lf 96218677297294))) (node (node (lf 756688309946753158) (lf 139101174472877) (lf 68727597867093) (lf 14630469690)) (node (lf 10330573028832560988180) (lf 7181279307) (lf 3522875) (lf 10330573028832560988180)) (node (lf 88859811084653856798556166) (lf 1777753) (lf 3408249) (lf 88859811084653856798556166)) (node (lf 132504104607917) (lf 1612345848116068390) (lf 119857371365406) (lf 132504104607917))) (node (node (lf 42333143965709) (lf 1441187618913452080) (lf 2039929) (lf 15369502784)) (node (lf 1286173) (lf 100344827939109294114947084) (lf 3359055) (lf 1286173)) (node (lf 12416524455) (lf 120960977617098) (lf 10939924496) (lf 12416524455)) (node (lf 12416622741) (lf 1925227) (lf 12885426211) (lf 12416622741))) (node (node (lf 10035389090457605734408) (lf 696397) (lf 139104597278908) (lf 16644595832)) (node (lf 15100797085) (lf 5436416017) (lf 3440987) (lf 15100797085)) (node (lf 11879686315) (lf 139103053766869) (lf 100065759117336) (lf 11879686315)) (node (lf 66524279119897) (lf 139104396091627) (lf 11677491246) (lf 66524279119897)))) (node (node (node (lf 873787397950750854) (lf 35738222026781) (lf 64329148555347) (lf 12214640694)) (node (lf 47830836387863) (lf 1646665) (lf 3260709) (lf 138553498501216)) (node (lf 1466531) (lf 120410819158163) (lf 3342701) (lf 1466531)) (node (lf 62125695639569) (lf 8929260084949279064226) (lf 131951865233436) (lf 62125695639569))) (node (node (lf 5033271307) (lf 532535) (lf 9298276040563618513076) (lf 15435874362)) (node (lf 12416393365) (lf 99740291233316286277107722) (lf 3522881) (lf 12416393365)) (node (lf 127005875314855) (lf 66526963769369) (lf 3539321) (lf 127005875314855)) (node (lf 8855301943827363070096) (lf 66528037642343) (lf 126454441230366) (lf 8855301943827363070096))) (node (node (lf 1140973575) (lf 12953526449) (lf 16712114361) (lf 133053792796736)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 3490127) (lf 10478164998020038606860)) (node (lf 15637815465) (lf 1810525) (lf 105562780467216) (lf 15637815465)) (node (lf 1499191) (lf 130307900137643) (lf 14362632278) (lf 1499191))) (node (node (lf 5570207763) (lf 1679561) (lf 3195139) (lf 126458199326806)) (node (lf 12953313425) (lf 62128917192781) (lf 3408225) (lf 12953313425)) (node (lf 12685025453) (lf 139103053717661) (lf 117657945423896) (lf 12685025453)) (node (lf 106115288719541) (lf 139104396091597) (lf 123156980039726) (lf 106115288719541)))) (node (node (node (lf 2617434119) (lf 68723570860061) (lf 1666395641519685682) (lf 131953610063926)) (node (lf 100615985504407) (lf 14564335817) (lf 3211559) (lf 16644874360)) (node (lf 1417385) (lf 14564368595) (lf 3457393) (lf 1417385)) (node (lf 97318524526737) (lf 958565) (lf 10940039198) (lf 97318524526737))) (node (node (lf 10403045515) (lf 483375) (lf 2040023) (lf 16643981370)) (node (lf 32437539397651) (lf 1053954476615417994) (lf 3293509) (lf 32437539397651)) (node (lf 8486285992611741450374) (lf 1794139) (lf 3391869) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 66527500754985) (lf 136350046027806) (lf 133602945179827))) (node (node (lf 96217938927759) (lf 680003) (lf 1711436585663037532) (lf 14362894422)) (node (lf 10671579287) (lf 5033746447) (lf 3359063) (lf 10671579287)) (node (lf 129204361715851) (lf 53332555816989) (lf 15369109520) (lf 129204361715851)) (node (lf 12416639155) (lf 1941613) (lf 16107044899) (lf 12416639155))) (node (node (lf 12013756563) (lf 1876173) (lf 3326211) (lf 138552827412566)) (node (lf 12953297041) (lf 132506252353737) (lf 3514795) (lf 12953297041)) (node (lf 1433647) (lf 1843297) (lf 131951596797976) (lf 1433647)) (node (lf 106115288719513) (lf 1974385) (lf 128654538260526) (lf 106115288719513))))) (node (node (node (node (lf 1335431) (lf 136902151184553) (lf 132507057856721) (lf 12214288438)) (node (lf 29139004497941) (lf 56630687899719) (lf 3244303) (lf 138553095848026)) (node (lf 1008911880117485712) (lf 50033618231379) (lf 3359079) (lf 1008911880117485712)) (node (lf 96768768688294) (lf 1585320401323098192) (lf 100066027552796) (lf 96768768688294))) (node (node (lf 1122313) (lf 106115557138589) (lf 66528306159701) (lf 548922)) (node (lf 1253401) (lf 8560262142083443769480) (lf 3522871) (lf 133057014022256)) (node (lf 1026919682631073954) (lf 1540279456911474758) (lf 3506547) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 1892455) (lf 10603749406) (lf 132504104607919))) (node (node (lf 13624500363) (lf 11732417493144888000542) (lf 1892567) (lf 119859653066816)) (node (lf 120407194820755) (lf 6241787981) (lf 3490121) (lf 120407194820755)) (node (lf 3825606697) (lf 121510733439131) (lf 83572547584016) (lf 3825606697)) (node (lf 12685058227) (lf 136905372803241) (lf 12215148598) (lf 12685058227))) (node (node (lf 1187857) (lf 1859779) (lf 139104127525053) (lf 16107044931)) (node (lf 10671595673) (lf 1712209) (lf 3539287) (lf 10671595673)) (node (lf 7315234859) (lf 68725987057693) (lf 86871619387416) (lf 7315234859)) (node (lf 828762948696850582) (lf 68727060930605) (lf 100067235512366) (lf 828762948696850582)))) (node (node (node (lf 1597579) (lf 3959840795) (lf 132506990543024) (lf 117659958689846)) (node (lf 117110136283283) (lf 127007083520135) (lf 3522845) (lf 131956428636256)) (node (lf 811043) (lf 50033618214931) (lf 3506535) (lf 811043)) (node (lf 1450033) (lf 63229100089443) (lf 119857237147676) (lf 1450033))) (node (node (lf 900812294652502150) (lf 864795044384964764) (lf 68727597867061) (lf 15033172026)) (node (lf 10330573028832560988168) (lf 5167996939) (lf 3277117) (lf 10330573028832560988168)) (node (lf 100617059377319) (lf 66526963769431) (lf 3424633) (lf 100617059377319)) (node (lf 106114751733905) (lf 1612345298024710182) (lf 123155906297886) (lf 106114751733905))) (node (node (lf 918828892453707914) (lf 106115557171377) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 10478020865789331144716) (lf 14027432139) (lf 3408207) (lf 10478020865789331144716)) (node (lf 11342766217) (lf 120960977617050) (lf 95667175669776) (lf 11342766217)) (node (lf 16443187381) (lf 1630362445917470794) (lf 12886237248) (lf 16443187381))) (node (node (lf 14026940559) (lf 11953940565911115726914) (lf 139104060407996) (lf 119861129461846)) (node (lf 10671562897) (lf 7584096337) (lf 3244381) (lf 10671562897)) (node (lf 12684992683) (lf 139103053766861) (lf 10201022488) (lf 12684992683)) (node (lf 66524816023577) (lf 132507057873101) (lf 13087653934) (lf 66524816023577)))) (node (node (node (lf 1105927) (lf 68723839311931) (lf 64329148424243) (lf 15369420854)) (node (lf 47830433718279) (lf 99135754527527676485877768) (lf 3309861) (lf 15436914790)) (node (lf 1859747) (lf 8929188018558074372242) (lf 3285391) (lf 1859747)) (node (lf 62126769446929) (lf 827491) (lf 136349911810076) (lf 62126769446929))) (node (node (lf 5033287691) (lf 532527) (lf 9150688575524852891828) (lf 15704342586)) (node (lf 14564139161) (lf 129207314784459) (lf 3547567) (lf 14564139161)) (node (lf 100617059360903) (lf 66526426767385) (lf 3187075) (lf 100617059360903)) (node (lf 1466419) (lf 62129454243913) (lf 128653464518686) (lf 1466419))) (node (node (lf 3154255887) (lf 106115490054320) (lf 16712016057) (lf 136352327729216)) (node (lf 10478164998020038557708) (lf 15906513101) (lf 3539279) (lf 10478164998020038557708)) (node (lf 1400875) (lf 53332555817045) (lf 13087408144) (lf 1400875)) (node (lf 3825655859) (lf 129758144512202) (lf 15033172003) (lf 3825655859))) (node (node (lf 5570224147) (lf 1745097) (lf 3227907) (lf 131955757547606)) (node (lf 15100797073) (lf 62128917192777) (lf 3440993) (lf 15100797073)) (node (lf 15906250925) (lf 139103053652125) (lf 123155503644696) (lf 15906250925)) (node (lf 101717107974297) (lf 139104396091565) (lf 11677769774) (lf 101717107974297)))) (node (node (node (lf 11208302727) (lf 68723839311901) (lf 1666395090623021106) (lf 133053121708086)) (node (lf 100615985488019) (lf 15638077641) (lf 3309863) (lf 131956831289446)) (node (lf 1482921) (lf 14832804051) (lf 3482023) (lf 1482921)) (node (lf 132503030849709) (lf 1876195) (lf 95668115193886) (lf 132503030849709))) (node (node (lf 11476787339) (lf 483359) (lf 2039991) (lf 16912449594)) (node (lf 50031738724379) (lf 5436448843) (lf 3342661) (lf 50031738724379)) (node (lf 8486322021408760414342) (lf 51133398278219) (lf 3416479) (lf 8486322021408760414342)) (node (lf 1089970077883973778) (lf 57731273269289) (lf 138549069316126) (lf 1089970077883973778))) (node (node (lf 96217938911371) (lf 811075) (lf 1711436585663037500) (lf 15033172035)) (node (lf 10671579279) (lf 183623811153990) (lf 3408215) (lf 10671579279)) (node (lf 783720904639398026) (lf 68725718605853) (lf 126453501706256) (lf 783720904639398026)) (node (lf 12416639143) (lf 68727060930667) (lf 16107462768) (lf 12416639143))) (node (node (lf 14161240211) (lf 1026937276964864194) (lf 3350935) (lf 123159932829786)) (node (lf 15101075613) (lf 1008921229187940496) (lf 3539297) (lf 15101075613)) (node (lf 97318524510375) (lf 1585320401323098192) (lf 136349643374616) (lf 97318524510375)) (node (lf 136902151184567) (lf 1657386792527921232) (lf 131953073193006) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a1f5c39b07d5 0x97c1d446ad85de 0x43c1d5425984b2 0x151428346af8212) (w 0x1a341da86928d63 0x1ad619a857a8d67 0x1a3225ac4850969 0x14ba35ac6a30d6a)) (q (w 0x14c428d46b78a62 0x1aee20286b98a5e 0x1af6297853109ed 0x1b0622886bf870a) (w 0x14aa361c3b5089d 0x151425546c58d62 0x1436241850c8957 0xe12363c5450a31))) (q (q (w 0x1aec36146c989e6 0x1b2e17c83848d77 0x1b3611982350c0d 0x1b3e11b82330bd1) (w 0x15d41ae80e70b19 0xe0c19783350cde 0x14dc252466f870a 0x1b4605180e4894b)) (q (w 0x141a00fc01f005d 0x5cc235402f8d8e 0xdac32c450782de 0x12ea369c6470c92) (w 0xda413784ef0a52 0x12ee1f683d686d3 0x13be29e853f09e9 0x175632e85d50029)))) (q (q (q (w 0x134a32ec4fd09f5 0x13f426a44d38a3e 0x1b5611d85a289ab 0x13cc274c54509d1) (w 0x1b66274853a8daf 0x173e32185cf0029 0x17662ec86610029 0x172e31485cb0029)) (q (w 0x1264137847f097d 0xdcc1b8827e8c87 0xdce09c818686e3 0x198613182650699) (w 0x1b6e1d183a508d1 0x1372270c53109c1 0x1b7e29586dd8a8a 0x9fc21b82d708d1))) (q (q (w 0x8cc11f85a48dc3 0x18342e380148dc7 0x183627084d08b8f 0x9fa372c2e30656) (w 0x1b74279436f86de 0x1ba629f853c8dcf 0x11aa375c4b904dd 0x1262376c3a3074a)) (q (w 0xcaa23fc11908fe 0x17c072449989ba 0x1bbe0d3825689bb 0x1332378c0c70029) (w 0x1bd627986f38a8a 0x14fc27546f785c6 0xd0437cc4df09d7 0xeb428684e28df7))))) (q (q (q (q (w 0x17a237fc32b0dfb 0x168a380c59f047e 0x1c04122c245047a 0x1a8418686808e03) (w 0x85c10a85988e07 0x85e1da83ac842b 0x1012382c5b50b72 0x16e41da8705005e)) (q (w 0x17bc00a402f8b6a 0x1b9432245c38b86 0x16ec1c785b68dcb 0xbe01785bc8e0b) (w 0xf2a09ec1110279 0x1c1e207840d053e 0x1c2609781a10315 0xa7614e82a10821))) (q (q (w 0x180a241c4830a39 0x19fa28ec5f1065e 0x1c2e2c8869506be 0x1442386c42508a1) (w 0x1ae422945118a8a 0x47409082088e1f 0xaa418283528e23 0x148e2a285228e27)) (q (w 0xdea38ac6bd070d 0x9cc3308353018a 0x9ce131826504e2 0x15021bdc52b08a5) (w 0x120629784610902 0x14b21fdc3a307f5 0x14dc238452f8dd2 0x46400084910e2f)))) (q (q (q (w 0x1c6e19a84508e33 0x149238ec4250b79 0x1c742df45258a7e 0x183c22286788e3b) (w 0x112c221861e8e3f 0x11c4000471f8e3e 0x31c2ec447188e6 0x62c0b6816088e7)) (q (w 0x44c0c64721831a 0x95a390c7210222 0x47408f81b10462 0x121624284ac8e47) (w 0x1c54256c1eb0e35 0x2440724715866a 0x45c1cf83948e37 0x12ae255853a8e4b))) (q (q (w 0x1c9e021804507b5 0x1034207829f05fd 0xfc02083da8e53 0x1cb61da84528e57) (w 0x1332397c3ed07b1 0x108c23444cd8d8e 0x1c3e38784048d8f 0x1a4a398c3ed08d1)) (q (w 0x183a399c613087e 0xe5239ac43f087a 0xe5239bc43b0872 0xdba1cac4450892) (w 0x69c2dc436d86da 0x10641ee86c686df 0x144e28f85128d8f 0x1ce60b781750311)))))) (q (q (q (q (q (w 0x6320a5c14b0311 0x1cf6390873b8086 0x95a39fc321062d 0xc8c237474183f6) (w 0x98c13283528e87 0x1a1433686f08e8b 0x1d1e06385ca8de3 0x162a285c5310a15)) (q (w 0x5541e54749843a 0x11423a5c40b081e 0x1b1c1e7474d8666 0x1d3e0ae818c8d8f) (w 0x15a62b985690029 0x9bc00087170971 0xbf617e827e8ae7 0x1482321c6430231))) (q (q (w 0xdac236471789fa 0xd4c168834e8ea3 0xa40f880ae8ea7 0xaac15985728eab) (w 0xd3402282bc8eaf 0x8f43034045869e 0x1d6e0d8840c8eb3 0x1d7619586e70709)) (q (w 0x1d7e18783070ae5 0x114a17ec2fb05f9 0xed435fc3350d7e 0x52e0a5818c8ec3) (w 0x1d8e1a086d70701 0xb7a27dc71709f5 0x126238bc3850dea 0x12fc13744998a8a)))) (q (q (q (w 0x14fc27a8380897f 0x90c2f3453d8a7a 0x139627e84e48a8b 0x179c3b2c23b0bd1) (w 0x11142a24767888a 0xbbc38b47698b3e 0x129e25b84a68ed7 0x1b3c3b6c0f90bd5)) (q (w 0x1b5c1c1476f8e02 0x1dc614483268daf 0x9bc28085370971 0x14061da83a88973) (w 0x1dce27b84e10651 0x1dd619586e706fd 0x26a137c4bd04dd 0x1af422744bd814e))) (q (q (w 0x1bde37b83848eef 0x14062fd85010bfd 0x10322a2c5450b3d 0xa2435647798766) (w 0x1c9613387248d5b 0x6fa00fc14f003d 0xe9421b414f822a 0xa4e1308292837f)) (q (w 0xc62130c2610521 0x44c0af429184ca 0x586089816082bf 0xc5a15dc2630575) (w 0x44409f431784ca 0xc661d28434827f 0xaf21fcc3a307f1 0xe841e4426384c6))))) (q (q (q (q (w 0xf261d083ca857b 0x1cda132c2650e7d 0x45c1ca43cb822e 0xad612d82b4822f) (w 0x4aa086c10d0371 0x974189412b8212 0x56608581588373 0xe42084c1090259)) (q (w 0x43c1c9412d821e 0xe4602f874e8627 0x1d5a1c9c5e50de1 0x9743af425b84b6) (w 0x10d636d86e0872b 0x221bc47b0001 0x11d4000447b88fa 0x11de23b800088eb))) (q (q (w 0x462000c4790001 0x124c08c44798922 0x124624a811888fb 0x91a08cc4970231) (w 0x131414b42478962 0x125626382968927 0xa5a24bc4c3052d 0x132c16642978982)) (q (w 0x14fc26d831a859b 0x125e29884968637 0xb32249c51f0925 0x13f424a42cd8a3e) (w 0x122625b8488892b 0x123a246c4b70919 0x14dc24d448f896e 0x128629b84a08937)))) (q (q (q (w 0x11d2123c537048d 0x14e423e44758a72 0x11de294847688fb 0x1242000c5170001) (w 0x13c421b44918a2e 0x9be278826e886f 0x5223dc4b308f5 0x46c00a41118222)) (q (w 0x44e08980148237 0x5208ac1150029 0x176c00a44b18b3a 0x12de2ef80148967) (w 0x52260c5e50029 0x1c09340158a9a 0x360068126800f 0x49a008c011024d))) (q (q (w 0x97c09641278ba2 0xc4e12f8312825b 0xc4a096c3970259 0x99c1e54313872e) (w 0x45e13381168797 0x12c2093c663024d 0x199425942678b52 0x12ce33484b68963)) (q (w 0x5225bc66d0981 0x9043ac40158aae 0x130e27584ce8983 0x17ac262c1ff0bcd) (w 0x12ac22f44c78476 0xeec1de86428957 0x136e30682e48997 0x3400880070b85))))))) (q (q (q (q (q (q (w 0x13f6182832889e3 0xa3602a828d05c5 0xd02284c6e90a11 0x1be419445178db2) (w 0xc3419980950682 0x131612184c48a3f 0x17e4102820709e1 0x2fc28b84608a53)) (q (w 0x1b3c2634517843a 0x26419444c78bd2 0x14de01181108a63 0x114229cc4490bcd) (w 0x11242fd44818902 0xc9a2a6c5e70a7f 0x144c27145578c1a 0xa241c78327079e))) (q (q (w 0x145a2cec30d0562 0xf94321451786be 0xa1c25f43e587ce 0x32406385c2850f) (w 0x16a60e9846e87cf 0x11a423781d3037d 0x170e16883d688d3 0x9fa278c5f909e1)) (q (w 0x11721bac37506ee 0xa64205437787be 0xa7c20642998536 0x11042fd429b881e) (w 0xb0416f429f8c02 0x4ac1d742c7858e 0xdc00d847a8ba3 0x14e22edc2e305be)))) (q (q (q (w 0x76620e832903b2 0x1dc0dc85db09b1 0xf5a03bc3270656 0xad215bc3ef056e) (w 0x107617182df006e 0x118229cc2ef0709 0x10941bb45df8a7a 0x42624f810886ef)) (q (w 0xcaa24fc7730701 0xfd423445e58512 0x1fc131835088d3 0x11602283170016) (w 0x95a331c43d0be1 0x13bc231466583fe 0xd9c10e83830cd3 0xc1415486c68cdb))) (q (q (w 0x179a363c34f06a2 0x12840ac46d9887e 0xb9c208415988f2 0x1b6e18687708943) (w 0xe0a370c2e7081d 0x12e418946f189f6 0x1cde1fb846a8973 0x11aa39fc17302bd)) (q (w 0xcc4298474f87e6 0x1d5e27d84028a63 0x11823acc6dd064d 0x1af41c0475f884a) (w 0x8b411484f08ee7 0x1df613b83788ef7 0x1dfe25686c30a99 0xe1227ec09109f9))))) (q (q (q (q (w 0xd3a3c0c3ff09f6 0x3040414315862a 0x1dde3bb83848f07 0x11a23c2c2f70782) (w 0x13ec202446984f6 0xca227dc2f90d96 0xc341934787861a 0x1e2e21187508f13)) (q (w 0x1c023c6c77b04ad 0x19a41c0478f81d6 0x90c36c466986ce 0x1d5c36547918b3e) (w 0xaa4356475785f2 0x17a411d86d88d5b 0x177e1b385de8db3 0x1e4e109878f0b0a))) (q (q (w 0xf0c21682230c85 0x117423182f505ee 0x120c37484030802 0x7041c084f909ea) (w 0x6ac2c284f106ce 0x1d5c2a781af01fa 0x63c2e085ed0bee 0x1b2c35e877e8357)) (q (w 0x3f407d854f0ad6 0x17c418481d8835f 0xf0c2fd83e5088e 0x113c36184510442) (w 0x148c37486b708c2 0x13cc27a84f70dba 0x6bc2c283670702 0x17b42fb84250f0a)))) (q (q (q (w 0x1d9c30041af8b82 0x95c0d581af03b3 0x6ae301832d0bea 0x76217ac3b50d75) (w 0x17d40d58793084a 0x4320d5c603065a 0x106420d830b03ae 0x11e428284a5025a)) (q (w 0x17fa086c3e508fe 0x109424041ab8356 0x90c3b0854c83af 0x3ac2a7859f05f2) (w 0x2dc2b581e901fa 0xed4212829e816f 0x13dc35b845308a2 0x2dc2c283670702))) (q (q (w 0x118a05bc1e9065a 0x12bc25f822506c6 0x58c248847f07ca 0xf0c1e0842f085a) (w 0x7ec229845109e2 0x179c37486b703ea 0x8fc12184f509ee 0x3ac2a7859f0d96)) (q (w 0x17b42fb80cd01fa 0x3360f482490b82 0x1b6430180b70355 0x2de2fa86050bfe) (w 0x6ae217842d07c9 0x8741e183c10219 0x113c36182230442 0x11841bb845d08a2)))))) (q (q (q (q (q (w 0x1ba42798523084a 0x43627b86b709ea 0x6be21281af08b9 0xf0c0f8c1f108a5) (w 0x6bc22286008447 0x90c2f3843f0c06 0xe0427a86e90b3e 0x14c418483e4844b)) (q (w 0x17c411083b70772 0x10f423086010bf6 0x179c21184390876 0x17b42fb843f08b2) (w 0x1ba427986dd0b82 0x1614078856b09ea 0x10141d9875701d6 0x89407a854f05f2))) (q (q (w 0x63c1c084f90906 0xed414f422184ae 0x10141108603035e 0x89407a854f05f2) (w 0x120c2ff8257031e 0xe0427a86e909f2 0x2de30285f5016e 0x17ec2f886ad07ad)) (q (w 0x17e421d843d0796 0xe0427986f30bfe 0x110414285fa8443 0xa7e05f8340844b) (w 0xf0401582250925 0x153c11182f90356 0x1da407880f50ad6 0x88430181af0c02)))) (q (q (q (w 0x118c1ee83df0bfa 0x1adc05b82130f26 0x13e427a84f70dd2 0x17042f685f70702) (w 0x2de30285f50bfe 0x3c42b583310cc5 0x3c438041af8f22 0x6bc30183350ad6)) (q (w 0x161205bc5f5016e 0x181405b83670f1e 0x4340ec40b78bea 0x17dc1c080cd0b0a) (w 0x18142ff85c10bda 0x3c40fe8544821b 0x131c0868602835f 0x180a086c5f5016e))) (q (q (w 0x3ac066859f098a 0x17fc08683670b0a 0x33630285f5016e 0x33419a84c70c05) (w 0x17d405b81af0ad6 0xf041e183e4816f 0x4400685c6819b 0x69c0c3410d8c2e)) (q (w 0x7661ae8762835f 0x184a086c0070219 0x6a40c44221870a 0x1e2418686fa844b) (w 0xc2e337861285ef 0xcb61a8807f0699 0x62a1b1c161030d 0x1adc22743778352))))) (q (q (q (q (w 0xe1c1ee86e08783 0x14cc374865d08ba 0xac41e943878a5a 0xdee36e837a8787) (w 0xf2e14484db0db5 0xd161a286f9064d 0xf6c1ec82d30575 0x10be37a82e0885b)) (q (w 0xce619c82770675 0x1882086c6170219 0xcd4198833b8e6a 0x114c36283ac8923) (w 0x5d40bb846e8927 0x1296098818682ef 0x12be2a882f10c25 0xc862108321037d))) (q (q (w 0xba416f82c307fd 0x1ac428c850f09aa 0x10861b6834e85d3 0x131608e819f0e0d) (w 0x63203cc0790229 0x11ca263c1130222 0x1cfc1eb44738192 0xe5c38c44db87b6)) (q (w 0x103c31c425f84be 0x31c03d80e4872f 0xc00580a48a63 0x151621186c28a67) (w 0xc5a297c52f08bd 0xe1c228454d863e 0x109419a8480870f 0x198e1c783d08b3f)))) (q (q (q (w 0x1c62356c1c7029d 0xf6a024c0490096 0xb8a35dc3d905a6 0xbcc20246bd8512) (w 0x1b6617787808d8b 0xe12370c2f30ab5 0x1bd6177842f885e 0xb8237cc3f107b1)) (q (w 0x1b5c1a146fb85de 0x10fc31e46d786ba 0x6840cd80068e33 0x1c08981868e7f) (w 0x1c0888127001a 0x1c2e54767801a 0x1d9a3b4c633001a 0x8ec2e54767824e))) (q (q (w 0x8ec30845c78b8e 0x1b542d0477f8c5a 0x1b5612087648b43 0x130e1a184c305c1) (w 0xe5e17382f3072d 0x14da3b2c32f0ec5 0xf60c48187007a 0x181a29bc30d0ec5)) (q (w 0x1682121c243047e 0x1e060fe824301e2 0x1d9a121c2430b41 0xc7c14847678022) (w 0x341334291868e 0x16cc00885b3000e 0xd1e179854a863f 0x1e163c086e30b45)))))))) (q (q (q (q (q (q (q (w 0x1c00680110b9d 0x8e4312478f8c9a 0x1e163c086e30f0a 0xfea3c8c0610b9d) (w 0x1e4e206841105ae 0x1b5e15882f10dad 0x1e56304823b0c49 0x5cc38347978f02)) (q (w 0xd9c19781d68f33 0x3cc2c58649043a 0x1114322865501ce 0x1e140f486250896) (w 0x1e043cb82030cae 0x1e4602f87908f2f 0x2fc36b479b81ca 0x1dce3b984508f3b))) (q (q (w 0x18923cfc32f0c89 0x18223d0c5eb047a 0x18943c7823b03ee 0x10b23d1c78102b6) (w 0xc3428b442d822e 0xfcc08b83d88a2f 0x7dc100878f0f46 0x1e043cb86590c9a)) (q (w 0x1e043d087810f2a 0x1e8e1ae86f08f2f 0x1e6e3c8873d0f35 0x1924178832f0ded) (w 0x1914327828901e6 0x1742aa844b0892 0x1e6c005872100a2 0x195c3c2809d0f2e)))) (q (q (q (w 0x189411e85eb0406 0x1d923cbc1df0f02 0x1d4c1314765861a 0x1e5c3ca479b86a6) (w 0x1d0c0df47818f02 0x6340ad8720837f 0x155e2ab82e28e87 0x18bc197828905e2)) (q (w 0x18f431586350aa6 0x39402884490896 0x3cc05a8083060a 0x8cc3c281dd01de) (w 0x39205ac2030f02 0xa243ac406580ca 0x1d661fb84c483bb 0xb8c14484490961))) (q (q (w 0xcbc1c284f30de6 0x3cc2ea85d905e2 0x17425b80150896 0x394028806100be) (w 0x2d605a82030f0a 0x17c428e82890ded 0x14428ec5fb0896 0x153c07985f505e2)) (q (w 0x1e14101844901de 0x39405a8781046e 0x8cc11a86070f0a 0x1e02059c0b30f02) (w 0x6fc18c40b58d9a 0xd6c1ae8598837f 0x2d409b818c8633 0x162436b862c8b33))))) (q (q (q (q (w 0x3243cbc6370aa6 0x31c3cb47a58172 0x1e5e3d285cb0172 0xbe41ae86f10809) (w 0x154c2c4862d076a 0x31c31e86390c6a 0x18b2378c2330182 0x32420285890f46)) (q (w 0x172c1da82f90186 0x18f431c86350aa6 0x3cc31786f10466 0x63c0cf819d0272) (w 0x8cc2cc8189031a 0x2d410180b30f02 0xeec25c419d8f0a 0xeb41d7830d060e))) (q (q (w 0x1344275850b0682 0x130c17182ab099e 0x37c0ce44b98512 0x1e0436787850166) (w 0x1da43198010833b 0x1e04119819d099f 0x67605a820103ee 0x1cf22ccc233099d)) (q (w 0x1b3c0ad813700c2 0x2d40fb82010b32 0x6743c287810166 0x1b3c0ef87428de3) (w 0x2d40fb82010b32 0x1e04059819d0086 0x130c1af863e8f47 0x11140df83970a0e)))) (q (q (q (w 0x14402e85530562 0x18dc2c4862d0f46 0x172c0ad80c1018e 0x10c05c82330d9e) (w 0x16640b9816d02de 0x2d40fb82030402 0x6743c287810166 0x1b5c2fe40b38de2)) (q (w 0x67636787a0816b 0x10420fbc2f30ec1 0xbc437b420385fa 0x17d40fb85fe872f) (w 0x180c2b5854f0bf6 0x17c39d80e48987 0x1b5e36687948b33 0x1bc6030805f0b8d))) (q (q (w 0x1cee3b4823b0219 0x1da6317835d0b11 0x44086823b0c65 0x1e16223813e8f03) (w 0x6223cac3ed0819 0x5343c247a180c2 0x1b5c12a87a1030e 0x112c11d823d0bce)) (q (w 0x8741b3859e8f0b 0xf74331861a8b3f 0x114c1d9840d0f2a 0x13cc27b85110d6e) (w 0x1e842cf86228f43 0x7dc30e82f1070a 0x55c223871f0c32 0x154430983350f0a)))))) (q (q (q (q (q (w 0x95407a80f90b0e 0x8ec2b6862101d6 0x1b5c19280b303d2 0x4fa2cfc43d0896) (w 0x6240c38061029a 0xecc3ca863e8f0b 0x1adc2568453084a 0x584178838509ee)) (q (w 0x12b619a86d500be 0x18fc1b38425070d 0x58407583ed0b12 0x53409f87070006) (w 0x18e43c284ad0316 0x111c31d863503ee 0x1c4436b81e90886 0x112c30386d50c66))) (q (q (w 0x15bc21e863d066a 0x18d20a6c0b30b3e 0x69c31c81f7088e 0x1b5436b81e9029a) (w 0x10f431e844b0c0e 0x536059859f0ade 0x18ba1c3c2b105bd 0x1b5c0a684ad81f2)) (q (w 0x154a0a6c44b0b3e 0x167c0a686d581ea 0x520a6c44b0dae 0x56030805d00be) (w 0x167e17883670e29 0x14a2388c2f10709 0x8140ff810d0482 0x2d42fa410d840e)))) (q (q (q (w 0x2d62a785f30b0a 0x1a1a032c07900c9 0x1e618c858f06ce 0x1d72120c2890931) (w 0x110430c43198512 0x1bcc14b44998512 0xbb401583bb05c6 0xeee2238618852f)) (q (w 0x14a615982ab0729 0xe5a16dc2db07f1 0x1e438543f98512 0x11ac16d846c80f3) (w 0xde2385c1cf05b7 0xdd416a837106da 0x56c37c43718646 0xc0413a830286eb))) (q (q (w 0x62c01f81608603 0x10061da84008607 0x1836193860d05bd 0x16a61f685a90e61) (w 0xdc6235837108dd 0x1bba17ec2fd0719 0x7d438086e30452 0x13a37cc5a30b42)) (q (w 0xccc2b7404f8076 0x112c2ba47858c7a 0x3e433847a18ada 0x19142d5867b066a) (w 0x3e430947a38896 0x1824248c2430922 0x16f23d0c7a10f46 0xccc349865701f2))))) (q (q (q (q (w 0x8cc11f87a10662 0x3e42bb47a38476 0x159c2b8857f065e 0x8fc11987a10f46) (w 0xc3414f47a18476 0x1824248856c853f 0x8ec11987a1087e 0x28409b80248923)) (q (w 0xccc2bb460980c2 0xcc434947a1865e 0x15d22bfc7a10afe 0xeb23d0c671066a) (w 0x14ec3d1c6b10512 0x31c06481108f4b 0x15fc3d0867a8f4f 0x11c020818c8aff))) (q (q (w 0x142628483aa8083 0x1e860cd822d04ad 0x195a01fc03f030d 0x192421f844b0f3e) (w 0x124411980f10dae 0x16aa3cfc49101e6 0x10fc22585bd065e 0x168424881030b5e)) (q (w 0x1e7c119823f0b4a 0x8ac113831e8923 0xfe01f818a8b43 0xa4208bc39f022d) (w 0x48c3ac429180fe 0x16963788242873f 0x97a378c7810e75 0xe6c1f2410f821e)))) (q (q (q (w 0x3361cc80cc84bf 0x132a0d5c39b0355 0xa1414b43998732 0x1163308044852f) (w 0xf5c1ec80470575 0xf9609184c48737 0xb8a14bc337052d 0x15e14482f100ae)) (q (w 0xe5424582970135 0xcfc25c801d0002 0x184415982ab0562 0x182c11f80b9018e) (w 0x1cc11d86150b8a 0x134427083270656 0x76248828905c6 0x7407c83530615))) (q (q (w 0x10e431084430552 0xc9c18286f309e6 0xa2417184d109c2 0x124430f84410c32) (w 0x88200ec23b0e3e 0x88611d849101f2 0xa5e12186d709e6 0x96a155c30d03b1)) (q (w 0xa2c171425b860e 0xefc2e8405580aa 0xc1e18984410c32 0xa0c24e8503092e) (w 0x96c23a84370056 0xd0c18682b30c3e 0x1e741ae80bf0ec6 0x17143058491047a))))))) (q (q (q (q (q (q (w 0x15b435884e90c2a 0x161c07c861301e2 0x15411084f701d6 0x90c36b80f50aa2) (w 0x1cc14b86f30476 0x1d74028871a84b7 0x71423c42b3872e 0xc2e06a80d102d6)) (q (w 0xfa412987290c39 0x10a4311811908d6 0x83420d875f0846 0xb341ee830b041e) (w 0xc243aa86eb009a 0x1d4c21d861f0c42 0x182c1e68441025a 0x3e429186150b8a))) (q (q (w 0x3d42a880f10ada 0x123427c80eb0b0e 0x13d437484ff091e 0x186412186d70442) (w 0x1b7419485030476 0xd3a106c491052e 0x2443cd820d06aa 0x14c40728471086e)) (q (w 0x182c028805305ba 0xa5c37980550b8a 0xa2414180730016 0x96c3bf80c70566) (w 0x3d42a880f90c26 0x1244121823b0dae 0x742138620841b 0xd84044831b0876)))) (q (q (q (w 0x1544078856d0922 0x161c07c861301ea 0x1b5c11084f501d6 0x1bcc170823b0486) (w 0x82c20f401d852e 0x1104054861f01ae 0xb04162812d00d6 0x10dc28186eb055a)) (q (w 0x18542e2860b08e2 0x1544078856d0a46 0x1224075858701ea 0x90c11084ff091e) (w 0xb8411d86190dae 0x34206bc2970de6 0x1ac054832d06aa 0x7406b8039006a))) (q (q (w 0xb8415487130652 0xa0c1448619041a 0x96c3bf80c70566 0x15b436e849100e6) (w 0x161c07c861301e2 0x13fc247848901d6 0x3d42a880550442 0x1bcc11d82430dae)) (q (w 0x88c310401d852e 0x18740e0843b0092 0x63c0d3873f00da 0x4ec012818b004e) (w 0x39430c80c90b8e 0x24404982810512 0x185c2488329064e 0x1b7430a85c50c16))))) (q (q (q (q (w 0x3ac2c380f10ada 0x13dc35b84ff0912 0x3d42a880550442 0x169414b86f30dae) (w 0x8ec11e85e7003a 0xa3c15340358486 0x1b4237836d004e 0x88c06680490c46)) (q (w 0xce418483dd0766 0x187c20184050c42 0x187418081c10876 0x69c129873f0882) (w 0x124409d818b031e 0x182c30b823d0bce 0x15b407c86150b8a 0x161c07a855101e2))) (q (q (w 0x13fc244823b01d6 0x13dc35b84f90906 0x90c19286d70442 0xfb430e40398012) (w 0x11e403683d7032a 0x86c05486230e4a 0x3443368413038a 0xb0c16281b901aa)) (q (w 0xf3420e826d058e 0x1544078856d0c2a 0x161c07c861301ea 0x13fc247848901d6) (w 0xcf436b82430442 0x136426482df0552 0x171414b86f30bb6 0xeb2054c23b0c16)))) (q (q (q (w 0x11e405881430292 0x34c02580690432 0x1bac1b0808901a2 0x11c4054861b055a) (w 0xe5c3ae82df00a6 0x171c01c86190512 0x182c24880b90192 0x15b435886150b8a)) (q (w 0x161c07c861301e2 0x13fc247848d01d6 0x3d42a880550442 0xa5c37982430dae) (w 0x8f42f3801d0b4a 0x1862025c0350476 0x39414480a50072 0x3c4248804b0566))) (q (q (w 0x15419280f90c26 0x1bcc36b80f50aa2 0x179c00e85a5052e 0xd4121823b047a) (w 0xcac24c861e8097 0xd402580930622 0x15b414b86dd0922 0x8ec36b824301e2)) (q (w 0x1d8c2948342806b 0xd4308835d017e 0x13a430a85c50922 0x3ac2c380f90c26) (w 0x1b5c07a855100aa 0xa5c379823b0486 0x1e24183861e806b 0x1ac436e823d0f3a)))))) (q (q (q (q (q (w 0x13dc24b80eb0b0e 0x176c282802b0442 0xe5c0298475093a 0x1bcc07a855100aa) (w 0x24c2e2860b052e 0x124401a82830eba 0x3c42b680f90c26 0x12e11d86d70486)) (q (w 0x18641df838f0ba1 0xacc06485c70072 0x12c3bf8077083a 0x176c23a84c9093a) (w 0xc9c24b80530126 0xac14183970eba 0x169401a826904d6 0x179c2488055003a))) (q (q (w 0x1bcc2e2860b047a 0x15b414b86b10dba 0x184c07a855101e2 0x88427b823b01f2) (w 0xbfa00ec6d70486 0x69c208840d05ae 0x125c1d983b70c3a 0xac1dd8295050a)) (q (w 0x3e411e85e70922 0x3d42a880f10ada 0x1b5c121822109ee 0xae11d801d0c1e) (w 0xd841b2816b0c85 0x2f404280d1019e 0x74223860e806b 0xed419d40398476)))) (q (q (q (w 0x187420280390c32 0x8f42f3818f034e 0x1b5c11084f90906 0xe6121823b003a) (w 0xb8401a8053021d 0x4ac161804d0756 0x11e408c849b04de 0x1b1436c84270326)) (q (w 0xed436181ed051a 0x188430c81f70446 0x8f439a871f088e 0x18542e2860b0922) (w 0x15b414b86b10de6 0x184c07a855101e2 0x123c075858701f2 0x1adc27c848309fe))) (q (q (w 0x1b5c121822109ee 0xac11d801d0c1e 0xb5421a82308057 0x103c08f827b04e2) (w 0x1c1c1f287290536 0x55c06f81888097 0xe3c3bf83d10d8e 0x119c1f6861b0f3a)) (q (w 0x12c1ee866d0c46 0x1cd438f84470c32 0x148c28886170886 0x184c07a8551052e) (w 0x95c075858701f2 0x74307814d0072 0xac30e82430dae 0x7611d823d0bce))))) (q (q (q (q (w 0xae24880bf0a6d 0x12ba01cc38f0755 0x90c36b80f501f2 0x13c200ec01d0476) (w 0x103c1d081790ece 0xbc42fa40698822 0x8f407a80f90a9e 0x4bc02f836280ef)) (q (w 0x8a412b40898e12 0x2243b380a583ea 0x1592044c3f707da 0xbc42a440a985e2) (w 0x2f610e86688163 0x2c624880a90162 0xf22066c17302c1 0x14bc22740cf887e))) (q (q (w 0x11143488733084a 0xecc00e823b0922 0x164410e869507ba 0x1dc04480b10d2a) (w 0x104420783a107ba 0x7407a80f901d6 0x124405e407785ce 0x61c01f80cc8163)) (q (w 0x1d9c0fa8256817b 0x3462d985a1019b 0x160c07e82f10a95 0xb9c20783dd0162) (w 0x2c611f80770b7e 0x71c0f3802100c5 0x1d9a06bc2570462 0x35a096c1fb03ea)))) (q (q (q (w 0x118a06bc18b007e 0x112c1aa85ab0f4a 0x8fc2d9801d05fa 0x103c1ee84110766) (w 0x10fc1e482770542 0x160c10e82670026 0x95c118811f0b7e 0x4e42da81370252)) (q (w 0xfc42d9812d01ae 0x1c0400e8411081e 0x45c39540d7847e 0x7406b815d0312) (w 0x9d41fd40d78e02 0x95c1e481790287 0x4bc0a4c1df087e 0x7438080bd0272))) (q (q (w 0x16bc08280ff01ae 0x103c208823f0162 0x1d9a058c2e700ee 0xfb437c80bd025e) (w 0x16cc20780b107ee 0x7411f80770e02 0x4c2e7407785ce 0x167432240b1801e)) (q (w 0x1244222844b0caa 0xd420b5c01d0466 0x37c0b586470da6 0x6740b082630312) (w 0xdf4119845b0ca2 0x794072416b8dc6 0x1b8c02f81890086 0xfd40b5819d003a))))))))) (q (q (q (q (q (q (q (q (w 0xfdc09c864f07ba 0x74173840f017a 0x5ae1198077033a 0xa9400fc0ef003d) (w 0x6240b0803b00e2 0x1924178855500ba 0x104405e83f702d6 0x1b8c1738233081e)) (q (w 0x7a0b5c077033a 0xec1fd807104ea 0x1740c4817302c2 0x4e4067401f817a) (w 0x740ce812f0077 0xe3c284875e819f 0x11142c58655043a 0xbf432b80ed06aa))) (q (q (w 0x33c13b82a1078a 0x7c2aa82f10c92 0x4e409b864f0162 0x103c1d980bd0252) (w 0x1b8c173801d0822 0x1964328819d0c9a 0x7e03b823302d6 0x13a067c2f10aa9)) (q (w 0x1c413a817101d2 0x1740c483c9054a 0x4e409782f10aaa 0x174067404f85ce) (w 0xda2027c04f0316 0x117c22e8309043a 0x1b7437483270db6 0xa24227852b0a5a)))) (q (q (q (w 0x193c32a8645084a 0x111422582eb05da 0x62c02e85550892 0x192c320801d0922) (w 0xfb432c86e307ba 0x7c0ce82e7081e 0x1912038c0770466 0x118c225853b0f46)) (q (w 0x3b41aa858b043a 0x2c413b829d05fa 0x4bc09b864f0792 0x196403881290272) (w 0x192420783dd07da 0x1b8c173801d009e 0xecc00f819d0c9a 0x10fc11980770cae))) (q (q (w 0x62a00fc01d0942 0xb8c1d680510252 0x113c29586f30d62 0x19543228289084a) (w 0x1124222844b0c9e 0xfb432c843f0cae 0x1244208840f0766 0x67400f801d0466)) (q (w 0xebc2828312809f 0x1b7435885db0db6 0xdfc3ba84f30de6 0x1de046878280e3) (w 0x23c02e8203020d 0x4c04180e50116 0x191a045c09f00ee 0x162c04580c70a2e))))) (q (q (q (q (w 0xfb432c842500ee 0x78c383878f080e 0x1b8c04f864d025e 0x45c1ba8449009e) (w 0x195c2228655033a 0x742258645087e 0xe2439440778466 0x31c1a9834f07aa)) (q (w 0x138436d8647056e 0x17414482e309a2 0x1dc0c5818700a2 0x674371801f0922) (w 0x11243278117009e 0x112c32284450caa 0x155a027c233003a 0x1fc07280510512))) (q (q (w 0x19140278077860a 0x1244224844b0c9e 0x1b8c04f801f0466 0x124403b404f803a) (w 0x112432786e3013e 0x8cc00e844b0c8a 0x1fe15883ca80ef 0x394028879b0c8e)) (q (w 0x14403f408b8ca2 0x4bc3cc8160811b 0x191c046818b0312 0x191403b808b018e) (w 0x10fc225864f0caa 0x7c2488449088a 0x27c005819d0c9a 0x13c328801d0dc6)))) (q (q (q (w 0x1e9c072404f8466 0x22e07286e280ef 0x4dc2e7804303ca 0x13c3c8818b0312) (w 0x7411986e3033a 0x740f2818a809f 0x1994383408d81ca 0x62409181730e72)) (q (w 0x23e0c581390e12 0x17d415982890a7d 0x17c407a80f90a9e 0x7c248823d011a) (w 0x23600e86d1009e 0xa242f080710d21 0x33e12e8703061a 0x1634338866d0cf9))) (q (q (w 0x1a4427086da82d7 0xd043b184ed0d1a 0x19b434340cf819e 0x1cc067858f0cfe) (w 0x2e424880cb00f2 0x1e413987a680f3 0x1c1c11483dd02d6 0x4e4094801f0ece)) (q (w 0x95c21f8445026e 0x1e6027801d03be 0x9e413e82ff00d1 0x77c12b8079024a) (w 0x13c07a801d047a 0x3e40218161079a 0x1c2404780eb0896 0x13c00e818b0312)))))) (q (q (q (q (q (w 0x114c3014069811a 0x95c1d981e903fe 0x57c0b9816f081a 0x13c00e8491047a) (w 0xfdc336860480f3 0x7c4301408f87ba 0x2140438049087e 0x18141b380d301aa)) (q (w 0xb640bd8213045a 0x103c14d83b305fe 0x13c00e808f081a 0x15ac2f685f70b82) (w 0x13dc35b84ff091e 0xe1427986f300aa 0x153c2f885f50922 0x1c1a042c01f047a))) (q (q (w 0x54421f80cf8892 0x1e32069c5f9081a 0x2d41f381df0266 0xf74336860507da) (w 0x2e400f801d01a6 0x3d411e85850bea 0x10c03c40d3809e 0x7ec0fa84f080f3)) (q (w 0x111403e814e81ab 0x35412b81e7038e 0x2e400e80d3010a 0x13c07a80f10b0a) (w 0x13dc35b807901ba 0x17d400f8491070a 0x1de42294079847a 0x1e2042c4f70d6e)))) (q (q (q (w 0x3ac07c801d0896 0x1a6027808d00d2 0x180c1c2808f0109 0x12440f481ff01aa) (w 0x1614027801f003a 0x5e40674079847a 0x8f42fc801d023a 0xe841d1840c810b)) (q (w 0x23e248842e811b 0x23c34682890c19 0xaa408d8083060a 0x124421683db04e6) (w 0x112402f806100a2 0x1e4a047c01d022e 0xf740b5808f0292 0x112421f81850e0e))) (q (q (w 0x71c0e8844b03ce 0x3ac06f80e10452 0x4840fa825701f2 0x234034801f003a) (w 0xa6c01d408f809e 0x5bc0bc8187081a 0x2340478767003a 0x33e22483e48077)) (q (w 0x33c1f881df0179 0x1d9c01d825703fe 0x13c046801d011e 0x111421f804a8077) (w 0x3ac11880890892 0x4740fd825701f2 0x7402e803b023e 0xee027808d00d2))))) (q (q (q (q (w 0x14009800b00c9 0x79c22281c7029e 0x95c07a80df01c2 0x13c075806900f2) (w 0x13a025c03b003a 0x4d428e406581f2 0x8f400f801d09e2 0x47c224813c8113)) (q (w 0x95c0428088811f 0x23c21f804f00f2 0x1942fa804b0046 0x7411e803b01d6) (w 0xee0348051009e 0x77c1ba80bd0e0d 0x7ec0968449022e 0x1c0411f85b30097))) (q (q (w 0x19600e804f0076 0x5e40b7837307c9 0x4e4097870680d3 0xfc031818a80f3) (w 0x79c22286ac810b 0x214010c0050042 0x1e40c5806f010b 0x18a044c5b3081e)) (q (w 0x19741c285af020a 0x16ec38e845f0a86 0xfb42df8021088a 0x12440c5803f017a) (w 0x2241ee8213003e 0xec380806504ae 0x23e11f801d009e 0xecc3c9872b00c5)))) (q (q (q (w 0x117c2a086b7089e 0x12442dd87250e3a 0x4e409b82130b7a 0x16fc33685af020a) (w 0xf742d987670df2 0x4bc06885830112 0x1c0412b8069011e 0x13c032801f003a)) (q (w 0xf2205ec23f0076 0x4e420880d70286 0x16fc33685af020a 0xf742d987670df2) (w 0x4bc06885830112 0x1c0412b8069011e 0x8fc01d801f003a 0x16aa067c04f00ca))) (q (q (w 0x1b7422585ad0db6 0xf5429d8267065a 0x1c740c4845f02ba 0xfec22285bb017a) (w 0x16bc06782d70712 0x160c37c85bf0cda 0x4dc2da80d10ece 0xf740478139025e)) (q (w 0x95c10980690112 0x7c00e849100ca 0x1c0411f85b3009e 0x7e00e843f0076) (w 0xaca01dc3df07a1 0x2443ae404f8512 0x19611986450922 0x17cc015c35d0055))))))) (q (q (q (q (q (q (w 0x16142fa86010be2 0xbc42b04089847a 0x2f61c28539011f 0x1552067c4ab0421) (w 0x72068c2f301ee 0x2c408a40d3887e 0x62c0c481370086 0x1b6a03ec07d0f22)) (q (w 0x191c06ac2890dfa 0x4a409b80b10f4e 0x67422586450922 0xed422286550dc6) (w 0x194c00e84490c9e 0x8cc0698657003e 0x191c36f86da81af 0x1e440f480c708a6))) (q (q (w 0xed406b818b03ce 0x1124222864f0caa 0x191403e86570922 0x34c00f86530896) (w 0x8cc00e86e3033a 0x173c021803c80fb 0x1f4050809f0162 0x8cc0ce86e3003a)) (q (w 0xed414486fe807b 0x62c09481390c9e 0x28c04f86450f22 0x1b8c00e84910122) (w 0x8cc3298657033a 0xf407280d3003e 0x112400e407d8dc6 0x2ac024806a81af)))) (q (q (q (w 0x114c11180970386 0x1adc2c58571089e 0x134407680f30912 0xb8c372864909ae) (w 0xed432282890566 0x74248864f0896 0xbcc32586410b9a 0x155406b86e30466)) (q (w 0x1443c8805d00e6 0x67432b803d00fa 0x7c11986e30ca6 0x10541d4403d81a6) (w 0x142c3618049864e 0xb8c26886b709c2 0x1a4433882f30512 0x1244359855b0d26))) (q (q (w 0xaa437d406b80a2 0xed41ff83dd07ae 0xfe433d407d85f2 0xb8a03ec49100fa) (w 0x1f42ac828905de 0x13cc27c86f30906 0x7c248806b017a 0x1a0203ec05101a6)) (q (w 0x1bd401582a906a6 0x1a8433a868d0b26 0x1f6028849100fa 0x19dc34f83f90d1d) (w 0x20403e81158ac2 0x37c0f381c7029e 0x17407080f901d6 0x14406b801f0922))))) (q (q (q (q (w 0x112c22281170316 0x95c0b78161003a 0x1f601f8187007a 0x95c0c5802100c5) (w 0x1f400e803f007a 0x46e17786f68103 0x20408285af0512 0x1f42dc85b50b56)) (q (w 0xf400f8491047e 0x112c0c5805101ae 0xec2df407d803a 0x6fc29585070a22) (w 0x5cc22987050b6e 0xc7c1da815b02de 0x8fc2dc85bd0b6a 0x55c069801f0922))) (q (q (w 0x19ec1fc85628077 0x2f427b86b70e5a 0x7c24880f900d6 0x206028803d01a6) (w 0x4961a8836d0d49 0x1b041548681084a 0x4c17c86f50056 0x1a8433a868d0b26)) (q (w 0x1a5c35184b10abe 0x14406984910102 0x37c01e80eb01f2 0xc0419c82a7022a) (w 0x184016829301f2 0x7d415e803b00ba 0x1f40f480b303f6 0xfc02884450896)))) (q (q (q (w 0x74248818b030e 0x35c01e80d3003e 0x28c02786768077 0xbc400e849101ba) (w 0xed41bd832a80fb 0xbbc18c40818512 0x16bc082854a8147 0x7ca08ac2ef05e6)) (q (w 0x1aaa099c47d0952 0x19da09ac6a5076a 0x3e4370413d8d7a 0xbbc01e80f50287) (w 0x524047868e8293 0xf407a80f9003e 0x19dc1448070811f 0x12443ce835d0896))) (q (q (w 0x1a7c33385dd0252 0x4f2038c01d0272 0x31c072844b00a2 0x1cc04f80710d06) (w 0x7401d81390d3e 0x3d42b080eb0b2a 0x1a3c1c284f30de6 0x124400f803d01f2)) (q (w 0x1f4072413d811e 0x112c33b41498f4e 0x2fc0ec8071061e 0x4dc24881490d06) (w 0x1a3c00e81390d3e 0x3c02f80718ac2 0x7c2ca813d0966 0x3e400e803b026e)))))) (q (q (q (q (q (w 0x23c01e80f501d6 0xc9c18484be827b 0x139424a86910bb6 0xba4055844509aa) (w 0x124c1d686ff0a1e 0x1a342bb86710512 0x1acc2eb865f0d12 0x1cc00e84910d26)) (q (w 0x1c0c06382b28157 0x1b7419382170abe 0x5261c284f30d62 0x124410e84250bbd) (w 0xb84154812502b7 0x1a0406380e500a2 0x4c34b86a10056 0x13cc379801d013e))) (q (q (w 0x5241448491070a 0xe4c15941258922 0x158c35482890db6 0xa9c00581250d46) (w 0x7c15e83010526 0xce409780f5005a 0x2ac1c284f30dba 0x3c409e81370896)) (q (w 0x7409c803d01f2 0x1244069803b0252 0x111400e4125811e 0x7422281248293) (w 0xb8415783ea824b 0x19e40298515071e 0x6ac222810f08fe 0x10141ff81ed02d2)))) (q (q (q (w 0x1d84142828d0756 0x88c36183b5042e 0x15d433a867b0ab2 0x4942e9865b0ce6) (w 0x1bcc35884830d6e 0xe1427984f909ee 0x1244039844b0156 0xec09c812901a6)) (q (w 0x3d407880f9003a 0x1ce09e808f007a 0x10dc25f82cb0069 0x175433c8033084e) (w 0x112c142828d073a 0x128c254819903e6 0x70c08c847f08fa 0xffc2298169028e))) (q (q (w 0x85c12c86af080a 0x1bcc35884830d6e 0x13e427b839d091e 0xe143bb84ff09e6) (w 0x8ec1198491047a 0xed400e81370252 0x2ae2258670806b 0xec09c844b0ce9)) (q (w 0x112c33d410f803a 0x34c055810f006a 0xf407c801d0076 0xd6039813d011e) (w 0xac04880770d09 0x1aa4007805f0632 0x124435184b70d26 0x1de00e8139026e))))) (q (q (q (q (w 0x13cc3588289042d 0x39427e84208157 0x56c34086a50f4e 0x1a84007805f0056) (w 0x1b7405586970962 0x4a4248838509e6 0x2ae00e8139026e 0x19fc048847301c9)) (q (w 0x1ac14480d50dfe 0x2ac359868d0d22 0xa4c19c82a700ee 0x4a42488035064a) (w 0xb40698139057a 0xec09780f1026e 0xc0409e808f003a 0xf407c801f01ea))) (q (q (w 0x163201ac14900e6 0x1ac410b82890896 0x164c2c8838509e6 0x23c09e80350b2e) (w 0x34c24880f901d6 0xec09c8129007a 0x8a418f4035803a 0x6ac2df87a104ae)) (q (w 0x114c142814703d2 0x120c35b8217080a 0x13cc27c84f70d62 0x12441c287770db2) (w 0x166c2d3812f0252 0x16d406985bd076a 0x45400e803b0272 0xf401a801f0b72)))) (q (q (q (w 0x112c00e406b847e 0xb8c01b843680e7 0x7b426a811905be 0x6542878093012e) (w 0x85c37f84930326 0x1cc2d58289005e 0x40c08285670a96 0x124408a806b0b5e)) (q (w 0x166c2d38129007a 0x34c2de83b50b62 0x7401d81390b6a 0x8fc00f80350b72) (w 0x3d422484c2805f 0xf400e876f01e2 0x34c017801f0e02 0xa1c2804035847a))) (q (q (w 0x17dc2ff838f07c2 0x57a01dc5fb0bda 0x17f41ec83d7008e 0xf740b4847f0076) (w 0x1b0c21383ff080a 0x17ec30085f1076a 0x112408b84450896 0x13dc35884830d6e)) (q (w 0xbe436584f309f2 0x15ac2a7814103da 0x3d4116877b0bea 0x124412b876f01e2) (w 0x17fc380803d003a 0x180c2fb85c1003e 0x7a411e80d3005e 0x3e405b4035806a)))))))) (q (q (q (q (q (q (w 0x1ae24e812a8077 0xbc38080350075 0x7e11e801f007a 0x2d2017c24f08d5) (w 0x1db201ac5f3017e 0xee11e87010466 0x10fc300815b0c05 0x181400e823d088a)) (q (w 0x161401d85f5007b 0x8cc2f5870101d6 0x6ec0f34073847a 0x136c15685fc80ef) (w 0xc2415480c9097e 0x1c5c15980930bb6 0xbc41448319064e 0x17c4044836d052a))) (q (q (w 0x45c222844b0c02 0x13cc37986dd00e6 0x17e424883550702 0x17ec2f685f70b82) (w 0xec2fa85ef01ae 0x6cc2a7801d01d6 0x1c04078856b003e 0x1ce11e82330bd6)) (q (w 0x112c21983f50089 0x16a4236846f088a 0xd40d681b109e2 0x3ac2c2803b0b52) (w 0x740d681b109e2 0x1c0400f82530366 0x1cc11e82330bd6 0x161401d85f5007a)))) (q (q (q (w 0x8cc2f5870101d6 0x10fc3014035847a 0x13e42418405076a 0x3d42a782f90d96) (w 0x63c00e84910bea 0x8cc2f58701003e 0xd42ff80d70bf6 0x17ac38080f9047a)) (q (w 0x131a01ac23d0466 0x192201dc09f0142 0xf6177823301a2 0x7c01e81a50285) (w 0x79a01ec2ef006a 0xc341a2404583ea 0x54c0a781e680e7 0x1d0c07b81b5023e))) (q (q (w 0x1e442e781370142 0x1b8c0d283468113 0xd400f823f007a 0x16d41da85bc807b) (w 0xa2422485b4811f 0x112421f808e812f 0x122047c01d047e 0x16f42d586c3012e)) (q (w 0x10fc22585b50b76 0x742488449088a 0x146435886dd047e 0x23c202851b0d6e) (w 0x23e01e801f031e 0x164a04bc3c10a35 0x11241da86a102b6 0x177a055c01d088a))))) (q (q (q (q (w 0xedc10e825f0856 0x1a8c35485970772 0x4d405585e30cd6 0x101420183dd08d6) (w 0x12441c284f90906 0x112401e801f031e 0x2d600e843f088a 0x1adc22782890091)) (q (w 0x146428d86dd0d62 0x1a343488671080a 0x94c05a86b30e66 0xf40c7823b0922) (w 0x112c21f84450892 0x704024c01f003a 0x23c07c808f01d6 0x3dc1c28648816b))) (q (q (w 0xed420285210cba 0x2d43278657036a 0x8cc248811f0242 0xf41fe801f031e) (w 0x7421f8449011e 0xd5414f86d2816b 0x5dc117846c817f 0x3b432c858b017e)) (q (w 0xe143618649084a 0x146c274865d0d6e 0xed420285190a42 0x193c32a86570c8a) (w 0x7c0c782330922 0x1114224808f007a 0x34600e844b087e 0x1cfc0068011098d)))) (q (q (q (w 0x34e0cd81a1024e 0x1a7406ac1ed03ed 0x1a5c34585790aba 0x12dc06a8568821f) (w 0x34c00a85d90962 0x43c39f800d0022 0x3e407580f10092 0x3440d2819b0342)) (q (w 0x11240478035003e 0x5605a801d087e 0x124432782f50cad 0xf400f818f0466) (w 0x12600e843f0892 0x7c0c7849105e9 0x25c20240b5807a 0xf400f818f0922))) (q (q (w 0x3400884b0812f 0x3460d0819b0e7e 0x43e09b80a103cd 0xdb41498301054d) (w 0x60c0724115801e 0x12c404f80c703ce 0x11bc087802d022a 0xac1ee86a50d02)) (q (w 0x1a343ab83390156 0x3ac2c980f901e2 0x25c06881c903a6 0x2d42af86a10cea) (w 0x1114047818f0922 0xaf40d283a50896 0x5421180490342 0x11241fe801f006a)))))) (q (q (q (q (w 0xe4a016c01d087e 0x3e407286930056 0x3ac0f385970306 0x2c04f80110392) (w 0x6840cd83a5000a 0x1114354801f006a 0x74225843f0cf6 0x1cfc0e4810e812f)) (q (w 0x32402740ab874a 0x3e4349802b0d0a 0x2ac25b80eb0b2e 0x1a8c354867b012e) (w 0x1240d2802d0ac6 0x7c24880150846 0x1124047803d006a 0x74225843f088a))) (q (q (w 0x2243b08648802b 0x95432786570ae2 0xf41fe801f0466 0x7a421f84450892) (w 0xd40f085990166 0x23c00e801503be 0x63c248870e805b 0x34201ec03d003e)) (q (w 0x12634b864f03ea 0x1240f483b50079 0x7c01a8449002a 0x4201ec233003a) (w 0x1a7432b819b03ea 0x540a9802d007a 0x7c00e8233087e 0xbc418c4015806a)))) (q (q (q (w 0x131c01d8076805b 0x1e3c1ed817f02ba 0x2c400f81a3033e 0x543298035003a) (w 0x35c0a487250466 0xf8c3638658807b 0x1274324847d0712 0x154045812b00ca)) (q (w 0xac4205864705ce 0x55c1e883d307ba 0x4a40a283b3031a 0x144c29283af0752) (w 0x138c26f84d30a1a 0x8ec248823d0656 0x6a42aa864b0b9a 0x68c0cf878f0382))) (q (q (w 0x7c01a80150ca6 0x7436886450512 0x8cc06b864f071e 0x195401e86510e36) (w 0x39201ec2330292 0xf600e803d03c2 0xec02381e50319 0xf407280350162)) (w 0x1ec01d0466 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,925755),(14,1491003),(15,1441851),(16,6973698022810101866631),(21,4243188036150669828125),(22,3800466176732372844561),(23,9335151509361437122737),(26,1425467),(28,13208386729564038815782),(29,58639654547857848767987850),(30,7084265881317145624635),(31,96768768655499),(32,111612175630475),(34,7121267470701444776086),(37,614091105678764991814487638191),(43,12322888965331752443921),(52,74962292998031483535220909),(53,14462490573459618586630),(56,2676394349061764670832431572556133505268408349),(57,34759975017706604842237978),(60,614091105974070521880817033383),(62,594259279229733383511183155217),(63,34760565381073157921366030),(64,36574175471422336863240214),(66,3833831032339473019571628735070351),(70,16175112368),(81,4169428084752198066198),(82,1139516820879220912),(84,1134986279256858705),(88,107215269707840),(89,1515673),(91,9298240000218438680622),(94,1585399019894218840),(95,57493593705626474551430957115814404125),(102,564558995521729838427049132200),(103,309520072654880861308701720602),(105,8412584591307564245134),(106,36574175471427282383609873),(107,1892411),(132,14905428604010761609222),(134,1121502422503899308),(135,6789226075725204021383),(136,873790146729820294),(137,873792345753075846),(139,1859767),(140,14905419600110310195234),(141,508960090112966670),(147,107214464712872),(150,68915892994512863035252908),(153,2028399433919380983149711151349784),(159,1035927981128999046),(164,1990715),(165,96218677321870),(166,14429921439),(167,133052988022930),(172,2028384577127457100133599765872650),(173,4612231017210728374301),(176,128654404575370),(206,1573038),(215,1085473624813813926),(223,9150688575525389566132),(235,37783396492987540009615416),(238,1860043276859138130),(251,36574175471427282584936465),(266,1134992872366907451),(274,1085463728873414798),(288,1860043276859138070),(289,1491102),(290,1294383),(291,14351855151611644330014),(304,126458200129735),(305,128656552321162),(306,1103514963975757970),(328,133055739748507),(332,132506990485703),(333,132506990485680),(334,132505715417264),(341,34760196392146838866862106),(346,12175328519691929477130),(347,1085496717980950733),(349,119860459298954),(355,183624683593798),(365,9335151511563211866284),(379,34760011924706101771681818),(382,72846193360509896266252482),(385,8633868956249298919590),(394,990912328840200339),(395,1089988771796639890),(396,3800466176732373319702),(400,136355885244596),(406,120960977551507),(433,8633868956249298878602),(438,9335079443522806939842),(439,7121240445803803050014),(440,76473265980763713637466300),(443,1085463728604979342),(451,1504261105521393734),(456,1058442130840871051),(459,436897547064320014),(460,2454431560583041301546289728946210),(461,1062978719844090060),(463,9335169526511208620205),(481,1630361895557619754),(485,34760417753075723381850126),(512,13577348635934797389872),(526,100957481266341228285886534),(528,76472970792326687394119834),(539,14942159955973048975366),(564,9335169527061703000269),(571,14647012050793696149510),(572,14315123789751604543522),(573,15089733908562725388294),(574,14499591230488700059682),(576,37783396497491139636985912),(577,3481969),(578,3547451),(580,3547409),(582,3547417),(584,729147),(591,3579082729849721864214),(594,1040428282691272873),(595,3547447),(598,106113543176250),(601,1080944184179867760),(602,3547457),(605,1139543212648317130),(606,84025989410114156860948486),(608,1490991),(611,7158124910807975280774),(614,3023183),(615,98967590600762),(617,3481935),(622,788217356300238987),(626,3514711),(629,3416411),(631,3121505),(637,4169432588351825117201),(646,3481959),(648,3383659),(649,3481963),(655,299616249518986732073845473305),(665,963870386017198219),(668,193521630584920),(670,209463475404888),(674,13873054991866326212696),(678,1089992620221554834),(697,2028448957264014187361744988487686),(703,1117015867252736089),(718,34760602292582301121052759),(719,309521584107469915760302956561),(724,1139543212648267957),(737,1062978719844114637),(739,100065357152390),(741,80273610948666),(751,4612208489316382900253),(754,1540287703315832854),(772,7305734908138730094727),(814,3514721),(817,13355960682703672369194),(820,4612172460519363936285),(823,106393515870361244291309648),(856,3383655),(858,9150621011629736509529),(859,3449209),(860,3088753),(861,129207784546474),(863,4464580493530641137689),(864,4464634536726706651192),(865,13872496542763753201752),(866,1657386792259026961),(868,226505905602640),(869,1585329197751664657),(870,1491009),(871,1425473),(872,968374535870169230),(874,106113542864912),(875,1573046),(877,12618090917005437370455),(878,3383639),(880,1008885488952279121),(881,12886196283),(883,2892119),(884,3416445),(886,16980418748),(887,1085473625686343855),(888,100067639132328),(889,3383631),(896,1425566),(899,74962293209726508034556072),(900,869295345141883022),(901,76473413581726355199271084),(902,13872514559911175847992),(904,193520556769297),(906,36574286124867379909812249),(907,436897547735875654),(908,12281905210),(912,1053938531213361290),(913,9298244486775031799964),(914,16242229475),(915,129207784136843),(916,8892393616199057277072),(919,1139543212648317098),(920,1139544862318485724),(923,1139544862318100653),(926,1053938531213467790),(928,869298094457880745),(930,14698438810),(931,8080390061846948790330),(932,7084252354570109820987),(933,74962293209726508034818248),(934,13872496542762007986201),(935,1139544861915447469),(936,1139544861244612796),(937,120410617782426),(938,84629271881429188815798289),(941,1085497268139204777),(942,3579064714900986707990),(943,14020088512500852293692),(944,36574175471427284195803161),(946,36574249231379233229168666),(947,8412526042313250930856),(948,1008892084679827514),(949,508960090112999494),(952,1540287703315832914),(953,4464634536726975152184),(954,29319845722928921377816598),(955,4464634540575601393744),(958,8265136760399987286172),(959,14631223386),(962,1116976276444995642),(963,12618090910408166268950),(965,1139534415481241717),(967,864790096045736000),(968,7084337941660231131200),(970,1139543212648366256),(971,579403998942969938275937820730),(976,1139516820946280621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1868289,get4 s1868289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1868289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd7c32885a90cb1 0x1cc17b82b106aa 0x68c0cf878f0922 0x7c01a80150ca6) (w 0x111432a40498466 0x191c2c582890092 0x112c06380c10c8a 0x35c327801d098e)) (q (w 0x2e411980b1006a 0xa24024404f807a 0x12422586448093 0x191c2c581490caa) (w 0x7402780c90186 0x2e411980d70c9e 0x1242c5403d807a 0x2e406380c10c8e))) (q (q (w 0x2fc23640498466 0x162c22884250cb2 0x1b7407684eb0a56 0xe5c193864909be) (w 0x19540248083060a 0x7e422282890cae 0x7a40e581cf039a 0x6ec22581e70c8a)) (q (w 0x1443c88183013e 0x193c00e8491007a 0x1e3c0d4855501ae 0x5432981a3033e) (w 0xf6119801f006a 0x10240ad838d0c91 0x1cc418e83d70cb2 0x99418b82910696)))) (q (q (q (w 0x195400f80150ca6 0xc430440498466 0xa8c304403184c2 0xd341ea829905fa) (w 0x33a027c2770012 0x7a41ee81e7036e 0xd541a4848107ae 0x19240798031009e)) (q (w 0x12440ad821d084a 0x6a40d1864d01ae 0x55c00f80150ca6 0x12405c8655031a) (w 0x10fc32b858b0196 0x112c05080e50466 0x4dc3908117088a 0xd40308003003a))) (q (q (w 0xf5a018c03d000a 0x19642d483ed0692 0x67c3c780cb0062 0x7c00a86530346) (w 0x45c39080050466 0x184001813701ca 0x7401e80a1006a 0x1d941ad8658800b)) (q (w 0x3b432385a90c92 0x1405c80c501b2 0x39432a86570c8a 0x1c84222843f0896) (w 0xc03081370142 0x67c0d1878f007a 0x7c00e82330ca6 0x1a3a002c015006a))))) (q (q (q (q (w 0x1584072807d01f2 0x69c06b869f034a 0x5400f8035000a 0xf601a805f0063) (w 0x11600881bb0089 0x1840c184b3013e 0x66c00e803d0062 0x140d3869b0342)) (q (w 0xc600a801f006a 0x60c07180450965 0x1a6c0d0819b00c2 0xd7417b403d834e) (w 0x1654353868f0512 0x111407c86770d06 0x12cc22580c70182 0x2e406b869f0922))) (q (q (w 0xd400a81a70062 0x116002801d003e 0x464026802900d9 0x844264821b056a) (w 0x1224242847b086e 0x1c5c27f80530126 0xac1cb857d0632 0xbc42ca8289017a)) (q (w 0x1a9c075867701e2 0x112c0ab83cd0d1e 0x1c8407c81b7037a 0x5c09b810f031a) (w 0x34c0e081f5008a 0x63c00e8491007a 0x199c2ee81a50ac2 0x35c34f86990d36)))) (q (q (q (w 0x7c01a8005034e 0x7601880b9002a 0x3e434782f100e1 0x63400781a50ac2) (w 0x30c2ca805f0086 0x140d38031003a 0x1600a801f006a 0x54002836f0dc5)) (q (w 0x1611f801f006a 0x19a431f40158b46 0x7600283dd07da 0x1afa00fc43f00d1) (w 0x2542f2402985e2 0xae002856f0f0a 0x40c317832f0cd1 0x117c29d86dd0056))) (q (q (w 0x1e4315842507ba 0x162431f863b0c7a 0x8a4222843f0896 0x69c04684cf044e) (w 0x4e431a812f002a 0x7c10980050486 0x77c12181a70dde 0x74207401f8486)) (q (w 0x1bc3c285890c5e 0x18ac08080fd020a 0x84225816100c6 0x14377821302de) (w 0x69c01f818b030e 0x2340258243003e 0x90c21f81a70486 0x7e0d88740803b)))))) (q (q (q (q (q (w 0xae1fb81bf0e6d 0xc619a83670ee5 0x56200ec01d0e01 0x484385403582ca) (w 0x1161998786807b 0x12619a82f90d81 0x14aa025c47d00d5 0x13bc3af404d8482)) (q (w 0x1c089404f8702 0xfd417f40558022 0x17a2032c40d0822 0x1ae2608069800a) (w 0x172a036c6ef087e 0x340038071800a 0x1426740738022 0x1de0368229045a))) (q (q (w 0x18d4316807f0c55 0x1d6a03cc6370c76 0xa74032407d88ca 0x6c4036807d08b2) (w 0x72032c077078e 0x1162032c06501ea 0x103420884650716 0x1dc0d883c700ca)) (q (w 0x6bc086406580da 0x1c09381110226 0xe8c1fb800d0022 0x1e0328207040a) (w 0x1154003802f0819 0x622003c06508ae 0x46001802302c2 0x15bc2d180950c55)))) (q (q (q (w 0x19611c8014805f 0x18aa036c2b907b5 0x65c3624077800a 0x4c418184a480fb) (w 0x20e177876080ff 0x103a044c35b08c1 0xfc1b1408b87da 0x1b22049c12f011f)) (q (w 0xbbc2b0409585e2 0x3402a409785e2 0x84c235400d824e 0xc242b940558846) (w 0x5540b6800c8157 0xae116802a801b 0x15e31a80570aa5 0x2c6090822905b5))) (q (q (w 0x95a05ac01d016d 0xcd431e40bd835a 0x158c19a8546817f 0x33e1c0838305e2) (w 0x3462c083350d55 0x2a205fc0bf0add 0x2a61c2838106b6 0x2a4067835b01a1)) (q (w 0xae090802a8153 0x1d3a05ec22d0179 0x7dc2a940cf845a 0x34631e86350c72) (w 0x8b41f981bf019d 0x34e3b4862c819f 0x35e212832f0bbd 0x15e37980570c55))))) (q (q (q (q (w 0x3662b783310c55 0xc2068c0d10add 0x18ec31e8589084a 0x38e002856f0c7e) (w 0xf2086c005048d 0x1c015403d8396 0x33e09080ce8057 0x1c1a010c0230041)) (q (w 0x42c01a410f811a 0x42e0028796806b 0x44a088c2f105c1 0x13ea050c0a1013e) (w 0x15c04a4113876a 0x15fc00284490aa6 0x91407a837d01e2 0x18ba02bc44b087e))) (q (q (w 0x15c07c8095800a 0x1e143154057848a 0x18b41af8588822b 0x100435c86c28233) (w 0x49e0f480e2824b 0x3460f4800501a1 0x34407e81fd024d 0x18f204ac09503fa)) (q (w 0x44c31740d1800a 0x1431c86350aa6 0x18ac197862e8227 0x4ae0028113024f) (w 0x6940688257031e 0x15c05b809504ae 0x13436140958892 0x18d40178333084a)))) (q (q (q (w 0x18ac31f863b0c72 0x136002863d0ade 0x112404a80f90206 0x18bc06b8588812b) (w 0x14315863f0c76 0x3ac02640b78426 0x112406880b701f6 0x11240264095812a)) (q (w 0x13604a810301f2 0x7f407886ef0169 0x14071862e812b 0x1bbc0f4801d01d6) (w 0x15c026809500d2 0x18bc3348588812b 0x43c1ee80050c7e 0x1c8c2bf82530426))) (q (q (w 0x2d6026809504a2 0x1d9c09780850e11 0x3ac113822b010b 0x94c04680b501fa) (w 0x94402b80690892 0x7204ac04d012a 0x256026809501e2 0x13404a80f90039)) (q (w 0x18bc3658552809b 0x112c222804c812b 0x69c1cf80cc809b 0x15c034401f803e) (w 0x14095863c80af 0x133c0c780a4816b 0x11e205bc005016a 0x154c0c9819501aa))))))) (q (q (q (q (q (q (w 0x172431a856f0c5e 0x2d431e86390c62 0x3d40788005021a 0x15c0be80db01f2) (w 0x28a066c1d50492 0x18d431c862b005e 0x1431e81270c5e 0x2dc0c7809281ab)) (q (w 0x7f408087a10256 0x35e002863d01aa 0x18b2049c1a10125 0x1b74237804506d6) (w 0x113c092852b07ba 0x95c0c782db0846 0x1e8404984cf0452 0x38e31c83b50c76))) (q (q (w 0xeac04380190095 0x1d5405680af0656 0x58c24686dd0d62 0x114c03985350a56) (w 0x38c0f481f503f6 0x15bc01781150aa6 0x3fc08181050b12 0x18dc1c783b501ae)) (q (w 0x18e431885c90c6a 0x18f4319862b0c76 0x5f402681d5000a 0x35200cc0cd00ae) (w 0x4cc229404b819a 0x13dc3bb86b70852 0x64c04a83b505f2 0x18bc2a981270282)))) (q (q (q (w 0x18e431885c90c6a 0x2dc05a863d0c76 0x40412481d5000a 0x134067804b014e) (w 0x1514236404b8032 0x147c36e83550a56 0x492022c0450176 0xdac211846f07ba)) (q (w 0x94c022862d0ea2 0x1624081856f031e 0x8a4042404581fe 0x114096863304ae) (w 0x18ec31c8635005e 0x5431e86330c56 0x41408180cf000a 0x13400c80cd00ae))) (q (q (w 0x1408a40198096 0x6602581030032 0x62017c1270c79 0x4a401c4019888a) (w 0x6622580188073 0xb3c17f80f900c5 0x22c1eb829b00de 0x24c01f802107da)) (q (w 0x1c940fd812f0e12 0x2942228767003e 0x15c0d3839f011a 0x66224804d0032) (w 0x20a00fc12f007d 0x8631a856f03de 0xfe197844b00ed 0x1161ad853d0111))))) (q (q (q (q (w 0x12e2a981970225 0x12a010c0050041 0x541be802101de 0x6400286250472) (w 0xdf4225802e8043 0x1431c8021000a 0xc141aa849e8043 0x13ca025c35306a2)) (q (w 0xd541c0804d83ba 0x18e0ae806c80af 0x342036c05f0da1 0x16c11240218042) (w 0xf7401a866280b7 0x1cc4205824d0c6e 0xef41cc82e70322 0x154c21184290766))) (q (q (w 0x18fc22884530cde 0x144c279852b01d2 0xd641ad81ef096a 0x1b741aa835701a6) (w 0x127c2b784e709c6 0xc34048809d0652 0x17c03b802f01ca 0x5f411c801500da)) (q (w 0x189c2e486350c76 0x140ce86250c62 0x84019837d0032 0x68c00f4033888a) (w 0xd61258772803f 0x18fc212835b008a 0x11600286250c76 0x27c072805100f1)))) (q (q (q (w 0x18942e58239002a 0xb4c3a5406d800a 0xcbc036406f84fa 0x1b600c803300ee) (w 0x27c07280510795 0x8e41eb80150552 0x18d42e5863b07da 0x1c9400280450c4a)) (q (w 0xcc03b806d065e 0xaea019c0190042 0x1b61f683d708d2 0xf5c03682d10575) (w 0x1114225803280db 0x1ce002862c8067 0x1e60d1812f030d 0xea019c03300e5))) (q (q (w 0x640ce408581c2 0x2260028624810f 0xd62128035009d 0x1c5c027c2f10aa5) (w 0x112c07480770512 0xd9c1a885890552 0x18fc00a803506aa 0x1411c86350c76)) (q (w 0xfc00c80330112 0x1d3402a824c802b 0x1adc27f84b503de 0x1374131403589ee) (w 0xd42b7809d00ab 0xf3c1ee829b031e 0x14441548637071e 0x604072403589e6)))))) (q (q (q (q (q (w 0x1cbc15c829b0142 0xd541c0803507da 0xd3c3a983530842 0xd6319832f0e8a) (w 0x1ec0f280410b95 0x1061a8846900aa 0x15618280570c69 0x10439885a90641)) (q (w 0x18ec032803500aa 0x1c9400286250c6a 0x542258077065e 0x640198021010e) (w 0x1140394015888a 0x1892019c03f0032 0x32401ac00500ca 0x143a380348083))) (q (q (w 0x6401980418082 0x16c0854033802a 0x540658043033a 0x1c2021c0190042) (w 0xd400a80430186 0xaac2c440438032 0x1dc002863b0c5a 0xfc05c80c10896)) (q (w 0x6401a80150086 0xfb4393806c807f 0xcc3928015007e 0x10400a40218042) (w 0x5622280190042 0xc52010c3110155 0xfb41cd4033818e 0x10613a877c807f)))) (q (q (q (w 0x1d9a021c0fb0411 0x4fa022c207040a 0x6240c380230876 0x6621f80188047) (w 0x1561eb82cf0735 0x15e090843105b5 0xcc41c286e70f0d 0x6340a5813e80b7)) (q (w 0x1b6002860680cb 0x1c608e83f7021d 0x15bc31d809900b5 0x22202dc62d0c5e) (w 0x1b843474073846e 0xbcc171407b812e 0xcc404c832a810f 0x9fc14e82fc8117))) (q (q (w 0x24e1978380811b 0xdc200ec01d0069 0x97401040958dda 0x5622680148043) (w 0x154207800d0815 0x18f2006c6bb07de 0xfa02ac56f03de 0x64121400d801a)) (q (w 0x7ac0414097806a 0x162410f863e813b 0x15341a940a1842a 0x13429c40a586a2) (w 0xafc16483ce809b 0x18dc1c786348157 0xfb42e1803e816b 0x79c222814e807f))))) (q (q (q (q (w 0x8d4224806c816f 0x1b6c31d406d8112 0x112c222811500ee 0xe0c27986dd087e) (w 0x39c317835b05e2 0x14074855301da 0x140368635012e 0x1c6205cc0890d9a)) (q (w 0x1b34222863b084a 0x45205dc0050112 0x1b6c31780c181e6 0x18f403b863b0126) (w 0x197421f844b088a 0x118429d85430dba 0x1b431a80970176 0xcf400281190d9a))) (q (q (w 0x22405c845b0142 0xcc404c849e8127 0x2e4078856e8173 0xd6c00c8607061a) (w 0x18ec0498097000a 0x1431a8441000a 0x1a840f5870c8173 0x18642bd86a30d6a)) (q (w 0x13dc35b8443088e 0x3d4078843d0152 0x25c1be80930032 0x1c542b740a988b6) (w 0x13c00c860701e2 0x25c31e842501ea 0x1da05dc0050c76 0x1622054c0b90152)))) (q (q (q (w 0x110c05d40b981d6 0x2ee1ad8093087a 0x15bc06c80990ee9 0x25c17880f1000a) (w 0xa24002860706b6 0x6405480bb00ee 0x25c00286d50126 0x133436240a98126)) (q (w 0x1405484ac8177 0x8a049c093012e 0x10ec31a402382de 0x7ac1d980288153) (w 0x22e144808a8053 0xc62061c0050c75 0xcbc19540cb8132 0x1c9c26e40cd8512))) (q (q (w 0x19422383b10a66 0x5741c880030032 0x254207400380be 0x4740a8808e80cb) (w 0x4dc09c8014812b 0x21e05d8086802b 0x30a05dc4430185 0x10e406140cf8882)) (q (w 0x47402180bc81a3 0x10e00380190242 0x39202bc22900ad 0x24c31f40d380ba) (w 0x30e22280c28127 0xaa06ac4130e49 0x104c02d402b8826 0x29620980a480b7)))))))) (q (q (q (q (q (q (q (w 0xe6206bc2350111 0x24c31640e182ce 0x139436d4093800a 0x18d405a84190a4e) (w 0x53404b40e3861a 0xa6c0d680d681cf 0x3a6091836d07ee 0x4c00780090b8d)) (q (w 0x1c2004c1d501d2 0x242378175019e 0x35a004c0d107ee 0x35a004c0090056) (w 0xe241bc400f8086 0x192009c271081e 0x2f410481030082 0x11bc23583230026))) (q (q (w 0x1c1fb811d0242 0x240ea822d035a 0x1431a4009801e 0x15bc212859e801f) (w 0x18fc2c4862f0aa6 0xc425640138c7a 0x15bc0f580b9000a 0xae002863d084a)) (q (w 0x105c21b810903b5 0x444194807500a6 0x1bcc36e80ad0eaa 0x13cc145848d094e) (w 0xe143ae86c109fe 0x154c02582f10552 0x189c07c80f50c5e 0x15bc0f580990b92)))) (q (q (q (w 0x3c43c2803181e2 0x106002863d00ee 0x142a987110c5d 0x16c027862e8087) (w 0x10407c80f501e2 0x143038077074e 0x92020c6d70876 0x2bc2e580270276)) (q (w 0x1d7424680c70502 0x13fc04c81eb00b6 0x154c001856f05e2 0x374317857f0086) (w 0x3e407a80f101be 0xe002863d00ee 0x9606380c90b95 0x1a421d80030081))) (q (q (w 0xe00286070dae 0x9e05087490cb1 0x1892020c0050c65 0x112013c0270142) (w 0x10400640458082 0x106020808c801b 0x18e2025c0050c4d 0x15bc31e8635013a)) (q (w 0x13e002862f0c0e 0x18f202dc0050c71 0x1400387950052 0x1dc04586348053) (w 0x19630380bb019e 0x3e431780f10ade 0x940184069800a 0x3c001808f0022))))) (q (q (q (q (w 0x2643c380cd0efe 0x15bc0d3817d00ee 0x2fc31e86070012 0x14003801d01e2) (w 0xac41a8877e8063 0x42c05a83cf0552 0x4409883dd08ce 0x18dc0478511081a)) (q (w 0x1bc401484f3012a 0x3ac11485530086 0xc407386ef01ea 0x181c004856f034e) (w 0x7407880bf06fa 0x740348005000e 0x2437380428013 0x1c078862f017e))) (q (q (w 0x7400c800501ea 0x2a2003c01d01f2 0x1dc06c8099005a 0x1b74032801301ce) (w 0x16241b3838309e6 0x18bc2a982f10c7e 0x3ac00c86070ade 0x14078800701f2)) (q (w 0x1bba004c01d01ea 0x4c0d380090046 0xe0c27986dd00ca 0xbc431f858906ce) (w 0x181c2b7862f0aa6 0x1c07c80eb0032 0x7407a800501e2 0x18dc01c808e8013)))) (q (q (q (w 0x103439483b3056e 0x118c06a863507ba 0x11437782130876 0x1ba435881a70012) (w 0x1b74032801309ea 0x16241b3838309e6 0x18bc2a982f10c7e 0x3ac00c86070ade)) (q (w 0x3c4003809301f2 0x2600e80f5000a 0x4c00482070e45 0xe0c27986dd00ca) (w 0x154c2c482f106ce 0x3e431780f501d6 0x181c2b780070c7e 0x740788019000a))) (q (q (w 0x1bc2003c01900d6 0x10f402740098342 0x1c22380f901e2 0x13a008c0190486) (w 0x264040401381f2 0x3c42b7811503d6 0x25c31e8003001e 0x1c31c84c100ee)) (q (w 0x6400280110c0e 0x18bc19880ca8007 0x3d407c856f00f6 0x25c003800f01e2) (w 0x64002860700ee 0x44001801d8876 0x1ac0cd80088007 0x4400e40098032)))))) (q (q (q (q (q (w 0x1e840598208803b 0x3a011c019023a 0x7ac04c808100fe 0x1bc4078856f022a) (w 0x2400e863d0046 0x18e40358077012e 0x140088607000e 0x95a004c0030032)) (q (w 0x8a40018007007a 0x108c058400f8012 0x154c07c862f0092 0x15bc0f5800f034a) (w 0x1c31c806b012e 0x2400180190c0e 0x3c402b80050c7a 0x25c00380030012))) (q (q (w 0x36405180a88007 0x1c31c80f90c5e 0x1dc2b78099012e 0x6400286070022) (w 0x25c001863f0056 0x3c400c80050c0e 0x260678003812e 0x2406880f10025)) (q (w 0x641218003000e 0x1421f86068007 0x382003c00301ae 0x16741d483c3084e) (w 0x172431b80b501c6 0x138c289850d0512 0x1431a830d0ee2 0xfc2d440098096)))) (q (q (q (w 0x240558386801f 0x7040078637016a 0x224367839f099e 0x24c14480d50006) (w 0x138c28984d3067a 0x113400286350db6 0x18bc07b85528013 0xed4026807d001f)) (q (w 0x22401a800900b6 0x138c241830d0006 0x1c6400286350db6 0x1400180d70c0e) (w 0xddc00a87188013 0xe14178855300ba 0x35c30386dd09e6 0x2243678035000a))) (q (q (w 0x4dc01240118006 0xd402e837701a6 0x1b3c06b80050c0e 0x41a009c0030112) (w 0x4062848b097a 0x14c028801b01ca 0x2440098553072e 0x44193832b0622)) (q (w 0x172406d80d70c5e 0xd400286350512 0x75a008c04b0006 0x12ec009c63f004e) (w 0xb7c20e82a9058e 0x561e68003000a 0x1144109878b004d 0x12d435b8019849a))))) (q (q (q (q (w 0xc04484d709a2 0xbac1768020803b 0x172423d84c9002a 0x5602580050c62) (w 0x18fc013835503ad 0xb9415484bb069a 0x18b4182801500a6 0x6200ac003000a)) (q (w 0x139c36e84b50a56 0x5200cc0030112 0x7400c83270622 0x10fc0c7863d00aa) (w 0x5c09b818b0e7a 0x35c30380e5004a 0x1b3c01a80050c5a 0x29200ac0030112))) (q (q (w 0x4a400bc18d008e 0x138c05a850d075e 0x37401d832b00c6 0x181c00a8091013e) (w 0xc9406a862901ae 0x22436786350512 0x3cc07b855301da 0xc01a862d0022)) (q (w 0xbec0374015800a 0x4a00cc26304ea 0xc002835506d6 0x172c00c832c8027) (w 0xd4030800500be 0x6600180890d9e 0x104172818f0039 0xadc19680330552)))) (q (q (q (w 0x18f402a80130032 0x18402f85cb000e 0x3b4079801500a2 0x18a404486cf0022) (w 0x18b431a828901aa 0x460018035000a 0xed422986b900f9 0x224002863d00aa)) (q (w 0x154c21f80138006 0x18d401a80f701e6 0x181c004801100b6 0x5600180d7000a) (w 0x26c03380a7020d 0x121c24580c500b2 0xdc23b800101ca 0xc4402880910036))) (q (q (w 0x13408d80a30ed6 0x4402d80150c5e 0x1cc14480090c5a 0xc06b803501b6) (w 0x12c00286350b92 0x1422586068003 0xba004c00301ae 0xc01a80050182)) (q (w 0x1dc000843f002b 0xc06b86070012 0x1430380c3000a 0x181c224800301ae) (w 0x600180d7000a 0x5a004c00300d9 0xd4005805f0192 0x143038001025e))))))) (q (q (q (w 0xc04486cf01ae 0x154c0cb80868017 0x31c07280d300a2 0xed40058085016e) (w 0xa24316801100b6 0x30c03b830d002a 0x47c31480350896 0x35c3038001025e)) (q (w 0x18d400180890d9e 0x3a005c0050c7a 0x4402d80830026 0x18f431a8035061a) (w 0x80408a856f03d2 0x400180d70c0e 0x2c0738077000a 0x181c00480070186))) (q (q (w 0x2e00180d7000a 0x3dc07980130aa5 0x1dc00a804d0c5e 0x2431a80070896) (w 0x14303803500b6 0x2e005800301ae 0x4419e800d0125 0x1c08b8077002a)) (q (w 0x47c00480c30896 0x1e400f811d02c2 0x404486cf0016 0xc00280d70c0e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h80 h93 h95 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1868289 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1428,(R (R Z2881 u55 55) u64 64),Z4031⟩,⟨(R u65 Z452 65),Z1746,Z3333,Z4127⟩,⟨(R u80 Z820 80),(R Z2061 u103 103),Z3765,(R u80 Z820 80)⟩,⟨Z1158,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3939,Z1158⟩⟩,⟨⟨(R u65 Z125 65),Z1519,(R u123 Z2941 123),Z4048⟩,⟨Z555,(R u98 Z1839 98),Z3517,Z4155⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3831,(R u82 Z910 82)⟩,⟨Z1213,(R u98 (R u82 Z2583 82) 98),Z3964,Z1213⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u31 Z1571 31) 63),(R u127 (R u123 Z3055 123) 127),Z4065⟩,⟨Z645,(R u34 Z1910 34),Z3652,Z645⟩,⟨Z970,(R (R Z2299 u47 47) u61 61),Z3876,Z970⟩,⟨Z1288,Z2664,Z3981,Z1288⟩⟩,⟨⟨Z343,(R u98 (R u65 Z1689 65) 98),(R (R Z3200 u61 61) u64 64),Z4086⟩,⟨(R u80 Z755 80),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3719,(R u80 Z755 80)⟩,⟨(R Z1074 u93 93),Z2342,Z3914,(R Z1074 u93 93)⟩,⟨(R u123 Z1377 123),Z2756,Z4011,(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1444,Z2901,Z4035⟩,⟨Z472,(R u39 Z1763 39),Z3399,Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,Z3786,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u80 Z2476 80),(R Z3945 u93 93),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z158,Z1539,Z2969,(R Z4052 u93 93)⟩,⟨Z567,Z1852,Z3582,Z4165⟩,⟨Z917,(R (R Z2193 u47 47) u59 59),Z3854,Z917⟩,⟨Z1218,(R (R Z2615 u55 55) u59 59),Z3968,Z1218⟩⟩,⟨⟨Z249,Z1606,(R u127 (R u123 Z3062 123) 127),Z4070⟩,⟨Z659,(R u34 Z1917 34),Z3670,Z659⟩,⟨(R u18 Z985 18),Z2311,Z3896,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),Z2695,(R Z3985 u93 93),(R u82 Z1323 82)⟩⟩,⟨⟨Z354,(R u34 Z1719 34),(R (R Z3224 u125 125) u128 128),Z4096⟩,⟨(R u80 Z805 80),(R u39 Z2014 39),Z3733,(R u80 Z805 80)⟩,⟨(R u18 Z1089 18),Z2351,Z3921,(R u18 Z1089 18)⟩,⟨Z1394,Z2769,(R Z4018 u93 93),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1472 u61 61),(R (R Z2910 u119 119) u128 128),Z4040⟩,⟨Z512,(R Z1793 u103 103),Z3488,Z4138⟩,⟨(R u82 (R u65 Z859 65) 82),Z2080,Z3801,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1196,Z2511,Z3952,Z1196⟩⟩,⟨⟨(R Z193 u66 66),(R Z1551 u93 93),Z3004,(R Z4057 u93 93)⟩,⟨(R Z591 u16 16),(R u39 Z1866 39),Z3606,(R Z591 u16 16)⟩,⟨Z950,Z2230,Z3861,Z950⟩,⟨Z1226,(R u123 Z2635 123),Z3973,Z1226⟩⟩,⟨⟨Z300,(R u80 Z1644 80),(R (R Z3094 u59 59) u64 64),Z4074⟩,⟨(R Z693 u16 16),(R u98 Z1936 98),Z3683,(R Z693 u16 16)⟩,⟨(R u82 Z1000 82),(R (R Z2326 u111 111) u125 125),Z3901,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R Z2722 u55 55) u61 61),Z3992,(R u82 Z1331 82)⟩⟩,⟨⟨Z402,(R u98 Z1731 98),Z3317,Z4115⟩,⟨(R u80 Z809 80),(R u39 Z2020 39),Z3756,(R u80 Z809 80)⟩,⟨(R u82 Z1108 82),Z2367,Z3925,(R u82 Z1108 82)⟩,⟨Z1414,Z2783,Z4023,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1506,(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨Z522,(R u98 Z1826 98),Z3496,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),Z2115,Z3826,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1203,(R u34 (R u18 Z2557 18) 34),Z3960,Z1203⟩⟩,⟨⟨(R u1 Z212 1),(R u63 (R u31 Z1563 31) 63),(R u127 (R u123 Z3045 123) 127),(R Z4061 u93 93)⟩,⟨Z618,Z1898,Z3632,Z618⟩,⟨Z961,Z2272,Z3868,Z961⟩,⟨Z1256,Z2654,Z3977,Z1256⟩⟩,⟨⟨Z321,(R u34 (R u1 Z1663 1) 34),(R Z3123 u128 128),Z4078⟩,⟨(R u80 Z701 80),(R u98 Z1944 98),Z3706,(R u80 Z701 80)⟩,⟨Z1044,Z2331,Z3907,Z1044⟩,⟨Z1344,(R (R Z2748 u119 119) u125 125),Z4000,Z1344⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1737 98),Z3323,Z4121⟩,⟨(R u80 Z813 80),Z2031,Z3761,(R u80 Z813 80)⟩,⟨(R u82 Z1120 82),Z2377,Z3933,(R u82 Z1120 82)⟩,⟨Z1424,Z2802,Z4027,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R (R Z2883 u55 55) u64 64),Z4032⟩,⟨Z455,(R u39 Z1751 39),Z3335,Z4129⟩,⟨(R u80 Z822 80),(R Z2062 u103 103),Z3773,(R u80 Z822 80)⟩,⟨Z1161,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3940,Z1161⟩⟩,⟨⟨(R u65 Z126 65),Z1520,Z2965,Z4049⟩,⟨Z557,(R u98 Z1840 98),Z3546,Z4156⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3833,(R u82 Z912 82)⟩,⟨Z1215,(R u98 (R u82 Z2586 82) 98),(R Z3965 u93 93),Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u31 Z1572 31) 63),(R u127 (R u123 Z3056 123) 127),Z4066⟩,⟨Z646,(R u34 Z1911 34),Z3654,Z646⟩,⟨(R u18 Z972 18),(R (R Z2300 u47 47) u61 61),Z3878,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2665,Z3982,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z348 u103 103),(R u98 (R u65 Z1692 65) 98),(R (R Z3201 u61 61) u64 64),Z4090⟩,⟨Z761,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3721,Z761⟩,⟨Z1076,Z2343,Z3916,Z1076⟩,⟨(R u123 Z1382 123),Z2762,Z4013,(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u31 Z1448 31),(R (R Z2906 u119 119) u128 128),Z4036⟩,⟨Z488,(R u39 Z1764 39),Z3427,Z4134⟩,⟨(R u18 (R u1 Z836 1) 18),Z2074,Z3787,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u80 Z2479 80),Z3946,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z159,Z1540,Z2971,(R Z4054 u93 93)⟩,⟨Z573,(R u39 Z1854 39),Z3589,Z4167⟩,⟨Z938,(R (R Z2195 u47 47) u59 59),Z3858,Z938⟩,⟨Z1222,(R (R Z2616 u55 55) u59 59),Z3970,Z1222⟩⟩,⟨⟨Z261,(R u31 Z1607 31),(R u127 (R u123 Z3063 123) 127),Z4071⟩,⟨(R Z669 u93 93),(R u34 Z1924 34),Z3675,(R Z669 u93 93)⟩,⟨(R u82 Z997 82),Z2320,Z3897,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2697,(R Z3986 u93 93),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z375 u16 16),(R u34 Z1720 34),(R (R Z3225 u125 125) u128 128),Z4099⟩,⟨(R u80 Z806 80),(R u39 Z2015 39),Z3735,(R u80 Z806 80)⟩,⟨(R u18 Z1094 18),Z2358,Z3922,(R u18 Z1094 18)⟩,⟨Z1404,Z2778,Z4019,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2912,Z4041⟩,⟨Z516,(R Z1798 u103 103),Z3489,Z4139⟩,⟨(R u82 (R u65 Z862 65) 82),Z2089,Z3806,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1198,Z2513,Z3955,Z1198⟩⟩,⟨⟨Z194,(R u63 (R u31 Z1557 31) 63),Z3010,(R Z4058 u93 93)⟩,⟨(R u80 Z597 80),(R u39 Z1867 39),Z3613,(R u80 Z597 80)⟩,⟨Z951,Z2233,Z3863,Z951⟩,⟨Z1228,Z2647,Z3974,Z1228⟩⟩,⟨⟨(R u39 Z304 39),(R u80 Z1646 80),(R (R Z3096 u59 59) u64 64),Z4075⟩,⟨(R Z694 u16 16),(R u98 Z1937 98),Z3684,(R Z694 u16 16)⟩,⟨(R u82 Z1007 82),(R (R Z2328 u111 111) u125 125),(R Z3902 u93 93),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),Z3995,(R u82 Z1332 82)⟩⟩,⟨⟨Z406,(R u98 Z1732 98),Z3318,Z4116⟩,⟨(R u80 Z810 80),(R u39 Z2021 39),Z3758,(R u80 Z810 80)⟩,⟨(R u82 Z1109 82),Z2369,Z3927,(R u82 Z1109 82)⟩,⟨Z1415,Z2788,Z4024,Z1415⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1508,(R (R Z2934 u59 59) u61 61),Z4045⟩,⟨Z533,(R u98 Z1828 98),Z3498,Z4146⟩,⟨(R u82 Z903 82),Z2140,Z3828,(R u82 Z903 82)⟩,⟨Z1210,(R u34 (R u18 Z2560 18) 34),Z3961,Z1210⟩⟩,⟨⟨(R u65 Z226 65),(R u63 (R u31 Z1566 31) 63),(R u127 (R u123 Z3049 123) 127),(R Z4062 u93 93)⟩,⟨Z622,(R Z1900 u103 103),Z3635,Z622⟩,⟨Z962,Z2274,Z3873,Z962⟩,⟨Z1264,Z2655,Z3978,Z1264⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1666 1) 34),Z3177,Z4081⟩,⟨Z724,(R u98 Z1948 98),Z3708,Z724⟩,⟨Z1053,Z2332,Z3909,Z1053⟩,⟨(R Z1365 u59 59),(R (R Z2752 u119 119) u125 125),Z4006,(R Z1365 u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1739 98),Z3325,Z4122⟩,⟨(R u80 Z815 80),Z2051,Z3762,(R u80 Z815 80)⟩,⟨Z1126,Z2381,Z3934,Z1126⟩,⟨Z1425,Z2804,Z4028,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R (R Z2884 u55 55) u64 64),Z4033⟩,⟨Z460,(R u39 Z1752 39),Z3339,Z4131⟩,⟨(R u80 Z823 80),Z2064,Z3774,(R u80 Z823 80)⟩,⟨Z1167,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3943,Z1167⟩⟩,⟨⟨Z139,Z1521,Z2966,(R Z4050 u93 93)⟩,⟨Z562,(R u98 Z1841 98),Z3553,Z4157⟩,⟨(R u82 Z914 82),Z2170,Z3835,(R u82 Z914 82)⟩,⟨Z1216,(R u98 (R u82 Z2587 82) 98),Z3966,Z1216⟩⟩,⟨⟨(R u65 Z238 65),(R u63 (R u31 Z1573 31) 63),(R u127 (R u123 Z3057 123) 127),Z4068⟩,⟨Z648,(R u34 Z1912 34),Z3656,Z648⟩,⟨(R u18 Z974 18),(R (R Z2302 u47 47) u61 61),Z3881,(R u18 Z974 18)⟩,⟨(R u18 Z1305 18),Z2690,Z3983,(R u18 Z1305 18)⟩⟩,⟨⟨(R Z349 u103 103),(R u98 (R u65 Z1694 65) 98),Z3221,Z4092⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3722,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2344,Z3917,(R u18 Z1081 18)⟩,⟨(R u123 Z1387 123),Z2767,Z4014,(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u31 Z1450 31),(R (R Z2907 u119 119) u128 128),Z4037⟩,⟨Z491,(R u39 Z1765 39),Z3439,Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),Z2076,Z3789,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),Z3950,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z188 u66 66),Z1541,Z2977,(R Z4055 u93 93)⟩,⟨(R Z588 u16 16),(R u39 Z1855 39),Z3596,(R Z588 u16 16)⟩,⟨Z940,Z2223,Z3859,Z940⟩,⟨Z1223,(R (R Z2619 u55 55) u59 59),Z3971,Z1223⟩⟩,⟨⟨Z262,(R (R Z1632 u16 16) u64 64),Z3071,Z4072⟩,⟨Z671,Z1929,Z3680,Z671⟩,⟨(R u82 Z998 82),(R (R Z2323 u111 111) u125 125),Z3899,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z2700,Z3987,(R u82 Z1328 82)⟩⟩,⟨⟨(R Z379 u16 16),(R u34 Z1723 34),(R (R Z3226 u125 125) u128 128),Z4100⟩,⟨(R u80 Z807 80),(R u39 Z2018 39),Z3737,(R u80 Z807 80)⟩,⟨(R u82 Z1103 82),Z2361,Z3923,(R u82 Z1103 82)⟩,⟨Z1410,Z2781,Z4020,Z1410⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1503,Z2920,Z4042⟩,⟨Z519,Z1799,Z3493,Z4140⟩,⟨(R u82 (R u65 Z864 65) 82),Z2097,Z3817,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1201,Z2538,Z3957,Z1201⟩⟩,⟨⟨(R u1 Z201 1),(R u63 (R u31 Z1560 31) 63),Z3013,(R Z4059 u93 93)⟩,⟨(R u80 Z603 80),Z1877,Z3619,(R u80 Z603 80)⟩,⟨Z952,Z2242,Z3864,Z952⟩,⟨Z1234,Z2652,Z3975,Z1234⟩⟩,⟨⟨(R u39 Z307 39),(R u80 Z1649 80),(R u123 Z3101 123),Z4076⟩,⟨(R Z695 u16 16),(R u98 Z1942 98),Z3686,(R Z695 u16 16)⟩,⟨(R u82 Z1009 82),Z2329,Z3903,(R u82 Z1009 82)⟩,⟨Z1341,Z2736,Z3996,Z1341⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1735 98),Z3319,Z4118⟩,⟨(R u80 Z811 80),Z2025,Z3759,(R u80 Z811 80)⟩,⟨(R u82 Z1113 82),Z2374,Z3929,(R u82 Z1113 82)⟩,⟨Z1421,Z2793,Z4025,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1510,(R (R Z2935 u59 59) u61 61),Z4046⟩,⟨Z544,(R u98 Z1836 98),Z3500,Z4150⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3829,(R u82 Z906 82)⟩,⟨Z1211,(R u34 (R u18 Z2561 18) 34),Z3962,Z1211⟩⟩,⟨⟨(R u65 Z231 65),(R u63 (R u31 Z1568 31) 63),(R u127 (R u123 Z3050 123) 127),(R Z4063 u93 93)⟩,⟨Z624,(R Z1901 u103 103),Z3639,Z624⟩,⟨Z966,Z2276,Z3874,Z966⟩,⟨Z1265,Z2656,Z3979,Z1265⟩⟩,⟨⟨Z334,(R u34 (R u1 Z1668 1) 34),(R (R Z3198 u61 61) u64 64),Z4082⟩,⟨(R u80 Z751 80),(R u39 Z1971 39),Z3716,(R u80 Z751 80)⟩,⟨Z1065,Z2333,Z3911,Z1065⟩,⟨(R u123 Z1371 123),Z2753,Z4009,(R u123 Z1371 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1740 98),Z3327,Z4123⟩,⟨(R u80 Z817 80),Z2054,Z3763,(R u80 Z817 80)⟩,⟨Z1129,Z2435,Z3936,Z1129⟩,⟨Z1426,Z2859,Z4029,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1438,Z2897,(R Z4034 u93 93)⟩,⟨Z471,Z1754,Z3385,Z4132⟩,⟨(R u80 Z829 80),Z2065,Z3784,(R u80 Z829 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2461 u16 16) u64 64),Z3944,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z141,Z1538,Z2968,(R Z4051 u93 93)⟩,⟨Z565,Z1850,Z3579,Z4162⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2191 u47 47) u59 59),Z3840,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2594,Z3967,Z1217⟩⟩,⟨⟨(R u65 Z239 65),(R u31 Z1574 31),(R u127 (R u123 Z3061 123) 127),Z4069⟩,⟨Z657,(R u34 Z1916 34),Z3658,Z657⟩,⟨(R u18 Z981 18),Z2309,Z3895,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),Z2691,Z3984,(R u82 Z1319 82)⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1695 65) 98),Z3223,Z4095⟩,⟨(R u80 Z804 80),Z2011,Z3724,(R u80 Z804 80)⟩,⟨(R u18 Z1083 18),Z2345,Z3919,(R u18 Z1083 18)⟩,⟨(R Z1388 u95 95),Z2768,Z4017,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u31 Z1459 31),(R (R Z2909 u119 119) u128 128),Z4039⟩,⟨Z495,Z1782,Z3458,Z4137⟩,⟨(R u18 (R u1 Z840 1) 18),Z2077,Z3791,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2499,Z3951,Z1182⟩⟩,⟨⟨(R Z191 u66 66),(R Z1547 u93 93),Z2978,(R Z4056 u93 93)⟩,⟨(R Z590 u16 16),(R u39 Z1856 39),Z3602,(R Z590 u16 16)⟩,⟨Z948,Z2229,Z3860,Z948⟩,⟨Z1225,(R (R Z2620 u55 55) u59 59),Z3972,Z1225⟩⟩,⟨⟨(R Z298 u66 66),Z1643,(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R Z692 u16 16),(R u98 Z1932 98),Z3682,(R Z692 u16 16)⟩,⟨(R u82 Z999 82),(R (R Z2325 u111 111) u125 125),Z3900,(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),Z3988,(R u82 Z1329 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R Z1729 u2 2) 34),(R (R Z3227 u125 125) u128 128),Z4114⟩,⟨(R u80 Z808 80),(R u39 Z2019 39),Z3745,(R u80 Z808 80)⟩,⟨(R u82 Z1107 82),Z2363,(R Z3924 u93 93),(R u82 Z1107 82)⟩,⟨Z1413,Z2782,Z4021,Z1413⟩⟩⟩,⟨⟨⟨Z88,Z1504,Z2922,Z4043⟩,⟨Z521,Z1824,Z3495,Z4142⟩,⟨(R u82 (R u65 Z866 65) 82),Z2114,Z3823,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R u34 (R u18 Z2551 18) 34),Z3959,Z1202⟩⟩,⟨⟨(R u1 Z207 1),(R u63 (R u31 Z1562 31) 63),Z3015,(R Z4060 u93 93)⟩,⟨(R u80 Z610 80),Z1886,Z3620,(R u80 Z610 80)⟩,⟨Z960,Z2243,Z3866,Z960⟩,⟨Z1235,Z2653,Z3976,Z1235⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1654 u95 95) u128 128),(R u123 Z3106 123),Z4077⟩,⟨(R Z697 u16 16),(R u98 Z1943 98),Z3688,(R Z697 u16 16)⟩,⟨Z1023,Z2330,Z3905,Z1023⟩,⟨(R u31 Z1342 31),(R (R Z2747 u119 119) u125 125),Z3999,(R u31 Z1342 31)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),Z3321,Z4120⟩,⟨(R u80 Z812 80),Z2028,Z3760,(R u80 Z812 80)⟩,⟨(R u82 Z1115 82),Z2375,Z3931,(R u82 Z1115 82)⟩,⟨Z1423,Z2794,Z4026,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1516,(R (R Z2938 u59 59) u61 61),Z4047⟩,⟨Z550,(R u98 Z1837 98),Z3505,Z4154⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3830,(R u82 Z907 82)⟩,⟨Z1212,(R u98 (R u82 Z2577 82) 98),Z3963,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u31 Z1569 31) 63),(R u127 (R u123 Z3051 123) 127),(R Z4064 u93 93)⟩,⟨Z628,(R u34 Z1906 34),Z3641,Z628⟩,⟨Z967,Z2281,Z3875,Z967⟩,⟨(R Z1286 u93 93),Z2657,Z3980,(R Z1286 u93 93)⟩⟩,⟨⟨Z340,(R u34 (R u1 Z1669 1) 34),(R (R Z3199 u61 61) u64 64),Z4085⟩,⟨(R u80 Z752 80),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3718,(R u80 Z752 80)⟩,⟨(R Z1070 u93 93),Z2339,Z3912,(R Z1070 u93 93)⟩,⟨(R u123 Z1376 123),Z2755,Z4010,(R u123 Z1376 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R Z1745 u66 66) 98),Z3328,Z4124⟩,⟨(R u80 Z819 80),(R Z2059 u103 103),Z3764,(R u80 Z819 80)⟩,⟨Z1156,(R (R Z2456 u47 47) u64 64),Z3938,Z1156⟩,⟨Z1427,(R (R Z2880 u55 55) u64 64),Z4030,Z1427⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
