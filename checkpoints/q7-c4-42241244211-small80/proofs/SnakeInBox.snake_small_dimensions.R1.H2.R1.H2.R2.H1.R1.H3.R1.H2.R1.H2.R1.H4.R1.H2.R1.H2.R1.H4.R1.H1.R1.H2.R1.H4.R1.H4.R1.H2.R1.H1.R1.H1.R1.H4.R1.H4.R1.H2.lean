import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2575636 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454307012636) (lf 90119) (lf 90119)) (lf 1482921) (lf 1679555) (lf 1657386792527724592)) (node (node (lf 114910844559501) (lf 113261912113206) (lf 114910844559501) (lf 114910844559501)) (lf 15906349229) (lf 13893189830) (lf 942139)) (node (node (lf 7896026205551489900678) (lf 126458870415456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094107701) (lf 1761367) (lf 3440961)) (node (lf 10738720922) (lf 4094124059) (lf 16309346531) (lf 3342709))) (node (node (node (lf 581639) (lf 15369224222) (lf 581639) (lf 581639)) (lf 100616656707719) (lf 113812943986823) (lf 7718330419)) (node (node (lf 82814444134824463330082835) (lf 15369453626) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 123709085573321) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 136355548954736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 53332287348761) (lf 3359055)) (node (lf 53328528777241) (lf 35738222026797) (lf 128108608643271) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 13825064995) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 13490512009) (lf 16712114419)) (node (node (lf 954862087250813074) (lf 13825065027) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607919) (lf 8855446076609906966672) (lf 3440927)) (node (lf 12550643867) (lf 66524279136309) (lf 119311441666201) (lf 3318163)) (node (lf 123705863954577) (lf 12685058205) (lf 132506789404873) (lf 136349106503696))) (node (node (node (lf 3154255883) (lf 105564793733166) (lf 3154255883) (lf 3154255883)) (lf 12550791339) (lf 6241755211) (lf 1761463)) (node (node (lf 87421443301523) (lf 123159127523406) (lf 87421443301523) (lf 87421443301523)) (lf 32439284424723) (lf 1744981) (lf 3506479)) (node (lf 103914654638229) (lf 101717107875993) (lf 14094516378) (lf 3539303)) (node (lf 8265006124671490523280) (lf 106115490054320) (lf 15839543466) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 1745101) (lf 132507057660081)) (node (node (lf 936836693155217544) (lf 15369420854) (lf 936836693155217544) (lf 936836693155217544)) (lf 1360113478899417126) (lf 44535523155985) (lf 16376496316)) (node (node (lf 84628054252200188107210772) (lf 15435874405) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852171285) (lf 1540278906820018198) (lf 3547567)) (node (lf 18144022470681) (lf 11584825526706189451290) (lf 893029) (lf 3449251))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 118211393151111) (lf 16443662547)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 123709085573265) (lf 3383707)) (node (lf 32437673631771) (lf 1396146674501828646) (lf 53332287332377) (lf 3539279)) (node (lf 35736342700049) (lf 106115557187765) (lf 15504007367) (lf 100065222246416))) (node (node (node (lf 352267) (lf 15033172003) (lf 352267) (lf 352267)) (lf 12416524425) (lf 15638143177) (lf 16712114357)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 63227757764691) (lf 3178789)) (node (lf 10671579275) (lf 66524279136297) (lf 136903762026649) (lf 3490145)) (node (lf 123705863938201) (lf 35738222010417) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 5301985297) (lf 117659421818926) (lf 5301985297) (lf 5301985297)) (lf 4094009387) (lf 7315628109) (lf 1693419988130267224)) (node (node (lf 118208171548823) (lf 131955220676686) (lf 118208171548823) (lf 118208171548823)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3326259)) (node (lf 720662262378037388) (lf 106115288604825) (lf 1843297) (lf 3342701)) (node (lf 417827) (lf 1597507) (lf 1639370194458083372) (lf 86871887822876)))) (node (node (node (node (lf 1597579) (lf 102265185058846) (lf 1597579) (lf 1597579)) (lf 56628540203047) (lf 47834058006599) (lf 132506990543024)) (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 11812593834) (lf 62127843434513) (lf 16376496316)) (node (node (lf 101715631349911) (lf 16241279077) (lf 101715631349911) (lf 101715631349911)) (lf 16443154611) (lf 14430134423) (lf 3293509)) (node (lf 18144022437905) (lf 102816351084699) (lf 1941733) (lf 3162491))) (node (node (node (lf 891803995751907463) (lf 12215148598) (lf 891803995751907463) (lf 891803995751907463)) (lf 8486322021408760414342) (lf 8486466154191170060422) (lf 16309313747)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 132505178579089) (lf 3162391)) (node (lf 87421711769747) (lf 101717107957911) (lf 103971162662587912732344344) (lf 3342675)) (node (lf 88521357631641) (lf 12685107381) (lf 1044962122311188646) (lf 13087408144))) (node (node (node (lf 13624369291) (lf 16107044899) (lf 13624369291) (lf 13624369291)) (lf 32438747504683) (lf 1486229663507824650) (lf 2040039)) (node (node (lf 30238650327059) (lf 15436636262) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607889) (lf 12470512450370236071954) (lf 3211559)) (node (lf 6862900449933387776138) (lf 35737953443865) (lf 136903761928345) (lf 3228003)) (node (lf 106113677861009) (lf 1441187618913452064) (lf 8855486620552901755048) (lf 105563317338136))) (node (node (node (lf 3154370567) (lf 126455514972206) (lf 3154370567) (lf 3154370567)) (lf 7315365933) (lf 14027432077) (lf 16712114409)) (node (node (lf 100615985488019) (lf 14362124374) (lf 100615985488019) (lf 100615985488019)) (lf 133603213631667) (lf 7852433429) (lf 3473719)) (node (lf 1302559) (lf 9150449853405433594008) (lf 1585320401054597152) (lf 3457393)) (node (lf 1466531) (lf 811075) (lf 1941709) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 113260301500446) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 56630151012359) (lf 7852679251)) (node (node (lf 3422740499) (lf 113262180548666) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 101553310987325458780586000) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058197) (lf 53332287348821) (lf 3162443)) (node (lf 53328528793617) (lf 846779546229620890) (lf 1612345848116297766) (lf 3342715))) (node (node (node (lf 92919001325703) (lf 12886237248) (lf 92919001325703) (lf 92919001325703)) (lf 7046897705) (lf 7047159881) (lf 2007157)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 132506252353681) (lf 3522841)) (node (lf 102814874558611) (lf 12282290327) (lf 123709622509769) (lf 3490135)) (node (lf 88521357598865) (lf 12953559221) (lf 66527500754985) (lf 15369109520))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 11745468587) (lf 1695947) (lf 1990871)) (node (node (lf 47830836371463) (lf 16241942642) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827363070096) (lf 16309215443) (lf 3359023)) (node (lf 88521223397525) (lf 101717107974297) (lf 1720522) (lf 3359079)) (node (lf 7084274890716363292816) (lf 106115557171361) (lf 15906660523) (lf 117657945423896))) (node (node (node (lf 9961593097067841011718) (lf 102266795671606) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 12685025453) (lf 114912858300615) (lf 16711884985)) (node (node (lf 118209782210711) (lf 133055269191766) (lf 118209782210711) (lf 118209782210711)) (lf 8929061900174174208146) (lf 16443449557) (lf 3522875)) (node (lf 88521357615255) (lf 1531963) (lf 123709555343520) (lf 3359091)) (node (lf 1384611) (lf 1859779) (lf 1974385) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 1745091) (lf 1657386792259289136)) (node (node (lf 97317584773257) (lf 117659958689846) (lf 97317584773257) (lf 97317584773257)) (lf 15906218125) (lf 1712209) (lf 25368084538)) (node (node (lf 7896026205551422750854) (lf 131956428636256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852204085) (lf 1540279456911474758) (lf 3473729)) (node (lf 10738720918) (lf 3959840811) (lf 8929260084949279064226) (lf 3252619))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 118210990497927) (lf 7718199347)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 132505178595529) (lf 3482023)) (node (node (lf 1269787) (lf 136355683172466) (lf 1269787) (lf 1269787)) (lf 31339772796951) (lf 66526426882121) (lf 3440975)) (node (lf 35736342732817) (lf 35738222026781) (lf 128108608643239) (lf 86871082516496))) (node (node (node (lf 110512261177481) (lf 13825761358) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 14564335817) (lf 16443662549)) (node (node (lf 954862087519248530) (lf 13826023502) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849681) (lf 8855446076609906933904) (lf 3473695)) (node (lf 102815008776339) (lf 35737953558569) (lf 136903762043033) (lf 3375457)) (node (lf 123708011454623) (lf 12684992669) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 2080514055) (lf 11677491246) (lf 2080514055) (lf 2080514055)) (lf 11745452171) (lf 7315497035) (lf 1117025763931635894)) (node (node (lf 100615582834835) (lf 13825253454) (lf 100615582834835) (lf 100615582834835)) (lf 63225878470707) (lf 5973385299) (lf 3522863)) (node (lf 103914654638221) (lf 136901614297257) (lf 53332555767837) (lf 3178857)) (node (lf 1335331) (lf 106115490054304) (lf 15839346858) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 1876173) (lf 132506789224625)) (node (node (lf 936845489248239752) (lf 126456051843126) (lf 936845489248239752) (lf 936845489248239752)) (lf 96768768688294) (lf 53331750412361) (lf 1999036)) (node (node (lf 84628054252200188107210760) (lf 15436914790) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622771) (lf 14564384979) (lf 3178821)) (node (lf 18144022470673) (lf 103916399648939) (lf 958565) (lf 3473785))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 127007486173319) (lf 16443662515)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 132505178595473) (lf 3211535)) (node (lf 32437673615379) (lf 1396146674501828630) (lf 66526963769417) (lf 3244369)) (node (lf 53328528744465) (lf 106115557187757) (lf 15504007335) (lf 102264245534736))) (node (node (node (lf 614411) (lf 15033720928) (lf 614411) (lf 614411)) (lf 15637881001) (lf 14564270217) (lf 16443416757)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 47834460741651) (lf 3227941)) (node (lf 12550660251) (lf 66524279136281) (lf 136904298930377) (lf 3514795)) (node (lf 106113677893777) (lf 35737953509409) (lf 132506789159081) (lf 95667712540696))) (node (node (node (lf 3154370571) (lf 123156980039726) (lf 3154370571) (lf 3154370571)) (lf 7315234859) (lf 14027432139) (lf 1693419988130267192)) (node (node (lf 100615582834823) (lf 133054732320846) (lf 100615582834823) (lf 100615582834823)) (lf 102816619602099) (lf 7852466261) (lf 3359031)) (node (lf 846764701413228692) (lf 136902151184553) (lf 1585320401323098192) (lf 3285391)) (node (lf 811043) (lf 581699) (lf 1974509) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 105563719991326) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 56630687899719) (lf 132506722107568)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (lf 11812593830) (lf 62128917192781) (lf 3162371)) (node (node (lf 101715094446217) (lf 16242221170) (lf 101715094446217) (lf 101715094446217)) (lf 12685090997) (lf 14430036119) (lf 3342661)) (node (lf 35736342749209) (lf 103366643826858) (lf 2007269) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 1646665) (lf 16309313715)) (node (node (lf 14161436819) (lf 123158187999296) (lf 14161436819) (lf 14161436819)) (lf 106114751783085) (lf 132506252353737) (lf 3293463)) (node (lf 87421711769739) (lf 12416639155) (lf 123709622509781) (lf 3359063)) (node (lf 88521357631633) (lf 12685107373) (lf 1908841) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (lf 32438747488267) (lf 13893214411) (lf 2040023)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 7084346957107568115856) (lf 14430150867) (lf 3326247)) (node (lf 1286173) (lf 66524816023593) (lf 9150593986187843240136) (lf 3260771)) (node (lf 123705863905425) (lf 1441187618913386528) (lf 9150634525732254580904) (lf 10201096216))) (node (node (node (lf 5301854215) (lf 131953073193006) (lf 5301854215) (lf 5301854215)) (lf 11879686315) (lf 15906480269) (lf 16712114393)) (node (node (lf 118208171532435) (lf 15369683030) (lf 118208171532435) (lf 118208171532435)) (lf 133603213598867) (lf 14564368595) (lf 3506487)) (node (lf 2214846487) (lf 9150418326558640242840) (lf 15101264080) (lf 3482023)) (node (lf 1859747) (lf 1630403) (lf 1941677) (lf 105563585773596)))) (node (node (node (node (lf 73735) (lf 117658348077086) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 7852679219)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 26941189365777) (lf 123709085573325) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 133056342933606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443220149) (lf 66526426882133) (lf 3244363)) (node (lf 53330676293663) (lf 102816283967642) (lf 1612345848116068390) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 14027399367) (lf 66528306159701)) (node (node (lf 99516339658901) (lf 131954281152576) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 8855446076609906966728) (lf 3244315)) (node (lf 10537361555) (lf 828762948696850582) (lf 136904298930391) (lf 3539287)) (node (lf 106113677910169) (lf 106115557073053) (lf 66528037642281) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 16644333688) (lf 918828891648401546) (lf 918828891648401546)) (lf 102815948431499) (lf 13893197963) (lf 1990839)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 14430134419) (lf 3408175)) (node (lf 103914654638235) (lf 106115288719529) (lf 1720474) (lf 3424615)) (node (lf 8264866511433774596240) (lf 106115557105825) (lf 15906463915) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 114363102478534) (lf 136905641238745)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 14564368533) (lf 3350935)) (node (lf 87971601793174) (lf 33539064487963) (lf 123709555343520) (lf 3178869)) (node (lf 1417379) (lf 696397) (lf 62129454063665) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 1679561) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 123157516910646) (lf 114910844690577) (lf 114910844690577)) (lf 1433647) (lf 53331750412365) (lf 16443613373)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 1540279456911474710) (lf 3506497)) (node (lf 10671571094) (lf 3959840795) (lf 827491) (lf 3375481))) (node (node (node (lf 10134560903) (lf 131951999451166) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 127007083520135) (lf 13651113095330339110962)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 114912858284177) (lf 3514795)) (node (lf 17044376608787) (lf 31339772698647) (lf 66526426882073) (lf 3457359)) (node (lf 53328528777233) (lf 35738221977629) (lf 15638257831) (lf 10939924496))) (node (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 11879653513) (lf 15638077641) (lf 16443662517)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 8855446076609772716176) (lf 3490079)) (node (lf 10671579283) (lf 35737953558553) (lf 136904298930389) (lf 3440993)) (node (lf 88521223381137) (lf 7084401006900703232156) (lf 136904835915977) (lf 86871619387416))) (node (node (node (lf 3154370577) (lf 13087653934) (lf 3154370577) (lf 3154370577)) (lf 12550758539) (lf 6241787981) (lf 2039929)) (node (node (lf 87421443301511) (lf 15369617486) (lf 87421443301511) (lf 87421443301511)) (lf 63225610002451) (lf 6241820755) (lf 3162419)) (node (lf 103914386137229) (lf 106115288703129) (lf 53332555702301) (lf 3342697)) (node (lf 319523) (lf 106115489988768) (lf 15168258218) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 95668115193886) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 1026937276964864194) (lf 132506990739664)) (node (node (lf 936845490254913672) (lf 131953610063926) (lf 936845490254913672) (lf 936845490254913672)) (lf 96768768688294) (lf 62128917192783) (lf 1933500)) (node (node (lf 84122774184073) (lf 16107044965) (lf 84122774184073) (lf 84122774184073)) (lf 12685058227) (lf 14564384967) (lf 3195205)) (node (lf 35736342749213) (lf 103916399648923) (lf 1876195) (lf 3506553))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 7896134315035445444742) (lf 134706483716307)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 132506252353741) (lf 3457297)) (node (lf 32437673615371) (lf 1396146674501730326) (lf 53332287234073) (lf 3195219)) (node (lf 53330676293657) (lf 106115557187741) (lf 127008828350631) (lf 105562780467216))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 15638012041) (lf 9150688575524852891828)) (node (node (lf 47830433718279) (lf 1876163) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607913) (lf 63227757748243) (lf 3309861)) (node (lf 12550627475) (lf 35737953542169) (lf 123709622395033) (lf 3539297)) (node (lf 123705863938193) (lf 11806208974138999439392) (lf 136904835670185) (lf 100065759117336))) (node (node (node (lf 5301854219) (lf 11677769774) (lf 5301854219) (lf 5301854219)) (lf 4094042157) (lf 15906480331) (lf 1693419988130136120)) (node (node (lf 118207768879239) (lf 136353267253326) (lf 118207768879239) (lf 118207768879239)) (lf 133603213615283) (lf 7852499029) (lf 3408183)) (node (lf 846763051944411276) (lf 136902151184537) (lf 1585320401323098144) (lf 3375473)) (node (lf 1368227) (lf 614467) (lf 16175177933) (lf 95667980976156)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 56630687948871) (lf 1990771)) (node (node (lf 5570207763) (lf 12482797626) (lf 5570207763) (lf 5570207763)) (lf 11745444006) (lf 62128917192777) (lf 3187075)) (node (node (lf 119309428007061) (lf 16643981413) (lf 119309428007061) (lf 119309428007061)) (lf 12416622741) (lf 972895731106496662) (lf 3162439)) (node (lf 53328528793625) (lf 103366643826842) (lf 1892455) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 12483584058) (lf 92918464454791) (lf 92918464454791)) (lf 2751782921) (lf 5436416071) (lf 16309182643)) (node (node (lf 46731190542357) (lf 12885729344) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526737) (lf 123709085524113) (lf 3424537)) (node (lf 102815008792731) (lf 100617327796375) (lf 136903762043093) (lf 3424599)) (node (lf 106113677910173) (lf 12685107357) (lf 66528037642343) (lf 117657408552976))) (node (node (node (lf 15944059559947) (lf 16241279011) (lf 15944059559947) (lf 15944059559947)) (lf 10994520700901422022666) (lf 13893214411) (lf 2039991)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320616) (lf 16309199059) (lf 3162411)) (node (lf 33537051025429) (lf 66524816023577) (lf 9150562459341049888920) (lf 3309923)) (node (lf 123708011454617) (lf 1441187618644951072) (lf 9150666052578913616040) (lf 13087473688))) (node (node (node (lf 5301985287) (lf 133052584837166) (lf 5301985287) (lf 5301985287)) (lf 12684992683) (lf 1695823) (lf 16712114361)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 6863008549520194945170) (lf 16443416787) (lf 3522871)) (node (lf 2080595991) (lf 9150449853405433495704) (lf 15101264032) (lf 3506545)) (node (lf 434221) (lf 1663171) (lf 16175177933) (lf 10469531676)))) (node (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 98531217821732469624815622) (lf 64329148424243)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (lf 62125695688749) (lf 132505178595533) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154581) (lf 53332287348809) (lf 3293515)) (node (lf 18143888220177) (lf 1548349) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 12416524455) (lf 14564270279) (lf 66528306159669)) (node (node (lf 117108525703317) (lf 133053792796736) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 8265082710607389065360) (lf 3391773)) (node (lf 102814874558603) (lf 1515577) (lf 123709622509721) (lf 3211609)) (node (lf 123705863954585) (lf 12953559213) (lf 108807456308923179341512744) (lf 131951059927056))) (node (node (node (lf 918828892453707914) (lf 100067235512366) (lf 918828892453707914) (lf 918828892453707914)) (lf 12550774955) (lf 13893197963) (lf 1892567)) (node (node (lf 47832446984199) (lf 16644595832) (lf 47832446984199) (lf 47832446984199)) (lf 32439284441139) (lf 16309182611) (lf 3440943)) (node (lf 103914386186389) (lf 106115288719513) (lf 1654938) (lf 3457383)) (node (lf 8265006124671624773784) (lf 106115288670369) (lf 15235375275) (lf 10201374744))) (node (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 13960339658) (lf 136905641107641)) (node (node (lf 7896026205551489900690) (lf 15033213024) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4094074931) (lf 16443416725) (lf 3375425)) (node (lf 87971601793174) (lf 4094124083) (lf 1859683) (lf 3277173)) (node (lf 1482915) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 1745097) (lf 132507057856689)) (node (node (lf 792721505079361672) (lf 12214640694) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719399) (lf 62127843434573) (lf 1999084)) (node (node (lf 48929945329673) (lf 136354475212896) (lf 48929945329673) (lf 48929945329673)) (lf 7852236853) (lf 1540279456911376406) (lf 3522881)) (node (lf 1318945) (lf 3959775259) (lf 860261) (lf 3424633))) (node (node (node (lf 11208302727) (lf 133051511095326) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 127008023109831) (lf 16443662563)) (node (node (lf 14161191059) (lf 133053390143546) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 132506252353743) (lf 3547567)) (node (lf 17044376608779) (lf 30239992635415) (lf 66526963769429) (lf 3490127)) (node (lf 53330676293661) (lf 35738221912093) (lf 128108608413863) (lf 95667175669776))) (node (node (node (lf 221195) (lf 14362632278) (lf 221195) (lf 221195)) (lf 15637815465) (lf 14027399305) (lf 16712114389)) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 1728595) (lf 3522847)) (node (lf 102815008776331) (lf 66524816023607) (lf 123709622493337) (lf 3473761)) (node (lf 106113677893785) (lf 1581121) (lf 136905372803273) (lf 10200834072))) (node (node (node (lf 5301854225) (lf 113261375242286) (lf 5301854225) (lf 5301854225)) (lf 6862972516324592599178) (lf 7315529805) (lf 66528306077753)) (node (node (lf 100615985504407) (lf 126457662455886) (lf 100615985504407) (lf 100615985504407)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3309875)) (node (lf 6936696433977169445004) (lf 136902151184565) (lf 1567303803253391388) (lf 3244397)) (node (lf 352291) (lf 106115221553312) (lf 1941613) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 100066161770526) (lf 1335435) (lf 1335435)) (lf 56628540153895) (lf 1630279) (lf 132506990739632)) (node (node (lf 1204243) (lf 133053121708086) (lf 1204243) (lf 1204243)) (lf 96768768688294) (lf 53331750412305) (lf 16376496316)) (node (node (lf 101715094462613) (lf 16108003440) (lf 101715094462613) (lf 101715094462613)) (lf 12148170901) (lf 14430134471) (lf 3227973)) (node (lf 53328528793629) (lf 103916399583387) (lf 1908965) (lf 3539321))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 134706483585203)) (node (node (lf 12013756563) (lf 113262583201856) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 123709085556881) (lf 3391763)) (node (lf 10404224881745549475850) (lf 1396146124410372118) (lf 66526963769369) (lf 3293523)) (node (lf 53330676293649) (lf 12953559227) (lf 15503777959) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 1663051) (lf 2040051)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 12470512451469814947906) (lf 3326245)) (node (lf 12550627467) (lf 66524816023605) (lf 136904298930329) (lf 3162467)) (node (lf 123708011454621) (lf 1441187618913452080) (lf 9150666052579048063176) (lf 102264782405656))) (node (node (node (lf 5301985291) (lf 15369355310) (lf 5301985291) (lf 5301985291)) (lf 7315267629) (lf 15906513101) (lf 1693419987324829752)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 102816619585683) (lf 6241820693) (lf 3424567)) (node (lf 846764701413179532) (lf 136901614182553) (lf 1585320401323032608) (lf 3441009)) (node (lf 1400995) (lf 680003) (lf 16175177901) (lf 100066027552796)))) (node (node (node (node (lf 873787397950750854) (lf 13087522846) (lf 873787397950750854) (lf 873787397950750854)) (lf 88858040197222780681601030) (lf 47834057990151) (lf 7852679267)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 62128917192721) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 16644874360) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443187381) (lf 1777753) (lf 3293511)) (node (lf 35736342749201) (lf 103366643761306) (lf 1612345848116297798) (lf 3244411))) (node (node (node (lf 110510650499207) (lf 12885426211) (lf 110510650499207) (lf 110510650499207)) (lf 7046832169) (lf 5973352521) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 15369502784) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 132505178546321) (lf 3490073)) (node (lf 10671595675) (lf 12282388631) (lf 119311441764505) (lf 3473751)) (node (lf 123705863954589) (lf 106115557138589) (lf 62129454243881) (lf 123154966773776))) (node (node (node (lf 24740957921293) (lf 16241680498) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 1679563) (lf 1990887)) (node (node (lf 30238650327047) (lf 16241279043) (lf 30238650327047) (lf 30238650327047)) (lf 8855234388183685070992) (lf 14295916691) (lf 3309867)) (node (lf 85835946946058649289785356) (lf 106115288719541) (lf 14161633435) (lf 3342691)) (node (lf 123708011454609) (lf 106115557171377) (lf 15906660555) (lf 113259898847256))) (node (node (node (lf 5301985311) (lf 136351119769646) (lf 5301985311) (lf 5301985311)) (lf 15906218155) (lf 1504246261309063238) (lf 16712016057)) (node (node (lf 118208171532423) (lf 131955757547606) (lf 118208171532423) (lf 118208171532423)) (lf 8929043885775664726162) (lf 14295916693) (lf 3391803)) (node (lf 1288047087694594070) (lf 9150449853405299277976) (lf 15101198496) (lf 3539313)) (node (lf 10773348927599370633250) (lf 1728707) (lf 16175177901) (lf 13087506460)))) (node (node (node (node (lf 188423) (lf 10604027934) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 118211393167559) (lf 7718330451)) (node (node (lf 5570453523) (lf 12483076154) (lf 5570453523) (lf 5570453523)) (lf 35737416622121) (lf 114912858316945) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 133057014022256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9002857885867424759956) (lf 66526963769431) (lf 3342667)) (node (lf 35736342732825) (lf 35738222026805) (lf 15638257891) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 1597603) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 15638012103) (lf 13724904574675183108148)) (node (node (lf 954848893111279762) (lf 136352327729216) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783057) (lf 8855378520966094717072) (lf 3359007)) (node (lf 10537361547) (lf 35737953558581) (lf 136903762043081) (lf 3244381)) (node (lf 106113677910161) (lf 12953559197) (lf 108807751456828358694338600) (lf 133050571571216))) (node (node (node (lf 2080514059) (lf 102266258800686) (lf 2080514059) (lf 2080514059)) (lf 102816082649227) (lf 1663115) (lf 1892535)) (node (node (lf 84023517438318590189256710) (lf 117661569302606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 63225610018867) (lf 8929188018558074372242) (lf 3457327)) (node (lf 103914386186381) (lf 136902151184567) (lf 14094516378) (lf 3506535)) (node (lf 8265006124671624773776) (lf 869298094524989600) (lf 15839543498) (lf 15369175064))) (node (node (node (lf 97316510998665) (lf 13087719478) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 13960339654) (lf 1121530463204868280)) (node (node (lf 7896026202252887867526) (lf 15369764960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7852171315) (lf 1098997070630109332) (lf 3408193)) (node (lf 87971601793174) (lf 4094124075) (lf 13060808269526108487714) (lf 3309941)) (node (lf 1417385) (lf 1646787) (lf 1657386792527921200) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24963db82a710d5 0x2182493c5890bd1 0x1eb2494c2a70562 0x24a649487a7054a) (w 0x1032495c48d08ed 0x120c23e492d8886 0x120421d847c925f 0x24ce03287ba9263)) (q (w 0x1afa49ac79d0eb1 0x24de37e86bf8f3a 0x1e2436e493982ee 0x24042da89069277) (w 0x24fe29787e0927b 0x1e7437e49418b6a 0x240c29787e29287 0x127c23e49459242))) (q (q (w 0x25263538706928f 0x1e24360494b87aa 0x24fc480494d8eb6 0x1e243c3493f923a) (w 0x19ac4a8c701129f 0x1dba4aac3d512a7 0x1e3a4abc7870f12 0x2566363866d0d4e)) (q (w 0x1b622a0c5410819 0x1e243a2495b8f3a 0x257e2b8895d8f0e 0x66c2b849618cda) (w 0x25962da866892c7 0x1e124b3c6bf0e85 0x1e1c33649698f3a 0x1e743a1496b8d42)))) (q (q (q (w 0x25be49a878492db 0x25c648c84970f75 0x25ce41284970f45 0x1b624bac6a30eb9) (w 0x25a437546d99286 0x25de22c85589287 0x25e61fa83f90bbd 0x12024bdc40f0901)) (q (w 0x11ac496497d8852 0x25fe3ce876c925b 0x260624f84a50819 0x1d9a363c6a70d8d) (w 0x17a436589838f06 0x260c387498583ee 0xa522f4c3fd0bd2 0x844144498384c2))) (q (q (w 0x262631685de930f 0x120c23f498b8ab2 0x263e4ad876c931b 0x200a4c8c2a507a9) (w 0x2a40c049938746 0x3940c149958306 0x125c0d58570932f 0x66c0cb87b69333)) (q (w 0x7c417980169337 0x2676254847e85e7 0x1b924cfc1c10305 0x7dc17386c90f26) (w 0x1b9607c818485cf 0x174a4d0c3470651 0x1d622d3c43f0b4e 0x268e2fe875992fe))))) (q (q (q (q (w 0x269633789570bfd 0x9644d3c2b70521 0x26ae18582f49353 0x26b613a82770d11) (w 0x18324d7c1c30305 0x13cc49649b18bd6 0x15742ad85750aee 0x26d63c1870e9367)) (q (w 0x82a4dbc5eb0bbd 0xed444949b986ca 0x3a40c149bb877e 0x231c4238016937b) (w 0x27061b08116937f 0x1c144e1c74b0e91 0x1c963b98724938b 0x15e24e3c2cd07cd))) (q (q (w 0x1d2c39349c98966 0x272e35086ee8e4f 0x5a4e6c9670add 0x1bda4e7c13b027e) (w 0x20d44e746f78f36 0x5a4e7c141112e 0x5a41cc8ad1072 0x5a4e8c84b1196)) (q (w 0x11ea41ac897106a 0x126c2bb49d3884e 0x15d42a68547081a 0x1a3413e83e493ab) (w 0xda44dc49d7877a 0x14de29b85409373 0x1b7a2a0c9d511bd 0x6ec0c046df8d46)))) (q (q (q (w 0x276e24d840c93b3 0x15624eec8b7115e 0x1baa4efc3f507ee 0x250c19649e18f3a) (w 0x27964a8866c93c7 0xcb44f3c9e10df9 0x1cf43ca870c93d3 0x1bca298c53107fa)) (q (w 0x1b14196870d8d4a 0x16442c986868e7b 0x15dc2ac892d13d7 0x27be3c4873493db) (w 0x27ce28389f18d82 0x1e144fac79d0e65 0x27e64e586c093ef 0x1034326846f0d0d))) (q (q (w 0x27f6054810293f7 0x1c1c28486a70e75 0x21fc41880168e0f 0xd7407381169063) (w 0x1b8e35386e293ff 0xf92500c9ef0e45 0x28161de8a038566 0x22c4441834711f5)) (q (w 0x220c28f8890940f 0x27d43a14a09910a 0x1a9635286c49417 0x22144598347120d) (w 0x28360a381808d8b 0x82a507c2b30415 0xff2423c8f3108e 0x7c41c94a118e16)))))) (q (q (q (q (q (w 0x164c3444a1383de 0x284c4dc8a158b22 0x284e1de83e49373 0x1a7e0fb869f0d9d) (w 0x156a367c45b0ab9 0x3840bf4a17815a 0x283a50dc1431433 0x9cc1c94a0f8572)) (q (w 0x27fa50ec3ab07c2 0xebc1ca4a1f8376 0x288e4e283d29443 0xa32512c14b0309) (w 0x51c0c24a2784c2 0x28ae13085e29453 0x1782516c0f90305 0x89c1494a2f8b02))) (q (q (w 0x28ce3ce87209463 0x1d6c2cd4a358e86 0x28e639286c2946f 0x284a350c6a1146d) (w 0x23fc435820b141e 0x25d439b484b9096 0x1bbe49d86ee941f 0xef449dc2c707c9)) (q (w 0x10c61f984309427 0xc64052815d0185 0x27fc2ba817f09f6 0xd740ea83e301ce) (w 0x28de113829493ff 0x28ee45183a31001 0x28f640283a3114d 0x5a51fc5b50b35)))) (q (q (q (w 0x5a520c82d10ca 0x8ba421c8c31086 0x11142e9422f83da 0xa4a521c6110c1e) (w 0x2002522c21b0572 0x291e45188230252 0x29261d482eb0725 0x178a525c6a30ee1)) (q (w 0x147c43b4a4d80a2 0xa042f14a4f90d2 0x10242624a5184ea 0x90c1f24a53880e) (w 0xc5c33a837106e6 0xdd4100837094ab 0x7fc102837286e3 0x295e15183d486eb))) (q (q (w 0x1de252cc2970525 0x6c40bf47798f3a 0x2976074818494b7 0x103252fc23d0459) (w 0xb6c1c94a6189a6 0x5fa532c24f14c7 0x196448d4a678262 0x195c47c4a698cba)) (q (w 0xe52534ca6911ea 0x602535c30b0626 0x1e4c3494a6d8296 0x7dc00186c914df) (w 0x29ce2d9866a94e3 0x19b253ac63b0cd9 0x13ec0614a778a5e 0x193c32988f894f3))))) (q (q (q (q (w 0x248c32c88fa94f7 0x196c47c4a7d94f6 0x19644474a7f9106 0xa53fca7f0cc2) (w 0x10c2349c6950d26 0x6d40c046958876 0x1bac1954a81826e 0xb423f46a98d52)) (q (w 0x285e50b81849507 0x5144e84a85828a 0xcb44a1866e950f 0x120434a847c9287) (w 0x7b40f782948d2b 0xd141a387e69513 0x8b60f6822c9517 0x2a3642e834710c1))) (q (q (w 0x1032547c14b0ab5 0x1a9c37c4a918946 0x1be61a5866c8d4f 0x2a4e46f865311d9) (w 0x29da54ac4590bbd 0x3cc0c24a778696 0x2a6622c897c952f 0x61254dc0c50309)) (q (w 0x8442ce4a9d81e2 0x2a862d48480953f 0x2a8e0f9858d0b05 0x1792552c6a30de1) (w 0x1782553c04f00a2 0x1f6a554c24f0bce 0xc84362834b0376 0x11642404aab920e)))) (q (q (q (w 0x184422284bc955b 0x16d43374aaf8c1e 0x2ace2f585e09563 0x1c0a4bfc97f0e41) (w 0x18e434346a38d46 0x2ade0178292956b 0x1dc255cc2610521 0xe7434546a38d46)) (q (w 0x17ac34347718c72 0x2af605681849577 0x220a55fc3471025 0x602560c6550ca6) (w 0x193c2c14ac3809e 0x197c2c14ac58ca2 0x107c2624ac78cb6 0x158220fc48108fa))) (q (q (w 0x1932564c14d09b6 0x279c1954acb89f2 0x1a2a567c3d1159b 0x179c55a4ad18622) (w 0x2b4e03287b6956b 0x1a1a56ac14d0ab5 0xa4256bc68d0636 0xa4256cc27704fa)) (q (w 0x1a3456dc27504f2 0x8ec1484ad995b2 0x8ec015823095bb 0x156256fc291052a) (w 0x2a943ae450f8a1e 0x61428885608ebb 0x2b8631c8688954b 0x6ec3ec4ae38bce))))))) (q (q (q (q (q (q (w 0x2b961908a070696 0x1a1a573c4d50ab1 0xc3417a4ae98c52 0x2bae32d868b0c6e) (w 0x21a576c4f509bd 0x128c23f4aef8596 0x2bce10f85b095e3 0xe7457ac5e70d19)) (q (w 0x17062e0860c95ef 0xca257cc14b0735 0xfdc2b04afb8422 0x18e43364afd87ea) (w 0x1c663c9871895ff 0x15ca580c1c302fd 0x11642b04b03894e 0x2c1e1d7868a960b))) (q (q (w 0xebc584c6470d15 0x2c3614b86009617 0xa9443982a30f79 0x27d43b64b0f850a) (w 0x2c4e1a588be9623 0x1eb258ac5570309 0x13642b04b1780d2 0x1d6e3c4875a9633)) (q (w 0x2772213c4270901 0x277645788ad0942 0x1c824f1c9e30cd5 0x25a6336872192d2) (w 0xb6258dc1450309 0x1a44574b1d840a 0x184412385d2963f 0x13e42064b218c1a)))) (q (q (q (w 0x13e4225840c9647 0x14cc29c840c964b 0x2ca613c83c4964f 0x1032377c6ef0511) (w 0x1e1457f454b8a96 0x2cb6292866c9657 0x1db2597c2db0735 0x14423e4b3193c2)) (q (w 0x166c3ae832c9667 0x2cde31c866a966b 0x11fa59cc2630529 0x12844ed4b3b887a) (w 0x2cf6253847a93b7 0x1f263ea87c9002d 0xf9259fc9cb0655 0xb5c5a0c3e70626))) (q (q (w 0x1c2a5a1c201040a 0x1c2e1fe800314de 0x29be16e82e114e1 0xdca0fcc1f9002d) (w 0x2d161f283e30486 0x6025a3c4b30819 0x15542ba4b498292 0x26ba5a5c4050812)) (q (w 0xf8a5a6c1810152 0x15d25a7c3e704f2 0x1a1a5a8c5770886 0x1bbc1974b5389f2) (w 0x21741a287ca96ab 0x2d660e0818096af 0x10e10180430819 0x15c2511ca230ad9))))) (q (q (q (q (w 0x1d2c3ba4b5b892e 0x2d7e22b855c96bb 0x11ea5b0c1bd1435 0x14842b64b6388b2) (w 0x2d9e4f383d496cb 0x21745b4c0650f51 0x5dc4f8850496d7 0x2bc1c6815096db)) (q (w 0x2dbe0658176871b 0x15da2d6c5ad1545 0x160a5b8c1d7095e 0x1a1a2c1c6590cba) (w 0x18bc3264b738502 0x27941e84b758622 0x15d40e684be96ef 0x2de620484070ae6))) (q (q (w 0x183a5bdc14b0729 0x282c2b84b7d859a 0xf8a5c0c50716ff 0x26d43954b83838e) (w 0x103224cc49907fa 0x184a395c54d0a8e 0xf5433782970b66 0x15142a549b586aa)) (q (w 0x2d1e2568b468a97 0x2e16188831b0725 0x5da5c3c9670ae1 0x257c3374b898252) (w 0x29824afc5b50a5e 0x62c3e14a6187ea 0x2b7414a4b8b8f3e 0x2e362f885de95bb)))) (q (q (q (w 0x1d225c7c1b90305 0x4d40c0474996ba 0x2e4609b818096bb 0x117c2f24b938366) (w 0x2e5e0dc817a972b 0x28d62b88a3508ed 0x1e9a386c70d0e71 0x27e41954b9980ce)) (q (w 0x5da5cdc17713f3 0x12342fe4b87970e 0x27ce4f98176973b 0x122c2b84b9f81b6) (w 0x2e8e16583e69743 0x1fb25d2c23b045d 0xefc1f14ba7831e 0x2eae1da87ec9753))) (q (q (w 0xff25d6c3ad1705 0x2e9c0bb47138e26 0x2e0a5d3c1230282 0xd544304baf877e) (w 0x2ece24185729763 0x16d42cb896f0cdd 0x1baa5dac87110e6 0x7544ea46eb92da)) (q (w 0x2ede253847c92db 0x2e024d1c9a30b2d 0x268a5dcc0cf035a 0x1ce25ddc5b5091a) (w 0x74c2bc47398e96 0x2efe033880c977b 0x74c0de8bc18f4e 0x2f1643385751787)))))) (q (q (q (q (q (w 0x25945e3c9570bf9 0x2f2643888730b6a 0x20345e5c1870301 0x1bd638486f4979b) (w 0x18da5e7cbc50f95 0x5c321855b015e 0x20b42ac85d708be 0x12345e44bd190ca)) (q (w 0x92c1f34bc990e6 0x2f560ea83e297a7 0x1234495897f0bf9 0x120c0c3857697af) (w 0x1db436085fd02ee 0x1ccc39a879d0f12 0x145c2928bce8e67 0x36c39985068e6b))) (q (q (w 0x20340a58aea8e67 0x156c09187350e66 0x21cc2da8bd710d6 0x196c42e85e7105a) (w 0x219c20a864f10ee 0xf82399c65910d2 0x17ac399479d859a 0x2b9c22785d708b2)) (q (w 0x21c45e880070c86 0x123430047338cae 0x2b9e0de880c905b 0x1ccc206846d0ab1) (w 0x140a399c86f10ca 0x36c0bb4aeb9622 0x2f3e26a840c9623 0x2b9e0338ae70f95)))) (q (q (q (w 0x18fc38887410efd 0x16d42cb4bd187fa 0x1c3e38783fc97b3 0x1f2a5edc45d08f9) (w 0x2174546834b03aa 0x21bc2f88bce951b 0x1a1a399c73310ca 0x115423e4bdd8c82)) (q (w 0x2f8620689db17bf 0x1f2a5f1c4570ab1 0xff25f2c5070196 0x9bc2f443fd8e22) (w 0x2f9e4ae86688e23 0x2e025f4c3d310c1 0xcaa5f5c0cb032a 0x1c844b24bed81b6))) (q (q (w 0x39c0c147219256 0x21c45ec887297df 0x19bc4a883d097e3 0x2fd6321868697e7) (w 0x180a5ccc4b91731 0x1ccc3434bf78906 0x2fee20a847697f3 0x1e24391897710ce)) (q (w 0x120c546866b0f0e 0x18e427c85730aea 0x2ff643888730b6a 0x15dc2b98bc30aa9) (w 0x10345f0846b10ce 0x196c432886f17fa 0x113c327887710d2 0x19645fc86270bbe))))) (q (q (q (q (w 0x25a423b4bc38e66 0x15d420a8a8d0e6a 0x2d1c25384f910ce 0x21bc5e18b210906) (w 0x21a432d887110ca 0x113c31c864f10ee 0x19645fc86270bbe 0x105449547358e66)) (q (w 0x25a422c886692d3 0x25943c387890e46 0x10323c3c44f0c72 0x21cc590846b0c86) (w 0x1cd44358a4f0f0e 0x21bc5fc86270bbe 0x21a4438873310ca 0x195c32c864f10ee))) (q (q (w 0x1e1e4fb85028e6b 0xf525e1c35516ed 0xfe45514be1868a 0x16b61f985ac9547) (w 0x8aa17cc1f105f1 0x164c326422b83da 0x10b61f9842c8c9b 0x99a17bc1f105ed)) (q (w 0xfdc26f426783de 0x8c60f6823089bf 0x10ba2d3c58f0b4d 0x7c417a442f87e6) (w 0x24b61fa892c85eb 0x17422e7c58f0b9d 0x163c2ea45d18b1e 0x174e2c785d28bab)))) (q (q (q (w 0x297a4d5c1f11355 0x164c5924a5f83da 0x2bb61fb8aec964b 0x2b12565c5931595) (w 0x7cc5634ac583e6 0x2dd62c98b74958f 0x16f22c1c1f30b05 0x162c31f45bd8b0e)) (q (w 0x10761f5841c8c7f 0x952228c3ed08a1 0x161c2df425583ce 0xba60f482e88b7f) (w 0x134210bc1e5042d 0xfbc26744d187de 0x8660f28218899f 0x15fa20dc3eb0835))) (q (q (w 0xebc4dc457f83d6 0x2b9657288fa9373 0xb9a544ca8915bd 0x14845dc42e783d2) (w 0x27ee4f589fa95bf 0xa34dc69b0005 0x1a5c001469d8d3a 0xe34c80028d2f)) (q (w 0x7da050c6af0141 0x1b2c0fb46998d92 0x7de36681f68d5f 0x1a0a364c7970d05) (w 0x1e4434146cb8f32 0x1af63cd86bc8d07 0x1ad2050c79b0141 0x1dcc35646b58f12)))))))) (q (q (q (q (q (q (q (w 0x1ade3a586b68d5b 0x1d3a35cc7090d71 0x1e4c38a46cd8f26 0x1ac63c986b08e13) (w 0x1a0a36ac7930da9 0x1e5439646838f26 0x1a5e3ca86968e2b 0xa396c7830ea1)) (q (w 0x1e0c35740038f06 0x1c3e3c1870e8d5f 0x1aca3a5c76b0ea5 0x1d0438b46b38e82) (w 0x1c763a0871c8e2f 0x1a6a397c7410e5d 0x1d041fe469b8e82 0x1b4e37d86d287fb))) (q (q (w 0x1a72374c6fb0dd1 0x7b400b469d8df6 0x7f60fe801683db 0x5a0f9c1f3002d) (w 0x7bc00b41e383c6 0x7c60f8801683df 0x5a0fdc1fb002d 0x202c00b46fb907a)) (q (w 0x1d3e42780168e83 0x5a3a8c857002d 0x1fac00b475390a6 0x1dce42d80168ed7) (w 0x82a00bc7a5002d 0x3c10540098012 0x4e009820a801f 0x15fa105c83f0415)))) (q (q (q (w 0x169a2bfc58507e2 0xfe456245a78482 0x1e261fc8ac68f07 0x160a3c8c4f516e9) (w 0xfe40f9458387f2 0x78e41d81e283e7 0x82a37dc3e90df5 0x205c3a0420b919a)) (q (w 0x1d3e468874e8e83 0x1d4a3a8c8d90ea1 0x1fdc3b5475391aa 0x1dce46e87728ed7) (w 0x293200bc7b1002d 0x21945e74793809e 0xff23cac73510de 0x25923cbc5230a36))) (q (q (w 0x115c2ef47878f0e 0x1ccc3ca86310f33 0x179c34347338e6a 0x26aa3cdc5fd0e6b) (w 0xf2433543318662 0x3c00481f08f4b 0x202e1d183d08fd7 0xf4c41dc6a30c01)) (q (w 0x20fe0eb8bc0907b 0x1412427c69b0dcd 0x2c82429c66d13ee 0x4d41ca48578bea) (w 0x12a4494860090b7 0x4cc0c048cd8906 0x2b161dd83e4949b 0x26ba563c35517e5))))) (q (q (q (q (w 0x1a743ab4b7581ce 0x2f060e685769773 0x3dc0c14bcf895e 0x2ff64a8866e97f3) (w 0xa5c2d98bff87aa 0x1cc2600c6110c1a 0x245204c038d3a 0x1a32602c00f0026)) (q (w 0xe745bb4c07875e 0x2032604c68d0c72 0x67c0c987ed026e 0x3036263855a9817) (w 0x30462828c0f8246 0x32c5b64c1396de 0x305e0628508982b 0x3012429c0cf10a5))) (q (q (w 0x3066437836706d6 0x11da60dc93707a1 0x2c324bfc5fd12fe 0x179c2ef4b0d8bce) (w 0x307e27a868a983b 0x17f2610c0cf0a09 0x292c3cd4c238bce 0x16d420a85030e6e)) (q (w 0x309606281828f37 0x20fa429c34b10a5 0x1dc4336483f8386 0x30a63c28c2787a2) (w 0x30ae39d89f51292 0x2172616c1c3177d 0x3d40c14c2f8192 0x1c0c52588cc9863)))) (q (q (q (w 0x1a1c1ce85e707a6 0x12fc4bb84f50d16 0x7540e988611252 0x21bc20685250f96) (w 0x23360c3887310ca 0x253c195861b0cd5 0x5dc3608c339396 0x19842da885d0192)) (q (w 0x74c40687cb10e2 0x1ccc43a84bf0382 0x15d40c3857310e6 0x19743308a8d12ee) (w 0x1034269855b0246 0x2a362ba886510de 0x3054360861912d5 0x30ac282496b96de))) (q (q (w 0x48c2ad84c7186b 0x1f2c065835512d6 0x75c0e9880d10c2 0x1ccc43a84bf0382) (w 0x2a3443488cd030e 0x140a61bc5750ae6 0x11644fa897b92f6 0x1a2c1ce83d30dfa)) (q (w 0x61c0ea88611252 0x21cc4bb84c70952 0x30ee22c855c9873 0x30fe5b78c3d8246) (w 0x141439d8c418d8e 0x103c5564c438196 0xd546158503188b 0x310c40681c310c2)))))) (q (q (q (q (q (w 0x131c27a8c390f96 0x21a44668c3712ee 0x15d42b98187151a 0x21dc432886f081a) (w 0x1f2c2928bc2919b 0x18e45cc880d037a 0x17ac3468687073a 0x2c0c4338c2d10c2)) (q (w 0x12e43d38575030e 0x13d455d4a8d8ae6 0x30de340885e9787 0x2e6461cc80d0296) (w 0x2a3443484d30ab6 0x2334581857310ce 0x21dc432886f081a 0x30da466c73310ea))) (q (q (w 0x30e2546c68b075e 0x48c1aa8c0b12d6 0x2e6454688609733 0x6445b74a8d8ab6) (w 0x1f2c28b8a8c9733 0x13cc2a384f910d2 0x21bc20688cd0a66 0x1ccc43a887710ca)) (q (w 0x2a3614b8602919b 0x199e19e866707ce 0xf9c1f1827905ad 0x1e14333866e9817) (w 0x199e3c286690eda 0x103446685450ae9 0x5da61bc86510de 0x48c2ad4c398246)))) (q (q (q (w 0x311e091855c9887 0x1c1a624c6470d0d 0x2d5c56783d10c46 0x2c2c3458861073a) (w 0x33c340885f0c8e 0x219c20a8bc50f96 0x217432888710a8a 0x1c1e32988690caa)) (q (w 0x2a9c5abc38f04cd 0xa0422c855d0bca 0x1c1c323868b0d0e 0x21d461b81870f06) (w 0x21bc20688cd0e66 0x17bc307470790ca 0xf543518602919b 0x312e18d868c986f))) (q (q (w 0x1a1c346831b0c99 0x30164378c04989b 0x3012511c1a71445 0x8420e4c4f84f2) (w 0x314e039870a98a3 0xf4262acb531899 0xd946024c57835a 0x10ec3064c5986d2)) (q (w 0x11143074c5b887e 0x314423b4c5d8c22 0x105c00f850698a3 0x19bc181863e882f) (w 0x1b434e43038cd2 0x122c2428c5f8e26 0x1194230847698c3 0x12c00f869c98c7))))) (q (q (q (q (w 0x26c2684c6588ee 0x1cc2633c5030a0e 0x141c04d84d118ca 0x72c1f2409b8a06) (w 0xee41658c0498d3 0x31ae4eb83e307ce 0x69c0d288610f4e 0x1cfc2b34c6d830e)) (q (w 0x17b43cc45678e1e 0x11dc02584508e1f 0x218462c87ca8e7f 0x1e660d381a118da) (w 0x17f430184690e21 0x2d5c2ad47118b6a 0x178427a827508be 0x2aec626868d0bbe))) (q (q (w 0x21b438888730bd6 0x1654551887710c6 0x1d9634f876496af 0x31b61e889c50ad9) (w 0x1a341c7827504cd 0x1e643f64c6f8ab6 0x34c2088c5e98e3 0x63c00c8b87146a)) (q (w 0x203452085630aca 0x5040a5814d0fda 0x156c227845f0246 0x20ac431886d0ab2) (w 0x31ce22f855c98bf 0x18644b24c75829e 0x1d144fa894f0a06 0x192c6264c778e86)))) (q (q (q (w 0x31e62e182c9180a 0x275c1d789b91705 0x61c0c788610fda 0x1c7a63dc57112c6) (w 0x193263ec73f18ca 0x31e43084c7f8622 0x1e9c2f58abb1362 0x120c246848f10e6)) (q (w 0x61c536880c98f3 0x203263dc57118f6 0x320606280db144a 0x156c0a58ba71019) (w 0x27d46408505098e 0x32063a687430d8e 0x2184641c639160d 0x1f2c26381ad10a6))) (q (q (w 0x15ac2b88c7b18be 0x2af426f4c7b9902 0x321630c85049903 0x197c42e8c7918f5) (w 0x217c527886910ee 0x313263cc8750d02 0x21cc2f58b21080e 0x31ee4378483091a)) (q (w 0x178462684f518dd 0x1e1a643c5eb1576 0x317c263879b0c72 0x321c4398c770ad6) (w 0x2a8c527887718ea 0x31ec4348871082a 0x21d4340885f18f2 0x317e36381768f37))))))) (q (q (q (q (q (q (w 0xe5263bc3af072d 0x1e6a317c68b0c5e 0x189c2f04c798cae 0x17ac55d8c6f18f7) (w 0x25fa637c55908be 0x12342da8721156a 0x15642278c6f10e6 0x172c627472190e2)) (q (w 0x26c43468c5d0c8a 0x123443985eb1576 0x16d43334c4f8906 0x21c420a87208ccf) (w 0x21a4527879b18f2 0x139c4b2472190ee 0x27d44a7809b0a06 0x15ac3a187451466))) (q (q (w 0xe52637c415091a 0xe8c5114c898282 0x1e5462784769447 0x10542ae8b5f089e) (w 0x17ac4c48aba8f2b 0x1d5438e873e989f 0x1234637857f18c6 0x155c627887317e2)) (q (w 0x185441588630f2a 0x140c39b89750e4a 0x21dc4388415098e 0x31e452787210f36) (w 0x160c643472190d2 0x30bc3e5479590de 0x31428a85370cc2 0x63c51a8b87081e)))) (q (q (q (w 0x113c22b87ed101a 0x156409181410296 0x1e6e43788650ab6 0x270c1da8c710ae1) (w 0x17f431c87750d16 0x31342f385f31792 0x21cc43885b5091a 0x1e6c269865d10ee)) (q (w 0x31d43ca8873091a 0x1c8443a868110be 0x1db45ab856e8f37 0x11dc3928a330e8e) (w 0x63c0768515081e 0x21c43f6880d1482 0x5040a5814d089e 0x12342ad85590cba))) (q (q (w 0x2d5e63a879510e6 0xe5c5e4c30d05ed 0x176c617c39b17e3 0x1c2a637c55d189f) (w 0x15ba638c06d0aca 0x1fb40688c71031e 0x20346378141174e 0x270c330885d144a)) (q (w 0x17f43bb87750d8e 0x20ac431886d0bce 0x31d45208019091a 0x313443a868110be) (w 0x3b432e88710b6a 0x2d5c26d84d31482 0x14ac293852f0f96 0x1e54439879b0a2e))))) (q (q (q (q (w 0x21d4340885f18ea 0x1c8432c872110ee 0x1e564e681768e43 0x112622184491361) (w 0xe5a3cdc95307a1 0x2d5e13289cd827a 0x31be2ae80b109bd 0x31c6204845717c6)) (q (w 0x2f9263ccb470aed 0x140a5f2c5170a9a 0x131c2814c87882a 0x15d2646c9f51917) (w 0x1c1a647cc790a66 0x32462b984b3095a 0x1c1c23784091899 0x2722649cb510aee))) (q (q (w 0x324c43549c98892 0x17c46264c938e42 0x21ac3838409192b 0xd545734c978e42) (w 0x18043bb894907aa 0x21ac43b88611252 0x2b9e3d381870e42 0x12d43d38c2d985a)) (q (w 0x32442b988730906 0x21ac62685e71926 0x326664b84070e42 0x25ae0658c1112d5) (w 0x7043d3849115cd 0xd54615896b101a 0x31342f3818710c2 0x325c2a687cb080e)))) (q (q (q (w 0x326428b872110d6 0x20fc43a88771926 0x21ac62685eb10e6 0x325c2038c930e42) (w 0x179c616483f90d2 0x120c2038c93189a 0x12d43d38c9110e6 0x325c41f85390ae6)) (q (w 0x1cca41fc72110d6 0x1c84435883f16a2 0x33c066821692d7 0x141c2cd86d3055e) (w 0x27d449a875707aa 0x1e3c3c2857f1292 0x67c1aa866f176a 0x33643988710b6a))) (q (q (w 0x47c09080a30185 0x33629280cc8147 0x324210bc77107a1 0x21ac41f87330892) (w 0x33443046d38e42 0x6f40e187ed0f96 0x21c420a8bbf036e 0x25ac30a88770cae)) (q (w 0x1ccc25a87a70da6 0x15cc390886b107e 0x21a2066c72110d6 0x33641f80cd0cb2) (w 0x292c3368ab50c01 0xf543808703129e 0x2184494849106aa 0x61c0e081c30f4e)))))) (q (q (q (q (q (w 0x19bc0eb8bb08ee3 0x27d403387850f4e 0x20342da841517ca 0x1b4c43985170ee2) (w 0x14e4434887712d6 0x1ccc066854d0f96 0x336390886b107e 0x20fc066865710e1)) (q (w 0x5fc2638c16819b 0xa5c5f446d38ab6 0x30142e38c5d16fa 0xe7422b8275081a) (w 0x177c2f086470c92 0x21942f58abb0d1a 0x1c64508472190de 0x2eac13347338e7e))) (q (q (w 0x178422f82750f32 0x1dc62f5868d0bbe 0x21cc41fc5c71361 0x6024b5c483091a) (w 0xb443084ae78366 0x1fb409b8bcc9757 0x69c4eb88609763 0x2f0c20647998f32)) (q (w 0x2194246896b10e6 0x2fec434496b90de 0x1c8437e86531466 0x2ed6066865110e2) (w 0x1c8c4f78a9b0a11 0x131c5da887312d2 0x156c4b5855d089e 0x1944438841516be)))) (q (q (q (w 0x27bc3694bb5819a 0x2ed423b81870e46 0x25ac3298869082a 0x2d7c2ad855d089e) (w 0x194455188710296 0x2034340885f019a 0x1422369c86b10ea 0x31824b5c4cd01a6)) (q (w 0x25ac28184770992 0x103220bc415082e 0x103229ac53f0a6a 0x15262a8853f8a92) (w 0x2ed62638c431621 0x105c28c806d18a5 0x1214245841512d6 0x2efe38f8450882f))) (q (q (w 0x15625e1c5ed0c19 0x29443464bcd98de 0x1dc43904be58be6 0x1dc609d855a8e43) (w 0x1ce4393841708ed 0xefc3464417882a 0x2fee22b8b8c97d3 0x305e2f983b30d19)) (q (w 0x1924616c3b10d15 0x314e32880cc9887 0x177c382844f082d 0x218c43685eb0e42) (w 0x217220bc0cd1056 0xd8c43087cb15be 0x22a1b1cc1906de 0x1a2c25d83b500ba))))) (q (q (q (q (w 0x1c8633885cd048e 0x27bc5d38c0d0a11 0x25a439487230d8e 0x19fc3238bcd089e) (w 0x1e9c3e5803f0e42 0x36c5c080670a42 0x195463a8bfb10ba 0x21cc246836308ea)) (q (w 0x105443a8aa3082e 0x30144348c5310e2 0x3344358c171886 0x21844dd8b828e43) (w 0x6540cd87ed0f96 0x12341b18721031e 0x21a420a841710e6 0x314c551887110ea))) (q (q (w 0x310c60b8c0510d6 0xbda1b1c0cd10be 0x1c861c98397015e 0x1a04066865306c5) (w 0x14fa1b1c6d310ea 0x2fac3e5855117f6 0x105420b8873091a 0x21a462988711546)) (q (w 0x33443a886f10ca 0xd8c06686530a2e 0x2f321b1c86b0da6 0x1c1c23b8407089e) (w 0x105e4348c71082a 0x1b4039869d0e3d 0x14fe20a896b0e7e 0x48c0a58b991019)))) (q (q (q (w 0x33c28484c70ab6 0x1c8c3e586c713de 0x105c20a8bc50e52 0x194432a887110ba) (w 0x31c438384b50f4e 0x1a0442f847510d2 0x33443a85730906 0x105e066865306c6)) (q (w 0x105c2a5853b18e1 0x334437886506c6 0x105e2278c1c86c7 0x1a32369c1870305) (w 0x47a415c5f30786 0x1024383485f807e 0x2d1c4d8486d880e 0x21ce5a38bc290e3))) (q (q (w 0x15c24b5c4830c21 0x3240bb4ba7938a 0x2f160a583969787 0xd8a602c059010d) (w 0x308a066c0cd0c9e 0xeac1f043639496 0x314e51987329833 0x1b362bf86cd0d31)) (q (w 0x2032630c45908f9 0x2ec60ca81a11762 0x2f32637c4f312ed 0x11542064c9188a6) (w 0x325e13b82669927 0x25da64cc5f30d11 0x14846104c9b89ea 0x32462048c909843))))))))) (q (q (q (q (q (q (q (q (w 0x472624cc490819 0x3276218802d0052 0x103264fc7490c01 0x2d4c2a94c95992a) (w 0x25ea650c5eb0892 0x25ee22c8977098e 0x2a524aec95d0ad9 0x7446354a958bd6)) (q (w 0xaac157869e98d7 0x16e410785989947 0x32961d783928b73 0x31aa30ec61d0655) (w 0x120c6304c5998b2 0x329e0e583e298d7 0x11ea1afc35f07c5 0x2f6c5204ca9887e))) (q (q (w 0x1296252847f0842 0x290626e814d0ac1 0x103422ac455128d 0x12964378865094a) (w 0x103224ec49d1521 0x251e2f5844916a6 0x6024a5c94b0e99 0x2df2548c48100a2)) (q (w 0xff43bf4cab8b86 0x32be3a48570995b 0x147c2b84cb18bfa 0x15c4207898c9967) (w 0x10ac240498d8a0e 0x1d0c4fa897a996b 0x3184241886b0ae2 0x156a4bdc0cd10ce)))) (q (q (q (w 0x13743b84cb789ae 0x32e6215847e8ee3 0x31325f3cbe70ae1 0x293a65dc4090bea) (w 0x21a4435897b0ca2 0x129420f4cbd8cba 0xe3c3458c9b15da 0x2a9c05885eb04ce)) (q (w 0x2f942ae85e50bbe 0x219c4bb845917f6 0x129665e8aa3019a 0x1a4a5f2c46f0819) (w 0xc1c3354cbd80be 0x330632c84a4997f 0x25ee660897b10d1 0x125c5ad87490c05))) (q (q (w 0x25ec3278a4e9987 0x129643584a51982 0x6644308a811019 0x31623d3c7a7035e) (w 0x16d4301497b93ae 0x66c4bd8860949f 0x20360c38b93101a 0x1f2a3ccc1870f31)) (q (w 0x1e643f68bb1101a 0x1fb43d3886b094a 0x1296252886b0f32 0x5fa383cb3b0e0d) (w 0x2f7c383479981e2 0x21bc43689db0ae6 0x33443384a510ca 0x129631c868a819b))))) (q (q (q (q (w 0x1a2a383c0c51449 0x191434447a78c8a 0x203637a832c8fdb 0x152a435c0b309bd) (w 0x19ec306486d8936 0xf8a33dc5f50d0e 0xc5c344486f862e 0x125c64f8b5a92f7)) (q (w 0x31662bf85969763 0x61264fc11502dd 0x97c1cb4cc181ee 0x331e0988830998b) (w 0x332622c84dd0ac1 0xe6a665c3551121 0x1a442e4ccd84c2 0x334602781ee999f))) (q (q (w 0xa4a669c5810bc9 0x4cc6634cd5857e 0x335e132839a998f 0x203a66cc0771101) (w 0xd546364cdb80ee 0x1dc42e4c6d8a5e 0x4ac096869c99bb 0xa6414f869899bf)) (q (w 0xa6414f81f699c3 0xe5c186839a853f 0x339603387a899c7 0x2224009800f1061) (w 0x33a60a0839699cf 0x1a32673c00919cd 0x19c4404ceb876a 0x33be161829099db)))) (q (q (q (w 0x1792678c261072d 0x3840c24cf39546 0x8c414a4cf5828a 0xc343454cf795ba) (w 0x33ee017829499f3 0x33f62ae80b10ab1 0x4d467fc1b70301 0x340e279855a9a03)) (q (w 0xe4a682cb510aa9 0x50c4184d0785da 0x32b41814d09828e 0xed4317855a8607) (w 0x2224673462f8282 0x339e2548576995b 0x2b9e5738997198d 0xb2c663c36907cd))) (q (q (w 0x3840a488309a17 0xf8a686c1810306 0x34461db8d0f86ca 0xf8a562c2c51589) (w 0x2b044484d13876e 0x2ffa68ac52f0a42 0x8c25ffc2a50b6a 0x25bc2cd4d178b5e)) (q (w 0x9f4346496f8cde 0x144c07f4d1984f2 0x253c4b24513805a 0x34760df83e69a37) (w 0xa3268fc0691101 0x2bc1c94d21843e 0x9e43084d23872e 0x5ac13f805a9a4b)))))) (q (q (q (q (q (w 0xda4656416982d2 0x13d4326427f86ca 0x1dfc31f4d278c52 0x118c2fe477f85fe) (w 0x1d7c393848708ee 0x1fa2243c9350eda 0xa5c1474d29834a 0xc4417b4d2b841a)) (q (w 0x34be3ac85989a5b 0x34c60ff82b71485 0xf52235c46b0979 0x2ac0f849e993d2) (w 0x1dbc4a7866a9a67 0x34de1348a709a6b 0xa5269cc25f185d 0x120269dc1ef03da))) (q (q (w 0x27a269ec3f307ea 0x68c1e949e9868a 0x127c3db4d3f8746 0x2a1e0a48a86893f) (w 0x325e2f28c970bbd 0x35063ec80f30f91 0x2cba6a1c4590bc9 0x2cbe144832f049e)) (q (w 0x2f8236ac6d50d31 0x1b641444be1854a 0x30661638c188db3 0x351637e89e10651) (w 0x2af26a3c0690f6d 0x4dc2ae4abd828a 0x3d407889be9a93 0x353624186009a97)))) (q (q (q (w 0x353e002800d01fd 0x24026a8cd4b0309 0x10845784d538422 0x103426a855a95e3) (w 0x307e60f855a9aab 0x6126abc20d0511 0x15c5384d5981ce 0x171c306405580aa)) (q (w 0x178423685e480af 0x1eac033881094e3 0x1a43de4d5b9132 0x1dc3d14d5d91d2) (w 0x1943d94d5f80d2 0x180a6b0cd5f1032 0x12346584d638922 0x359603b881c9963))) (q (q (w 0x14126a9cd531109 0x6643d64d6781b6 0x3326b4c8b31026 0x4a43fc4afb95f6) (w 0x200a6b5c8991032 0x35b645288250252 0x35be6b389f11621 0x22ba2f7c5ef0bc1)) (q (w 0x1a843914d71854a 0x204a350c41512d2 0x165a6b9c8af00ee 0x24d4281861f8c3e) (w 0x22f26bac41513ea 0x1d426bbc7bf057e 0x35e6489800f0012 0x226bdc5e7180d))))) (q (q (q (q (w 0x35e26bec2b90566 0x20d26bfc2b90566 0x3606450800f0012 0xa3250cc1451431) (w 0x3c00481ef03da 0xe3c1484d838416 0x36060098d809b0b 0x360a6c3c147072d)) (q (w 0x3c3a04d838026 0x208400988210012 0x3c00988389b13 0x6126c5c8b70012) (w 0x19b26c6c0e10286 0x147c458495d92ba 0x50c0a388389b1f 0x364e56d83969b23))) (q (q (w 0x6122b0c0b30ac1 0xa041c941118222 0x9743c483330bc2 0x22e420a88b08503) (w 0x365e32b86591b2b 0xa326ccc3130725 0x1c826cdc243047a 0x96414a4d9d8766)) (q (w 0x36862fb8d309b3f 0x9646d1c5f30bc1 0x364e12b8d929b4b 0x90c6d3c23d0525) (w 0x36661858d989b53 0x36ae247849711d1 0x1fc26d6c1bd0305 0x2d1c3094daf8342)))) (q (q (q (w 0x36ce24b895e9b63 0x36ca6dac0691131 0x17ac3074db78356 0x15dc238816e9b73) (w 0x36f603487a89b77 0x33026dfcd330309 0x19043444dc18296 0x371620a88809b87)) (q (w 0x21c046847100b9 0x47c53c81169b8f 0xf8a53cc0e50072 0xc5c3454dc98752) (w 0x37361d883929b97 0xa526e7c21d0525 0x9842f24dd18452 0x375601589829ba7))) (q (q (w 0x29541f14dd78306 0xdac1f34a558d16 0x14bc0d58bb09bb3 0x377611482929bb7) (w 0xaec145c21d0515 0x37866a283ce9bbf 0x378e25784b50819 0x36226f2c02b0525)) (q (w 0x15726f3c2bd056e 0x130a6f4c45f027e 0x15ba260c4c1080a 0x16d42ff44c3891a) (w 0x36226f6c2a51bd7 0x4626f7c2c9059e 0x280423b40418082 0xed46744a018a06))))))) (q (q (q (q (q (q (w 0x37c61d783e099d3 0x37ce1e98af70c01 0x312e2f58c4b1575 0x542147c5a3051d) (w 0xec43444df580a2 0x37e62f58df78c92 0x15ca6fdc5c91b71 0x2b7c3e24dfd968e)) (q (w 0x20640ef80a3082a 0x120c304849d19d6 0x191c6fe881d1362 0x90c12288130cfe) (w 0x205c6fd8def059a 0x195440785c91042 0x194441186531036 0x77c3398aba83bf))) (q (q (w 0x17261668df083bf 0x77e6fc81df1b11 0x193c6fcc681104d 0x1a220efc1df1022) (w 0x18143434dff8bd6 0x380625b840c8c0b 0x1a2a701c1410ab5 0x14944294e058782)) (q (w 0x381e254847c90a7 0x1f3a704c2b30521 0x1f62705c8a90a4a 0x1f32706c7cd0cc2) (w 0x1752707c8910a4a 0x14943b94e11888a 0x14943ed4e138f92 0x14844834e158a3e)))) (q (q (q (w 0x1f6270bce150fce 0x1f1270cc8ef0a5e 0xd6c1f34e1b8a5e 0x12fa70fc2b91c3b) (w 0x7b2710c4070812 0x23ea711c1450292 0x26fa712ce171c32 0x14844824e278cc2)) (q (w 0xef41f04e298fca 0x363c45f4e2b8566 0xa426c7c6550cc2 0x147c40d4e2d84b2) (w 0x38be32a86611052 0x16a718c2630521 0x5bc346804d08e6 0xb1c6c44e3382d6))) (q (q (w 0x12e46b04e35859a 0x195c4134e37894e 0x91c12082929c73 0x51c0a18e269c77) (w 0x6245e14e3d8dca 0x38fe20a8b809787 0x266c3d181af1039 0x39061308b849337)) (q (w 0x390e446848d1101 0x391616282cb1959 0x15e2723cb6b101d 0x33b43d44e49964e) (w 0x392e246857099db 0x20c2726c64b0819 0x1a32727c0e101ca 0x7042bb4e51878a))))) (q (q (q (q (w 0x1e0e2c687829ca7 0x160a3c4c58d0f11 0x3e46a545838b1a 0x9fe1ae827e9a97) (w 0x34424cdc99b1ad1 0x7446854d11838e 0x345e0178d169a17 0x393a6b4ce151c31)) (q (w 0x4c3f54e1581ce 0x1dfe30d877e8fd7 0x2e3a251c4a300ad 0x81c6d04e1981ca) (w 0x35463728d509b43 0x2faa140c2070501 0x80453c4beb8a42 0x3f4003810094f3))) (q (q (w 0x40610587ea81fb 0x34e23f5c2071a61 0x1c53c4d31801a 0x31b60d68c6c94f3) (w 0x34e60df81d101f9 0x360263fc62b18fd 0x1c0a84d819142 0x11647034e4f800a)) (q (w 0x2e4098816a9c0f 0x25ec1f140b9876e 0x39561ba83e092f7 0x360c1ab83b907c1) (w 0x24d42cd4e57948a 0x396e1ab83e09cb3 0xa4a72ec4150b35 0x1d5c2bf4e5f841a)))) (q (q (q (w 0x39662d98e589cc3 0x398e2c785910c1d 0x3996113821b1485 0x1fca733c1310f31) (w 0xd8c3c54e698342 0x39ae711818086c7 0x15ca736c3b91b11 0x39be2038409097e)) (q (w 0x99a738c0e702fd 0x39ce2f085df00a6 0x1a225d4c1b51751 0x1d942df43d787ae) (w 0x1d960da8d128b7f 0x344e07880f51a75 0x39d63db849111c1 0x248a73bc4591261))) (q (q (w 0x34ea73cc91b0b6a 0x35f473dc00f0026 0x39f615982b90416 0x2400780130ee5) (w 0x117434a4e7f922e 0x95c4d34e81800a 0x3a0e5228d82934f 0x76a742ce3b0c1d)) (q (w 0x172743c4ab094e 0x169c23f447388e6 0x17ac60345a78526 0x3a2e2fb868c9d13) (w 0x7ca5e3cbc70cd5 0x1634004800f0026 0x3a3e17581009d1b 0x23aa748c01303d9)))))) (q (q (q (q (q (w 0x1202749c7bf0922 0x11142e84ab7956e 0x220a74ac67f0ae6 0x11146544e979c1e) (w 0x16d43354ca98ba2 0x5342b083949d33 0x49c092869c8ac3 0x3a760a0855c9d37)) (q (w 0xeac1d482cb1b11 0x1c4a74fc3e307ce 0x8941494ea19946 0x3a9624b89609d47) (w 0xa4a753c2a70f45 0x74474f4ea98436 0x3aae2da85989d3f 0x26a756c4151031))) (q (q (w 0x7542ba409b882a 0x3ac60ea83e69d5f 0x33c4a14eb386d2 0x3a3275ac34b0a4a) (w 0xe5275bcd991b36 0x3dc6a04eb98762 0x4c3e44d418a02 0x1f7c00487df001e)) (q (w 0x2dce5b9868a9d77 0x3af6009800903dd 0x4c00780091085 0x8444404ebf91ca) (w 0x1a44214ec191ce 0x240f78ab29d87 0x3a341058013001e 0x1e7434585930c92)))) (q (q (q (w 0x36023cec3e1058e 0x35e41d78ec58d02 0x1e741de83b90c9e 0x3b264f580129d8f) (w 0x1e741dc83bd1d8e 0x1e741668dfa8f3b 0x36d66da87aa8f3b 0x20d26fdc4b10819)) (q (w 0x183a763c7510d02 0x19dc33a85eb07ae 0xebc34443d78f3a 0x1efc03488ea8cef) (w 0x228c340891a8f3b 0x36c06487d89d97 0x2cd61088b349d9b 0x3c009800913a1))) (q (q (w 0x6940d0879e9d9f 0x5ac026805a9da3 0x32c441404d82de 0x1eda769cecd0f9a) (w 0x5a76ac191032a 0x23fc7674ed7801e 0x4c004874e9d9f 0xf8a485c90b001e)) (q (w 0x4c6bc4ed98772 0x391e0e18e469af3 0x3b6e44882111239 0x3b763df8065104d) (w 0x3b7e3e080651051 0x21e2770c4ab0c25 0x196432d889b01b6 0x25664ac8bc29dc7))))) (q (q (q (q (w 0x34da772c0db0659 0x2f0a69bc2890092 0x6fc1f24ee78252 0x3bae1308adc9dd3) (w 0x1662776c6d9079d 0x3bbe33586178c2e 0x368a778c2251305 0x351c4704da384ba)) (q (w 0x1d763ae85989a8f 0x2382779c24f0511 0xa941e94d659aca 0x3bde07281849deb) (w 0x3be61a2819307a1 0x25c77dc2e1065d 0x1ba63748780812f 0x1e0658789291175))) (q (q (w 0xf9216ac24305a9 0x2b345f04929857e 0x13e42aa4efd868a 0x3c0616283e49dff) (w 0x3325d5c5eb1755 0x70c0c04f038522 0x1ed4032881a9e0b 0x5ea784c8691e0f)) (q (w 0xd5462b417b81ca 0x19bc4a883ce98af 0x3c3609989be9e17 0x3c340c04f0f932e) (w 0x3c461308ce89e1b 0x952789c7110add 0x352c0c14f158092 0x3c5678a82889a97)))) (q (q (q (w 0x260a5d0c52b1741 0xd0434f4f17841a 0x4e44df4f198692 0x3c7622c88de9e37) (w 0x26fa78fc1390729 0x89c4c14f2199fa 0x123463088de9e47 0x11a42f44f258906)) (q (w 0x3c9e22c8cfc8bd3 0xca2794c1c50119 0x11645db4f2b8dea 0x3cb603388de976f) (w 0x3cbe15e82b7108d 0x178a798c2970521 0x3cd62f68f3388ae 0x2f3c79bc72b0ae9))) (q (q (w 0x3cee03387b49e73 0x23bc3da8f390ff5 0x61c0cd8197031a 0x64c3ec88c711e6) (w 0x3cfe0de85789e7b 0x26fa6b1c2b11ac5 0x3845334f41809e 0xa446f28f409e87)) (q (w 0x3c3c3fd4f418152 0x2a40d481a30fb2 0x3c3e0c381830302 0x211a7a2c3bb108d) (w 0xf941f383bb06d2 0xa4a7a3c1c71a22 0x126c5ef4f49843e 0x169e2d386129e97)))))))) (q (q (q (q (q (q (q (w 0x344415c82b3108d 0xedc7a24f479e8e 0x1fec7a387d89e8b 0x1d927a6c18f032a) (w 0x193c503476586ce 0xd145668ef89e9f 0x2b3644187d91da6 0x31a27a8c0d70d25)) (q (w 0xf0c4234c69857e 0x3d3c1e84f538782 0x170c6dc4f559162 0x14ac23485669eaf) (w 0x15bc5ad860109d2 0x292c4e1849711f6 0x1c0c38288f70c9e 0xe747a983d3057a))) (q (q (w 0xa5c0a988f1118a 0xaf43d388469eb3 0x2bd43004f5b856e 0xf5257ac7031496) (w 0x3d3e24b8af51e9e 0xa5c7ac8f5b11ee 0x18e45394f5d9162 0x183c47d8a071ebf)) (q (w 0x3d862f58bdd0d0e 0x11a421c84e90acd 0x2d6c30086030ade 0x3d8447b82b1092e) (w 0x1c144a78a4b1386 0xe747aa87010e06 0x22c40a988f1118a 0x3d962f5868c9ec7)))) (q (q (q (w 0x172c309849d1e59 0x19142fa840d108e 0x23cc345868d0c86 0x3d747b18e8b118e) (w 0x23bc0e287b51036 0xac47a745f58392 0x3d747b185f511ee 0x7240e288ef0f6a)) (q (w 0x16d453445f59162 0x23ba7aec66b1e9f 0x23cc24b84910a82 0x1cd43004541918e) (w 0x292c7ae86390a82 0x3d543808703129e 0x193c3da88fb140e 0x3d4c15e82bb11ee))) (q (q (w 0x3d7614b8615073a 0x1ed452585410c01 0x211c1ea82bb0e06 0x19142f3827d140e) (w 0xa5c345868d0c82 0x15067ad88f71162 0x17ac7424f5d9eba 0x23d27b1cf531d0b)) (q (w 0x253c33585b51e92 0x23ec50383d10e02 0x22c43438bdd0c72 0x3c947a785fc9e93) (w 0x281c1e887031496 0x3d9e458861511f6 0x23bc79bc5f11e6d 0x3d242f3864f1ece))))) (q (q (q (q (w 0x3d4c1ce88c711e6 0x17d47ae8f6311ee 0x3d7630a8a689e93 0x1e2c5258f250bf9) (w 0x179c7ae85b50cd6 0x190447d8f6391de 0x1a2c47b868d0c72 0x16d42418bc69ed3)) (q (w 0x17c43958f5d0af6 0x3da42f388c711e6 0x1a3431c864111f6 0x1904503868b11ee) (w 0x124c7504bc78d16 0x2f1e7b28bc69d43 0x258a2fac5f51e92 0x4747a4c5171e4a))) (q (q (w 0x1afc4e18b89018a 0xf4c47786fd0e0a 0x23dc16c81d30106 0x80418983191896) (w 0x22c41d18279078a 0xa5c44d881b0ff6 0x3da632b88f49ebb 0x179c47d85ff0b6a)) (q (w 0xa5c345868d0c82 0x23dc1e987031496 0x22c41d18f5d1eb6 0xa5c44d85f50ff6) (w 0x3147a4811a9eb7 0x1bf435f88ef1712 0xe8c1e987051386 0x3d762f886869e93)))) (q (q (q (w 0x2e24062811b0e56 0xf4c37e86bf1e92 0xc643228c4b11ee 0x23cc13c83c50626) (w 0x3d6c14b83a3118e 0x22c440d85f50ff6 0x19146ff411b9136 0x46c2a04f49908e)) (q (w 0x2b6c1e2411b9eb6 0x3dae55d8f5b8c8a 0x1a1c2f3864f1ecd 0x22c444d87fb0746) (w 0x3c4c47a4f6791ee 0x292c4e18a2f1e4a 0x14ac29387030e0a 0xf145bb83d104ea))) (q (q (w 0x191434288fb140e 0x23c446286390c82 0x22c444d87fb0746 0x23dc4778f6711de) (w 0x3c4e2fa8a2f9ed6 0x13ac23384370a61 0x19ac78585ff0c06 0x193c53e85b5140e)) (q (w 0x253c525865711ea 0xac41e987010e06 0x3c4c2b481d30f6a 0x23c44628f6b11ee) (w 0x1fec1d181050c2a 0x10de44d88b10bea 0x190447d8a071ec5 0x23dc345868d0c72)))))) (q (q (q (q (q (w 0x193c2d345319eca 0x74c3da8f2d094e 0x19ac57185fe8b4f 0x193c53e85b5140e) (w 0x253c525865711ea 0xac47aa87010e06 0x74c3da85a711ee 0xe8c30a84370a62)) (q (w 0x206c2fa87fb1162 0x3cda08dc11b1136 0x1a1c21bc8c711e6 0x46c2fa8a2f1eb6) (w 0x1ed208dc11b178e 0x23bc7a982bb1eb2 0x190453b88fa8a63 0x14c6298868b0c72))) (q (q (w 0x16d43358ab50bfd 0x1afc1c281768b4f 0xf4437e8acd0beb 0x1f641a2881b1da6) (w 0xdf459f4a2f9106 0xe04566c1770d82 0x3b4c4418345145e 0x22c408d87d91036)) (q (w 0x11bc395411b9136 0x2b8e7b288f6945f 0x23e259fc9db0ae5 0x3c2e44d8bc78d02) (w 0x193c5e3411b8236 0x206c79e811a9e27 0x6c45c8411b9162 0x23ba79bc11b1e5b)))) (q (q (q (w 0x16d447b45318a62 0x18a43378f539576 0x156c5348a7d1c4a 0x3d5647c81370c9e) (w 0x3d4a7accabb11ed 0x23ec2aa866f0c86 0x195c327851711ea 0x3d540db857516a2)) (q (w 0xd141e88701129e 0xb8c47c8f370fb2 0x46c45888831136 0x6dc612832a85c7) (w 0x2784171811b0a62 0xf44380894f0dfa 0x220c79b87d9068a 0x14c644d8bc71162))) (q (q (w 0x14c44418e5f0651 0xd141e886fd13c2 0x220c1718f370fb2 0x61c5c842e39162) (w 0xb8e08d82e30a63 0x34160db8d050ae9 0x25842f58f2511ed 0x23ec68288ef1c4a)) (q (w 0x1a3431c86410c86 0x18e455d4d058d16 0x60c7a081809ea7 0xd146828bc69e83) (w 0x46c4418f370fb2 0x226c45882e3073a 0xb62171c11b0a62 0xf14100831b1576))))) (q (q (q (q (w 0x1802682c2e304f2 0x1a3447b85e7092e 0x292c68288ef1eca 0x6e43da8d3f0e06) (w 0x226c08d81bd052e 0x3cde17187fb1162 0x37ac47b82c31a09 0x193c47a85e711f6)) (q (w 0x1c0c52586570d0e 0x1fec1d183d31a0b 0xc6c14b88b11136 0x23e413c82e3078a) (w 0x23da7aac89b0d02 0x3d542a04f5b857a 0x226c79b868111f2 0x15dc2a38de28a83))) (q (q (w 0x3d564778f378aea 0x61c78781a70f6a 0x22c446388f30a82 0x150617187fb0236) (w 0x220c1a28d050799 0xe8c2a087d9033e 0x22c414b889b0ff6 0x9e417183c50636)) (q (w 0x3d6a682c89b178e 0x9f447d88471bd6 0x23d432086450bce 0xa5c32b868b0d1a) (w 0x1c0c5258d05178e 0x67c4418345079a 0x1fec1d185410fb2 0x22c414b889b05c6)))) (q (q (q (w 0x180c2da8a7c879b 0xac41e987031496 0xf122a0c3a3092e 0x23dc3278da11896) (w 0x185432b88f50a82 0x22c444d82e30ff6 0x6e43da81bd11de 0x150644d8bc70236)) (q (w 0x29f2682c3cd1ec1 0x18544778f2512be 0x3d8632788fa9eb7 0x7043da82b10b4e) (w 0x23d468288f71eb6 0x1c044a7811b0cae 0xd141e887031496 0xe8c44185410fb2))) (q (q (w 0x22c444d82e30ff6 0x46a2a0c89b178e 0xf362a083cd1e82 0x253c33585b515c5) (w 0x23ec50383d10e02 0x1a2c47a86390c82 0xb8c3fd83a30cae 0x2f1c1e688b11136)) (q (w 0x190434543cd9136 0x1ed47aa87d88a83 0x61c787819f034e 0x22c446388f3079a) (w 0x46e17187fb0236 0x2f1a171c68114f5 0x211c1dc868b0c8a 0x2f521e6c2b30572))))))) (q (q (q (q (q (q (w 0xf3444d45a786ca 0x369c42343cd8236 0xf841ba8dcb17ab 0x341608d83bf1e8e) (w 0x369e1dc8dcb07c1 0x2aec3428e3b16f9 0x1ed25bec3bd108e 0x14ac6858a11197a)) (q (w 0x3b4c06b85650ac6 0x5dc2b7857101a2 0x1ddc3ba86c71386 0x220c42288f1118a) (w 0x342c79d40d791de 0x2f9c4bb8e2511be 0x179c34386391a4e 0x3c942da80d70bfa))) (q (q (w 0xef4423868114d2 0x23bc7a681291b4e 0x369c5be88f711f6 0x46c1e68d050ff6) (w 0x17cc42340d79136 0x1f64712895896fb 0x1a3431c8b7d06d2 0x369c47d88830d16)) (q (w 0x226c68287fb0252 0x35c08d83e1067a 0x25ac4b040d7879a 0x389455d86390d0a) (w 0xf9c0c381bb15ca 0x211c47d88ef1b52 0x220c08d8da7077a 0x25ae3408a6892b3)))) (q (q (q (w 0x2b943da87d91b6e 0x23bc47d81bf0376 0x2df647b88831e82 0x257a65ec1bb198d) (w 0x25645be4cc7891a 0xf3406b881b1136 0x36a41b949598236 0xf941f081bb16fb)) (q (w 0x35c40d8da712b2 0x308a06bc3cd0236 0x18e42b986870906 0x397c19649598a2e) (w 0x4a45e186c11396 0xefc3fd8ed31136 0x211c75987d90696 0x35c1e683b9077a))) (q (q (w 0x206c44188fb0236 0xf846d38b7c9847 0xf3461183e503aa 0x2f525bec0d70236) (w 0x2d041f383e5077a 0x46c06b8b7d0386 0x35e44d82e3079a 0x237a08dc3bd108d)) (q (w 0x7c06f42e380ee 0xb741708ce10d62 0xf361088329065a 0x29ca358c0650f69) (w 0xb447704a73929e 0x15fc11b859896fb 0x1a7434987570d32 0x844144806b00e2))))) (q (q (q (q (w 0x2f560688f50846f 0x1f62611c57f0b31 0xcb44df834b01ca 0x60406280a90292) (w 0xd9c1f14ce18306 0x1a7473085b89a0b 0x237a2dcc2e114de 0xa641444da780d2)) (q (w 0xb741708383046e 0x256c4f089351342 0x66c1e886810dfa 0x3d4c53b42378422) (w 0xa2415283cd11ee 0x1c044ad89e1129e 0x231411b82110dfa 0xa66478884511de))) (q (q (w 0x4dc62e8b5f1aa9 0x69c47b87fb0bd6 0xf3c1e88297054a 0x26821e6c8c711e6) (w 0x1bf414c89e10706 0x206c34088f9079a 0x231447d8a07046e 0x22c4477884511e2)) (q (w 0x1a6a11bc8830422 0x3c4c11b4299803e 0x8de44d80d710d2 0x8de11b896b1135) (w 0x26821e6c6470939 0x25ae1088ded1662 0x29a2377c6ef1341 0x179c2f588f712d6)))) (q (q (q (w 0x23ec340837d0d1a 0xe7406b88691106 0x25ae458889b046e 0x1a04345864111f1) (w 0x226c11b839d12d6 0x4a465e881a846f 0xef41df88470ff6 0x61440d496b8772)) (q (w 0x2cc609180c502ea 0x23da08dc3b90235 0x2fd46fd4cbd8bfe 0x1ed42f5861118ba) (w 0x23cc14e829b11ee 0x338214dc297118e 0x18440d87b5037e 0x17ac521406180d6))) (q (q (w 0x29bc11982a111ee 0x7c14b829b00c2 0x23cc47888c50512 0x8442ca88fb108a) (w 0x23dc1668db89bf7 0x2ee272fc5b30b6a 0x16642cd857f0046 0x23dc08d8f489773)) (q (w 0x18fa72fc5b51cbe 0x15fc293874b0efa 0x1d2e2cc866b0cde 0x397c47b82c71b71) (w 0x1d2a3bec5b30b6a 0xcb272fc94f0eb6 0x1d2a6fdc2111bf6 0x1bc44f089750f0a)))))) (q (q (q (q (q (w 0x23ec72f86dd1bf6 0x397e16e821111f2 0x338640d8ae519c1 0x18414d8a6f00e2) (w 0x211447888c50512 0x1a6a730c8fb0692 0x15fc3aa802100c2 0x1b743ad85990b36)) (q (w 0x84442288c51cc2 0x1df41c18e5f05c2 0x23bc11b868111f2 0x23ec44d80d710d2) (w 0xa6c3664e619106 0x1b7c4ba82890b32 0x397c1a48e610de2 0x211447882dd0706))) (q (q (w 0x21a4441821111de 0x1a0447c877d01ae 0x1b3611b88fb1136 0x206c72fcee90f69) (w 0x106c66f896b00d2 0xe241448021052e 0x179220dc845118a 0x18dc0dd817f0aae)) (q (w 0x23c06882f51036 0x211446280c51772 0x8442cc857d11f2 0x25ae06b88691106) (w 0x25ac01080a10d35 0x106c1278253070e 0x1d5c38b872f099e 0x149c17d83090eaa)))) (q (q (q (w 0x15fc31c852b1c4a 0x166c335866f0e96 0x25d437b87850b32 0x1bc437689e10dbe) (w 0x23bc42288c50652 0x35c43488830422 0x226c34088f90efa 0x86366823711f6)) (q (w 0x1a9c1978b310711 0x15fc2cc87610dea 0xa2414d8f190eae 0x84447c884511e2) (w 0x4b435980de8143 0x8c2bf8bb90eaa 0xcbc2cc859b012e 0x1bdc4e5875b0712))) (q (q (w 0x231405086db0dba 0x8e1a58211108a 0x1bd41978bd519c1 0x1d5c2bf85990ec2) (w 0x94c1288f190d32 0x841a083490046 0x2314108877d0d9a 0x21a4441884511e2)) (q (w 0x23e447d823701ae 0x325a010c89b0d02 0x1164669855d009e 0x1604434807711be) (w 0x1a040108a688047 0x1ac34d40219136 0x3c4c010409780e2 0x94414440219136))))) (q (q (q (q (w 0x1df461140a184da 0x190c34540df8c2a 0x206c0dd81828537 0x32f2184c0c501a2) (w 0x2844ad876d1eca 0x2861ce826d04e2 0x25d43c28cbf0e95 0x9b619486f113c2)) (q (w 0xcbc03083090531 0x1d5c06f87610dea 0xd2478c87d903ee 0x284136834b0682) (w 0x23c446282110efa 0x29a447c8883108a 0x8dc47780d710d2 0x226c340802106fa))) (q (q (w 0x226c34088f91ec2 0x1862f586108043 0xa8c47b87b50972 0xcb2050c297054a) (w 0x278449a85b9003e 0x3bb437e825304a2 0x23c446280a1079e 0x15da06fc211108a)) (q (w 0x9460e082378972 0x2d1a129ced31035 0x9b62f5806117ea 0xb3408d87ed108d) (w 0x23cc2f5826d058e 0x75c673411b918e 0xa6603487b484db 0x3152184cbd50d31)))) (q (q (q (w 0xd062bb8575145e 0x237a1a4c1d70d61 0x37c7b442998532 0x3da206fc68111f2) (w 0x35c43488830422 0xe1e44d868111f2 0x37e05080df1bc1 0x37c1be837f0ddd)) (q (w 0x220c47d8a07070e 0x8444d88b10142 0x1a0453d80d710d2 0x3d3c33740a19136) (w 0x37ec01188f481bf 0x37c3c786e30dea 0xe0c1a485750a2e 0x23dc06b88691106))) (q (q (w 0x23ec34088f90236 0x8e44d80210142 0x28408d80df11ed 0x8444d868111f2) (w 0x1cac2c08bfa81bf 0xcac57d8ed311ea 0x145c06f878f0dea 0x23cc01183490aea)) (q (w 0x35c4348883118e 0x28447d868111f2 0x27b2011c89b0042 0x2fd4343892d1312) (w 0x75421b85750aee 0x1a0447c88c711e6 0x37c1b18bf481af 0x145c2aa84830efa)))))))))) (q (q (q (q (q (w 0x15d45a8857711ea 0x8c40d81c30cae 0x23dc44188fb0696 0x1f6434088f90236) (w 0x226c01080a101ae 0x226c34088f90c9e 0x8e0c38bee8043 0x2862f2804f0ab9)) (q (w 0x3ca206bc4b11c01 0x12ac63040df8066 0xc5c18986888237 0x226c3408a7e8693) (w 0xe1e010832106c7 0x26fa20dc70f1891 0x12dc2e0443781c6 0x19bc275863e899f))) (q (q (w 0x12c462444eb8cd6 0x16e67338f0c8963 0x37aa2e0c5cb0819 0x15d22e5c5b50f4a) (w 0x74c79b46b38a96 0x1b6e02c816e8d9b 0x1fba376c34707a1 0x213c17446ef868e)) (q (w 0x1c5e032880e8def 0x204a3a5c25f1399 0x1aec097477d80ca 0x120c045412f8006) (w 0x3323d2c2970d77 0x213e1ea820d14b2 0x23c61f583ef0a11 0x3324b5c2610199)))) (q (q (q (w 0x83414389898526 0x27437b4287852e 0xab41ea409d83d2 0x36c4fc8b108def) (w 0x28be03b80cc939b 0x105454f4a5984c2 0x2cc601f811c95f7 0x4ba5dcc2bb1b9d)) (q (w 0x359a611c06d00e6 0x29641cd4cbd93ea 0x14742458b8094b3 0x1943de44118822) (w 0x1ecc24687bc997f 0x19c3df4cdf9b56 0x23aa6d5c8eb19c3 0x1bac1954de180ce))) (q (q (w 0x37ee03b88ea8dd7 0x2b3a700c0650f81 0x203a730c345019e 0x1dc4744eb399b2) (w 0x2a2c66587cc9dc3 0x2a2c58987d09997 0x3b4c06787c49627 0x9742f74eed8a02)) (q (w 0x2c7e58f87ac8bdf 0x1f5a787c0690f7d 0x1dc4134f1380ee 0x3aa615d8ea89e53) (w 0x3af6105800f1d79 0x47279bc0650f7d 0xfd46494f3b86de 0x244c6bc4c938bbe))))) (q (q (q (w 0x3d061d98e8a9af3 0x3d263e083470f51 0x1e442afc5db0abd 0x50434583950d1a) (w 0x3d3e6748f4d876a 0x20b27a8c0771049 0x117c2f1482d854a 0x3d6e03b88429eab)) (q (w 0x130a7b0c2cf1ead 0x2e727b1c82d0e92 0x35ca7b3c4c30e92 0x13f40614f69854a) (w 0x158c3894f6b814a 0x1dc4084f6d8aca 0x1eaa7b8c8991edf 0x1dc44c4f7380ca))) (q (q (w 0x3dbe7b780cc9eeb 0x3327bbc3c31d15 0x161c3344f739ee6 0x279c772458b8b16) (w 0x3de60cd83d51dcb 0x3ae278dc13d1e35 0x210a7bdc00f1d1e 0x3b5a7bec14f029a)) (w 0x23aa76bc0090026 0x2ec08b4f7f8d02 0x1f03 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,117660227911766),(17,100615985504289),(32,65289410570967669760229521),(33,7822338328240803946633),(38,61662153550824910076674192),(42,16616688715103144019930474951534026758),(43,1121528814205796553),(48,16174940336),(75,14942159963120948469778),(77,465561775529117575319551556915063255744546),(78,282270278373146871828672757766),(80,15168258187),(81,534854176828936409132123234440),(92,7121258451956042801299),(102,1425454),(107,8892357580805304238225),(111,7674638254519522304135),(126,963870386419859607),(128,1026919683100868776),(136,833254452421148825),(141,16174932113),(151,163425615864559321056148537350),(180,61661120465599488792330378),(189,720663361889706119),(239,1121528809910419486),(241,80273610948643),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(251,14905419600110310195234),(252,873791246241448070),(253,873793445264703622),(254,873797843311214726),(261,107214464712872),(267,1441216206551318560),(268,10847144907794660253702),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(283,132506251952273),(296,132506251944081),(297,7896026205551489368087),(298,1342104577746755594),(307,837765199746654346),(310,123708951240849),(319,869296444452053046),(320,102816753836205),(323,401447),(325,792729753094529159),(327,8597223194668955984042),(332,963883579619328047),(333,16309199036),(335,122105197422654854925770786),(362,8855301948225745174700),(369,963883575726694431),(371,282280554095039643588122443794),(372,11289920815357093109778),(377,8965991420966902775942),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(385,62476170255734852596722090179832643650),(388,16616688722534411402086030355577626634),(408,837771247530205330),(416,74962330067183107373793433),(420,15839207605),(431,1121502422705299616),(433,117660227125302),(440,1116998273120780440),(442,1116994424628682904),(451,14362820694),(454,6973675491067398676618),(486,75264672261099652355055810),(491,16712081601),(510,14942313105852063088706),(520,3579060206902842753046),(523,15167496267),(525,75264524664629065682583746),(526,12027736550504451858438),(527,72543814286610505391489168),(531,127008023109834),(534,963883583378350214),(535,1035941177416278150),(536,1035945575462789254),(539,64684283546847403920375894),(548,16175014089),(552,181424519471114),(554,13893214353),(565,8265082710607321956496),(569,1067447680156934282),(579,13245271208861257801798),(588,2028478670243140771177216585777168),(590,8892357580805304344770),(591,8265082711157211136016),(593,1121528814205788361),(594,1540213),(600,616566986052641296725877211281),(608,1080987069898670224),(609,12987016787981905813536),(615,1085497268072161425),(616,1522279351851835410),(623,1089988771796639890),(629,113652751966364216383176756),(647,14430060743),(649,896316391606640786),(664,10671595553),(666,9187505488733838868674),(667,8412692696941886718105),(671,465561775549399984620713495498123246845983),(672,16712097980),(676,9187505488733100589209),(677,9187505493132019597506),(687,130306222153882),(688,111063292403859),(691,30226576963107594317611036),(703,23757471843),(705,1859799),(709,206716307021912),(723,1013416031648391321),(726,133056142303399),(732,64684283578377000633548886),(734,13282160193960348811304),(735,2434149150677748454006948261855266),(736,72846377841457033391915177),(740,1085473625619234985),(741,7627097171416228316220263823319101),(743,1117024664621465800),(744,1080992019110232232),(745,1117020816129196200),(746,1117024664621220008),(756,32946918352194336587268140),(759,132506319282349),(762,15237276345301798739990),(770,134156593733841),(779,13208395741161340067878),(782,93696068076206599713513494),(783,13208386727914704101446),(791,16308986013),(799,1675403390463148084),(806,1117027414004367540),(819,1020120928945452853645846184016),(827,134156257861819),(829,1121528812930728141),(833,26106282042),(841,14351864145614343323654),(842,1035945575932575878),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,279805884750272098667825020966),(849,3023169),(850,3514655),(851,3547451),(852,1860017436120989718),(854,3481873),(855,14647165183078376472610),(856,963849490866233375),(857,9187505493131147100320),(858,3449113),(859,3514649),(860,3547417),(861,792713258406576209),(862,3416349),(863,3383583),(866,9150593972441799458873),(867,3547423),(868,26576044090),(869,27381350458),(870,1026944423118971025),(871,13892796555),(873,10671538209),(874,11031603344631304355874),(876,1445681871819456550),(877,6936754982421794029713),(879,3481903),(881,3547439),(882,118209782210714),(884,3055923),(885,1589801458478759958),(886,11806461178467179749408),(887,6715317470896962609180),(890,3547447),(891,11806208971938969419793),(892,13872496542762075086873),(893,80273610948675),(899,12550660119),(900,3187015),(901,2028448957264014187361744988487686),(902,2810167),(903,16175087821),(904,61146942257473754413815136910865662018),(905,15052993570294320398402),(906,3219795),(907,819741997224288273),(908,3187019),(910,3318091),(912,8929070911221921120426),(914,3481935),(915,3514703),(917,8412728726838417309849),(918,3252579),(919,3318099),(921,6774572421017909044438524787998786),(922,1998957),(924,3514711),(926,1292563883072208918),(927,12323911273100780077126),(928,711649014735487006),(932,3023201),(933,846779546028187787),(935,1035908187906162790),(936,1089951383434608754),(937,1080944184179867760),(940,3023207),(941,3449191),(942,1400676665629884454),(946,1121502422235340957),(949,702641815480746012),(952,16308740243),(953,1116972981198831736),(956,3383667),(958,864777994169081873),(959,222109201236019),(960,8855301942176215605295),(961,2040035),(963,299616552525258930575983132742),(964,1859767),(968,136355885244595),(969,15838961803),(970,29319845686869884500394006),(971,122408203798455938494070850),(972,824246703410593939),(973,36574286156377732552261664),(974,1089984369185931311),(978,653098920910135345),(979,16308994229),(996,684627416971264024),(1013,9150670557827942441133),(1014,133606502006965),(1029,11806208973589243494429),(1030,1950089428668301334),(1045,1417373),(1046,111225344855148633803726895),(1048,819735405792378934),(1050,837749804301860922),(1052,864771402066083904),(1053,1445717610041311280),(1054,34156139261156903793066016),(1055,136905372598473),(1057,927821796849270862),(1059,963869287847886934),(1061,67706967152371988312096814),(1063,11806208971939305021472),(1065,4464634531228745654297),(1067,74962293182703809416765640),(1069,846779546229530781),(1071,65288783422205408773849233),(1077,1089988771796639923),(1078,75264044999737504878420162),(1079,1103488024195801248),(1080,8892375604000980631746),(1081,72846340947976033335353538),(1126,132506721845421),(1144,188022327369750),(1157,1035926881885814886),(1170,8264925050529462878257),(1171,200118431744044),(1172,869298093920878737),(1173,12322934001327489499206),(1174,1026940026280878283),(1175,13893189713),(1176,13893189833),(1177,1035907085977903135),(1178,3383655),(1179,2629919),(1180,1445673074652561430),(1181,1085473625686253728),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,69518842983037269615321177),(1185,36573843362457421347078166),(1186,9150666047626010296409),(1187,1085492869086150850),(1188,3547457),(1189,1589806406348177440),(1190,2941215),(1191,3449209),(1192,3088705),(1193,1445722008624889912),(1194,36574286156377732283760672),(1195,3088753),(1196,13577817012495402729561),(1197,3383599),(1198,36574286124867380446691360),(1199,299615645461932312132019552281),(1200,36574286124865180886564896),(1201,12986944725439260139551),(1202,13872496542763753201752),(1203,2892063),(1204,100949475365906288218857546),(1205,12550758446),(1206,8412728721340188074137),(1207,36573843430029008950460454),(1208,8855473062466563088465),(1209,8855148803293056737310),(1210,3481959),(1211,1720527),(1212,1933507),(1213,1062955627549466784),(1214,118211393175687),(1215,34156139369251542462447686),(1216,8412670175645416308881),(1217,12550791334),(1218,32946918275615548856664098),(1219,11142297321521979711530),(1220,11812519982),(1221,134706483790026),(1222,871613158451873708387380494358),(1223,3023151),(1224,11806425149669892284448),(1225,8855139778499468304443),(1226,10738720915),(1227,87971601784967),(1228,12987016787981636935697),(1229,1008911880251637793),(1230,123708951281809),(1231,123705729663121),(1232,11437526296992653131814),(1233,34156139369264188121284678),(1234,36574175493949131160223792),(1235,132503701938349),(1236,16174669997),(1237,837771247731761298),(1238,16375980203),(1239,123708011438230),(1240,16175136976),(1241,1026944423119028378),(1242,7626978365443625745080110658355225),(1243,16175087818),(1244,869297544836251801),(1245,103914385440826),(1246,118208238706841),(1247,963850593868234838),(1248,55314591967526261657600136),(1249,3514721),(1250,2892097),(1251,1085473625417785504),(1252,132506252288160),(1253,3449143),(1254,26296202859679909463449626),(1255,86322065752122),(1256,1008886590141939808),(1257,1040449725382910154),(1258,8412728721340187803801),(1259,12953428128),(1260,106113543651481),(1261,8412728724089973891266),(1262,8301989711202151415872),(1263,195),(1264,3383607),(1265,36574286156372784414244886),(1266,1445722008624758840),(1267,2629943),(1268,19647073926779507122053142),(1269,229),(1270,8302012230850764619936),(1271,3449175),(1272,2810143),(1273,26599578080260235488083990),(1274,3383639),(1275,3088727),(1276,1292563883072307222),(1277,74962329995116717645775028),(1278,7896026205551691227270),(1279,8301904128513366237320),(1280,26599578134329822517215302),(1281,869298093920985248),(1282,106114617548960),(1283,9150548936445525671993),(1284,9150593984536427307062),(1285,2892119),(1286,102815075917963),(1287,2941271),(1288,14315123807345938333762),(1289,132504104575136),(1290,1876156),(1291,10671571091),(1292,87971601784979),(1293,842261101920067731),(1294,869297544769192109),(1295,7121267458605139001480),(1296,106115422896282),(1297,29319845722916825340444701),(1298,12550660246),(1299,102816149790886),(1300,102815008735371),(1301,129755929600175),(1302,118209782218911),(1303,11677589535),(1304,127005875372207),(1305,3383631),(1306,29319698112943136233275424),(1307,127005875364010),(1308,2744607),(1309,8486340029205837258813),(1310,8929061886975671803965),(1311,13208413754460270542886),(1312,133604220297363),(1313,74962293209726508034556072),(1314,106115154436265),(1315,8486340030308973068315),(1316,869297544702107818),(1317,3481969),(1318,87971601817739),(1319,13577348635934461657136),(1320,13557538989),(1321,1080987070167130256),(1322,869298094390640792),(1323,11806208971939372072977),(1324,842270997188567071),(1325,716158662750707862),(1326,118208171557017),(1327,1035929631336022183),(1328,8412683687543608795336),(1329,103366643761203),(1330,103366642786347),(1331,720663362091008147),(1332,7651246166),(1333,102816753819802),(1334,12550668447),(1335,16616688732438838669006218255830958086),(1336,15168282794),(1337,1896143544348737592),(1338,13872496542212319518776),(1339,13872496542762679066649),(1340,55616823422433217888854151),(1341,16711041110),(1342,8053997654),(1343,7651115062),(1344,12953313437),(1345,114363102060679),(1346,1302675),(1347,1008893738108371040),(1348,1035927981598785687),(1349,1116976274834137143),(1350,1657421977235554384),(1351,14094393503),(1352,932353985255563403),(1353,113257751429198),(1354,16175087823),(1355,118208171557011),(1356,14430101639),(1357,10671570967),(1358,100615985512595),(1359,13208332681418425950255),(1360,127008828416202),(1361,16242229475),(1362,118211057279130),(1363,15167873163),(1364,15167496235),(1365,74961665682618988334882871),(1366,1695942),(1367,72846488503903778604712080),(1368,13872496541113814548536),(1369,16175087786),(1370,958573),(1371,932356185352691847),(1372,12550799535),(1373,1999089),(1374,14161272979),(1375,7084261359569871495198),(1376,16710811702),(1377,94018982895755),(1378,869289846577012881),(1379,36573843362462369484898329),(1380,118211057508499),(1381,1117027414004408500),(1382,151046518514938761147261861910),(1383,19647258430258388293386262),(1384,12617949363),(1385,1008885487811026975),(1386,14094393491),(1387,1933493),(1388,1433773),(1389,12685009069),(1390,11745444009),(1391,29319661219450040407744537),(1392,15839232117),(1393,117660361556054),(1394,74961296747737513472761911),(1395,55012028466727877189181494),(1396,16309387475),(1397,1661876646850478150),(1398,1103514963975757970),(1399,7121204408759574691976),(1400,132505044328583),(1401,8560329705973257461929),(1402,1445758842062897200),(1403,892989),(1404,102816283967647),(1405,108202661326189092844003375),(1406,1597594),(1407,1693488158186602552),(1408,1013416029702013078),(1409,132506252411087),(1410,14094557338),(1411,16376144059),(1412,16711852220),(1413,136903493427387),(1414,1657454966879428688),(1415,1080943079768596527),(1416,10551929453568162258970),(1417,1116998270905163831),(1418,116012101132438),(1419,864770298594459695),(1420,133605092835482),(1421,10671538323),(1422,8855301946026721869968),(1423,927847086018789423),(1424,74962293209726508034818248),(1425,9039931536143424225474),(1426,1103501219409182857),(1427,8412728726839155589314),(1428,7084401006900703273116),(1429,1855617744771940408),(1430,13872496542762007986201),(1431,6288294749438710112992674367979542),(1432,65288783422201560281809041),(1433,114363102093451),(1434,31435871654542306642878486),(1435,1693488158186733624),(1436,11745411211),(1437,119310971953353),(1438,1085491219147604166),(1439,8412728726289198473410),(1440,106115020226720),(1441,8855306449626147848336),(1442,74960522106096258303393944),(1443,8892357587952331268290),(1444,10738720907),(1445,9150598488137598763160),(1446,1013416029769162899),(1447,106115221528736),(1448,15101141152),(1449,15839469781),(1450,16624574910307145563291670),(1451,103366643654795),(1452,123705729695889),(1453,12987016787981636993041),(1454,102815075917981),(1455,1679514),(1456,1013412731167121555),(1457,13960339654),(1458,12986944727638752886809),(1459,1400655221998616608),(1460,819734300642893855),(1461,819750799357165599),(1462,26599578134303431016529942),(1463,10551929440923711389721),(1464,123708817023121),(1465,1999021),(1466,1013416031312666777),(1467,36574286084320138514333728),(1468,8855450584058294812829),(1469,103366643826847),(1470,1085495067438227601),(1471,1544788004408262688),(1472,29319698144468883111936022),(1473,869298094524833945),(1474,134702725243050),(1475,29319698112917294823981078),(1476,10551803340134145040406),(1477,5756068777307792465944),(1478,15168282826),(1479,87421443293329),(1480,10738720925),(1481,10671595665),(1482,15167996043),(1483,716157013416132753),(1484,10551929440373620023313),(1485,16926990841650492131721238),(1486,13577312604388730871887),(1487,26599578080272879938953242),(1488,12987052816778052313120),(1489,869295894494970001),(1490,1035925232752582790),(1491,1445708812606111776),(1492,106115221414045),(1493,132505111371921),(1494,869297544769020057),(1495,106115221397657),(1496,34156139337730741036646417),(1497,15101263953),(1498,10551929468962868559903),(1499,16175079631),(1500,96218610016391),(1501,299615645646426784365235789894),(1502,1013428677374058641),(1503,224305472954378),(1504,123709018054801),(1505,10551785325185745502233),(1506,103366643761311),(1507,133055268962363),(1508,1089975025887764626),(1509,10671570977),(1510,133055269994698),(1511,123708816728209),(1512,289712427268365160154757873716),(1513,1049444827861950624),(1514,117570471175457090184601610),(1515,34156139369260888311283782),(1516,13208413754460270772294),(1517,13960339595),(1518,16712098028),(1519,13960339661),(1520,96718234826095207838384153),(1521,1720525),(1522,8744783628215627874498),(1523,36574286156395326617550880),(1524,15839273117),(1525,3579060207452397232153),(1526,11437373169657520209951),(1527,100616052662425),(1528,73146911988722182323912850),(1529,36573843362462369485094944),(1530,16309387477),(1531,1657439569421598768),(1532,118208238706823),(1533,1851597),(1534,1445722007819452472),(1535,299615645461891771489036132384),(1536,596758433233301074223644999712),(1537,12507189738243388162054),(1538,6494033124652764766344),(1539,15839273147),(1540,74055413859582765645103136),(1541,72542670448848202592682128),(1542,1261651),(1543,679963),(1544,1540279456911024150),(1545,846837428314321341751721402390),(1546,26599578134303431016529945),(1547,1532077),(1548,1085473625619234989),(1549,1292568831210225696),(1550,15168258157),(1551,14295728282),(1552,12618009843415447429145),(1553,195614475623089176797392363538),(1554,10738720791),(1555,113650833504966254321401888),(1556,124531165881497916893757472),(1557,12655011418502538395680),(1558,16376094901),(1559,8929066404872709161106),(1560,100616052662407),(1561,127243907144476693860114454),(1562,299608089085196348100224221206),(1563,34155991687204313848217632),(1564,1288114707726852118),(1565,1695898),(1566,1695771),(1567,10552469903115632762905),(1568,15975812660786240938009),(1569,16711639221),(1570,1695815),(1571,1654811),(1572,9187541523577433555138),(1573,1974453),(1574,136355684122836),(1575,73148756757709544305672338),(1576,827042477460455760500823244872),(1577,8376882779706391007930357639594050),(1578,136355684122841),(1579,11806461196059701379097),(1580,13209463093723271061574),(1581,132506990485703),(1582,132506990485680),(1583,1950076232918056982),(1584,1704143),(1585,1504253408134668358),(1586,8296332496021207130562548075782162),(1587,103375628089503363965288518),(1588,869298093920854161),(1589,1695825),(1590,4464548965583463874585),(1591,14564368591),(1592,16242098381),(1593,1261707),(1594,1532043),(1595,106115422830746),(1596,8892357587952331145376),(1597,134706483789994),(1598,6774522901905032740218755923238930),(1599,136355885252787),(1600,8929188018558074085530),(1601,12953542773),(1602,12618099930801560543254),(1603,12618036865563303231567),(1604,103366643826845),(1605,1540347076943732806),(1606,1860102650487038022),(1607,8892357587952532471968),(1608,133055269953741),(1609,8707890147764991549640),(1610,9150675057028315545794),(1611,1017924578943811722),(1612,16376103085),(1613,16443416783),(1614,569517707961641409315949715604),(1615,65591162523119250050326668),(1616,1117025213773193430),(1617,123616834470152191827386402),(1618,106115422896298),(1619,869298094524833937),(1620,8855486620551492485288),(1621,1085497268072095913),(1622,819754099772031030),(1623,1661881594719895584),(1624,34156139369260888915304480),(1625,12987052816778589241376),(1626,127007486197895),(1627,14295449747),(1628,127007553347719),(1629,136355684163789),(1630,15237406969485557424159),(1631,1080943082922696735),(1632,118208171556999),(1633,34155991763778151360233489),(1634,846779546028163211),(1635,299615645461932311582263738393),(1636,133604555571347),(1637,1116992773347090489),(1638,102816284008602),(1639,819750794995089425),(1640,873792346357121158),(1641,133606166577322),(1642,106114617491601),(1643,102816283836555),(1644,927841582420713503),(1645,819741998902067247),(1646,819750794995089439),(1647,1080977169931051089),(1648,1089950282311917599),(1649,102816485294234),(1650,819734302320672799),(1651,123708950970513),(1652,12550750365),(1653,15839223965),(1654,927841588460568607),(1655,132502896590993),(1656,103366643802266),(1657,133056343654570),(1658,10671562899),(1659,1035927981598785670),(1660,16376045747),(1661,109413152407687),(1662,1654931),(1663,123705729720474),(1664,123707608785053),(1665,14564368538),(1666,1121502422705283232),(1667,1094478076094881962),(1668,6899902026121131114550),(1669,106114214731921),(1670,6715335506192099229750),(1671,869298094323531929),(1672,106115020071065),(1673,7158160955549053804682),(1674,819708464468508697),(1675,109413622153383),(1676,1450157),(1677,15532703509397612847192),(1678,869295894964723857),(1679,927841582420713489),(1680,1040428282691272873),(1681,103366643761299),(1682,1085497266528559277),(1683,136355885244596),(1684,5829873742162616893457),(1685,96218676338727),(1686,1103514961828012178),(1687,1661885444017373222),(1688,8929066404873044705419),(1689,873796744135131270),(1690,1661894790738673720),(1691,3367548648892260790728930442054176270729756678),(1692,7896075758342134489233),(1693,873794544776331398),(1694,1695939),(1695,11806208973588706598929),(1696,7932816107608877383704),(1697,15168299178),(1698,1445686270402904102),(1699,1008919575893114927),(1700,13557293213),(1701,824246703410462806),(1702,1657439569421631536),(1703,963870386017198219),(1704,824246153319104598),(1705,8486511180284925698087),(1706,8966144552701491953818),(1707,1360178899908419626),(1708,100615985512601),(1709,927843788424085562),(1710,1080977169931173935),(1711,86871082917935),(1712,113260302041135),(1713,13577312602188029632529),(1714,1008919576832639023),(1715,12617969311018801094687),(1716,1008923974476701785),(1717,7600896314770914394139),(1718,8855274911783164182555),(1719,26599578134316075467399194),(1720,7600923311624432263215),(1721,927847086958313519),(1722,124825834094778407486939215),(1723,8929021365024385925136),(1724,1089970077414260850),(1725,12953542765),(1726,8412584591307564245127),(1727,73147133340642768407642226),(1728,837768498281513018),(1729,8412526042313250930856),(1730,851283145722814619),(1731,846779545692659851),(1732,810742502202261534),(1733,864790096045736000),(1734,102815008759955),(1735,864791740279365696),(1736,7084391984856363483200),(1737,102816082665626),(1738,8486466149785069477952),(1739,1094480267869478976),(1740,102816753819818),(1741,101716571013289),(1742,8929066404873380405418),(1743,11745468582),(1744,1117025214175502509),(1745,15168135341),(1746,15168037037),(1747,963883575726694417),(1748,12416573609),(1749,1089984369185931295),(1750,123705729687702),(1751,6862891410292029530137),(1752,72846340947976033335263408),(1753,299615645461932298936269348881),(1754,927843787483856943),(1755,36574175471427282584936465),(1756,16175136944),(1757,8301958174457740894356),(1758,819734302320672815),(1759,7158142932354115649670),(1760,118210050646151),(1761,136905507045564),(1762,7600878270131204579382),(1763,53199082463666751790989448),(1764,869297544769216672),(1765,12617982133),(1766,102816485359786),(1767,96768768680071),(1768,127005338452103),(1769,124258371461295),(1770,102816082485383),(1771,842269348324434055),(1772,1121502421899878560),(1773,36574175493945280184918033),(1774,127005405601927),(1775,788223404620783751),(1776,1089984367171985425),(1777,8412728724089973784721),(1778,96768768532615),(1779,8892141388779454971934),(1780,1286283),(1781,13577348635934797389872),(1782,111225640025577860217970735),(1783,8892141388778314014750),(1784,106115422945456),(1785,111232981829703800906448928),(1786,7490215850328657715346),(1787,136905036882101),(1788,133051510644766),(1789,1089984367172116511),(1790,8892357587952599728322),(1791,16376537276),(1792,1116971880478531615),(1793,14094393501),(1794,16376045725),(1795,15101190289),(1796,106114617548970),(1797,9150422813659485626426),(1798,83568655515672),(1799,9150404799260976144438),(1800,1117024664621293736),(1801,74959009283906837427200087),(1802,716156463526002742),(1803,1117015863091470423),(1804,87421443252359),(1805,5829855740962542395422),(1806,869295345208991904),(1807,869295345141883040),(1808,1080981022584717456),(1809,873790147602374790),(1810,1117015867252736089),(1811,824239005419749462),(1812,8929233021562488823895),(1813,106115221545133),(1814,11812593837),(1815,824245599737683998),(1816,11812593803),(1817,6936750478822166659216),(1818,8892199937224012447774),(1819,1085491219281461295),(1820,127004197142558),(1821,15637799081),(1822,7932942225441410826326),(1823,255044967790932805512935505942),(1824,134702725243055),(1825,8855364996965891448886),(1826,7121262966551994310710),(1827,68009198616286143462899766),(1828,68917073721255315042222240),(1829,12987016787981637378080),(1830,9039931528996330160309),(1831,837756402579759239),(1832,8707727996186025885852),(1833,123709018071185),(1834,74960522106096258035064984),(1835,8412584592956764577964),(1836,1860114746121437222),(1837,869298094457921712),(1838,13208337187767973437478),(1839,64684652639368610373615632),(1840,26296534923593984359268377),(1841,16175112368),(1842,614091105974070521880817033383),(1843,824246703410618515),(1844,7084252339176946802713),(1845,873790147669516422),(1846,7121294487350735519774),(1847,8855450584058294812816),(1848,824246703410593945),(1849,1062973769357050028),(1850,8265069165717538734161),(1851,1695945),(1852,9150675058121249792105),(1853,68915929865478614002499718),(1854,1026926829993599151),(1855,1116991675178483832),(1856,126458200187019),(1857,68915892985504014513070252),(1858,132502963740841),(1859,72845492303137862524829848),(1860,16174817467),(1861,16174776493),(1862,124806650757288),(1863,8412557571359201657000),(1864,564559297457987292910505246854),(1865,8929151952371149840465),(1866,616567892894588976283856076968),(1867,9150548930945954291766),(1868,13872496542763753201720),(1869,123615100178952994481725446),(1870,13557522589),(1871,58337570707438628175487006),(1872,153824247165813226898073070772647151149090),(1873,100617126535303),(1874,299616552525231908976138125329),(1875,5829819707764255350814),(1876,100617059377297),(1877,13208413754460270772262),(1878,7600770183740147687454),(1879,123709555220633),(1880,1013416031379914905),(1881,927841589400092719),(1882,4464580488031405129753),(1883,8375664084311025746090),(1884,102816485359770),(1885,810742502202212376),(1886,1026919682631098536),(1887,927840490828922958),(1888,8486430115490425069607),(1889,7600716159789226647569),(1890,837768498281513075),(1891,1089973374204067974),(1892,98967590600851),(1893,133056343523430),(1894,963853886832238615),(1895,1008905284121591904),(1896,684626314707345437),(1897,963870386016215063),(1898,1008885483583037465),(1899,8412526040113757683728),(1900,106115221594272),(1901,9150620988537844391975),(1902,1089957980906864687),(1903,1116979578671136815),(1904,1080977167783157791),(1905,1094476967924981783),(1906,11843201539279130247199),(1907,10551803352778528759833),(1908,869298093987979409),(1909,12550791337),(1910,6715326495140123959319),(1911,931039112868091513011654033446),(1912,102816619552903),(1913,1360181098931675174),(1914,11806425149670160719904),(1915,87421510426759),(1916,11806208974138932191257),(1917,11437247068317056942099),(1918,279794095952431733781381193750),(1919,9150688561780017922200),(1920,869298093786661009),(1921,11812552750),(1922,123708011438234),(1923,963857191340261423),(1924,963865988373282902),(1925,133055269781590),(1926,64683435023644910116978774),(1927,1089950282311917615),(1928,12550791325),(1929,927825089276403736),(1930,91284893901607603404111910),(1931,12550791207),(1932,123617129618052973334986786),(1933,7896048723000072126550),(1934,117661367976014),(1935,846779546229514387),(1936,963881380193812566),(1937,127006143865007),(1938,963832449174519889),(1939,1695891),(1940,1089957978893312047),(1941,1950089428668399654),(1942,10671595673),(1943,8892294512816187367510),(1944,11745443889),(1945,15839371434),(1946,16174915754),(1947,1089950282311655455),(1948,68917073626653331433922705),(1949,75263602025642968384438408),(1950,963817603619627039),(1951,1013428677374107801),(1952,16174768301),(1953,720663362091032723),(1954,7896075762190894997590),(1955,7896075754493575372886),(1956,9150404794861318774800),(1957,15101190349),(1958,136351992602781),(1959,16644530333),(1960,1080950779504353327),(1961,1974389),(1962,15839084683),(1963,132506654736553),(1964,134154780803158),(1965,7600716159789226647583),(1966,1999053),(1967,1693488165703065656),(1968,132506654679185),(1969,279807093454708262015361998880),(1970,1974460),(1971,34156139369260889183739936),(1972,7600923336365792698415),(1973,1103480875222524053),(1974,123314123386407213708361757),(1975,837765198806376506),(1976,927843788423381039),(1977,837765197866680351),(1978,927843781712404511),(1979,16174653597),(1980,240186664156269352916145717279),(1981,68915671624570731414896779),(1982,927844337978490958),(1983,133054732025915),(1984,55617266144289887205113992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575636,get4 s2575636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b1a7c1c065002d 0x3b1e0058011002a 0x217a7c2c65711cd 0xbbc78f485f86c2) (w 0x69c0d787a09e3f 0x3e2607187409f0f 0x26a532ca651341 0x39727c5ca3313ea)) (q (w 0x147c3374e5d8422 0x10542ce4f8d868e 0x3e460bd87529f1f 0x23b2377c6ef100d) (w 0x4827c9c881068e 0x4c3b54f95817a 0x36027cbc00f0012 0x2e5a7ccc3c30782))) (q (q (w 0x4c3a94f9b8266 0x1fe2009c00f0012 0xfd464b4f9d834e 0x324a7cfc3f90022) (w 0x1c2a649c40d0be2 0x63c3f944c98992 0x3e8e34088929f43 0x3af27d2c13d1071)) (q (w 0x63c3f84fa784e6 0x3eae1de8e8a9f53 0x1eea7d6c0771045 0x3a644544faf80d2) (w 0x3a327d8c8a3114a 0xb347d9c3bd0772 0x63c0cc87a09f6b 0x3d467a888e89f6f)))) (q (q (q (w 0x2262753cea71049 0xee46874f6f9ede 0x80410282d69a1f 0x3edc69487a29f73) (w 0x3ede0c78b889a53 0x7e27ddc18b0ff9 0x330a7dec3f508be 0x1e8c40d88290a3e)) (q (w 0x3c027dfcea7104a 0x32fc4124fc18756 0x3f1616383e09f87 0x3f1e3f181ad1175) (w 0x3f260cd81950fa1 0x3f2e0cd81ad0f89 0x1f0a7e6c13514d5 0x1fa27e7c195031e))) (q (q (w 0x3f3e7e787c50342 0x76a7e8c5eb1955 0x3f4e1f183e105a2 0x3e12009c90f0025) (w 0x2d942b183030b6a 0x1a044a7874311d6 0x1b0435f84950926 0x23b46b58fb7170e)) (q (w 0x226447188c10ff2 0x3c4c77080cb00ee 0x3c4e20a89189dc3 0x3e163eb852f11d9) (w 0x22a27eacdf91021 0xb147744fd78a5e 0x3f6e75e8ca49fb3 0x3f763ec81ab0f69))))) (q (q (q (q (w 0x1e8276bc7b91dad 0x3b4676887c30356 0x3f7e75d81a11f2d 0x22e27ecc3bd1fb1) (w 0x3f5c3e74fe18b6a 0x3e1424689449faf 0x3f8e2b4856d0ade 0x3f960cc81ab0f89)) (q (w 0x3f943d181950f3d 0x271e1ad89c69fcb 0x1ffa7f3c135072d 0x3f7e7ef8ebb0342) (w 0x1ecc4748db711cd 0x36027f4c7d711da 0x1dc4574feb86ae 0x3fbe1db8d789fdb))) (q (q (w 0x329a7f8c1cb169d 0x1dc4734ca7877e 0x3fd63408f749fe7 0x27d46094ff79bf6) (w 0x2cb43c787850d8e 0x304e065868b0c72 0x2a8c739c5eb1ce5 0x3faa7fcc65f1f56)) (q (w 0x72c3408ca713ae 0x3fe46b08dfb1dc2 0x14840ca8105050a 0x325a770c65b0caa) (w 0x1e2422c8feb9d02 0x3fee28082850cbe 0xd5c7e94ee19dc2 0xe4c1ca8ebd0282)))) (q (q (q (w 0xebc50a8fab1d1e 0x1b0430c8d1a9fa7 0xe540918b6f182a 0x285460b88ed1d1e) (w 0x239c4748655075e 0x14840ca865f00ee 0x3b847e9865b1bf6 0x31827fec569020a)) (q (w 0xf8c16b8fff810a 0x179475e83571cb6 0x285422c8789182e 0x3f4c7fe9001875e) (w 0x3b840828569050a 0x3f4e6258ebc9dc3 0x28547d58e8f0726 0x3fec7fb4ffd875e))) (q (q (w 0x307c4354ff78cb6 0x21ae0a08e03072a 0x37c41f182cb03b6 0xd6c7fb83af0cb6) (w 0x4142b485011dc2 0x3fde0e58ac49dc3 0x274a61cc6c71871 0x11fc6b04ffb8906)) (q (w 0x23ac24787bea007 0x198432a88faa00b 0x402613285e4a00f 0x3a427e2c3bd1f89) (w 0x3a46007820b0012 0x17267fe835b0b91 0xa143c48fab1ce6 0x402e29790069ffb)))))) (q (q (q (q (q (w 0x2b4264cc3bd1931 0x1a32568c2f90772 0x35e2806c3bd0be6 0x1984785500f9d8a) (w 0xd8a808c65b1dc2 0x5aa1b1c3210cc2 0x198417150138396 0xb2c80042e39dc2)) (q (w 0x37c414b8cc30f6a 0x211a80ac8f7050a 0x305c80a835706b6 0x401c47a88f70b6a) (w 0xb8c805865f0cc2 0x6547708ffd2022 0x204432d8df885c7 0x1d0a770c2e31bf3))) (q (q (w 0x35d624685711aea 0x198440d90011032 0x16d466187a30596 0x37c414b86551052) (w 0xebc1f18187104e 0x3b8432d85c9104a 0xb8c32f8823050a 0x36222e4c2e31c5e)) (q (w 0x17241ab835b182e 0xb5a171c2e31dc2 0x11646b045c984fa 0x3b8601f8aee9c5f) (w 0x16d424b82a70c05 0x11643308fea9ffb 0x19c3e04feb8cbe 0xa9c661500791da)))) (q (q (q (w 0x37ec3408f70a017 0x197c55182851fd6 0x1ac27f5cdf90cb6 0x7bc2f250118a3e) (w 0x3e5e3ff8f96a02b 0x30647478fd31949 0x1a327e9c3af142a 0x37c41428fd30b92)) (q (w 0x179280bcfeb075e 0x40442b84e2f9c5e 0x24bc30087751386 0x38bc2ed8d61197e) (w 0x195434685e71c02 0x196c32f8aa30cc2 0x37c414b9017059a 0x3fac1d783e3030e))) (q (q (w 0x1dc80087d6997f 0x32fc0e882d10596 0xb8c1428df107c6 0x3aea65fcfeb075e) (w 0xd5c1ae835b182e 0x32fe7f582e3197e 0x3f4a700c35d1d3d 0x3efa717cdf1059a)) (q (w 0x195441485b50cc2 0x38bc412865f1046 0xd747008bad1a52 0xb8c7f58cbf0f8a) (w 0x120c23f8cde85c7 0x1f3c290889a997f 0x2b0e56182669c03 0x24ea74fc1450f31))))) (q (q (q (q (w 0x1a4476493b8776 0xa0c2394fbf8f82 0x11ce18e8f6a8507 0x35023c0c2850f01) (w 0xc847764d4181d2 0x3dae1da8f989ddb 0x372a71ec5011c79 0x6c47a14f998626)) (q (w 0x3fae0d98a4c9fa7 0x290a439c40b10e5 0x161c2df4a439cc6 0x39be2798e6e8b7f) (w 0x3ce22f4c5890bd1 0x7a45374f39838a 0x21ae1da886a83d3 0x26f2181c58b0605))) (q (q (w 0x70c5a6458b8376 0x21ce2008872937b 0x40205cc1b50171 0x29242f083930b22) (w 0xa0475e83929493 0x7ba140ce630666 0x614199c0f501e2 0x1dac0d087c894df)) (q (w 0x40060a586e4969b 0xebc1ca83370309 0x4046171814b05c6 0x3f6a80bc2771d79) (w 0x19343454fdb8202 0x406e2da8cc2a033 0x228c45487ab054e 0x3ff448d501d914a)))) (q (q (q (w 0x292c3df891f1246 0x337c2b887470d02 0x197c80e855d08b2 0x404480ec2851ff2) (w 0x6ec71281bf030e 0x179280fc56905c6 0xbe419d82211f7a 0x403a17cc2010f12)) (q (w 0xbe416b83e10772 0xa140a4814504ce 0x407c0bc81bf2022 0x403a80fd00d05c6) (w 0x407c1ad8357201a 0x32ec726501fa022 0x407a726c2090d16 0x407e80882851ff2))) (q (q (w 0x2b42810cbef1c49 0x39c0bf833b014a 0x8ec1228ed1143e 0x287e1f38ba90596) (w 0x5147de80f505f1 0xb2c80e8aa7192e 0x403c17182850f12 0xf9c808900d1586)) (q (w 0xa142b482e32042 0xbe680f83e30772 0xbe450f8bef1fbd 0xb8c5d483e30772) (w 0xb8e806901f2022 0xbe61ad8357201d 0xb8e808900d05c6 0x287e1dc8fb91cb5))))))) (q (q (q (q (q (q (w 0x3872171c65505c5 0xd5c76c4ac38596 0x198432d82e295a3 0xcdc66b89d085c7) (w 0x3c60bc80f501e2 0x157a19bc6811139 0x52c60f8bc509be 0x8ec078833b05de)) (q (w 0x269419e8df10b92 0x241c1d7868d0bce 0x249447781bb1c2e 0x70c481893d037e) (w 0x70c48283370cbe 0x3c4744833681e3 0xb8c0e18285120a 0x3ab441140f18cb6))) (q (q (w 0x2496292879e8abf 0x179c6f549a58f82 0x20a475388250d1a 0xf741404e1d875e) (w 0xebc717835b06ae 0x253c25289648503 0xa044128e1d0ede 0x20a41d7865f1046)) (q (w 0x3876171881d03ae 0x3874717c6811021 0x20740ea87c50a4a 0x209c40d882905c6) (w 0x2b4a078c65b01e2 0x2ab44704ad385c6 0x238270ec40f082a 0x141c03b873b1882)))) (q (q (q (w 0x38943ed80cb1c3a 0x197c4808ad303a2 0xb8c47780f1030e 0x15cc64d8e2095a7) (w 0x31063458acb0c9a 0xa141d78281143e 0x1eaa140cad303ae 0x38763df8a1f8d02)) (q (w 0x131c72dc97711d5 0x3ab634087ce9d4f 0x19470e4fdf8fca 0x3c456981d70502) (w 0x15da078c6550cb6 0x226a140cb4b097e 0x6443d04ad39c16 0x2e2e5c587c4a023))) (q (q (w 0x407641281891005 0x407e2bb892d1799 0x4042810c3b707bd 0x31e2808cb8b0312) (w 0x2412811c5750a8e 0x409e1719025866e 0x2d4480f8c6f0501 0x2b0c10190270aea)) (q (w 0x40a607883e3075e 0x205a4fdc9fb0aed 0x2c00880151f06 0x27fc2a6854713f6) (w 0x2b0c12290291d5e 0xf8c1d7902707ce 0xef480780f115a2 0x3c456883e3075e))))) (q (q (q (q (w 0x405c7478ca493f7 0x2b0e50a868d0be6 0x3e0e2ba8acb0d15 0x27ec1ad8ac3204a) (w 0x2b0e0788ad105c6 0x2b0c1d783bd201d 0x3c456889fb06b6 0xb8c7c18ece93f7)) (q (w 0xb8e56889c71426 0x27ec17183af1ff1 0x3c632a80f1050a 0x3c2171c8f11189) (w 0x255c4b240f18cb6 0x86c51349579bd6 0x27ee17781f0938f 0x2922561c0eb0675))) (q (q (w 0x147c44e4a4984c2 0x14943f04f839136 0x147c68d4ff991ea 0x1edc7dd881c9a37) (w 0x3c40664fbb9a52 0x280e1dd8a0281e3 0x1ff280ed01d0fc5 0xa9c3dd50278312)) (q (w 0x19c3dd50299232 0x40b61598e2ca057 0x209a7d6cfad11cd 0x13642ac502f80ce) (w 0x1f940c48804a063 0x3c633080f0a067 0x403452482b9138d 0x196c0788aa3075e)))) (q (q (q (w 0x1fa40ce87a2938f 0x228a524d0111716 0x2e2e45488a52036 0x1a0448f8e791985) (w 0x29148074b8b9716 0xa5c522c3e10772 0x40467158e1d1716 0x70c0df81bb1c4a)) (q (w 0x40944e380f1030e 0x403a81ac9c70386 0x40d456883e70572 0x196c0788e2b138e) (w 0x3b3c6d987b89c57 0x4c73f8d831216 0xcf4078900d1d76 0x61c1ad835d06ae))) (q (q (w 0x38ac1ee81bf0386 0x1a0432d8d789d77 0x3aec50290359b02 0x271c715835706b6) (w 0x147c767435781e2 0x228a715c8471cfe 0xafc5224ebb8d02 0x3c41ab900d03b6)) (q (w 0x2e2c8124a45938e 0xefc1f082971c3a 0x38940c38a45194e 0x40344e382f9138e) (w 0x207480d87a285f3 0xee47414a459052 0x1a044524b8b87c2 0x409280dc91f1d07)))))) (q (q (q (q (q (w 0x7441ae80f12022 0xbe64e3818705f2 0x248447b851f1205 0x404634088a886bb) (w 0x2f1c7c150379246 0x2f1e81290370a3e 0x255a17cc9c705f2 0x1a2c31c868d0bce)) (q (w 0x2e2a81cc29707b6 0xf646094b8b9142 0x2e2a609c187067a 0x2e2e34088a32072) (w 0x4a45b680671d4d 0x304c5c588a7100a 0x3f7c0e781870196 0x3f540eb8e1d03aa))) (q (q (w 0x271c81b8f0b2036 0xbe4806835701e2 0x40dc2928f0a86af 0xbe40ea83571fbe) (w 0x3e0c45442f9938e 0x2e2e03387aa86af 0xf9a17cc65b05f1 0x271c8074c138572)) (q (w 0x2b440788a051c3e 0xc0a17cc65b05f2 0x198417c49c7929e 0x36847318e5685f3) (w 0x3c617c80f10582 0x3c217cc3bd1e01 0xb2c1ef40f18cbe 0x2b461aa8bfe877b)))) (q (q (q (w 0x1d3c41c87530f92 0x3f247e588129c3f 0x8be11f822e9caf 0x398e0c38a6d1cad) (w 0x58e04681630115 0x1e62753cf690511 0x3f843374f018286 0x1d144a4894f1322)) (q (w 0x1f227b4c5710e9a 0x51c6c89039835a 0x3c0472b81870302 0x1f3a780c1871cae) (w 0x286a81dc893035a 0x4d4738503d8372 0x69c0cd8803104a 0x410622c8694a07f))) (q (q (w 0x410e1cb83b31ef5 0xed43a58f1f1071 0x411669e8d3a9e3f 0x22ba823cc751071) (w 0x19844588d751e4e 0x196c45e90472093 0x1f4429788b90b6a 0x395c6c88180a08f)) (q (w 0x3562823d047030e 0x1b3c7f64d599b22 0x196c45e90491072 0x3346ac88130b6a) (w 0x53441c4d599172 0x2cc26accd59029e 0x96c7bd4b3186c2 0x363c6ac425ba086))))) (q (q (q (q (w 0xbbc5ab81f09ab3 0x1fcc5abc3b5072a 0x22b47388813031e 0x4e47d24d8f830e) (w 0x3644409818f0fe6 0x3c48238d591b1e 0x402c1aa879e9ab3 0x3da26c7c5b517fe)) (q (w 0x363c3f0897106aa 0x363e2f3868e92e3 0x2326c8c0ad15a9 0x77416a83770492) (w 0x120c6c881850676 0x270c1448571041a 0xf4c37e870512b6 0x93c1ce83b512e2))) (q (q (w 0xe6c75c839504ba 0x3c463a8e1f05de 0x3346ac82a50ad2 0x53c0a68e1e85ab) (w 0xb5606680f105aa 0xb5428f852f1c19 0x2d743e142d58642 0x61c0d381ad1cae)) (q (w 0xb566ac80f105aa 0x37b21bbc4151469 0x7ba4b8c965156a 0x2d761cb839505de) (w 0x15c4246845911cd 0x292c4e1855d12e2 0x1c043818705129e 0x2bf45ae839d07a6)))) (q (q (q (w 0x3346ac82a518ea 0x210a6c8c14f12e3 0x19843a88d752082 0x1d3c2da865b1c4e) (w 0x25c64b88d91029a 0x355a077c0ef086d 0xd8437e833b12b6 0xecc1278ebd07a6)) (q (w 0xe6c75c88f3073a 0x54177866116ba 0xa9463980ef1c4e 0x147c16a80cd1ab2) (w 0x53471340ef92e2 0x25c428f80ef029e 0x1fa440b8b5681df 0x69c0c382d51ce2))) (q (q (w 0xb566ac80ef0336 0x4f60a3813d0fd1 0x1daa21bc0e71f11 0x1d024b8c143026a) (w 0x4f44b887e90272 0x3bc0d3819b05aa 0x176c34340ef9ab2 0xd545bb86390aba)) (q (w 0x4f636c83d28273 0x23a420a86bb1469 0x2c3c67e844f08b2 0x8bc5af805d027a) (w 0x38c19d820d174a 0x3af409c87e306c2 0xe741da83b3049e 0xe6c75c88f706ba)))))))) (q (q (q (q (q (q (q (w 0x54177866116ba 0x3342b48c750ea6 0x246448780f11176 0x5343a940e381de) (w 0x38c117c14f0273 0x40fc7e340e381de 0x3bc45d80e3030e 0x32bc30140e381e2)) (q (w 0xb567bf889881df 0x20e219dc51f06c5 0x22f21b0c0f1153a 0xd846b986811992) (w 0x3c441c8893019a 0x45a1b0cc7301c6 0x7f481a4363838a 0x325a0fdc1f903f6))) (q (q (w 0x196c55186bb88b2 0x1a0432d88ea8db3 0x123436c89719132 0x3342da82a501de) (w 0x13742ad4b578676 0x1d3c340891b174b 0x31cc0718b571146 0x10dc0bf4b5786c2)) (q (w 0x3f5221bc7c90e82 0x1fa4657c7990ee2 0x66c0d684370f32 0xd845ab8187034e) (w 0x22f21b0c0e318e6 0x1e6644986810cb6 0x1fcc07381a10fa1 0x2d5e0c381330306)))) (q (q (q (w 0x25c2664cfa11025 0x3bc241848d08fa 0x1e6402882a50b6a 0xd8407880cd01c6) (w 0x13647408ff292e3 0x208c34085591236 0x52402889711146 0xcec1b080cd01c6)) (q (w 0x271c380497181c6 0xe8c51183d30ac6 0x226446087f90d02 0x7ea36cc5b50db2) (w 0x1b6409d81fb93be 0x3bc2468493092a 0x3eb236cc2a50b6a 0x1d3c058814512ee))) (q (q (w 0x25c419d80cd0db2 0x3c407183610f32 0x4cc07387c28db3 0x271e09f87e892e3) (w 0x25c64e389710305 0x271e09b81450ed5 0x271c3a0813b0fd1 0x69c0cd81ad12e2)) (q (w 0xd843cc86d9030e 0x247a1b0c0e301e2 0x1b6645286810cb6 0x3db2071c36101c6) (w 0x96a1b0c4c31946 0x260c2f0821b0b22 0xe6c1788aa304be 0x196c48d425b84be))))) (q (q (q (q (w 0x2e52178c8a30d02 0x2ccc473497184c6 0x17fa4e3c483091a 0x17942f3857d1a5e) (w 0xa5414b820d0bc6 0x13c02885b50522 0x20f2511c0e318e6 0xa442f38a3b052e)) (q (w 0x22e44e385e3027e 0x144027814f1446 0x14607180f118e6 0x9844e3c2ef0735) (w 0x7c40f7839a9447 0x28d2599c1fb15fa 0x123420a8cb1082e 0x34be3408898972b))) (q (q (w 0x2a8c8208b9505a9 0xe1c28f865b1aaf 0xbc26acc5b51446 0x2ccc3308d591446) (w 0x3df26acc05101c6 0x9845ca85e508b2 0x16d40f989bf0a3e 0x7ee3a7866103f6)) (q (w 0x196c3308d57070d 0x534178833b0b6a 0x38c0288d5903f6 0x69c0cd87e880a3) (w 0x10da178ccc903f7 0xed478f874b0336 0x3c04011810505e2 0x66c40c433b830e)))) (q (q (q (w 0x66c4114437915e 0xed45ae474b9172 0x69c0d687c2972b 0x2d5e0118b570266) (w 0x332641c819b0e81 0x51441c80232071 0x2d5e0c3818116ae 0xcec3cc819b1bf1)) (q (w 0x66c3cc433b801a 0x2ccc00a8b95195e 0xcee17881870676 0xcec09f813b1991) (w 0x3c40288b5705e2 0x96c36c405181c6 0x1b64511875284b7 0x38e02880e304b6))) (q (q (w 0x144071822f0db1 0x1a746318bbe80a3 0x1bc20a84c312d2 0x28cc4e1904111da) (w 0xf4c10986fd0e0a 0x216443b82a5027a 0x23c47d891d11b6 0x288c1cd824f0ee6)) (q (w 0x23745ae82ef073a 0x3c445f8c730ee6 0x40da071c0511242 0x31cc3b980e3174a) (w 0x1dca071c66100a2 0x38c028814d029e 0x38c32d903681c7 0x3fac3b940e380a2)))))) (q (q (q (q (q (w 0x201c3e088291cce 0x61c0d381af0336 0x3c402888bf01c6 0x17941fa81f080a3) (w 0x38e51182610736 0x10320f8c3530ded 0x9d4745421390ae 0x96e739822f9566)) (q (w 0xbbe55982751ce5 0x47219dccc516b9 0xc4467c46f78a6e 0x2aec6258d2690af) (w 0x10f4220811c90ef 0x11066ca88ae887b 0x21de02888770ab5 0x4052511c49d08f5))) (q (q (w 0xfd40f74b3393be 0x17ac5598aa70bbe 0x1445518877029a 0x2d7618983c496af) (w 0x312c346813b0789 0x177c3f583f503de 0x17ac559825b154e 0x1440788aa316ae)) (q (w 0x1daa3f5c65b10ee 0x1a0445e476b834e 0x6943d648779126 0x22da5abcf870fe6) (w 0x13225cac8210336 0xf1434544c9899a 0x6125b9cb73099b 0x10ac5514ba581ea)))) (q (q (q (w 0x1422c8aad192e 0x325e0ad868a977f 0x1f12657c42b1559 0x1f5a662c82515a2) (w 0x53c2ae4cf98326 0xfcc1fa847a9aaf 0x32de0a28cb688f7 0x3566204846d1799)) (q (w 0x163e2c785910c19 0x15626bac4db15a9 0x11bc62a4d9188be 0x20f26cac53b164e) (w 0x142c5f14df98bce 0xe3c3464e27964e 0x114c5934e678bc2 0x116c6ab445387ea))) (q (q (w 0x3c061588c369ce3 0x2c841f985ed164d 0x14e422989d3167a 0x3bb412943f39606) (w 0x17b61638ebc84a7 0x1e7a4e9cec3002d 0x13645f14b3d8346 0x14cc4f58c95164e)) (q (w 0x3bb60748b8e9d87 0x1e8278fc5250fad 0x1f0a7b4c19f0352 0x5246394b3d967a) (w 0x3dee55e84de98e7 0x224046827b00b9 0x3df60de857484f7 0x1d427bfc1c30ae9))))) (q (q (q (q (w 0x193c3904f89941a 0x243c46a840c9f43 0x3e9635183ce921f 0x2d62060c0a70181) (w 0x16442ef4fad828e 0x3da459e458d8b1a 0x1f3c0cf87f0967b 0x3f1e589887a9ed3)) (q (w 0x1e8281ac0670f41 0x33281cc197031a 0x7345c5503f99aa 0x1f6c76a881ca083) (w 0x10dc4704ed59fca 0x22bc0d787b2886f 0xedc6824fe591c2 0x410e16187ac9a0b))) (q (q (w 0x1fcc3e881891025 0x41260c987c2a08f 0x24e2825c1931159 0x1eb2826cef90192) (w 0xb346ec504f80ce 0xcc60558330a0a3 0x178a824c18d2091 0xae46ec505384ce)) (q (w 0x304e1b48c12a0ab 0x1eca5dec4b51779 0x415e4578819032e 0x22cc3fe818d1039) (w 0x1cf40bb42f185e2 0x41662f58c5c8e7b 0x416e40c848d1049 0xf3a82ec34f0d31)))) (q (q (q (w 0x306c5c4505f854a 0x3e7445750618746 0x264e4c988ba9f3b 0x332831cccb07a9) (w 0x67c3f44db59b6a 0x411e82390490f8a 0x30da824cccb07a1 0x8443d450658922)) (q (w 0xb3c6c050678f76 0x92404350698592 0x41b615e8dcea0d7 0x48273dc0091cf5) (w 0xa5c779506f86de 0x2464108888c9de7 0x41ce1618b8aa0e3 0x1e8a83ac2b120c9))) (q (q (w 0xf5283bc7e90346 0x3e7447050799e62 0x200c0d389029f3b 0x241c0cd8828a0f7) (w 0x22140cd880ea0fb 0x42061678d60a0ff 0x2d127f4cfe911c1 0x33944074b439686)) (q (w 0x17b616685eca107 0xa4417682b90201 0xebc50a8261194a 0x306e1aa8c1aa10b) (w 0xcb281cd03920ed 0x252437a83d51a56 0xcd619a82949a57 0x21d283bc1d719c1))))))) (q (q (q (q (q (q (w 0x34146bc50878f3a 0x21d249dd0511276 0x1ce42834d0580ee 0x3b4c129880ea0a3) (w 0x27c64f8850884a7 0x205a406c80d0e75 0x3582769c8c300ee 0xd9c39050898d2a)) (q (w 0x300a845cdf1075e 0x3cc3a84c0380e6 0x2934846c18301ee 0xa5c6ec508f836a) (w 0x424e6708826a123 0x21a84ac0671aed 0x2bd41ea509783ba 0x426e63088eaa133))) (q (q (w 0x13be27780910e15 0x295a385c5f71a49 0x8e42df4d25974e 0x42404881768b7f) (w 0x4c43a84091818e 0x1efc7cd8e1902fe 0x1f940d38805035e 0x61c0cd8827035a)) (q (w 0x3e6e22f8d48818f 0x3840728feb0ea1 0x1f9440287bf018e 0x6b40d381af104e) (w 0x3843a840c78336 0x2bbc6bc509d81ca 0x2bbe1dd83b702be 0x6843f28b492139)))) (q (q (q (w 0x427e0c38531100a 0x21c7f882cb1af1 0x436086810f0176 0x5ba7f8c3651af1) (w 0xd9465350a1821a 0x201402c82cb1af2 0x42961b48ff0a147 0x428402c90a307be)) (q (w 0x4fc3a8802515de 0x1efc3f288bd0152 0x42941f350a1900a 0x404a853c0592147) (w 0xb2c6bc80bb076e 0x429e4028059214e 0xeec1db8ee11af1 0x2014853810d02ce))) (q (q (w 0x63c3f287bf2142 0x427c41381950332 0x43606388bd030e 0x429405d8ba31af1) (w 0xfc7f743bb958a 0x42941dd811702ce 0xef46bc4167958a 0x429405d81650777)) (q (w 0x1fc8108d7882cb 0x59c0b28117007e 0x1efc4028ac5214a 0x5fc4138199031e) (w 0x43406388bd030e 0xfc6888d7880ff 0xeea01fd0a5022e 0x429401f815d0176))))) (q (q (q (q (w 0x63c3df88051fee 0x31c45e81870332 0x209a01fc07f021a 0x61c01f807f8306) (w 0x65403f403f821a 0x61c086803f0fca 0x1fe5408826807f 0x15dc05dc08102dd)) (q (w 0x23ac4948d04818f 0x61c01f890504da 0x2bbc1248d78821b 0x4360c3810d076e) (w 0x378c27d83bf2025 0x23640c385750aee 0x43401f89051226 0x152c03f80f106ea))) (q (q (w 0x24145e781870aea 0x329c48988d9007e 0xfc2bb890480ff 0xedc73e410d830e) (w 0x13ec07f804d1bca 0x26f44d78a4d1a26 0x136501849b13b6 0x280c3b290551af1)) (q (w 0x110c0268280822f 0x24140c38117211e 0x1efc0c88827007e 0x4342fc87e500fe) (w 0x209a026c91311b2 0x1efc3f28191211e 0x4dc0b4411780fe 0x15540b2c4fb149a)))) (q (q (q (w 0xfc48281871696 0x110c3f28191104e 0x45c03f87bf021a 0x2414436879c822f) (w 0x244c46c810d007e 0x45c03f804d10ea 0x31e45a58164809b 0x24ec46c8913191e)) (q (w 0xfc482804d123e 0x1fc3df8191104e 0x61c2ba81870fca 0x41aa026c03f120a) (w 0xb2c5a483e700ba 0x1a2c1dc83af201e 0x378c257857509f2 0x24140c388d91226))) (q (q (w 0x6743df8fd9007e 0x40cc41387e5100a 0x24140c38577009a 0x244c1a0404d807e) (w 0xfc482818711b2 0x1a443a407f809a 0xdb403f410d8f7e 0x61c5a7807f809a)) (q (w 0x5960a38cd6822f 0x35e46bf82cb210d 0x236448989d50772 0x45c85283e307ce) (w 0x134070803f120a 0xfc48289af030e 0x15dc24d879c822f 0xede1dc8d7882cf)))))) (q (q (q (q (q (w 0x20140c587bf0596 0xf8c13c8117104e 0x45e0c3807f07ce 0xae4395816710e9) (w 0x3ce46888d791d5e 0xf9c1f18279022e 0x61c46c891300fe 0x136026803f120a)) (q (w 0x60a03fc1871691 0x1fe0c3807f213a 0x209c0c68f391009 0x241446c891300fe) (w 0x1fe02688bd007e 0x209a08bc9831a09 0x1fc3df81971796 0x1d420b3c04d117a))) (q (q (w 0x59c0988133132e 0x209c0c381a3100a 0x22f403f87bf032e 0x4dc2ad407f809a) (w 0x15d42bb8de309e6 0x67c41387bf100a 0x1fc3f281930352 0xfc482804d117a)) (q (w 0x13646c8913030e 0xefc5b78c1b1179 0x1f9449188f9073a 0x151c2a285330d16) (w 0x32453f407f89f2 0x59e0268b6f0267 0xc44b482291235 0x1f9429b803311f2)))) (q (q (q (w 0x103c3638a3302ce 0x28d43a68743018a 0x12340668571170e 0x1efc03f890500ee) (w 0x116448f88eb00ce 0x4dc3a888271576 0x156c09d844f0246 0x13446c89130ab2)) (q (w 0x13cc27c84090a2e 0x59e0d9805a80ff 0xeee2ae84590f39 0x1a321deceeb0199) (w 0x59c0b5449b84ee 0x142c26f416782da 0x12be4158167014e 0x315c27dc48d174d))) (q (q (w 0x14d43f289051246 0x23644898537164e 0x22f464087658a2e 0x247c257839d077e) (w 0x115c2ad88eb128e 0x244c6a4813708b2 0x12be03f804d11b2 0x197c4478bb51acd)) (q (w 0x105436389f51236 0x15c451a874d0e86 0x23ac4a3891f091a 0x2364489845908ae) (w 0x209c2278517009a 0x21b648288f9095e 0x253c37e82171659 0x85e1aa86c10d7e))))) (q (q (q (q (w 0x85c6158c111731 0x32442a5892306aa 0x22f43f280cb1b56 0x7340e781c90f7e) (w 0x236447c886d0aee 0x12bc4138517009a 0x21b603f8913125a 0x2c9c29d846d18a9)) (q (w 0x156a49dc8d91226 0x1340bb81230a16 0x253c37e8c26937b 0x30a2526c6c10d7e) (w 0x4cc4de4a818dfa 0x145c0268355149a 0x248c28084af104e 0x315423685370fca))) (q (q (w 0x26f643688d91226 0x42c00d804709dd 0x1b1c35c81770212 0x25844ae878f08ca) (w 0x18e41a580c90cda 0xefc078868b111e 0x10cc3f289bd117a 0x3154236840d0a6e)) (q (w 0x244446c89131246 0x145c026885511ae 0x2414257882700fe 0x14d2236c86d1276) (w 0x2364489846d08ae 0x142c5e6446d90da 0x37a403f846d0ab2 0x11dc20b860080ff)))) (q (q (q (w 0x1bf43818a331496 0x1efc74982b11a7e 0x2e34206441791d6 0x244c46c855909a6) (w 0x12be2b9890488db 0x13be026892b0eca 0x2aec2f586471641 0x11dc24184ef123e)) (q (w 0x11b422b840d089e 0x13be46c89131546 0x178430785a11485 0xf1413a81ff04f2) (w 0x17ac62586470d1a 0x386482445a19576 0x1ca433086531292 0x10bc27784171c9e))) (q (q (w 0x168448f865d1546 0x229c2078805147a 0x25dc475855b009a 0x2364489840d09a6) (w 0x192c3434417878e 0xa5415d85db1af2 0x1dc3df88750526 0x209c3a8802f00ce)) (q (w 0x156441581370276 0x25dc6c888eb0ab6 0x2364489840d09a6 0x40142978a3489df) (w 0x60c48287e5037e 0x13bc72789af0b16 0x1342078559089e 0x40ba2d0c02d08ea))))))))) (q (q (q (q (q (q (q (q (w 0x12ea3b2c7bf144a 0x21c04581d71d12 0x11d402e87650596 0x1c8480b8277000a) (w 0xebc345864b0cc2 0x301c46c8913081a 0x140453e85a10282 0x11d42178029005a)) (q (w 0x52c08b88268b43 0x45c2778416822f 0x10bc01785a1117a 0x1234257411788ea) (w 0xe746c744178906 0x252452583d3105a 0xa942b8874d0e8e 0x3a4a01fc03f091a))) (q (q (w 0x180441384831ca6 0xf3c3818a4b00ee 0x18fc37482e8895f 0xfc63788ea89df) (w 0x23aa01fc51709f2 0x179c1ce8355095e 0x1a2c49187e518de 0x24142a2854718aa)) (q (w 0xfe27c82a5007e 0x13e401f8abb123d 0x12be3418a10807f 0x15722a2c4431675) (w 0x6443e845a18296 0xcd612f83348c7f 0x1ba607b80f31071 0x84a258c4b70961)))) (q (q (q (w 0x102425688730b86 0x17044384213880a 0x17068218860896f 0x20a23b2c3130d15) (w 0x310c423486183be 0x28e4588486d870e 0x156c227812308ee 0x26a473d48738ab2)) (q (w 0x26a66cc87209277 0x21ea4dec2950199 0x3f1a526c7d1019e 0x378c2bb4ac59996) (w 0x15d259dc1c115df 0x7348274b4f839a 0x2e660e08574971b 0x15d23b2c6490ec9))) (q (q (w 0x5400b4ba3836e 0x17ac20d4ba78022 0xc4c302867e8837 0x181632485730d16) (w 0x31225daccb70819 0x135c27f44a38946 0x128a0fec31903fa 0x11ec2c78bdf0bd6)) (q (w 0x2aec2c983cc88f7 0x106a1e6c47b1a7a 0x1a3223dc8e51186 0x219c760813d073a) (w 0x35c44c8fe504c2 0x15c3408871052e 0x93c20385c720b2 0x193c559847b11d6))))) (q (q (q (q (w 0x17ac45788e51186 0x19441e686550f06 0x61c2ba8f9c80af 0x22bc1ce813d079b) (w 0x219c76082a50d1a 0x1784435824f04c2 0x23a445786550ca6 0x23ac340889900ae)) (q (w 0x1954696447b8c9e 0x128e1c98d230d16 0x13fe064819313d1 0x23ac34084a31131) (w 0x22c66f44a38c9e 0x19fc47082430492 0x17fc24185b30ae6 0xf4c3818a4b0c02))) (q (q (w 0x289a2c9c8e9054a 0x366c33f82470482 0xa0c1e6859310ce 0xed41d88ebf18ea) (w 0x15c251839d0d0a 0x23ac3408899115e 0x11ec2f985e70c9e 0x128e1c7855c879b)) (q (w 0x1a2c32386531799 0x11ec1e685db0946 0x193c47586811132 0x41321e6c6510f06) (w 0x3e4c457447b8326 0x149406585048947 0x219e0c98b6e8b27 0x40d2461c291145d)))) (q (q (q (w 0x2ae406648e583ae 0xa3a513c297054a 0x2334423428f8c16 0x3cbc1468d210b46) (w 0x169c3ec428d84c2 0x6940ce88b111de 0x340440d45a38346 0x40f44df48cd8ff6)) (q (w 0x26fa5e5ce191fd6 0x206c5b08e191f5a 0x2b040784bdf91de 0x29b4560c0210642) (w 0x31c3fd4c11830e 0xc54608881b0312 0xf8c1b287d91682 0x31e0c38ac10752))) (q (q (w 0x6543fd8fcd1035 0x1f6406388ef0342 0x61c1d483e306ca 0x3c1440d40c79582) (w 0x1fec0d088ef0312 0xda43ec83e5075a 0x31c42382cb07ce 0x30460c38ac11f82)) (q (w 0x30440a3805d010d 0x624477881b1696 0x9243fd87d90342 0xf941f383ad06d2) (w 0x31c42382cb1bb2 0x31e0c38ac11f82 0x69c0c68bdf0fb1 0x31c4588387033e)))))) (q (q (q (q (q (w 0x1fec68083869583 0x3cf440d4b4b9582 0x2d2e06388b11696 0x66c3ec8bcb1035) (w 0x1fec5a588ef035a 0x31c1c388b11582 0x61c7e98f0c818f 0x6943fd81991036)) (q (w 0x31c4778fdd0f6a 0x3f740cc881b132e 0x31c3da818711de 0x2d2e0c389969583) (w 0x841d68c9f1759 0x1cac2bb847101e2 0x61c47988c70a9e 0x3d1c78444719582))) (q (q (w 0x2d2c40d81971162 0x206a5d6c0c70f6a 0x2eb43fd818b132e 0x2eb606387b5030e) (w 0x206c6808d4b0041 0x1f640ce81910ff6 0x1ed40c38005175a 0x1fea5d6cac1018e)) (q (w 0x27fc3ec819d0b72 0x2eb456080c70f6a 0x61c1ad83e7048a 0x1f642388eae86b7) (w 0x206c0c581910ff6 0x2b0406387b506b6 0x206c5ba87d886b7 0x3d143fd818b033a)))) (q (q (q (w 0x2b0406387b506b6 0xd6c1af80f086b7 0x3f9c40d435b830e 0x3e9c0ce81910ff6) (w 0x23cc1b683670fb2 0xd6c01080c70f6a 0x61c1f283e30486 0x286c6c389be86bf)) (q (w 0x11c60108bad030e 0x62c3fd8f1b072d 0x2d147d384711036 0x2eb406387b511e6) (w 0xf8c121835b0042 0xd7e1af818707ca 0x206c0bf80b901fd 0x1f643fd81911e36))) (q (q (w 0xf8c1af83650b46 0x2eb406387b5030e 0x26fa05cc35b0042 0x1f6450d80ff941a) (w 0x1fec0c5819d1036 0xd6c01080b9075a 0x2eb406387b5030e 0x68c0cb88cc8173)) (q (w 0x2b0405c83871162 0x270205cc0c70f6a 0x332063c03901d6 0x17ec2b8435b9b9e) (w 0x1bf43a1866f07aa 0xd7e36086bf129e 0x211a1d6c2571c11 0x260a1d5c3a90756))))) (q (q (q (q (w 0xa9427f44718476 0xeae1d583e28b47 0x2e43ec870713d1 0x386407f45b9854a) (w 0x26fa07fcd8d0372 0x52c0c280e51ce2 0x3fc3da806911be 0x220c10885b91b1a)) (q (w 0x2cba2dcc02110d2 0x18022fdc6e30dea 0x17ec3bb87fb9af6 0x6fc3da82a7092e) (w 0x52c0c28181018a 0xeae16583aa919b 0x842dc88cd1161 0x16e643488830422))) (q (q (w 0x3c5419481f505d1 0x264437e895b13c2 0x185467941f5854a 0x1b5c37381f508b2) (w 0xcb412780d1012e 0x1bf44ad89e10512 0x2e446288451322 0x1dc46f82110b2a)) (q (w 0x13dc64e41f5854a 0x152449889810ab2 0x115422c8c61155a 0x1f642ca88f3118e) (w 0x7d450382110b46 0x3c1c44183791162 0x16e440d807711be 0xf9a174c02110d2)))) (q (q (q (w 0x3ffc6f843ab8756 0xba41d5807711be 0x842dc881b1e0e 0x75c1d542e990d2) (w 0x3c1c0a58f048757 0x1f621d5c8690756 0x60406281bd13d2 0x27522dcc0b9030a)) (q (w 0x52c2dc46d7837a 0x16e645882a51e0e 0x60c3ec80c513d1 0x3fe05c81c101fe) (w 0x153c47d8a0717fd 0x12a40e985790a2e 0x1dc2d188df0fb2 0xa942dc80ff1036))) (q (q (w 0xba447783ab1162 0x220c10880b90042 0x11646d340ff90d2 0x7043da814b0aba) (w 0xba40a589b285d3 0xba643488f3118e 0x29b401043ab8042 0x1a342f38dda8af3)) (q (w 0xa5c32885b991f6 0x37c41d787b50fb2 0x3fc47a81bf0376 0x15e401083ab11de) (w 0x2b9479290988dcf 0x21a415280b90ca2 0x23360a58c3a908b 0x31344e0c4f50ab5))))))) (q (q (q (q (q (q (w 0x237c41685e70d0e 0x292c0a58651119a 0x21141ce8ef50e06 0x2e42bc86e71162) (w 0x8432b88691106 0xeac47780ff11ea 0x1b9e05982f68757 0x2ab422c842b1e41)) (q (w 0x21a403b88df1ce2 0x841d5881b108b 0x15ba07fc0ff11ea 0xba478443ab892e) (w 0x4440f042e98042 0x42641da814b0302 0x3c2417488ef092e 0xa941e380210f6a))) (q (q (w 0x2e443480ff067a 0x6e432883708223 0x3fc1e388f50af2 0xb6c57c41118222) (w 0x8441448329049e 0x256c15288830222 0xcf44c886fd13c2 0x8405c886901fe)) (q (w 0xba62a68bbc8223 0x841bc81f51105 0x7d643480ff067a 0x23d22bcc42b137d) (w 0x44440d81f5108a 0x7447e041118042 0x1ac443441f59372 0x126e24d89a88d63)))) (q (q (q (w 0x31820fac1f51e0d 0x237c0918c1f1302 0x94c35880770e7a 0x195c47a821103ea) (w 0x23cc44180b9118e 0xebc07f833d10d2 0x5c401081111162 0x198c2b0857883eb)) (q (w 0x237c7388459155a 0x7d4434802100ee 0x8408888b1075e 0xd9c12e8ebc8af3) (w 0x26a4479857906d6 0x22c41d780ff03ea 0x29b20fac0210222 0x8408888b10376))) (q (q (w 0x1ed22bcc1f51036 0x70c0df88ef1b66 0xc5c58346b18172 0x1ac44dfcb45108b) (w 0xebc19e865711ea 0x1ac647d87d90042 0xa9e14b82a71cbd 0x1ed40e185b911dd)) (q (w 0x16e61d78ee907ca 0x90c7d3814b14d5 0x23cc35889a90b72 0xa9c2bc87d901fe) (w 0x841d781f51036 0xa9e43481111162 0x9cc13e8dc31351 0xebc6e1849a8af3))))) (q (q (q (q (w 0xdac1b388470042 0x126c13b8bc48937 0xa9c1b58367108e 0x22c41d781f51036) (w 0x3fe07f80210222 0x4462da8b370d15 0x28aa0fac26120f1 0x1782153c5f108ae)) (q (w 0x8ec436449b8f06 0x8413089830522 0x3fc130849b0be6 0x276a2dcc021140e) (w 0x1ac62b9868b0c8e 0x2784194826114c5 0x2e437e81f48fb3 0x8407f88b10b72))) (q (q (w 0x211c238829090db 0x1f6413083b30762 0x8407f888310da 0x125c3fd44718b72) (w 0xeb61d690848b73 0x1f66010847101fe 0x1fee1c988570e41 0x11c413087d9075e)) (q (w 0x19da238c02101fe 0x179c2e547d98bce 0x3c5c23845cb8c72 0x1a2207fc02101fe) (w 0x2aca238c3b1170a 0x16bc240486d84c2 0x23dc43680209107 0x181c14849ff81fe)))) (q (q (q (w 0x28360e490228c0f 0xa3413085eb08e1 0x23dc01089ff1546 0x314478e428d81fe) (w 0x10e42de87630e12 0x3d4c227866d0cd6 0x28cc4a788fb140e 0xf4c37e87010ca2)) (q (w 0x26c414b88b10906 0x170c7ab8cab073a 0x367442387210466 0x2a8c2ca80b908e2) (w 0x23dc2f580210bc6 0x16cc4aa447181fe 0x16f6308860d052e 0x2aea306c0ff15c5))) (q (q (w 0x237c3b1c49d1936 0xb3c4d887b500d2 0x2a8c47988c70b86 0x211c1d8860c8b87) (w 0x170c7ab460d8042 0x23dc14688690c1a 0x11c412e8aa301fe 0x29cc38044718042)) (q (w 0xed40a08c1e8b87 0x1ed44e080d692ab 0x2aec346838f00d2 0x21a447988c70042) (w 0x237c07f88f70bd6 0x2acc2f585df08b2 0x11c414680ff11ee 0x974123860c851b)))))) (q (q (q (q (q (w 0x23dc55980611362 0xa34010847101fe 0x1847798ab2851b 0xd262f5834888e3) (w 0xebc1f0824b1b71 0x3fc47b82cd0042 0x195c521460d908e 0xa340ff85f7058e)) (q (w 0x1ed607f88f707ae 0x1834423c645160d 0x1836010828d0f6a 0x1a2c3228f2f1571) (w 0x3fc47b8021051a 0x27fe07f8f588f6b 0x281c30785c307a1 0x18e4320868511f6))) (q (q (w 0xe741d88f2f13fe 0x23dc05c80210f6a 0x1834458828d01fe 0x127406b82988043) (w 0x2e446386850b7a 0x281c7b2863911e6 0x23dc320864311f6 0x1834458828d01fe)) (q (w 0x864ff802110d2 0x2ab207fc4571d39 0x70c841428d805e 0x2ac4445429983ae) (w 0x1e144da45bd9122 0x186463345c38dfa 0x1836398850309ce 0x260c666802b1a65)))) (q (q (q (w 0x1ed6340888e8c83 0x90c7d348698cae 0x2c1a463c3e507c6 0x195c54448f38c56) (w 0x19024dac25f1a62 0xb4556464190fe 0x3842503c18513ff 0x19442d8860b1c76)) (q (w 0x13544ed8a0894c7 0x140c340888f0c9e 0x1bf42ac89f5098e 0x21fc444887b1a7e) (w 0x18d418f4a738042 0x15647bd80bf0c52 0x6ec6be83dd14a6 0x29cc16083db0386))) (q (q (w 0x103c21480850f52 0x4dc5568c610fde 0x260c14b887908b2 0x281c00388890526) (w 0x2fe14689ff0306 0x2ab467b85af0529 0x514418428d817e 0x30ec05f828d04c6)) (q (w 0x353c0298aa4817f 0x6040c281bd1512 0x21a454288310292 0x26d4514405390f2) (w 0x20c40298d09051b 0x143204053950a 0x156c2ed8ae8863f 0x21e4340888f0aba))))) (q (q (q (q (w 0x6140158295063e 0x195c445431f80a6 0x141c2d7c88f082a 0x27d42ba85170d02) (w 0x21e41d183d30dfa 0x21ec0cf814b0fde 0x5e406280bf1102 0x1f3407b8021063e)) (q (w 0x14c6f2829701ca 0xee452a46358fde 0x3946f286351afa 0xc7c029888902f2) (w 0x3a5c56285bc80a7 0x223c32c86570c9e 0x34fc3808681129e 0x18d643d88790562))) (q (q (w 0x17ac320cc4b1ca1 0x1fbc56c8635111a 0x26bc4cf87a91b5a 0x14e18f814b00a6) (w 0x14e0298137063d 0x289218fc68110f1 0x33345e480ab8156 0x1a0443c814b19e2)) (q (w 0x17ac62646358c2a 0x20c47358b3890d3 0x26d643f8a19132e 0x26d43f781a10f99) (w 0x22145c081871722 0x14c32c864f1412 0x223c32b888b082a 0x18d453f80bf1102)))) (q (q (q (w 0x22341618060936b 0x120c247848d0f52 0x221405f8881136a 0x83472c49b580a6) (w 0x21ec14986130b86 0x6e40df82c30f9a 0x60c3d4888d030e 0x2214241848f091a)) (q (w 0x19643278a091122 0x195c445841500a6 0x29fc05f8881111e 0x170e4da80c50c6a) (w 0x140c1fd84cb18f9 0x1d0c51989f51f16 0x1b4c265c4150ae2 0x28244da80c50b86))) (q (q (w 0x196432b864f1116 0x221431a888f14fe 0x21f405f888100a6 0xab482e4053905e) (w 0x2fe1e983d10552 0xe52154c5391d85 0xebc583855b0f22 0x15646fa855a855b)) (q (w 0x348c0a787528b87 0x18d611288d50676 0xcec31a825f0271 0x4a09cc22511aa) (w 0x86c09c83b10766 0x24e41e840139306 0x22a41a388928273 0xcee7e488b28437)))))))) (q (q (q (q (q (q (w 0x5960b2826517e1 0x156a317c62f10d5 0x195407846358c52 0x1e4631586888da7) (w 0x21ae0ff85f71485 0x16c249cc2a50511 0xd2c3e04425884a 0xaf469049b58f3e)) (q (w 0x19dc2ec8ca49453 0x134233bc6270c66 0x29ce283850909c6 0x261a351c6a31059) (w 0x252437183d306fe 0x2b0632e88f8954b 0x2b020fbc39f03ed 0x98c2f24ad981b6))) (q (q (w 0xc240bb445d88ba 0xe841cf834300da 0x1b1c1e983d50702 0xc2630087771292) (w 0x1efa050c4590141 0x1dc033887518d2 0x2b8e0df879c873f 0xf8c12183171af1)) (q (w 0xc5480c4ae587ca 0x194c08f811902ba 0x4ca08fc0ed0076 0x14bc53e41338a02) (w 0x2ba60268b87062b 0x120c2468b6311d5 0x47c3f2813315d2 0x1404269840d0846)))) (q (q (q (w 0x247c2f888d91226 0x15d448281230bd6 0x2d7c206413380fe 0x1412574c91311b2) (w 0x1f9471480cb16fe 0x2aec22c8b78965f 0x338259bc4f50aba 0x403c03b88751bbe)) (q (w 0x255441585db0782 0x116447586870d16 0x135c3a884f512ab 0x2ba42ae845f0aba) (w 0x1a3c13b816696eb 0x59a5bfc3b519d2 0x3bd25c2c68f0be6 0x87414a46a38d46))) (q (q (w 0x179c2ed86a310ea 0xf0c45e900f0d0e 0x2e141ce83bf0782 0x2aec22c891f11d6) (w 0x13dc026875116fe 0x2ed403f8b37120a 0x2dd44138d490812 0x244c2ad8ae909ea)) (q (w 0x2dd44138f9b11b2 0x2f1c6b743c38ab6 0x19746794ae991f2 0x2cde2ac8cfd15da) (w 0x194432f8ae9111d 0x15d409985e51546 0x178c59b868b02b6 0x3524413807f009a))))) (q (q (q (q (w 0x33f43a8855d0246 0x2ba259bc559098e 0x197c0ad888f0aea 0x1fc02686510d16) (w 0x30543f24ae98246 0x23e43318bc7018e 0x1f9401c906e96eb 0x2dd432a888f08f6)) (q (w 0x56c80b88bd0aea 0x1a1c1ce83bf0782 0x1fc02689130d16 0x137c27b8b370246) (w 0x15642638aed15d2 0x33f46a488270ea2 0xec08e40398aba 0x1ddc0648c5e95d3))) (q (q (w 0x105c57485fd0fca 0x39e418b848111d6 0x194c53f868b0c9a 0x4cc0ad81590a22) (w 0x108c2f385eb123e 0x134551846d0bbe 0x48c6a4882700fe 0x140467e87510aba)) (q (w 0x19742ac803909a6 0xefc1cf40398072 0xcac1be847b117a 0xd2c0bb86c11396) (w 0x108c08b41338192 0x4cc3f280ed0a2a 0x209c32e8a7d14fe 0x13409181370aae)))) (q (q (q (w 0x35da08bc50100fe 0x21d414882970612 0x614413806700ee 0x179c2ed891f082e) (w 0x194c53f8c4d10d2 0x244446b88550a22 0x23ac03f88a7009a 0x156c269850108b2)) (q (w 0x23ac22b88a7022e 0x156a08bc03908b2 0x45c3a8813b09b6 0xf0c2038f7a822f) (w 0x71402041338ab6 0x1345a78905165e 0x23e4475807f19c2 0x137c05380ad098e))) (q (q (w 0x209c2ad83c3080e 0xe422c81170266 0x247c41f88688083 0x104099c483082e) (w 0x23ac03f83c3080e 0x4ca020c03908b2 0x10544394133880e 0x194432a891b111e)) (q (w 0x89c4474159809a 0x105406d82951236 0x313451a8b870bb6 0x2d3c4828159178e) (w 0x19c03b87bf10ea 0x113c03f804d0266 0x101c47c845911d6 0x21d45dc900e80ff)))))) (q (q (q (q (q (w 0x19c03b864b0f7e 0x20ac22c88eb12aa 0x115c4ef8913081a 0x155c413875100fe) (w 0x10409181370276 0x18201cc039022e 0x12344528c4b20d2 0x1062418bc1204a)) (q (w 0x409445289470ae5 0x10470e848f0922 0x10624188a113be 0x2fec03fc5831799) (w 0x226208bc40908ae 0x120c020813398c2 0xaec0434041822e 0x15d42628035177e))) (q (q (w 0x56c0af8f6b08fa 0x157455d868b139e 0x103422c8c9b18de 0x5664ef88a1022e) (w 0x64c184c21710cd 0x4dc78590371faa 0x2c9c2a58fdf0246 0x7345bc86cd1366)) (q (w 0x1a2c25d8e211376 0x228408b840d1576 0x21a1cfc15913be 0x12ec25e9069006a) (w 0x5640ad815f0aea 0x13d42ad89cf09f2 0x228408b840d073e 0x12ea1e1c20113be)))) (q (q (q (w 0xf0c807483f96f2 0x13e441f864b1eca 0x45c206882b073e 0xe7e0ac89df1142) (w 0xf0e03082471361 0x3f7c7eb835512c1 0x3f54090819b10d3 0x156c81b813702b6)) (q (w 0x18e427a864709fa 0x3dac12282431376 0x3f7c0c38f9489fb 0x1ddc4a48c5707a6) (w 0x19fc2f390370c02 0x15cc81284fd0d0e 0xf0c45289bb073a 0x91c1228243052e))) (q (q (w 0x270c4b142439ed6 0x3f542bb8775204a 0x179c09b815b0c02 0x90c28b8b531a06) (w 0xf0c45289bb052e 0x176c46142439ed6 0x13cc09b85591faa 0x56444c8b531a06)) (q (w 0x1034020839f0486 0x9164ef88a1022e 0x4dc7ea807706b5 0xd4046435b939e) (w 0x13dc26b8169106a 0x1a047b5835b0ab6 0x90c0ac88990072 0x228408b840d0082))))) (q (q (q (q (w 0xe4340839f13be 0x1a8c14580cc811b 0x1a1c41a85e70bb6 0x156c2ae84f509ae) (w 0x4094046818702b6 0x229412182450ae6 0xe744dd8f6b0786 0x277c4508117081a)) (q (w 0xe7c0ac88990082 0x3dba020c0390d02 0x1dc4de408d8522 0x3f542ed808d0476) (w 0x192c09b8559201e 0x1a2c3468c1f09ea 0x10340ac88990082 0x22844ef882b022e))) (q (q (w 0x3f7a020c0390d02 0x11ec7ef408d8232 0x19cc32a812110f2 0x3f543438c4d0cea) (w 0x4dc0ae815b007a 0x1042038123139e 0x1a047b589bb073a 0x11ec43c403d8072)) (q (w 0x56632984de8243 0x232121c407000e 0x58c43c844308f6 0x5a402182bb1d52) (w 0x90c0fc80ad014e 0x277c6268f71019a 0x3dac1ce8407080a 0xf42ae84590ab6)))) (q (q (q (w 0x1a044dd804102e2 0x3aa409040438072 0x48632a8878811b 0x152479d416388f6) (w 0x2b40b18fdf008a 0x584626824303f2 0x101445089df0086 0x26ec1ce8041080e)) (q (w 0x1a0401e855b1ed6 0x29c08e40438072 0xdbc32984df015a 0x101c20280450a92) (w 0x2b3c1728c22814f 0x64c34080c9068a 0x29c7ef812102c3 0x20cc44a88a1189a))) (w 0x258a090c4070d02 0x3f7c7eb8c57138a 0x163a06e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1080966727188471920),(11,657604719695413264),(16,14362787926),(17,100615985504289),(28,1089973374942265458),(30,73148719801170450669854858),(31,8929201529900201680943),(32,1089981073469972618),(33,599234312611188331886309269530),(38,16241279009),(40,9150666050926625734753),(41,100067303481398),(42,16616688715103144019930474951534026758),(43,136905372467278),(48,16174940336),(63,133056142409930),(70,30908100742147492325104245591781883929),(72,708186330525489717430808944659),(75,14942159963120948469778),(77,465561775529117575319551556915063255744546),(78,282270278373146871828672757766),(80,15168299147),(81,534854176828936409132123234440),(83,616567287988871729611703394457),(85,102816350986387),(92,14362001441),(93,63173310847861194681909393),(95,7870367244415686452791706793541649),(96,954879131560116373),(99,6752269527285920596103),(102,1425454),(107,8892357580805304238225),(111,7674638254519522304135),(113,68311208714765065155330182),(119,34155991763778153507848224),(120,16644579511),(126,963870386419859607),(127,13758849181),(128,1026919683100868776),(134,1089966776999886927),(136,13872798286687566094392),(139,1982669),(141,16174932113),(143,40213528405346391293616609626325983367),(144,181107458374001063700689890249785666657725385864871963),(151,163425615864559321056148537350),(153,114361692176442),(156,19647258430245742634549270),(158,19647258394225192691089440),(172,1121529362351022226),(176,156543016248890053419431181136566428065817),(177,41210976673016113138596106282612506655),(178,73146911988711186133827723),(179,505136361888353159748890296458),(189,720663361889706119),(239,1121528809910419486),(241,80273610948643),(244,2028404386284037923462673126735878),(246,873790146729820294),(247,873792345753075846),(248,11806461178465904492561),(249,124804368777350),(250,11806758476516061282336),(251,1000285777286429109445917474850),(252,873791246241448070),(253,711654509541597217),(254,604180029024711541770182279302),(261,107214464712872),(265,74962293173694960693166249),(267,10588976081697312604185),(268,10847144907794660253702),(269,9150449853946866901047),(277,819750800968704134),(278,1035927981531660455),(279,16175087789),(280,1035927981128999046),(283,132506251952273),(296,132506251944081),(297,963870386419859479),(298,1342104577746755594),(301,132506319274158),(307,837765199746654346),(310,123708951240849),(317,62871669612204502599942280),(319,869296444452053046),(320,5030631860934444735308793803636880),(321,130302598029450),(323,401447),(325,792729753094529159),(326,6899902034917492736139),(327,72846377854976078946623658),(332,8301904127963744034870),(333,16309199036),(335,122105197422654854925770786),(339,13758849199),(340,1117016417210392770),(342,136352395387034),(362,133054732910670),(369,188030850195478),(371,282280554095039643588122443794),(372,123708548259985),(375,1085491767695327406),(376,1008911880251736097),(377,8965991420966902775942),(378,837769598330101906),(379,1089971177462849682),(380,106114483224721),(385,7626485626920758319577906935300162),(388,36573216069562928042557465),(394,513463689807577113),(399,102266796138550),(408,102266997989527),(409,7158160953350030549130),(410,6899906540717217079435),(411,123157785501792),(413,8265006119717513207839),(416,74962330067183107373793433),(420,16174751925),(427,9150593984536695742522),(430,9150666047630171045977),(431,710614156725252678529719926816),(432,32154296149512646441001482581962825534671677554717),(433,55616380669045303128760456),(440,1116998273120780440),(442,1116994424628682904),(443,255044967790932805512935850016),(451,14362820694),(454,6973675491067398676618),(469,12987016787981905428497),(470,133603616317615),(475,8929093430318898413682),(477,1089955781883609135),(478,12550742062),(481,16174940329),(486,1121515068297052238),(491,16712081601),(505,74962293173694961364369615),(510,14942313105852063088706),(520,3579060206902842753046),(523,8929196971874681757775),(525,9187564041577046802626),(526,12027736550504451858438),(527,72543814286610505391489168),(530,8560329705973458714759),(531,127008023109834),(534,963883583378350214),(535,1035941177416278150),(536,1035945575462789254),(539,8265069192108837552161),(542,7416487435122425118868),(544,8486466157489234174016),(548,16175014089),(552,181424519471114),(553,8412728726839155613899),(554,13893214353),(558,124258706907275),(565,8265082710607321956496),(566,8929242063402266329202),(568,11142918912289538433062),(569,134700644655253),(573,2398346975798534291481),(579,13245271208861257801798),(588,2028478670243140771177216585777168),(589,16712040618),(590,8892357580805304344770),(591,8265082711157211136016),(593,9150512907648506642489),(594,1540213),(599,34458075586175828362805306),(600,75264524664629064541683857),(603,72846193360505497414287529),(608,1080987069898670224),(609,12987016787981905813536),(612,19109680895795185690677187267669344262),(613,155185875094005305429377127046687840534551),(614,9002875901365378711708),(615,1085497268072161425),(616,1522279351851835410),(623,1089988771796639890),(629,113652751966364216383176756),(631,35365286459710967164330002),(637,11843318655411645177888),(639,2398324453952576544793),(647,14430060743),(649,896316391606640786),(664,10671595553),(666,9187505488733838868674),(667,8412692696941886718105),(671,465561775549399984620713495498123246845983),(672,16712097980),(674,14564319433),(676,9187505488733100589209),(677,9187505493132019597506),(687,8486430102296889712670),(688,111063292403859),(691,30226576963107594317611036),(700,75262569089057228275982509),(703,23757471843),(705,1859799),(709,118210453299353),(710,1876170),(711,16175112400),(713,12618117929806504124441),(720,13557522591),(721,34154552728566677006180377),(723,1013416031648391321),(726,133056142303399),(727,6715128301021855014966),(732,111228296689993595195097105),(734,931005871429744064899861381174),(735,297137347494716231541116469282),(736,8892195431967533416464),(737,945858186933665938),(740,8855504605810728960144),(741,7627097208897392872371151748735037),(743,1117024664621465800),(744,1080992019110232232),(745,1117020816129196200),(746,1117024664621220008),(756,4021809089018348453932),(758,8892357570357997478059),(759,132506319282349),(762,15237276345301798739990),(765,1072112596985051201050039861270),(770,1121528813467664565),(771,1085497817961980074),(774,15054083459546891345990),(779,13208395741161340067878),(782,93696068076206599713513494),(783,13208386727914704101446),(791,14362828957),(794,16443662490),(799,7084234306634415071249),(800,8892393598605663240348),(806,1117027414004367540),(819,1020120928945452853645846184016),(827,133605898068155),(829,1121528812930728141),(833,26106282042),(841,14351864145614343323654),(842,1035945575932575878),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,279805884750272098667825020966),(849,279807093454649707523289243680),(850,3514655),(851,3547451),(852,1860017436120989718),(854,3481873),(855,14647165183078376472610),(856,75264044999736954988282044),(857,9187505493131147100320),(858,3449113),(859,3514649),(860,3547417),(861,1017927327722881162),(862,3416349),(863,3383583),(866,9150593972441799458873),(867,3547423),(868,26576044090),(869,27381350458),(870,1026944423118971025),(871,13892796555),(873,1581239),(874,11031603344631304355874),(875,8412728721340187795609),(876,131953879081072),(877,6936754982421794029713),(879,3481903),(881,3547439),(882,118209782210714),(883,1089987120515678387),(884,7932964730244871307328),(885,1589801458478759958),(886,11806461178467179749408),(887,9150404801458388541468),(890,3547447),(891,4624921765511848535971321275908232),(892,13872496542762075086873),(893,80273610948675),(899,12550660119),(900,3187015),(901,132505111339181),(902,2810167),(903,16175087821),(904,61146942257473754413815136910865662018),(905,15052993570294320398402),(906,3219795),(907,819741997224288273),(908,3187019),(910,3318091),(912,8929070911221921120426),(914,3481935),(915,3514703),(917,8412728726838417309849),(918,3252579),(919,3318099),(921,6774572421017909044438524787998786),(922,1998957),(924,3514711),(926,16926990787607296603275286),(927,12323911273100780077126),(928,711649014735487006),(932,3023201),(933,8486367051903113371681),(935,1035908187906162790),(936,1089951383434608754),(937,1080944184179867760),(940,3023207),(941,3449191),(942,1400676665629884454),(945,1085492868549304514),(946,16711622837),(949,47153494035810483368894497),(952,16308740243),(953,1116972981198831736),(956,3383667),(958,864777994169081873),(959,222109201236019),(960,1080969473349263407),(961,2040035),(963,299616552525258930575983132742),(964,1859767),(968,133606502006963),(969,15838961803),(970,29319845686869884500394006),(971,122408203798455938494070850),(972,105565600014400),(973,36574286156377732552261664),(974,1089984369185931311),(978,653098920910135345),(979,16308994229),(986,133053121257526),(996,684627416971264024),(1004,134153372131437),(1013,1117019163707097185),(1014,133606502006965),(1021,1089974476467519658),(1029,11806208973589243494429),(1030,1544765462204956694),(1045,1417373),(1046,111225344855148633803726895),(1048,819735405792378934),(1050,837749804301860922),(1052,864771402066083904),(1053,1445717610041311280),(1054,34156139261156903793066016),(1055,594276508710496062912792690845),(1057,927821796849270862),(1058,106115422953653),(1059,133603616317621),(1061,67706967152371988312096814),(1063,11806208971939305021472),(1065,4464634531228745654297),(1067,1482931),(1069,846779546229530781),(1071,65288746528717261354746001),(1072,1085462078800461854),(1075,10551929459065653248025),(1076,337600320905348006086262530054427452588064),(1077,1117025214175510701),(1078,132506319282351),(1079,1103488024195801248),(1080,8892375604000980631746),(1081,519961113588271208292870783007),(1083,133053793386560),(1089,127007486197927),(1123,8412584595705812050080),(1126,13893066911),(1138,68009198521700650179616796),(1144,188022327369750),(1145,133603616317619),(1157,1035926881885814886),(1159,1080980472493310064),(1170,5608458783280471924752),(1171,200118431744044),(1172,869298093920878737),(1173,12322934001327489499206),(1174,1026940026280878283),(1175,13893189713),(1176,13893189833),(1177,1035907085977903135),(1178,3383655),(1179,2629919),(1180,11142342363015744405542),(1181,8892357570907753275560),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,69518842983037269615321177),(1185,36573843362457421347078166),(1186,9150666047626010296409),(1187,1085492869086150850),(1188,3547457),(1189,1589806406348177440),(1190,2941215),(1191,3449209),(1192,3088705),(1193,1445722008624889912),(1195,36574286196933771584536624),(1196,13577817012495402729561),(1197,3383599),(1198,36574286124867380446691360),(1199,299615645461932312132019552281),(1200,36574286124865180886564896),(1202,13872496542763753201752),(1203,2892063),(1204,100949475365906288218857546),(1205,12550758446),(1206,8412728721340188074137),(1207,36573843430029008950460454),(1208,15168037003),(1209,8855148803293056737310),(1210,3481959),(1211,1720527),(1212,1933507),(1213,1062955627549466784),(1214,118211393175687),(1215,34156139369251542462447686),(1216,8412670175645416308881),(1217,12550791334),(1218,32946918275615548856664098),(1219,11142297321521979711530),(1220,11812519982),(1221,134706483790026),(1222,871613158451873708387380494358),(1223,3023151),(1224,11806425149669892284448),(1225,8855301932278463569979),(1226,10738720915),(1227,87971601784967),(1228,12987016787981636935697),(1229,1008911880251637793),(1230,123708951281809),(1231,123705729663121),(1232,11437526296992653131814),(1233,34156139369264188121284678),(1234,9150269686874108518416),(1235,132503701938349),(1236,8929070911222122463402),(1237,837771247731761298),(1238,16375980203),(1239,123708011438230),(1240,16175136976),(1241,1026944423119028378),(1242,9150269686871960772624),(1243,16175087818),(1244,869297544836251801),(1245,103914385440826),(1246,11409866798),(1247,614076597093163068769795571864),(1248,16443416730),(1249,3514721),(1250,2892097),(1251,842273747041992851),(1252,132506252288160),(1253,3449143),(1254,26296202859679909463449626),(1255,86322065752122),(1256,1008886590141939808),(1257,7600716163088030679087),(1258,8412728721340187803801),(1259,12953428128),(1260,106113543651481),(1261,8412728724089973891266),(1262,8301989711202151415872),(1263,195),(1264,3383607),(1265,36574286156372784414244886),(1266,1445722008624758840),(1267,2629943),(1268,19647073926779507122053142),(1269,229),(1270,8302012230850764619936),(1271,3449175),(1272,1292580927314640918),(1273,26599578080260235488083990),(1274,3383639),(1275,3088727),(1276,1292563883072307222),(1277,7158178974346951868550),(1278,7896026205551691227270),(1279,13892771975),(1280,26599578134329822517215302),(1281,869290946961080477),(1282,106114617548960),(1283,113810125045895),(1284,9150593984536427307062),(1285,2892119),(1286,8892357587951122882713),(1287,2941271),(1288,14315123807345938333762),(1289,132504104575136),(1290,1876156),(1291,10671571091),(1292,87971601784979),(1293,842261101920067731),(1294,869297544769192109),(1295,102264246001680),(1296,106115422896282),(1297,72846193301955953345216706),(1298,12550660246),(1299,102811921031217),(1300,1085494515534741673),(1301,129755929600175),(1302,118209782218911),(1303,11677589535),(1304,127005875372207),(1305,3383631),(1306,29319698112943136233275424),(1307,127005875364010),(1308,2744607),(1309,8486340029205837258813),(1310,8929061886975671803965),(1311,13208413754460270542886),(1312,133604220297363),(1313,9150670557827942449320),(1314,41210611520316187947307356373102362654),(1315,8486340030308973068315),(1316,711654513233231905),(1317,3481969),(1318,7084369463005371957271),(1319,13577348635934461657136),(1320,13557538989),(1321,1080987070167130256),(1322,869298094390640792),(1323,11806208971939372072977),(1324,842270997188567071),(1325,716158662750707862),(1326,118208171557017),(1327,1035929631336022183),(1328,8412683687543608795336),(1329,69823804952427337207898278),(1330,767579650770084912868771586086),(1331,720663362091008147),(1332,7651246166),(1333,102816753819802),(1334,12550668447),(1335,7158160953350030573706),(1336,15168282794),(1337,103375628089502813068115986),(1338,13872496542212319518776),(1339,13872496542762679066649),(1340,55616823422433217888854151),(1341,16711041110),(1342,8053997654),(1343,7651115062),(1344,15200662100674456518688),(1345,114363102060679),(1346,1302675),(1347,1008893738108371040),(1348,1035927981598785687),(1349,1116976274834137143),(1350,1657421977235554384),(1351,14094393503),(1352,932353985255563403),(1353,113257751429198),(1354,16175087823),(1355,118208171557011),(1356,14430101639),(1357,10671570967),(1358,100615985512595),(1359,13208332681418425950255),(1360,127008828416202),(1361,16242229475),(1362,1072087206259336866963938205728),(1363,15167873163),(1364,15167496235),(1365,74961665682618988334882871),(1366,1695942),(1367,72846488503903778604712080),(1368,13872496541113814548536),(1369,16175087786),(1370,958573),(1371,932356185352691847),(1372,12550799535),(1373,1999089),(1374,14161272979),(1375,7084261359569871495198),(1376,133056410042454),(1377,6789226075724599992455),(1378,1116998272919207993),(1379,36573843362462369484898329),(1380,118211057508499),(1381,1117027414004408500),(1382,151046518514938761147261861910),(1383,19647258430258388293386262),(1384,299615645461891771488432029721),(1385,9150548933144977547322),(1386,14094393491),(1387,1933493),(1388,8929264525865199591447),(1389,12685009069),(1390,11745444009),(1391,29319661219450040407744537),(1392,15839232117),(1393,73147613014526682844774447),(1394,74055635544825806093287538),(1395,55012028466727877189181494),(1396,65289410679054060817121415),(1397,1661876646850478150),(1398,1103514963975757970),(1399,8412728724088966873233),(1400,132505044328583),(1401,8560329705973257461929),(1402,1445758842062897200),(1403,892989),(1404,102816283967647),(1405,108202661326189092844003375),(1406,1597594),(1407,1693488158186602552),(1408,1013416029702013078),(1409,132506252411087),(1410,14094557338),(1411,16376144059),(1412,16711852220),(1413,136903493427387),(1414,1657454966879428688),(1415,1080943079768596527),(1416,10551929453568162258970),(1417,1116998270905163831),(1418,116012101132438),(1419,864770298594459695),(1420,133605092835482),(1421,10671538323),(1422,8855301946026721869968),(1423,927847086018789423),(1424,74962293209726508034818248),(1425,9039931536143424225474),(1426,1103501219409182857),(1427,8412728726839155589314),(1428,7084401006900703273116),(1429,1855617744771940408),(1430,13872496542762007986201),(1432,65288746528713412862705809),(1433,1017924576259162246),(1434,31435871654542306642878486),(1436,11745411211),(1437,8412728724088966865041),(1438,702645114417717281),(1439,8412728726289198473410),(1440,106115020226720),(1441,5030631851262078839599242801250448),(1442,74960522106096258303393944),(1443,8892357587952331268290),(1444,10738720907),(1445,87421443170337),(1446,47153715432770366409023521),(1447,123709554925713),(1448,15101141152),(1449,15839469781),(1450,16624574910307145563291670),(1451,864776900026572833),(1452,123705729695889),(1453,12987016787981636993041),(1454,7084401006901038776476),(1455,1679514),(1456,1013412731167121555),(1457,13960339654),(1458,12986944727638752886809),(1459,1400655221998616608),(1460,819734300642893855),(1461,819750799357165599),(1462,26599578134303431016529942),(1463,10551929440923711389721),(1464,123708817023121),(1465,1098983874678390940),(1467,36574286084320138514333728),(1469,103366643826847),(1470,1085495067438227601),(1472,29319698144468883111936022),(1473,869298094524833945),(1475,29319698112917294823981078),(1476,10551803340134145040406),(1477,837748700830187551),(1478,68009161628213052516597791),(1479,87421443293329),(1480,10738720925),(1481,10671595665),(1482,1031429878388105249),(1483,716157013416132753),(1484,123709554942097),(1485,16926990841650492131721238),(1486,13577312604388730871887),(1487,26599578080272879938953242),(1488,12987052816778052313120),(1489,123709554942109),(1490,100615985512583),(1491,107212048482320),(1492,106115221414045),(1493,132505111371921),(1495,106115221397657),(1496,34156139337730741036646417),(1497,15101263953),(1498,8412634141899722317971),(1499,16175079631),(1501,299615645646426784365235789894),(1503,1089984921760809095),(1505,10551785325185745502233),(1506,103366643761311),(1507,9150675054829426393177),(1508,1089975025887764626),(1510,133055269994698),(1511,123708816728209),(1512,289712427268365160154757873716),(1513,1049444827861950624),(1514,117570471175457090184601610),(1515,34156139369260888311283782),(1516,13208413754460270772294),(1517,13960339595),(1518,16712098028),(1520,96718234826095207838384153),(1521,1720525),(1522,8744783628215627874498),(1523,36574286156395326617550880),(1524,15839273117),(1525,3579060207452397232153),(1526,11437373169657520209951),(1527,100616052662425),(1529,36573843362462369485094944),(1530,16309387477),(1531,1657439569421598768),(1532,118208238706823),(1533,1851597),(1534,1445722007819452472),(1535,299615645461891771489036132384),(1536,596758433233301074223644999712),(1537,102459378095159737850150922),(1538,6494033124652764766344),(1539,15839273147),(1540,74055413859582765645103136),(1541,72542670448848202592682128),(1542,1261651),(1543,679963),(1545,869290946692645017),(1547,1532077),(1548,1085473625619234989),(1550,15168258157),(1551,14295728282),(1552,12618009843415447429145),(1553,195614475623089176797392363538),(1554,10738720791),(1557,12655011418502538395680),(1558,16376094901),(1559,8929066404872709161106),(1560,100616052662407),(1561,127243907144476693860114454),(1562,299608089085196348100224221206),(1563,34155991687204313848217632),(1564,1950143852950315030),(1565,1695898),(1566,1695771),(1567,10552469903115632762905),(1568,74962330121226302499750032),(1569,16711639221),(1570,1695815),(1571,1654811),(1572,9187541523577433555138),(1573,1974453),(1574,136355684122836),(1575,73148756757709544305672338),(1576,827042477460455760500823244872),(1577,8376882779706391007930357639594050),(1578,136355684122841),(1579,11806461196059701379097),(1580,13209463093723271061574),(1581,132506990485703),(1582,132506990485680),(1584,1704143),(1585,1504253408134668358),(1586,8296332496021207130562548075782162),(1588,869298093920854161),(1589,1695825),(1590,4464548965583463874585),(1591,14564368591),(1592,16242098381),(1593,1302667),(1594,1532043),(1595,106115422830746),(1597,134706483789994),(1599,136355885252787),(1601,12953542773),(1602,12618099930801560543254),(1603,12618036865563303231567),(1604,103366643826845),(1605,1540347076943732806),(1606,1860102650487038022),(1607,8892357587952532471968),(1608,133055269953741),(1609,8412733227689466986690),(1610,9150675057028315545794),(1611,134151224402075),(1612,16376144045),(1613,16443416783),(1614,569517707961641409315949715604),(1616,1117025213773193430),(1617,123616834470152191827386402),(1618,106115422896298),(1620,8855486620551492485288),(1622,819754099772031030),(1623,15503843463),(1624,34156139369260888915304480),(1625,12987052816778589241376),(1626,127007486197895),(1628,127007553347719),(1629,136355684163789),(1630,15237406969485557424159),(1631,1080972771884539985),(1632,118208171556999),(1633,34155991763778151360233489),(1634,39880044870635198900265773264640671774),(1635,299615645461932311582263738393),(1636,58034269170230913495998497),(1637,1116992773347090489),(1638,102816284008602),(1639,819750794995089425),(1640,873792346357121158),(1641,133606166577322),(1642,106114617491601),(1644,927841582420713503),(1645,819741998902067247),(1646,819750794995089439),(1647,1080977169931051089),(1648,1089950282311917599),(1649,102816485294234),(1650,819734302320672799),(1651,123708950970513),(1652,12550750365),(1653,15839223965),(1654,927841588460568607),(1655,132502896590993),(1656,103366643802266),(1658,10671562899),(1659,1035927981598785670),(1660,7600743148397011410975),(1661,109413152407687),(1662,1654931),(1663,123705729720474),(1666,1089966774986334239),(1667,1094478076094881962),(1669,106114214731921),(1670,6715335506192099229750),(1671,106115020095641),(1672,106115020071065),(1673,7158160955549053804682),(1674,819708464468508697),(1675,109413622153383),(1676,1450157),(1677,127243907148985244444270679),(1678,869295894964723857),(1679,927841582420713489),(1681,103366643761299),(1682,240186966941167111731060932625),(1683,136355885244596),(1684,711654512695975969),(1685,1072108970797933207916078432278),(1686,1103514961828012178),(1687,113262180851790),(1688,8929066404873044705419),(1689,873796744135131270),(1690,1661894790738673720),(1691,3367548648892260790728930442054176270729756678),(1692,7896075758342134489233),(1693,873794544776331398),(1694,1695939),(1695,11806208973588706598929),(1696,968361341193633816),(1697,15168299178),(1698,1445686270402904102),(1699,1008919575893114927),(1700,13557293213),(1702,1657439569421631536),(1703,963870386017198219),(1704,824246153319104598),(1705,8486511180284925698087),(1706,8966144552701491953818),(1707,13557522571),(1708,133056813514957),(1709,927843788424085562),(1710,1080977169931173935),(1711,86871082917935),(1712,113260302041135),(1713,13577312602188029632529),(1714,1008919576832639023),(1715,12617969311018801094687),(1716,1008923974476701785),(1717,7600896314770914394139),(1718,8855274911783164182555),(1720,7600923311624432263215),(1721,927847086958313519),(1722,14429937811),(1723,8929021365024385925136),(1724,1089970077414260850),(1728,837768498281513018),(1729,8412526042313250930856),(1730,851283145722814619),(1731,846779545692659851),(1732,810742502202261534),(1733,864790096045736000),(1736,1720459),(1737,102816082665626),(1738,73148424815411904225353922),(1739,1094480267869478976),(1740,102816753819818),(1741,101716571013289),(1742,8929066404873380405418),(1743,11745468582),(1744,1117025214175502509),(1745,15168135341),(1746,15168037037),(1748,12416573609),(1750,123705729687702),(1751,6862891410292029530137),(1752,72846340947976033335263408),(1754,927843789497827386),(1755,36574175471427282584936465),(1756,16175136944),(1757,8301958174457740894356),(1758,819734302320672815),(1759,7158142932354115649670),(1760,118210050646151),(1762,7600878270131204579382),(1763,53199082463666751790989448),(1764,869297544769216672),(1765,12617982133),(1766,102816485359786),(1767,96768768680071),(1768,127005338452103),(1769,124258371461295),(1770,102816082485383),(1771,842269348324434055),(1773,36574175493945280184918033),(1774,127005405601927),(1775,788223404620783751),(1776,1089984367171985425),(1777,8412728724089973784721),(1778,96768768532615),(1779,8892141388779454971934),(1780,1286283),(1781,13577348635934797389872),(1782,111225640025577860217970735),(1783,8892141388778314014750),(1784,106115422945456),(1785,111232981829703800906448928),(1787,136905036882101),(1788,71633024136651145304473632),(1789,1089984367172116511),(1790,8892357587952599728322),(1791,16376537276),(1792,7896044216647773003834),(1793,14094393501),(1794,16376045725),(1795,15101190289),(1797,9150422813659485626426),(1798,83568655515672),(1799,9150404799260976144438),(1801,74959009283906837427200087),(1802,716156463526002742),(1803,1117015863091470423),(1804,87421443252359),(1805,5829855740962542395422),(1806,133053390389264),(1807,326709291443578763060133405436107263696928),(1808,1080981022584717456),(1809,873790147602374790),(1810,1117015867252736089),(1811,1026944424662982850),(1812,8929233021562488823895),(1813,74961665921321318558793817),(1814,11812593837),(1815,102265185525790),(1816,11812593803),(1817,6936750478822166659216),(1818,8892199937224012447774),(1819,1085491219281461295),(1820,127004197142558),(1821,15637799081),(1822,968376736504078470),(1823,255044967790932805512935505942),(1824,134702725243055),(1825,8855364996965891448886),(1826,7121262966551994310710),(1827,68009198616286143462899766),(1828,68917073721255315042222240),(1829,12987016787981637378080),(1830,74962330125716158634492085),(1831,837756402579759239),(1833,123709018071185),(1834,74960522106096258035064984),(1835,864778000075071521),(1837,133055000756302),(1838,108202698242195238399959087),(1840,26296534923593984359268377),(1841,864793942993674273),(1842,614091105974070521880817033383),(1843,129757540212891),(1844,7084252339176946802713),(1846,7121294487350735519774),(1847,8855450582408893153424),(1848,13893066891),(1849,1085491767493902508),(1850,8265069165717538734161),(1851,1695945),(1852,9150675058121249792105),(1853,8412589094907057373352),(1854,1026926829993599151),(1855,1116991675178483832),(1856,126458200187019),(1857,131953878524016),(1858,132502963740841),(1859,72845492303137862524829848),(1860,16174817467),(1861,16174776493),(1862,124806650757288),(1863,8412557571359201657000),(1864,1026919682631073959),(1865,8929151952371149840465),(1866,616567892894588976283856076968),(1867,9150548930945954291766),(1868,13872496542763753201720),(1869,123615100178952994481725446),(1870,13557522589),(1871,100616052662419),(1872,153824247165813226898073070772647151149090),(1873,100617126535303),(1874,299616552525231908976138125329),(1875,747778050492341194612722188326),(1876,100617059377297),(1877,13208413754460270772262),(1878,102264782872600),(1880,1013416031379914905),(1881,927841589400092719),(1882,4464580488031405129753),(1883,8375664084311025746090),(1884,102816485359770),(1885,126456320385126),(1886,1026919682631098536),(1887,927840490828922958),(1888,8486430115490425069607),(1890,837768498281513075),(1891,16241942714),(1892,98967590600851),(1893,133056343523430),(1894,963853886832238615),(1895,1008905284121591904),(1896,702645114417979425),(1897,113262785183791),(1898,1008893188151312417),(1899,810742502202146832),(1900,106115221594272),(1901,9150620988537844391975),(1902,1089957980906864687),(1903,1116979578671136815),(1905,1094476967924981783),(1906,11843201539279130247199),(1907,10551803352778528759833),(1908,869298093987979409),(1909,12550791337),(1910,118208171548817),(1911,931039112868091513011654033446),(1912,102816619552903),(1914,11806425149670160719904),(1915,87421510426759),(1916,11806208974138932191257),(1917,11437247068317056942099),(1918,279794095952431733781381193750),(1919,9150688561780017922200),(1920,34155991687204313848086545),(1921,11812552750),(1923,963857191340261423),(1925,133055269781590),(1927,1089950282311917615),(1928,12550791325),(1929,8855473044873370263623),(1930,91284893901607603404111910),(1931,12550791207),(1932,123617129618052973334986786),(1935,7600743172038122463310),(1937,127006143865007),(1939,1695891),(1940,1089957978893312047),(1941,1950089428668399654),(1942,10671595673),(1944,11745443889),(1945,15839371434),(1946,16174915754),(1947,1089950282311655455),(1948,8412728714190879137937),(1951,1013428677374107801),(1952,16174768301),(1953,720663362091032723),(1956,9150404794861318774800),(1957,15101190349),(1958,136351992602781),(1959,16644530333),(1960,1080977170870698031),(1961,1974389),(1962,15839084683),(1963,132506654736553),(1965,7600716159789226647583),(1966,1999053),(1967,1693488165703065656),(1968,132506654679185),(1969,279807093454708262015361998880),(1970,1974460),(1971,34156139369260889183739936),(1972,6862891440529069260833),(1973,103915124400186),(1974,123314123386407213708361757),(1975,927843789497942074),(1976,927843788423381039),(1977,837765197866680351),(1978,927843781712404511),(1979,16174653597),(1980,240186664156269352916145717279),(1982,123709554942105),(1983,123709555220639),(1984,55617266144289887205113992),(1985,8265105217604838694970),(1986,9150512885652569923662),(1987,702640713217089569),(1988,73146911889631993794707570),(1989,68623707732133345900019043124610875426),(1990,113643491624268673533354039),(1991,13208332681419566997542),(1992,594259581756525371023258894448),(1993,9150512902143969075257),(1995,810742502202245148),(1996,1515701),(1998,8265069192108703334433),(1999,13087752366),(2000,9187325328253854843050),(2001,105565599457344),(2002,1661864000654606384),(2003,1026919682966642856),(2004,6862891410292029530143),(2005,16174817453),(2007,1035907085978165295),(2008,931005871798895159290219675704),(2009,124807523311784),(2010,1085492317719601329),(2011,10551974491763392094230),(2012,1080963428250927248),(2013,1008893188419747873),(2014,111611772813446),(2015,1117005966950203439),(2017,1080950781652107311),(2018,132504104665261),(2021,711652310518341665),(2023,711654513232846881),(2024,132506654875817),(2026,133053390503966),(2027,9150422813660022513722),(2028,106114483216529),(2029,8412584595156056244392),(2031,133053390454808),(2032,8486367031562886520896),(2033,871584749913088801011032358944),(2034,8265069192107898028065),(2036,5030631862445970944682165109637176),(2037,87421711687819),(2038,927847080649941023),(2040,73147133363158017295720562),(2041,1035941170838364191),(2042,927843785537609759),(2044,8486466127797655748697),(2045,1040449725315760209),(2046,111225640025575111036100625),(2048,118210050842783),(2049,936857584748593199),(2050,8929151952371149709393),(2051,1117005966950203423),(2052,124258371461259),(2053,34155991763778151293124625),(2054,1581229),(2055,1089973376486047912),(2056,136351925076083),(2058,8338838155103873089670),(2059,1067478468093370536),(2061,133057014612080),(2062,8855148809893817745441),(2063,73148424815411904158269600),(2065,8892357587951122907289),(2066,133055940870240),(2067,8264843959342521901081),(2068,8855473062466562695215),(2069,1035907085978165279),(2070,12953444525),(2071,1089957978893312017),(2072,16309215434),(2075,136355683713144),(2076,711654512695713825),(2077,7084387477404552478753),(2079,106114013339694),(2080,68008940267284168001929247),(2082,932341339932147846),(2083,864778000343957537),(2085,878307482668359705),(2088,1932092624492609558),(2089,8707773032181896937610),(2091,7600923336367873310753),(2092,16174882992),(2093,8855364983771751915550),(2095,11806425149670160793647),(2096,19647221536757595215470614),(2097,96723215973969593341706272),(2098,279805883864684250897179738129),(2099,8486322008206566809616),(2100,8892168412026620747834),(2102,132502896582791),(2104,8855473083357954695207),(2105,72844643617810174343331871),(2106,34155991682700714220716049),(2107,73148313990801480787550239),(2109,8855446047466539458593),(2110,9150593953745940783137),(2111,8264961087019841667105),(2112,8892258482369363951663),(2116,69521130744118721045905455),(2117,75264561364439886183399594),(2118,8929192493566909300850),(2120,1121502421430042673),(2121,1089957980906864719),(2122,73146543022279770505740319),(2123,4543735173391625697805835942592648),(2125,133054866538574),(2126,8928940288138948984946),(2129,73147133322625620112515186),(2130,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277c0a981210085 0x3dac4dd839d0082 0x157422c88990ab6 0x10e01c8681007a) (w 0x3134542840702b1 0x156c0218fd5080e 0x59a01ec041007a 0x12344344043826e)) (q (w 0x116402d8899038a 0x40dc2ae816d02d6 0x4860218fd50336 0x1a320acc869206d) (w 0x3141b1403d807a 0x59e0338b871c3a 0x145c5e380ed0239 0x22642a28ae882d3))) (q (q (w 0xec5c38167018a 0x120c246813282cf 0x273c01d816902ce 0x15a40cd81210246) (w 0xee20280431faa 0x224a090c1c916a1 0x484812803b1a22 0x1a042f588a51056)) (q (w 0xf434286390072 0x101c326831d062e 0x31847ba403b8082 0x31a41ef80cd0102) (w 0x123473b88988103 0x204449813382b2 0x6544158e3302de 0x65409940819fbe)))) (q (q (q (w 0x10140218fd51fbe 0x38741a58ea48267 0x224c07881cb10f2 0x3f5c0ca80810266) (w 0xe434085eb114a 0x3f5418b90370c72 0x1a14326831d0086 0x1014203882b007a)) (q (w 0x20601d8fdf0082 0x2dbc7d8865d1135 0x1bf438086bf129e 0x5b41aa83d50246) (w 0x387402d88930562 0x2d440e68187039e 0xec7ef8081204a 0x193418e80431faa))) (q (q (w 0x101c4158405206e 0x1a042f588a50082 0xf434286390072 0x22648208fd48077) (w 0x2d442a586b1036e 0x16e20288a113be 0x2fac20a86511145 0x12347ef86531e16)) (q (w 0x1a1401d805b204a 0xf42f588a50082 0x39dc44c80390d02 0x20601c86810082) (w 0x4dc02180c10ab5 0x20ac20280811faa 0xf43428041080e 0x224a021c03b0c92))))) (q (q (q (q (w 0x10545c188730336 0x228c43c8f0b1faa 0x194432a8653026e 0x10c053836f0ab6) (w 0x409473b8899091a 0xec324900f00b6 0x20ac45089df0d0a 0xf42f588a50082)) (q (w 0x1a2c01dc0390d02 0x101429b811e8087 0xcfc2df405b880e 0xf4c1e882ab068e) (w 0x1c9437e8969173a 0x1b0c35f88991496 0x2f34588844f08b2 0x31c43c805b1e16))) (q (q (w 0x48c4e7815d02b6 0x101c41988a113be 0x66c7b5839d0866 0x16e4dd8121204a) (w 0x16d42078af31145 0x12346588a350b66 0x3b421180308103 0x2f1c26d8835043a)) (q (w 0x226435180cd0102 0x113c22c85d7206e 0x16c2ad855d014e 0x11409090250336) (w 0x10c1ce89bb1ed6 0x179c02088a113be 0x1a0401e85eb114a 0x11942b3405b8072)))) (q (q (q (w 0x3f5c636816314ea 0x253c3408895113e 0x40dc1aa83d10e02 0x3532040cfdf0326) (w 0x14e470e85730562 0x2048128b51039a 0xd541e887031496 0x10cc0a98653206e)) (q (w 0x21e2040cfdf0326 0x1afc7548b6f02c2 0xf4c7b886fd019a 0x64c0b88833112a) (w 0x232060c6811132 0x23c41988951846 0xa94066828b03f2 0x19c70e80c1052e))) (q (q (w 0x2f3422c85db1132 0x26ec7b580811e16 0x101c4ef8153073a 0x17ac45285e70082) (w 0x3f7c01c8681007a 0xee01d868b00b6 0x385202dc1b716a1 0x5f481b83cf068e)) (q (w 0x40ec3bb80a71292 0xa94351882d030e 0x16c8128add019a 0xe741df89bb1ed6) (w 0x11642ed88990086 0x3f5409b8d490ab6 0x179c2f588a50076 0x1a044508041007a)))))) (q (q (q (q (q (w 0x231a01cc9df0072 0xe5c0da8ba914d6 0x268201dc135076a 0x180a01ec34716ce) (w 0xc2c46340419cf2 0x153464a404387c6 0xed442d40818a8e 0x3061328d86811b)) (q (w 0x3c630d862310a5 0xcb205dc0850175 0x1e3c777411f868a 0xadc08041218ec2) (w 0x20740c9833a8267 0x1aca09ace570fb6 0x23a20a9cbcf039a 0x2e5447f41599ae2))) (q (q (w 0x337c73a890282bb 0x61c043899a82c3 0x59e13085e082c7 0x14840b4c0cf0a0d) (w 0x5be42b8ca482db 0x5f603289a51e0d 0x11fa0dac4a70aed 0x131c5b641cb9d0e)) (q (w 0x91667c88188487 0x3672145c9531321 0x53c3a8431d840a 0xd6e28f89648677) (w 0x35e219dc14d0675 0x35144c843638766 0xe7e28f856c86df 0x3212221c2c30c25)))) (q (q (q (w 0x134c2ad44fd93ea 0x52c0748b968a9b 0x159e11280cc81d3 0x407a2dfc2b112ad) (w 0x15d42bb84f91b2a 0x19362c890168c27 0x5544198895025d 0x4241c080470036)) (q (w 0x1ae41e880910216 0x141439d89490d8e 0x556065819316da 0x332339c3b90f4d) (w 0xda41ef46b19322 0xed464443df8596 0x204c0c587ac8d67 0x15a3bad0390fe6))) (q (q (w 0x7441ef405787ae 0x1e9e0e98ce687bf 0x2c82429c6551f41 0x129c1f9458f8b1e) (w 0x12de10184b687e7 0x39ea109c40b0425 0x9e42bc420b8416 0x29e10180a68817)) (q (w 0x5f2040c54f0101 0xc6c0fe417d82e2 0x13261f784c883fb 0x5922bcc407107d) (w 0x19943f54165801a 0x84e20082128fd7 0xaa2053c3ff014d 0x100c0fe42a98a76))))) (q (q (q (q (w 0x1006204857883fb 0x4ba2bccddd0199 0xaec517412f808e 0x13c404984ee907f) (w 0x1be4084832b05fe 0x1ae429280cf0696 0x27d43c2873b0dea 0xbfe09b8a5a8127)) (q (w 0x10d423284ed17a1 0x140c336856d0ae2 0x1c144fa894f1386 0x119628f86fd0e02) (w 0x844276c5b51d69 0x13c628f895c89df 0x3a320aac52502a9 0x203a42dc3b30762))) (q (q (w 0x1b346724869957e 0x24c45f2847c90e7 0x22860e785749137 0x277c4f584ad128d) (w 0x19c6c448c38aee 0x28547ed48ff9dae 0x40ec44e4953875e 0x3f3c81387da92ab)) (q (w 0x40642b810092c7 0x25963e783551151 0x20a24d2d07d117d 0x86c43c486990d2) (w 0x22ec1a389208437 0x2c341f049bb911a 0xd544af4a5b8d1a 0x1f4466388ba92bf)))) (q (q (q (w 0x22cc45788b9117e 0x1e8c1a58db694eb 0x203c41487c5104a 0x20a255fc81d1046) (w 0x1e8a574c823198a 0x2b42579c8250562 0x23a43eb88ed1f0a 0xd2c6634b0d91ce)) (q (w 0x2cbe3228e049643 0x2b3a099c2bd0265 0x34447dd4b37868e 0x19342f24b679daa) (w 0x2cec459464d8bbe 0x20e25b7c8b7115a 0x2c525bac149028a 0x4142541c47d1506))) (q (q (w 0x20e258ac6f3081e 0x281e4bb8abd140e 0xb6427a82010999 0x22dc4568bb713b6) (w 0xf14316868e899b 0x324423782010bbe 0x2a8a237c4c505b2 0x182424e85df09aa)) (q (w 0x367c04284cd08de 0x10a4215802f0526 0x155c54189310902 0x52c09b8b7512ee) (w 0x281a237c8b7115a 0x2dd2237c46f0d9e 0x11bc0c0818313fe 0x133678988e888df))))))) (q (q (q (q (q (q (w 0x1a3e44580db1045 0x3f7a1ecc3d916b9 0x145c2a48507019e 0x403c1b583c49263) (w 0x1ed443c436b8626 0x1c94495901a8f6b 0x251c2a58737204a 0x1ed43c18bfb1262)) (q (w 0xb5420a83f5089e 0x1954329802108b2 0x403a503c6511d96 0x80e1048203040e) (w 0x18040c390912075 0x12340678a4b1702 0x24c48128fdf0e6e 0x225c452854b0a92))) (q (q (w 0x179c3da8bfb0a2e 0x80c50385df0bd6 0x194c01084150f06 0x81e3288ecb0caa) (w 0x40944fa87431c95 0x247c026854b1262 0x81c104c68111b2 0x3b2c5fd8517082a)) (q (w 0x194c01087b50ca2 0x281c2ef85eb0caa 0x2f32103c7830406 0x80c503865318de) (w 0x224c0c38ed89263 0x12340678adf1702 0x152c2a490251fbe 0x19e428b8897114a)))) (q (q (q (w 0x177c2f587b517f6 0x19543298021082a 0x81c32686511d96 0x281c3c1893105aa) (w 0xb5420a82090406 0x842ef85eb1262 0x281c5fd8ecb0f6a 0x194432a87830ca6)) (q (w 0xe2103c5170406 0x343c44942099bd2 0x1fc40d081a71fbe 0x8240c3804d0d02) (w 0x24c6324868a8cf3 0xb5402b84591951 0x106a503c6510402 0x118c41e441b8b8e))) (q (q (w 0x1c744b48ca30e7e 0x165c2bf87550eae 0x123420a8a33126a 0x1d0c1b083d288c7) (w 0x201423183618dfa 0x235c42a8911117a 0x24d430f850888c7 0x474062836113ea)) (q (w 0x1fc44498adf1fbe 0x1a044198895113e 0x1234219844d08c6 0x105420d901b0ba2) (w 0xc4c33f85b3140e 0x24c41ce83b90632 0x82476382030cf2 0x1ed432482fb0402))))) (q (q (q (q (w 0x3b2c3c182070caa 0xd863298f0b0ca2 0x40943b286051d29 0x804324865106c2) (w 0x30fc7854361840e 0x1b1c7ea84bf1fbe 0x70c0eb81d50ca6 0x17cc2fe83c50eee)) (q (w 0x10346248b090bce 0x15cc0c38483088a 0x45c10382030aea 0x406c1b082091d8e) (w 0xa4c35d441b8b66 0x314a231c4bb1d02 0x1db423083ed0b0a 0x3d9c4bf89a30a3a))) (q (q (w 0x10542468cb1173a 0x61c2318c6105aa 0x194c76583e71e16 0x194412082470f06) (w 0x17cc1b5900f078a 0x31242708b090bce 0x3b1c08b8203081a 0x16cc80d83610412)) (q (w 0x1782120c41b204a 0x403c2f98671135a 0x9042e285cd1546 0x9d4346424186c2) (w 0xd84807841b8be6 0x11dc5d9902488c7 0xb5420a844f12d2 0x118c24d44bb88b2)))) (q (q (q (w 0x118e1b0900f0be6 0x7fc1b586750d15 0x3f521b5c4630412 0x61c588811d02f2) (w 0x156c051812308e6 0x1b1c10480a7008a 0x10345e684bb0e52 0x1ed41018ec7022e)) (q (w 0x191c1b084630caa 0x3c2c3288ecb0cfe 0x406c120836b0ca6 0x8740664045840e) (w 0x21dc0188be10147 0x5140bc89af1f7a 0x10ec70e80671faa 0x12d42ad8187088e))) (q (q (w 0x40942638b510ae6 0x3f7c067816d0a12 0x10544a489ef008a 0x12ec16a87290e46) (w 0x3c2c2068bcd08b2 0x194432986471d96 0x19543da836b0cfe 0x80c80d824108c6)) (q (w 0x1167638117040e 0x3e9c13982bd1ce5 0x312462e87830936 0x3b1c1b080450bd6) (w 0x1f82022c203022e 0x321c282888b019e 0x22cc0d187b682f3 0x22ba103cb570ffa)))))) (q (q (q (q (q (w 0x2292120c8bb091a 0xfb43994273891a 0x1121b0c47708c2 0x11941e840458c9e) (w 0x359c6e2868e86d7 0x140c2af85050a06 0x239c6f588ec8877 0x321a223c601091a)) (q (w 0x2f62231ce4b1416 0x20a2232cdeb0eb2 0xd02239c7c506aa 0x19641c3449b83aa) (w 0xed482344bb8a3e 0x5044d94585875e 0x205c41086cc8b8b 0x378c25c84008b8f))) (q (q (w 0x2d3c5a88b228803 0x2c9c25484008b9b 0x38d2200cbcf1c92 0x7541f383e30752) (w 0xcf4434834b0f8a 0x169a2e8c829101e 0x36c59a45a78772 0x3a5c2de4605882a)) (q (w 0x22e452788be8c3f 0x6341ea46719176 0x19e647f8ebe8ceb 0x1f443f181f50d61) (w 0x1fdc0c688ac8d63 0x1b4c1df8b448e3b 0x17ac5fa84b68eb3 0x21ec0cb87a8896f)))) (q (q (q (w 0x1ed615e8f568ecb 0x23fe412818d1005 0x1802498cfa50c01 0x14943e249ad854a) (w 0x91445749af9052 0x1f043668906848b 0x67c0d181a70fce 0x1f0248bc91711ba)) (q (w 0x231a503c907035e 0x231e1ca839705da 0x3bea1b3c3671b91 0x389c2b94a0b81aa) (w 0x278430e8504949f 0x1cac7be4a8393ea 0x1f6c0d387d095bf 0x67c3fe4b578f86))) (q (q (w 0x22144e6881c96bb 0x22b4154857296f3 0x32ec4a34b7f9166 0x331c3308ac49707) (w 0x398c45f88b90fa2 0x15142064b8590ee 0x26c445d454598de 0x2e5e2c185e4972b)) (q (w 0x33bc4cb80e119a1 0xb4a5d6cb8f0302 0xa025dcc0610786 0x2b7c5a88575128e) (w 0x2f061ac8d8a977b 0x2e52179c2f31999 0x266a5cac5b30b6a 0x2f2e0c382071722))))) (q (q (q (q (w 0x253c1d88ae10cd1 0x17ac1e186dd1d7a 0x11c66d184711566 0x253c3ad86170cd1) (w 0x3a9c5548b9c8c2f 0x3a430b86dd0ede 0x11c445d8b17170a 0x22dc43b8b7f172a)) (q (w 0x22f432988bf0b06 0x197445c82110cb2 0x11c6457866110f6 0x3a9c334c6e91449) (w 0x179c2f0824f04ca 0x22e410885830bfa 0x21dc330887b0cba 0x19a46b946e98cb2))) (q (q (w 0x19a645d8ab304ca 0x185c36e876f0dd2 0x84432988bf0b06 0x198443d865d1172) (w 0x22f443b84710906 0x16d433444718cb2 0x22fc2c1887708e2 0x196432e88b90ca6)) (q (w 0x11642878aac88e3 0x2dba334cd730c2f 0x3a42a687d10a5e 0x2c5c43b84710296) (w 0x19a432c8653117e 0x233443b40e9915e 0x3a632c866901d2 0x2092238c3a91a0d)))) (q (q (q (w 0x19a645d87bd032e 0x18fa36ec765101d 0x22dc45687ad141a 0x1ec43dc8a0c8c7f) (w 0x18fc0c981970f3e 0x4745988bc08c7f 0x15642ef84f70be6 0x22b445b840d0a8a)) (q (w 0x22cc5f587d10da6 0x318424184a908f2 0x1b4c55188b108aa 0x10ac2108029005a) (w 0x1b4c41c8aad081e 0x6140a5887688f3 0x20e423c881301ea 0x30c409a44798da6))) (q (q (w 0x11e22f9c6d3030e 0x13544bb44798cb6 0x1d9636987988dd3 0x11642ae814b0ef9) (w 0x1eb441c8ef1019a 0x11e636984790eca 0x1a2a3b2c0651029 0x164444d838f1936)) (q (w 0x157455185df0bca 0x2c32d8459195e 0x46627981188efb 0x209c47c88670fc9) (w 0x4064f581008f33 0x140a3d8cea30199 0x30c44cd47b98a3e 0x2402554c6d3030e)))))))) (q (q (q (q (q (q (q (w 0x23d647a891d1966 0x2b863f381931051 0x3e0258bc77d0089 0x2f405d435986b2) (w 0x16413c80891302 0x10842a94059980a 0x31c42f8031017a 0xd6402c80090442)) (q (w 0x198461882f102ba 0x2c0c38aa90066 0x1660758b170da6 0x1d8a044c4f70231) (w 0x2ee22c847d0b1a 0x294482940bd8016 0x3ae15280ee818f 0x180c07582970f61))) (q (q (w 0x4662b887471496 0x1a1a02cc0590be5 0x10345fd85f10c5a 0x2c73b855909aa) (w 0x61c41e415d88b2 0x1a1c2ba839d0bce 0x13d463782b10d16 0x12a44ed89771c3a)) (q (w 0x197c76542218906 0x406c5e381190b6a 0x21dc58b9037017a 0x198481280590da6) (w 0x57480d88770442 0x2f400586d30906 0x14945fe899080b3 0x16463040bd86aa)))) (q (q (q (w 0x11642c640598efa 0x34f40f7405980b2 0x7cc0a689c68233 0x53408c415d8bca) (w 0x1164738815d1876 0x33f40f7411980b2 0x46402c8ec708b2 0x7cc6a1415d8cb6)) (q (w 0x1640ae8f2706b3 0x5764fa850280b3 0x8844d68bc715d5 0x406c1c3840f019a) (w 0x19745568a370bce 0x13c3c984830ec6 0x1564263855d17b6 0x80c43b80a11546))) (q (q (w 0x4408c80450da6 0x16632d805908b6 0x46605680a91609 0x22dc410818d0ffd) (w 0x88607a8e4e8407 0x3c02210c2011639 0x13ec4c844f58b6a 0x1f6c75a890689f7)) (q (w 0x30841c34553910a 0x10060e684008b1b 0x17ce3bf872f09a1 0x33c610832b013e) (w 0x1d0c4fa874d0dea 0x36e471d8a42813f 0x3a2413382c10e5f 0x17ac55985df08be))))) (q (q (q (q (w 0x160c32e8653201a 0x256c4c3887484cf 0x179c13586fd02ce 0x328c1d3883d07a6) (w 0x215419f83430d32 0x307430047939222 0x1d1c4758a4b08b2 0x14840b68571082a)) (q (w 0x223c3c18a7d009a 0x248c328891b0caa 0x2c440318e9a8f63 0x7440dd87bf104e) (w 0x1afc4fa87b10fca 0x29f402688d710aa 0x18e4918655111e 0xa5c031876d14b5))) (q (q (w 0x22f41d78df107c6 0x1e0c026833d0f26 0x194448d8655111e 0x20141bc86830d96) (w 0x248c32980450c5e 0xe5c6e8833a80c7 0x2ac17b462f84c2 0xea45e240ab8da6)) (q (w 0x6fc1dd40ab8156 0xe441c580430777 0x10e43a89130156 0x2bc0598b051bf5) (w 0x2ae021882710ea 0x21d403b8c3b11d5 0x246a1c5c043104e 0x84449187938ca2)))) (q (q (q (w 0x272c195832f0696 0x223c0648bc30d82 0x74479b47b18da6 0x21d41f187b10fca) (w 0x2f24021882705b6 0x1b4c05582f70616 0xe2c0a088050246 0x2f0c1a589f88087)) (q (w 0x31ac47540ab8192 0x286c70c8f888617 0x15d45b8854a8717 0x52c1dd81808f63) (w 0x2c2433143bb90ea 0x39dc206842b0852 0x288419d8455155a 0x1b4c46c8913075e))) (q (q (w 0x19403b87bf11d6 0x10c43a83bb104e 0x1f9471483148087 0xeee572868a862b) (w 0x1ffe43a847515c5 0x1d44410c1490ab9 0xee48078a791f7a 0x82450c90a507c6)) (q (w 0x139c04f485fa01a 0x19744fa88f91842 0x392c4b0891b0e86 0x14bc026848d1642) (w 0x167c331409f8696 0xb44133825b1b72 0x1f94787809f123e 0x11449187ff10be)))))) (q (q (q (q (q (w 0x10c369888f10ea 0x371a3ffc8751e52 0x403c16583e70492 0x12fc27983b91b22) (w 0x32542ba868b1576 0x275c309857716a2 0x9260228209022e 0x241448988d908ea)) (q (w 0x1e72309c0430ffe 0x1ffc482861303ae 0x1aea309c87508ea 0x16a455646bb8142) (w 0x23ac02186bb1546 0x2d243a840438c26 0x184e4cb85a99432 0x248c3ffc51f1581))) (q (q (w 0x15c4725830a90bf 0x2644185c7051386 0x22f41aa81ad10ea 0x2aea43bc52f0086) (w 0x37fa45bc5eb1812 0x247a4e3c639073a 0xd542978877116e 0x10c45e87e5035a)) (q (w 0x17ac258806090ef 0x236448983d5052e 0x22de02188bd035a 0x22dc1a28655111d) (w 0x1b2a45bc043117a 0x23ac7b182710d3e 0xd441a6888f00b2 0x247c4c88be11dea)))) (q (q (q (w 0x15b43a68949116e 0x6b443a891110aa 0x1141bc8043117a 0xd347148a7a869b) (w 0x21dc49187e50ad2 0x46e08d88ea869b 0x29f461080cf1019 0x1dc4138a8f098e)) (q (w 0xd44108879286a3 0x10c45e834510ea 0x223c022811b1246 0x1f9443b89230caa) (w 0x20140918bc28237 0x168474e855d104e 0x14a429684ae86a3 0x235c4168e4b08d2))) (q (q (w 0x10c45e81ad1222 0x11641a844af90ea 0x292c4e184af11d6 0x1bf438187050d7e) (w 0x223c08d891f17c2 0xd3402283790caa 0x6b443a88771246 0x46e02188bd0fca)) (q (w 0x6b41aa852f1a49 0x248c1a88044869b 0x295c37e86bf069a 0x10c45e81ad068a) (w 0x11644478c6b10ea 0x1efc3f288eb00b2 0x43608d810d0236 0x46e0868bb71209))))) (q (q (q (q (w 0xd141a6c059111d 0x2a845514351917a 0x11644d685e70bbe 0xd4452b87031496) (w 0x6a443a811b123e 0x10c45e87e50f7e 0x1e7463588750f3a 0x2d24846411b90ea)) (q (w 0x378c01f8b9886a3 0x2e440c1802504f6 0xd4463889950ea2 0x341441381c11692) (w 0x21d408d88d91226 0x4344828043117a 0xfc70388ea807f 0xfe08d810d120a))) (q (q (w 0x21d43668f7d1db9 0x244c46c803f0102 0x46e6308e92821b 0x260401989ff0111) (w 0x25dc67e8c610ea2 0xfc46c891318ea 0x2b647db408988b2 0x2a8c1a3885f06be)) (q (w 0x229c02286bb1246 0x22f4086804d120a 0x23ac02c888f0086 0xcf47bc43519a0a) (w 0x246c64e88f90422 0x25dc215842909ee 0x30ec2a2840d0676 0x244c73b8455155a)))) (q (q (q (w 0xfc086890511b2 0x21d402188bd054a 0x34144758059111e 0x224104435186a2) (w 0x20146fd803f038a 0x141a044c87506a2 0x37ea0e2c4150a3e 0x37ea1a8c87518c2)) (q (w 0x247c43a83510956 0x1c2c74540898112 0x22479b43519772 0x38642d4408990ea) (w 0x224413803f0372 0x209c309803e86bf 0xd7c3ce44298112 0x42740c244af90ea))) (q (q (w 0xe7451e80c10296 0x209c01f8043117a 0x1fc2ef45298112 0x294c294883d0bce) (w 0x12bc3b18459123e 0x43402688d91226 0xd7c3df82a30906 0x6c443a8043117a)) (q (w 0xfc04488270852 0x1efc034909a807f 0xfe01f887506be 0xde4021c2091479) (w 0x1fe138869f0d96 0x147c447866111f1 0x25241ea8063068e 0x13457b86010eee))))))) (q (q (q (q (q (q (w 0xc0411c86ae80c7 0x252449383d50ece 0x330c3a6827108d2 0x21540318b5b1762) (w 0x13415884971222 0xc0411c807e80c7 0x292c1ea86010c06 0x15bc3a687471292)) (q (w 0x134488885500c6 0x3fc2031c2b1092e 0x6ec60983e3140a 0x20479f407f807e) (w 0x23644898063120a 0x2261ce807f117a 0x28f45b080c10ea1 0x236448980811746))) (q (q (w 0x4361ce807f117a 0x22f40de80631209 0x247c3df839d00fe 0x2ce42d68a9080c7) (w 0x13044ca875108ba 0x2240318997021a 0x18e48f803f0f7e 0x42741c58feb1479)) (q (w 0x22f40318b8f0372 0x28f2031c39d00fe 0x375c3a840398072 0x22601f8cf10286) (w 0xe445e86d314a9 0x226031839d0112 0x2a9c086c5ab1545 0xfc0448b390302)))) (q (q (q (w 0x353c55381848113 0x1b4c67b865d0b56 0x8e61318b39000a 0x30411c80431179) (w 0xe4031839d007e 0x3060a58cf08073 0xe61ce803f0072 0x248a060c0c1007d)) (q (w 0x1144758239813e 0xa5456e8d17155a 0x223c01f80630fca 0x241448f80c10da6) (w 0x22401c88bd0386 0x11411c40c1873a 0xc0648287e50473 0x318473b81170989))) (q (q (w 0x1b4c447830111d6 0x6fc0e180c104c2 0x18c01c88bd0112 0x27201cc03f123e) (w 0x298a00dc01b06f6 0x374465c84810bba 0x18e6ee842b0452 0xcac02383050035)) (q (w 0x1bd458881090216 0x13446b86c70d72 0x6e413888f01b6 0x72445e862f1479) (w 0x236448989d512da 0x2e1a023c39d007e 0x31ac482804d187a 0x248c02389050ffe))))) (q (q (q (q (w 0x229a023c0db0ca2 0xe04091808999e2 0xfc28f848d170e 0x1b3467040c1873a) (w 0x23ac06089050603 0x236448980db008e 0x11e3288923009a 0x247c023865f111d)) (q (w 0x11e5608039104e 0x6c3c784a51659 0x223c534834b0a4a 0x1a6200dc39d0da6) (w 0xe9c4a784eb0b76 0x2014380877b074a 0x98467481f50d06 0x22f41aa804306f2))) (q (q (w 0x248c02387e50036 0x244442a85950ca2 0xe4026891f007e 0x8341a18f2a8037) (w 0x17fc4c1888f0eee 0x1a6411985b71d1e 0xb6c2f383a5074e 0x59c3418297100a)) (q (w 0x98455c8ce90726 0x244442a804306f2 0xfc6d2839d1226 0x9840b78720808f) (w 0x116420f40c18da6 0x35dc15f806711d6 0x1f9424d90a507c2 0x201449186630156)))) (q (q (q (w 0x824022838106fa 0x1b4c44780c1114e 0x244c5fd8047117a 0x209c48f839d11b2) (w 0x2a8c6d2891b0072 0x261201cc03f0036 0x176c346404788ce 0x333419a8c2e8467)) (q (w 0x97e01f825f001a 0x247a182c3d31179 0x2a466643358586 0x375446c87511a66) (w 0x97e12f835f807e 0x97c553810d1305 0xcb2086c03f06be 0x1c54368425f8696))) (q (q (w 0xe2e11c890486bf 0x2b420fc0a90ab5 0x24140e182488853 0x2e2445e8827013e) (w 0x82401c880507a2 0x1bcc4f086a50dfa 0x31402688d91226 0xd2c2fc810d114e)) (q (w 0xd7c10c409f91d6 0x141405a823509a2 0x14942ca81090216 0x6407b88f90cc6) (w 0x5dc4138b390ea2 0xa1435b86a50e72 0x83449180c5007e 0x3f428885c2816b)))))) (q (q (q (q (q (w 0xf4445e82490386 0xe1440280b50e0a 0x236448982090072 0x17e408688a7009a) (w 0x10a4190838b0fca 0x27c19582e1065a 0x1f941a580c511d6 0x27e08688a71246)) (q (w 0x2d614b82c10609 0x422a07ec52502d1 0x114369803f04c2 0xec41b1416987b6) (w 0x37ac2f38ad68433 0x248c14b891b123e 0x1c0c5258abb008a 0x2ca445e831b07a6))) (q (q (w 0xe740c3829707b6 0x23c3a8423582b6 0xd1c44782e7044a 0x252435383d10712) (w 0x1d5c2bf85990ec2 0x215465182ab055e 0xaae106803f1222 0x138420b844b1929)) (q (w 0x23ac74983fd0116 0x120c2338aad0eaa 0x180c20784350afe 0x292c51f85991bd6) (w 0xf4c37e8703126a 0x1144918e790556 0xa44149824f041a 0xc6c45e8abb123e)))) (q (q (q (w 0x244446b82fb0772 0x48c0c388d91226 0x17448d88a7073a 0x2a8c6d28aa717f6) (w 0x8d611a815b007e 0x23ac20c806d0d35 0x103c2bf8aad0eaa 0x235c42a8a3f0b32)) (q (w 0x1bdc47c42ab9236 0x1b1c7738b110fca 0x2fec41382ab0ec2 0x23c0a280a9014a) (w 0x83410e823f0ea2 0x223c14989231cf2 0xf1436983db02d2 0x61c46c89131af2))) (q (q (w 0x2a9c45388050246 0xfc5518da507b2 0x36e20b4c91f02b6 0xf140b48e3b07b6) (w 0x2a8c6d282351af2 0x1a340adc15b007e 0x2b640bb41698bd6 0x2d605a803e843b)) (q (w 0x36e47d58e3b1af1 0xfa11ac03f1896 0x9d4147423f9c76 0x8fc5218d791b4a) (w 0x36e40308f651896 0x8fe02285eb007e 0xadc15e8c4b1af1 0xde401f823f051f))))) (q (q (q (q (w 0xe46fc8ad68557 0xade45e82ab123e 0x70447c82170f31 0x15dc08b8b270fca) (w 0x123448285730d9a 0x244c63088eb056e 0x22f4155891f11b2 0xb9e1bc80451246)) (q (w 0x35e41738483056d 0x346414b82ab05b2 0x2bd401c83d2856f 0x2ca2173c91f092e) (w 0x241417383058412 0x1efc10088bd052e 0xb9e1bc803f0576 0x11417383051881))) (q (q (w 0xaec10082ab06f2 0xeea15bc03f056e 0xacc6bc83b9039e 0x442173c03f0572) (w 0x246c0bb83890646 0x1fc32e88270072 0x23e436386a7129e 0x147c3bb876f0fca)) (q (w 0xa5c5d886011bb6 0x247c24b86d3111e 0x179c1e38d770556 0x1a2c324892315ae) (w 0xae41598d790772 0x446482803f056e 0x1a2c2a2864b167d 0xee446c8913022e)))) (q (q (q (w 0x1db42fa80aa860b 0xf740e18a5b104e 0x33c1828e930492 0x16543288a691246) (w 0x247c1bc88d91226 0x1b4c44782bf0556 0x35e42d387e50772 0x201401f82b90566)) (q (w 0xb9e15b811105ce 0x39e431c834b1a69 0x11434589230082 0x3a4c48f83790083) (w 0xafc14b82ab123e 0x1f941dc86d3111e 0xae41598d790b4e 0xb9c15b8111007e))) (q (q (w 0xc146358040860b 0x4442d387e505ce 0xae44478d790772 0xa5c15b86d30566) (w 0xaac48f8379007e 0x198c73b846c8083 0x446551804508b2 0x48c01f83810111)) (q (w 0xb6c6664089873a 0xb9e7758d78856f 0xfc15a82bb1af1 0xc162b48314856b) (w 0x1faa18ac65f0fd5 0xfa113c225044e 0x220c149431b9572 0x11422c803f0cc6))))))))) (q (q (q (q (q (q (q (q (w 0xc8c32e81108647 0xc8e369831b0223 0x428c0e881bb2125 0xc6c80682390fca) (w 0xc8c4758235123e 0x114211ac6d3111e 0x1c6420e8c510002 0x1c4450887330e12)) (q (w 0x15bc5d085270aca 0x28cc52589c30ae2 0x123437e87030e0a 0x202c1a38a7e8003) (w 0x442191c501009a 0xc8c00088eb00b2 0x82402288051246 0x13448888d7114e))) (q (q (w 0x4462808235117a 0x164191c6e71609 0xfc55c811086bf 0x247c18d823e8223) (w 0x2b6c01f41118222 0x23ac231891a8637 0xd1c44780591462 0xfc48888d706d6)) (q (w 0x2b0c18a4363809a 0xd1c3f2888f044e 0x13401f880b18ae 0xdae7258e5a862b) (w 0x131c18a87051386 0xbec186831306c6 0x8fc48f831b078a 0x22f402188f9009a)))) (q (q (q (w 0x82440288a7046a 0x4440228bc71246 0x1341b5423f8ad2 0xd1c113888e85f7) (w 0x1d344a4880b0526 0x1341b184c705f6 0x201402188a7007e 0xbee02289230412)) (q (w 0xbec1a7830b07a1 0x2f1c11f8f65123e 0x13402180451246 0x23e411a88bd0ad2) (w 0x10e01f8ab90222 0xfc802848d0669 0xec415a411188ea 0xea416c42358086))) (q (q (w 0x17e417382790402 0x10c11a8279007e 0x247c15e8218846b 0x8d6021803f046a) (w 0x1c843df877d1bc1 0x33c419d8043056a 0x98411a8bc5104e 0x3c5c197423f807e)) (q (w 0x36c58886c11396 0x13411f82eb111e 0x209c1c982db0246 0x8d46788261178a) (w 0x2f14817423f807e 0xb9e01f823504c2 0x1f9449185430239 0x83401384ff007a))))) (q (q (q (q (w 0x13401f8d771306 0xc3c447810d052e 0x1efc15a82eb1b32 0x23e454c88eb05ce) (w 0xcec16d8827047e 0x8d46788393178a 0x8d6021803f04c2 0x8fe0219095007d)) (q (w 0x8e41dc807f0fc9 0xacc15c888f1af2 0x2d445e891f0da6 0xa5c026803f07a6) (w 0xc1203fc2350086 0x270c2b88bc714ba 0x48c044807f0e0a 0x8d40228569009a))) (q (q (w 0x247a044c0430222 0x15c428f8001051e 0x244446b87051386 0x824402804d007e) (w 0x44411a80451246 0xdfc02040b58086 0x10c026808900fe 0x1fe05a8235114e)) (q (w 0x1041bf83d3047d 0x2d403f88270252 0x229c0218297009a 0x1fe11a8209100a) (w 0x2ec437e83d31aed 0x8743ff891f0d7e 0x178c55185e70bd6 0x104127837f0bca)))) (q (q (q (w 0xa5c01f804d0252 0x82440288a70086 0x116411a80451246 0x1fc4758059111e) (w 0x1d441278cfa8113 0x30f40a481450082 0x22441384811876 0x229c03f88eb08b2)) (q (w 0x13401f8043046a 0x27bc3a1898c8083 0x3252021c6c10d7e 0x102420288d91226) (w 0x2ad4498407f8ca2 0x70c45e82b116ee 0x267c3df8e93177a 0x1f9404f85250696))) (q (q (w 0x13446c891315be 0x10448289230a02 0x11ec1c28e608113 0x27c83b88bc813f) (w 0x27e0208905009a 0x244c04f83010fc9 0x27e020890511b2 0x1f9423d82491179)) (q (w 0x27c4d983410246 0x244c4758089104e 0x10448288a711b2 0x1d4455080a08113) (w 0x224031845919fa 0x194432f801b111e 0x247c560803f00fe 0x6c77582188037)))))) (q (q (q (q (q (w 0xfc13087fb007e 0x1f9200dc01b0cbe 0x27846d6832b019e 0xf544e686fd104e) (w 0x48c16d88bd068e 0x33c41c982970582 0x104482804d1572 0x86401f8261021a)) (q (w 0x197c5148923111e 0x2b0401f82610ca2 0x251c2ba407f8036 0xaac00d40899976) (w 0x22200dc07f114e 0x2d44482407f8ca2 0x179c62640898082 0xe4158883d008a))) (q (q (w 0x27e48f804d117a 0x241404f81c3205d 0x27e3df88eb0082 0x20f205ac3af0181) (w 0x2d445e80390562 0x22404f81670bce 0x128425a891f0f7e 0x13401f84830966)) (q (w 0x6c5518041120a 0x46c41e4089880e 0x27e02687bf0562 0x11ec5678123056d) (w 0x1f9441383450192 0xe404f82e9133e 0x59c05a85e7117a 0x2a8c026803f021a)))) (q (q (q (w 0x241448f80890036 0x293c331409f8082 0x6c46c8913008a 0x27c02089050642) (w 0x11246fe40898112 0x244c044809f880e 0x226020890511b2 0x304c1f182b3076d)) (q (w 0x22f43f281d51d62 0xfc19e83470696 0x25da05ac041120a 0x32545fd84bf09a6) (w 0x99c2b9857503ae 0x6c55186631c4e 0x104482891311b2 0x2ae40ad868a821b))) (q (q (w 0x12fc74c80850c72 0x1c042ba8977129e 0x14cc2a684d3149e 0x32545fd866307a2) (w 0x2a8c48d804d0072 0x2364332803f0036 0x22f402089051226 0x52c0b44111923e)) (q (w 0x12e43df8067104e 0xfcc2b9855b11d6 0x198c29984d3191e 0x434088870f081a) (w 0x23644898665016a 0x6c5518041120a 0x424a05ac0890642 0xd143f281d3037a))))) (q (q (q (q (w 0x11dc394894903ea 0x15cc2ba84150906 0x350c227854b11d6 0x9846e98a7d14e2) (w 0x13446c8913008a 0xfc00d8aa31236 0x10448280b51246 0x2c2c206410d917a)) (q (w 0x244c022865318e2 0x2d4491808911b2 0x19542c74089821a 0xd3204fc5eb013e) (w 0x8241e240b58112 0x36844368f651896 0x1b4c00d8aa3007e 0xfe044888f0caa))) (q (q (w 0xd542928f8b1501 0x12fc27086cd0fca 0x244c46b8855081a 0x6c48d804d11b2) (w 0x2d447586d3117a 0x19544918a7f0906 0x1044828c71007e 0x436044888f0cc2)) (q (w 0x2f342f3844f12fd 0x120c0868407189a 0x246c53f84150cc2 0x247c73c80b511d6) (w 0x223c32a801b007e 0x16d4563403f8112 0x145c3f2891f0072 0x15cc395809f1246)))) (q (q (q (w 0x244c01f8bfb0caa 0x104482804d11b2 0x22f400d8aa31236 0x6e044888f0da6) (w 0x5da01cc6d31ae5 0x1f7c64a403f825e 0x14cc29c86590faa 0x19c3e240418a76)) (q (w 0x1f7c0208dfc809b 0x1343eb40898faa 0x15cc25c879f1606 0x41b449d404d8082) (w 0x2a3c3e4825b1896 0x1f7c2698d91176a 0x101c32c8aa30faa 0x197402680890812))) (q (q (w 0x2262808e0c809b 0x51c69884d9151d 0x27c6a08184813f 0x2260a580890642) (w 0x289204fc0690fad 0x2c6461740b59a82 0x116c04f410d801a 0x1e7c71e8265021a)) (q (w 0x2d4002814716b2 0x3f7a044c0890f96 0x22604480b58cb2 0x6c34081410f9d) (w 0xa1c090410d8cb2 0x1ac42418949186e 0x1f3c0869047149e 0x1f443ea87df0d02))))))) (q (q (q (q (q (q (w 0x2c4c32c801b0112 0x1f9c2da85011c1a 0x1f8c32e87e10ca6 0x313c626404d809a) (w 0x19842a68d750aba 0x3f7c02686530cb2 0x1943e5404d8cb2 0x19ac1e586028113)) (q (w 0xebc0608088821b 0x15d2044c659009a 0x13402080c183ae 0x2247bf87c48223) (w 0x13402081110f3e 0x2d4c2aa4041816a 0x6a026c5eb0892 0x193c00d40898cae))) (q (q (w 0x1f6c2988fca816b 0x6a088c3c716ae 0x1db42dc411b8cb2 0xfe41fa8dd2825f) (w 0x254c7208b0682b7 0x9844d441698572 0xeb40b483e10da6 0x95c18e4169875e)) (q (w 0x5a636983ad02d2 0xc720e9cd470199 0x2d1210cc6d304ba 0x1b4c1f183e50816) (w 0x395210ec205075e 0x1b4c60385410b92 0x75c11ac1ff075e 0x87610c8169043a)))) (q (q (q (w 0x306211cc1d513ad 0x8e410e83d706ea 0x52c463421d8da6 0x8641d78a150376) (w 0x25cc4e68b6a8473 0x2de428f89611e82 0xb6c12e8392847f 0x5a41d78021047e)) (q (w 0x7440c38239043a 0x876369833d13ae 0x48c63b8277180d 0xdb476f8c83043a) (w 0x74411c8169019a 0x9f43c8421d93ae 0xebc10e8a1d1be2 0xb1411a421d8432))) (q (q (w 0x8740b48df11f8a 0x193c1b942358432 0x87411a81ff040a 0x2f320ffc6d30432) (w 0x191c60382058bb6 0x193c3698721160e 0x37c210ccc43075e 0x1b4c39089a91f72)) (q (w 0x1b4c5a1421d875e 0x419c27687ba846b 0x3f0c032879f0f82 0x20a427788228473) (w 0x8fe3e2880f104a 0x1f6211cc6d30472 0x8e45b542578c72 0x8d40e180cd047e))))) (q (q (q (q (w 0x8640b483af0042 0x5a45b542398da6 0x2c54196425d8da6 0x358403289b508fe) (w 0x24cc108817d1c6e 0x8e410c802104ba 0x70c1298169019a 0x72c2af417d8da6)) (q (w 0x1bcc39c8507081e 0x17442928211065a 0x1f1440788611046 0x70c066825302fa) (w 0x7fc0b48021039e 0x5f611c86d30432 0x5f41f183491689 0x8641d786d30472))) (q (q (w 0x72e4df83e282fb 0xebc369817d03ae 0x1b4c0e5417d8432 0x13b20e5c219075e) (w 0x239c47687d71d82 0x5da11cc8e91102 0x154a12ec043187a 0x354c48089030b6a)) (q (w 0x389412e4265920e 0x94c13281cb030e 0x33411f80770472 0x8410c817d02d2) (w 0x99e466823f8da6 0x9de3f180cf1119 0x1f9c3cf8ffd0fc1 0x222c7fe87a8850f)))) (q (q (q (w 0x9dc14380cf1122 0x1be412b8446851f 0xa1c445891d2052 0xa3c5c084cd082a) (w 0x1d1c3a28a4b129e 0x99c11c81610ae2 0x334132823f037e 0x61c71286d30042)) (q (w 0x5a40be82190396 0x72e383825282fb 0x2e020bece8902f9 0x203a11cc415091e) (w 0x8470788cd04ba 0x8fe36988810432 0x684407803b0fdd 0xebc50a823f032a))) (q (q (w 0x1c5a01dc6d30f9a 0x21741d782350386 0x6d211ac6d30f52 0x22140b482351c8e) (w 0x86436988810076 0x220401d888504da 0xee36981cb0da6 0xec0b486d3199d)) (q (w 0x336a0dac6d30f52 0xf8c5a28a6b0296 0x217401d8219075e 0x336a0e5c1690da6) (w 0xec0da81cb037e 0xee0b486d310ba 0x2c443e280f11051 0xcac16d83950246)))))) (q (q (q (q (q (w 0x141c39d86c70dea 0x1a342ec85b1081e 0x92c32b801b1352 0xb2c1f0833d047a) (w 0x254a0dac6d3075e 0x15840f741cb908a 0x5ba11ac5e52012 0xc411a816f8bb6)) (q (w 0x34e41d785a50b3e 0x254c0e58df10106 0x6d42ea843f07fe 0x75c0df8e2504a6) (w 0x8640be803b030e 0x301c369802103fe 0xc40f985b0846b 0x272c311832f041a))) (q (q (w 0x27cc360840f16da 0x48c0a7814d02ee 0xec36980210aba 0x254c423801b1c4a) (w 0x8f60be81ff0432 0x8f20b7c16f180d 0x37c40418d39046a 0x6d44a9816f0396)) (q (w 0xec0c38e2504a6 0x1b4c010821902fa 0x20e0eb81bf03fe 0x25842b88a830e85) (w 0xd2c630905b046b 0x20c3e28829103a 0x6c0e58df1010a 0x94c0da8953108e)))) (q (q (q (w 0x61c0eb81bf1c4a 0x8410c817d0076 0xf82041c1ff0da6 0x254c04182d10692) (w 0x6fc7128253036a 0x7fc1d7802103ae 0xec0be86d30432 0xe44156403b830e)) (q (w 0x5f410c8657043a 0x20e0b48e890076 0x301c620864b0409 0xe4c32b83af0d16) (w 0x5f410c83af0106 0x1a22041ce890076 0x168460f85db18fe 0x76c0dac14b16f6))) (q (q (w 0x5a41d7821d1e9e 0x20c744803b0432 0x26fa01dc17d0cae 0xec1f182190da6) (w 0x5bc2ef403b875e 0x2bc46b040838bd6 0x211c1eb800b1c9a 0x8ec4a982d70456)) (q (w 0x7446f886d3019a 0x7fc4dc83e30376 0x5be01d8169075e 0x37c4166808312a5) (w 0x20e01d81ff1372 0x176c21684c508f9 0x198c39085b10be2 0x17c4262900282fb))))) (q (q (q (q (w 0x5f432b8431019a 0x10f42408d6082fb 0x7e469180a50bb6 0x3340be83ff154e) (w 0x176c84440a593fa 0x334052865110a6 0x29616b82471f72 0x137c0bec5db0ab1)) (q (w 0x3ee432788531612 0x5a41d783e303a2 0x7fc01d89b91be2 0x2c1c69385588397) (w 0x1c0e58fb90bb6 0x7440dd816f014a 0x20c3698df103aa 0xebc0ff89b907c6))) (q (q (w 0x1c82052c03b02d2 0x1b4c052839311e6 0x37c40b480831f72 0x7fc4dc83e303a2) (w 0x34b2041c03b075e 0x301a052c0af0c56 0x176410e40838106 0x20c33b8c070bd6)) (q (w 0x7fc4dc83e303a2 0x20e01d8169075e 0xd7a0b7d06716a9 0x261c6b088230cae) (w 0x209440e812f12b6 0x2884369880f0f46 0xc8a097cc77049e 0x36c6b0816f0cae)))) (q (q (q (w 0x33436980650f52 0x288416d8c77049e 0xa5c0668fb9025e 0x17b41888dfe825f) (w 0x20c63b8a21025e 0xf8c0ea81d10376 0x7fc01d89b91be2 0x841d78a1502d2)) (q (w 0x230c2ba403b8da6 0x10606480408107 0xcc44d580af1601 0x75c3d8412f8da6) (w 0x27e04f879e82df 0x3b320e5c2d11a39 0x189c00d40418082 0x7fe63d868683b7))) (q (q (w 0x1b4c4408e451b79 0x8660e785c4840b 0x1dd410188ad0d99 0xbc210ec2f1208e) (w 0x15d2115c1870aea 0x205c577423d830e 0x151c3ba8203030e 0x8fe82382f10456)) (q (w 0x151c11f871d15dd 0x1dd410181870456 0x3db2101c2f1208e 0x1cc0ba8e9b0822) (w 0x8fe4a6859c8457 0x1f42123cc0314e5 0x64c3cf424b8222 0x65c3e242578f46)))))))) (q (q (q (q (q (q (w 0x1eaa12bc2570352 0x22647b88069037e 0x99e1b3804484bb 0x974143c6530075) (w 0xa1c022428f8d02 0x6c1478266850f 0x1a47448e1c84cf 0xa3c74482d4851f)) (q (w 0x482147c2851f72 0x239c19685b50dea 0xb5401d865d1d82 0x23b43eb80c90696) (w 0x1b4c00d88e91032 0xab632e803a8557 0x1f1459088231faa 0xaac03b88251052))) (q (q (w 0xaae6b286d31d66 0xaaa15ace1b1051 0x61c0df81d703a2 0x99e14782d104ce) (w 0x6a147c4d90035 0xbb400d42ab8cb6 0xb16322801a856f 0x6a168c6370035)) (q (w 0x18c400d42d58b02 0xb9e319801a85af 0xbda175c62d0035 0x190c00d42ed8c2a) (w 0xbee26a801a85ef 0x6a180c61509bd 0x1854331430589ba 0xc3e314801a8617)))) (q (q (q (w 0x2bb2188cb190035 0x185455143138c2a 0xc6e30a8aca862b 0x6a191cbdd0035) (w 0x1854626433197ea 0xcee30a8bcc866b 0x31c21a4ca410035 0x185464a434d8c2a)) (q (w 0xd8e30a8c5486bf 0x6a1b3c6151975 0x355400d436b8ee2 0xdce30a8d3086db) (w 0x6a1bacd970035 0x18541a0437f9dc6 0xe262a0801a8683 0x6a1c5c6151921))) (q (q (w 0x18546ac439199a6 0xea630a8bbe872b 0x6a1d6c615178d 0x18d400d43b7a062) (w 0x59630a81648777 0x30ba053c615014d 0x185404043cb8c2a 0xc7630a831c8103)) (q (w 0x126a08bc615022d 0x12dc00d43d98c2a 0xf76339801a87b7 0x6a1f0cb2f0035) (w 0x185410443e59316 0xfce25d801a8413 0x6a205c6151d8d 0x11c400d429b8536))))) (q (q (q (q (w 0xbce179801a882f 0x6a124c6150491 0x18545c144198dd2 0x1fe30a807e883b) (w 0x6a214c7ed0035 0x1854133401b83fe 0x99e7a487ac83ff 0x81a215c26b130d)) (q (w 0x182455c41318262 0x255c446420782ce 0xa3e147855a885b 0x9840ad83cb05e5) (w 0x10c6330883085e7 0x3704218814b152d 0xc846ba82f28863 0xbce0a58dc10862))) (q (q (w 0x52c17986e50519 0x141318cf6851b 0xbce0ea8040800b 0x28d2218c4951d41) (w 0x1b6c13f4435891a 0x7d4066443d877e 0x2c1c720831a887f 0x222415385368893)) (q (w 0x4440444b90fe 0x7d444688850a8a 0x221c20e82a9054e 0x140443f888910fa) (w 0xa34407818d1122 0x21ec2258ccb0fde 0xa9c29a428d8892 0xa3643f8889051a)))) (q (q (q (w 0x222429c853306bd 0x10b21afc65310fe 0x17c46f88297128e 0x18e418d85e7062e) (w 0x21fc4448b07180e 0x223218dc8910a2e 0x14dc3e68ad1128e 0x224428b887f1112)) (q (w 0x324c440442d90f6 0xa942da80ef091a 0x10142048367111a 0xc6c43d81a7085a) (w 0x222c18a835f110a 0x33432988910cba 0x145c43f8889051a 0x3284077c31f0fde))) (q (q (w 0x19ec4a3428d8ad2 0x21fc444888d051a 0xa3628b85710906 0x220418dc38b0a89) (w 0x21fc444828d1c96 0x37ca146c0ef0a2e 0x251a1afc48d144e 0x22041af888d069a)) (q (w 0x21e401d887b0636 0x1d1c4a486811496 0x21fc444828d0e9a 0x3864686428d81de) (w 0x69440787cd0f52 0xa340c3818f0342 0x1b343d4428d8fde 0x1564279833a8637)))))) (q (q (w 0x2cc2ed8af88677 0x2a3c1b184f30602 0x2041a682530a96 0xcec43f8889063e) (w 0xcee077828d110a 0x2a3c0918177101d 0x85c61a84c70ab6 0xec43d8ac5033e)) (w 0x1f344488021063e 0x22241b183950e56 0x22143f7851710fe 0xcee19d80ef051a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,14647012050793696149510),(2,126456052441227),(4,1026919682631073927),(7,1026919682631073931),(9,1080966727188471920),(11,657604719695413264),(13,15839084658),(16,14362787926),(17,100615985504289),(28,927842139155988527),(29,14362878139),(30,36572404367797585294180384),(31,47521239631955905073861166860389728262),(32,1013393482733314071),(33,86748064946293707244830742),(34,2039994),(35,32946918298133546993516578),(38,1117025213303406744),(40,9150666050926625734753),(41,100067303481398),(42,16616688715103144019930474951534026758),(43,16712081486),(44,1695927),(45,123708548309149),(48,16174940336),(49,127007485976711),(63,72846304054487884707922035),(64,8412728726837745885299),(65,16175079584),(68,1892466),(70,102816283877533),(72,708186330525489717430808944659),(73,849263441162063704976221536281),(75,14942159963120948469778),(77,465561775529117575319551556915063255744546),(78,282270278373146871828672757766),(79,927825095786094616),(80,15168299147),(81,92919940833326),(82,134702389682331),(83,9187428918740993122419),(85,36572035410387666330664985),(90,2039922),(92,14362001441),(93,16174932162),(94,299615645498780756036223762457),(95,7870367244415686452791706793541649),(96,123709555220625),(99,8707773033831969702026),(102,1425454),(107,8892357580805304238225),(111,7674638254519522304135),(113,68311208714765065155330182),(116,118210385412143),(117,279805884528870633537433624608),(119,8006855301975858110518),(120,4464630027627306311705),(126,12618117929805699014681),(127,13758849181),(128,12013895848),(134,7627097171416228316218063256559649),(136,1008889883777048600),(139,1679475),(140,13892771987),(141,1761394),(143,11437274089914821189654),(144,130568453148416927244681254),(151,8301904130164378722463),(152,67706930164301101020610593),(153,8892357563211104788655),(154,1008911880251703329),(156,19647258430245742634549270),(158,19647258394225192691089440),(169,9187505493130475708561),(170,460550267830307604527801688089),(172,8855365002462174257199),(173,13087760559),(174,1860035030454779974),(176,1080987069696835665),(177,67706930240863943483523105),(178,6899902026121064046707),(179,129757540212911),(180,12953542831),(182,12618009843414642122777),(183,9187505493130476003473),(188,846820506821127387566534443087),(189,720663361889706119),(190,15906521259),(218,1116996074231652511),(226,103367622153040725921095702),(229,1085473625417703569),(233,1008919577906774112),(237,16443531378),(239,1121528809910419486),(241,80273610948643),(244,2028404386284037923462673126735878),(246,873790146729820294),(247,873792345753075846),(248,11806461178465904492561),(249,124804368777350),(250,11806758476516061282336),(251,1000285777286429109445917474850),(252,873791246241448070),(253,711654509541597217),(254,7969952810479152873606),(255,62266800968614704522879023),(257,105563720744993),(258,7600927852064342982703),(259,1085491769037512879),(260,12483534963),(261,1026919682832433320),(265,1117025213840203945),(267,10588976081697312604185),(268,8412728714193295335581),(269,9150449853955188408377),(270,864778000343236641),(272,6863013039924072079495),(275,824254950284402785),(277,136129065544303796075469867974877459488795),(278,1035927981531660455),(279,16175087789),(280,1035927981128999046),(281,13624639659),(282,20106906153538239719257918478580187158),(283,132506251952273),(284,255044967790932804960025493521),(286,15101263905),(287,1292589724481404966),(288,8855365002463449587776),(289,63774084003459423694700566),(290,7600923336368410181665),(291,465525221211549004271624725797284287234058),(292,564568667592419091056478650483),(293,1008911879848075288),(296,132506251944081),(297,963870386419859479),(298,1342104577746755594),(299,711652313672458273),(301,132506319274158),(302,7600927855361804156975),(303,11437526291493953937430),(306,5030631862445970836595770831593519),(307,9150449851753615007760),(310,123708951240849),(313,8855274878243026100282),(315,8855256894083166822423),(317,62871669612204502599942280),(319,869296444452053046),(320,5030631860934444735308793803636880),(321,130302598029450),(323,2040001),(325,299616552525263421529146122272),(326,8006706668891752112182),(327,14429667442),(332,8301904127963744034870),(333,14295728242),(335,122105197422654854925770786),(339,13758849199),(340,123709622509762),(341,1499250),(342,15503728827),(346,9150296712870456139806),(347,102816485367922),(354,16443154546),(360,1099002567986659442),(362,15504007282),(363,15235440754),(369,188030850195478),(371,15235178610),(372,123708548259985),(373,134705409843314),(374,819754100241612915),(375,1085491767695327406),(376,1008911880251736097),(377,8301904116411758010391),(378,837769598330101906),(379,16443416690),(380,106114483224721),(381,14295916658),(383,87421711753366),(384,963886882650996851),(385,7626485626920758319577906935300162),(386,14161174642),(388,36573216069562928042557465),(389,1117019165787865203),(391,16443400306),(392,118211057238130),(393,1103499570611110003),(394,15436898419),(397,68917073626665425792581648),(398,842273197487636595),(399,102266796138550),(401,16712040562),(408,15839436914),(409,7158160953350030549130),(410,136355281272947),(411,123157785501792),(413,9150562441745105051702),(416,74961813544821199912247411),(420,111063224967282),(422,14362976371),(424,1085481872291905680),(427,9150593984536695742522),(428,932338591153078406),(429,113643491678320666228826199),(430,9150666047630171045977),(432,826974172819597133426425659462),(433,136355281313907),(435,136355616759923),(437,10537295986),(438,8412634141899722276978),(439,279794095989347741577211330592),(440,1116998273120780440),(441,6899902034917157068915),(442,864753805920100416),(443,255044967790932805512935850016),(447,837732206746263575),(451,14362820694),(452,16711647346),(453,117661637386355),(454,6973675491067398676618),(456,127007150391410),(458,130306490867827),(463,12987052816778924843040),(468,932347389125124211),(469,12987016787981905428497),(470,9150593984536695955545),(475,14430060658),(477,16442933362),(478,12550742062),(481,16174940329),(485,6899902032168378056819),(486,1121515068297052238),(491,16712081601),(492,74961813544821202126839923),(493,8892344065607368777842),(494,12953493618),(495,869298093518168209),(496,12147990642),(498,134706013749362),(505,837736058795597913),(510,14942313105852063088706),(512,8412728725738234290321),(517,13087752307),(520,3579060206902842753046),(523,869297544567799922),(524,14295883890),(525,1417387),(526,9150670553429023670387),(527,14094098579),(528,1080969475833340048),(530,8560329705973458714759),(531,127008023109834),(532,129754990026866),(533,91277921235013572783104045),(535,1035941177416278150),(536,18777373921608059924054163248659177506),(538,34155733468823776722993184),(539,8265069192108837552161),(541,846820507706706249576388157522),(542,477900773886979215561518620726),(543,11806758416042317692960),(544,8486466157489234174016),(545,1085495067505189009),(547,911198830801286066893874798640),(552,181424519471114),(553,8412728726839155613899),(554,13893214353),(558,124258706907275),(561,279805582297415733729571758112),(562,36574175493948582075613232),(565,8265082710607321956496),(567,932350687727312960),(569,9150296712868308394014),(572,7896138809285666750528),(579,13245271208861257801798),(588,2028478670243140771177216585777168),(590,8892357580805304344770),(591,8265082711157211136016),(593,9150512907648506642489),(600,75264524664629064541683857),(609,12987016787981905813536),(612,2332724718724998253256490438705158),(613,155185875094005305429377127046687840534551),(614,8855473096552094556231),(615,1085497268072161425),(616,1522279351851835410),(631,36574175471421784959868953),(632,36574286124867380379582496),(634,299615645461855742692017045521),(637,279803768576604373966018437152),(638,15237537589268316872726),(647,14430060743),(649,896316391606640786),(667,8412692696941886718105),(671,465561775549399984620713495498123246845983),(674,1026940025945292994),(676,9187505488733100589209),(677,9187505493132019597506),(678,14430150810),(687,8486430102296889712670),(688,111063292403859),(691,100616522227758),(700,127005405274158),(703,23757471843),(705,1859799),(706,851283144514666529),(709,118210453299353),(710,103371053621237204633706521),(711,9150670557827942711496),(713,12618117929806504124441),(721,34154552728566677006180377),(723,123708011618457),(727,6715128301021855014966),(734,931005871429744064899861381174),(735,299616552525281456820524163089),(736,8892195431967533416464),(738,8412728714192892461213),(739,1013396787845799966),(741,7627097208897392872371151748735037),(742,606659536323508042720177528977),(743,1117024664621465800),(745,1117020816129196200),(756,4021809089018348453932),(759,132506319282349),(761,4317051569790614134802),(765,1072112596985051201050039861270),(770,257522661221303457866307723295),(771,1085497817961980074),(774,15054083459546891345990),(779,1761487),(782,93696068076206599713513494),(783,7626800098753644282063944331755574),(799,72846082531392026856136735),(800,8892393598605663240348),(806,124258371403944),(819,1020120928945452853645846184016),(820,8855301933380123099169),(824,911198831170329078187952701488),(826,11806208971939439173661),(828,7600869300870537527440),(839,8486322015906839584791),(841,14351864145614343323654),(842,1035945575932575878),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(848,279805884750272098667825020966),(849,279807093454649707523289243680),(850,3514655),(852,1860017436120989718),(854,3481873),(857,12550815901),(858,3449113),(859,3514649),(860,3547417),(861,124258706997422),(862,3416349),(863,3383583),(866,9150593972441799458873),(867,3547423),(868,26576044090),(869,27381350458),(870,1026944423118971025),(871,13892796555),(873,1581239),(874,11031603344631304355874),(875,8412728721340187795609),(876,131953879081072),(878,7084369466307731963937),(879,3481903),(881,3547439),(882,118209782210714),(885,1589801458478759958),(886,11806461178467179749408),(887,9150404801458388541468),(890,3547447),(892,13872496542762075086873),(893,80273610948675),(902,2810167),(905,15052993570294320398402),(914,3481935),(915,3514703),(917,8412728726838417309849),(918,3252579),(919,9150670557827942449327),(921,6774572421017909044438524787998786),(922,1998957),(924,3514711),(926,16926990787607296603275286),(927,12323911273100780077126),(928,711649014735487006),(932,3023201),(933,8486367051903113371681),(935,1035908187906162790),(937,1080944184179867760),(940,9150454354254805311640),(941,3449191),(942,1400676665629884454),(945,1085492868549304514),(946,86865915273233),(949,47153494035810483368894497),(953,1116972981198831736),(954,864778000343892001),(956,3383667),(959,222109201236019),(960,1080969473349263407),(961,2040035),(963,299616552525258930575983132742),(964,1859767),(970,29319845686869884500394006),(971,122408203798455938494070850),(973,36574286156377732552261664),(978,653098920910135345),(979,123708950913169),(986,132506654728361),(988,12618117935304398225478),(1013,1035928528602734689),(1029,11806208973589243494429),(1040,13557293195),(1045,1417373),(1050,837749804301860922),(1052,864771402066083904),(1053,1445717610041311280),(1054,34156139261156903793066016),(1055,797230052508557343),(1057,927821796849270862),(1061,67706967152371988312096814),(1063,11806208971939305021472),(1067,1482931),(1069,124807254859944),(1072,1085462078800461854),(1075,10551929459065653248025),(1076,9150449851754554531870),(1077,1117025214175510701),(1078,132506319282351),(1079,1103488024195801248),(1080,8892375604000980631746),(1081,564568667149643168094506893343),(1101,8744783628215493673154),(1104,123709555220637),(1138,68009198521700650179616796),(1144,188022327369750),(1146,871584749544235018415329902624),(1151,8855148809891133005857),(1157,1035926881885814886),(1159,1080980472493310064),(1163,1116958682647896093),(1170,5608458783280471924752),(1171,200118431744044),(1172,869298093920878737),(1173,12322934001327489499206),(1174,1026940026280878283),(1175,13893189713),(1178,3383655),(1179,2629919),(1180,11142342363015744405542),(1181,8892357570907753275560),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,69518842983037269615321177),(1185,36573843362457421347078166),(1186,9150666047626010296409),(1187,1085492869086150850),(1188,3547457),(1189,1589806406348177440),(1191,3449209),(1192,3088705),(1193,869297544500707496),(1194,8265006138415116664865),(1196,13577817012495402729561),(1197,3383599),(1198,36574286124867380446691360),(1199,299615645461932312132623532057),(1200,36574286124865180886564896),(1201,8264852999535111446559),(1202,9150422813657874776121),(1203,2892063),(1204,100949475365906288218857546),(1205,12550758446),(1206,8412728721340188074137),(1207,36573843430029008950460454),(1208,15168037003),(1209,8855148803293056737310),(1210,3481959),(1211,1720527),(1212,1933507),(1213,1062955627549466784),(1214,118211393175687),(1215,34156139369251542462447686),(1216,8412670175645416308881),(1217,12550791334),(1219,11142297321521979711530),(1220,11812519982),(1223,3023151),(1224,11806425149669892284448),(1225,8855301932278463569979),(1226,10738720915),(1227,87971601784967),(1228,12987016787981636935697),(1229,1008911880251637793),(1230,123708951281809),(1231,123705729663121),(1232,11437526296992653131814),(1233,34156139369264188121284678),(1234,9150593972440189042721),(1235,132503701938349),(1238,13577312604387119996975),(1239,9150296712869919252510),(1240,16175136976),(1241,1026944423119028378),(1243,16175087818),(1245,9150666030035837517881),(1246,11409866798),(1248,16443416730),(1249,3514721),(1250,2892097),(1251,16174194749),(1252,132506252288160),(1253,3449143),(1254,26296202859679909463449626),(1255,86322065752122),(1256,1008886590141939808),(1257,7600716163088030679087),(1258,8412728721340187803801),(1259,12953428128),(1260,106113543651481),(1262,8301989711202151415872),(1263,195),(1264,3383607),(1265,36574286156372784414244886),(1266,1445722008624758840),(1267,2629943),(1268,19647073926779507122053142),(1269,229),(1270,8302012230850764619936),(1271,3449175),(1272,1292580927314640918),(1273,26599578080260235488083990),(1274,3383639),(1275,3088727),(1277,7158178974346951868550),(1279,13892771975),(1280,26599578134329822517215302),(1281,869290946961080477),(1282,106114617548960),(1283,9150593946049359388705),(1284,9150593984536427307062),(1285,11437373171306787553299),(1286,8892357587951122882713),(1287,2941271),(1288,14315123807345938333762),(1289,132504104575136),(1291,10671571091),(1292,87971601784979),(1295,102264246001680),(1296,106115422896282),(1297,72846193301955953345216706),(1298,12550660246),(1301,129755929600175),(1302,118209782218911),(1303,11677589535),(1305,3383631),(1308,2744607),(1309,8486340029205837258813),(1311,13208413754460270542886),(1314,41210611520316187947307356373102362654),(1315,8486340030308973068315),(1316,711654513233231905),(1317,3481969),(1318,7084369463005371957271),(1324,842270997188567071),(1327,1035929631336022183),(1328,8412683687543608795336),(1330,767579650770084912868771586086),(1331,720663362091008147),(1334,12550668447),(1335,7158160953350030573706),(1336,15168282794),(1338,41210936217157393979016444960349552672),(1339,13872496542762679066649),(1340,55616823422433217888854151),(1344,15200662100674456518688),(1345,1022573837773095336522956595222),(1346,1302675),(1347,1008893738108371040),(1348,1035927981598785687),(1349,1116976274834137143),(1350,1657421977235554384),(1351,14094393503),(1353,113257751429198),(1354,16175087823),(1355,118208171557011),(1356,14430101639),(1357,10671570967),(1358,100615985512595),(1359,13208332681418425950255),(1362,1072087206259336866963938205728),(1365,74961665682618988334882871),(1366,1695942),(1367,72846488503903778604712080),(1368,13872496541113814548536),(1369,16175087786),(1370,958573),(1371,932356185352691847),(1372,12550799535),(1373,1999089),(1374,14161272979),(1375,5030631862445970836599073125040158),(1378,1116998272919207993),(1380,118211057508499),(1382,151046518514938761147261861910),(1383,19647258430258388293386262),(1385,9150548933144977547322),(1386,14094393491),(1387,1933493),(1391,8412728719690920353945),(1392,9150296712871999447073),(1395,55012028466727877189181494),(1396,41210936217137444710276021427191939102),(1401,8855148803290908991518),(1404,102816283967647),(1405,108202661326189092844003375),(1406,1597594),(1407,1693488158186602552),(1412,16711852220),(1414,41210936217151951820151936521968410656),(1415,1080943079768596527),(1416,10551929453568162258970),(1417,1116998270905163831),(1421,10671538323),(1423,927847086018789423),(1424,299615645461932311582196629529),(1425,9039931536143424225474),(1426,1103501219409182857),(1427,8412728726839155589314),(1428,7084401006900703273116),(1429,1855617744771940408),(1433,1017924576259162246),(1434,31435871654542306642878486),(1435,36572404390318332344270870),(1436,11745411211),(1437,8412728724088966865041),(1438,702645114417717281),(1439,8412728726289198473410),(1440,106115020226720),(1442,74960522106096258303393944),(1443,8892357587952331268290),(1444,10738720907),(1445,87421443170337),(1446,47153715432770366409023521),(1447,123709554925713),(1448,15101141152),(1449,15839469781),(1452,123705729695889),(1454,8264843959344669401113),(1455,1679514),(1457,13960339654),(1458,12986944727638752886809),(1459,8265010639266368323617),(1460,819734300642893855),(1461,819750799357165599),(1462,26599578134303431016529942),(1464,123708817023121),(1465,1098983874678390940),(1466,864778550032515136),(1467,36574286084320138514333728),(1470,1085495067438227601),(1472,29319698144468883111936022),(1475,29319698112917294823981078),(1477,837748700830187551),(1478,68009161628213052516597791),(1479,87421443293329),(1480,10738720925),(1481,10671595665),(1483,14430060714),(1484,123709554942097),(1485,16926990841650492131721238),(1486,13577312604388730871887),(1487,26599578080272879938953242),(1489,123709554942109),(1490,100615985512583),(1491,107212048482320),(1492,106115221414045),(1493,132505111371921),(1494,72844938756699913473695889),(1495,106115221397657),(1497,15101263953),(1498,8412634141899722317971),(1501,299615645646426784365235789894),(1506,103366643761311),(1509,123158188392481),(1511,123708816728209),(1513,1049444827861950624),(1514,117570471175457090184601610),(1515,34156139369260888311283782),(1516,13208413754460270772294),(1520,96718234826095207838384153),(1521,1720525),(1523,36574286156395326617550880),(1524,15839273117),(1526,11437373169657520209951),(1527,100616052662425),(1529,36573843362462369485094944),(1531,1657439569421598768),(1532,118208238706823),(1533,1851597),(1535,299615645461891771489036132384),(1536,596758433233301074223644999712),(1538,6494033124652764766344),(1541,72542670448848202592682128),(1542,1261651),(1543,679963),(1545,869290946692645017),(1547,1532077),(1551,14295728282),(1554,10738720791),(1557,12655011418502538395680),(1558,16376094901),(1560,100616052662407),(1561,127243907144476693860114454),(1562,299608089085196348100224221206),(1563,34155991687204313848217632),(1564,1950143852950315030),(1565,1695898),(1566,1695771),(1570,1695815),(1571,1654811),(1572,9187541523577433555138),(1573,1974453),(1580,13209463093723271061574),(1581,132506990485703),(1584,1704143),(1585,1504253408134668358),(1586,8296332496021207130562548075782162),(1589,1695825),(1593,1302667),(1594,1532043),(1595,106115422830746),(1603,12618036865563303231567),(1605,1540347076943732806),(1606,1860102650487038022),(1607,8892357587952532471968),(1611,134151224402075),(1612,16376144045),(1613,16443416783),(1617,123616834470152191827386402),(1618,106115422896298),(1622,819754099772031030),(1625,12987052816778589241376),(1626,127007486197895),(1630,15237406969485557424159),(1631,1080972771884539985),(1632,118208171556999),(1636,58034269170230913495998497),(1638,102816284008602),(1642,106114617491601),(1644,927841582420713503),(1646,819750794995089439),(1649,102816485294234),(1651,123708950970513),(1652,12550750365),(1653,15839223965),(1654,927841588460568607),(1655,132502896590993),(1658,10671562899),(1659,1035927981598785670),(1661,109413152407687),(1662,1654931),(1663,123705729720474),(1669,106114214731921),(1671,106115020095641),(1672,106115020071065),(1673,7158160955549053804682),(1674,819708464468508697),(1677,127243907148985244444270679),(1678,869295894964723857),(1679,927841582420713489),(1683,136355885244596),(1684,711654512695975969),(1685,1072108970797933207916078432278),(1687,113262180851790),(1689,873796744135131270),(1691,3367548648892260790728930442054176270729756678),(1693,873794544776331398),(1694,1695939),(1695,11806208973588706598929),(1697,15168299178),(1700,13557293213),(1704,824246153319104598),(1705,8486511180284925698087),(1707,13557522571),(1709,927843788424085562),(1710,1080977169931173935),(1711,86871082917935),(1712,113260302041135),(1713,13577312602188029632529),(1714,1008919576832639023),(1716,1008923974476701785),(1717,7600896314770914394139),(1718,8855274911783164182555),(1721,927847086958313519),(1722,14429937811),(1728,837768498281513018),(1729,8412526042313250930856),(1730,851283145722814619),(1732,810742502202261534),(1733,864790096045736000),(1736,1720459),(1737,102816082665626),(1741,101716571013289),(1743,11745468582),(1744,1117025214175502509),(1745,15168135341),(1746,15168037037),(1748,12416573609),(1750,123705729687702),(1751,6862891410292029530137),(1752,72846340947976033335263408),(1754,927843789497827386),(1755,36574175471427282584936465),(1756,16175136944),(1757,8301958174457740894356),(1759,7158142932354115649670),(1763,53199082463666751790989448),(1765,12617982133),(1766,102816485359786),(1767,96768768680071),(1768,127005338452103),(1769,124258371461295),(1770,102816082485383),(1775,788223404620783751),(1777,8412728724089973784721),(1778,96768768532615),(1779,8892141388779454971934),(1780,1286283),(1781,13577348635934797389872),(1782,111225640025577860217970735),(1783,8892141388778314014750),(1784,106115422945456),(1787,136905036882101),(1790,8892357587952599728322),(1791,16376537276),(1792,7896044216647773003834),(1793,14094393501),(1797,9150422813659485626426),(1801,74959009283906837427200087),(1803,1117015863091470423),(1804,87421443252359),(1807,326709291443578763060133405436107263696928),(1808,1080981022584717456),(1809,873790147602374790),(1810,1117015867252736089),(1813,74961665921321318558793817),(1814,11812593837),(1815,102265185525790),(1816,11812593803),(1820,127004197142558),(1823,255044967790932805512935505942),(1825,8855364996965891448886),(1826,7121262966551994310710),(1829,12987016787981637378080),(1831,837756402579759239),(1833,123709018071185),(1838,108202698242195238399959087),(1840,26296534923593984359268377),(1842,614091105974070521880817033383),(1843,129757540212891),(1844,7084252339176946802713),(1846,7121294487350735519774),(1847,8855450582408893153424),(1849,1085491767493902508),(1851,1695945),(1854,1026926829993599151),(1855,1116991675178483832),(1856,126458200187019),(1857,131953878524016),(1858,132502963740841),(1860,16174817467),(1861,16174776493),(1862,124806650757288),(1863,8412557571359201657000),(1864,1026919682631073959),(1867,9150548930945954291766),(1868,13872496542763753201720),(1869,123615100178952994481725446),(1870,13557522589),(1871,100616052662419),(1877,13208413754460270772262),(1878,102264782872600),(1880,1013416031379914905),(1881,927841589400092719),(1882,4464580488031405129753),(1883,8375664084311025746090),(1884,102816485359770),(1885,126456320385126),(1887,927840490828922958),(1888,8486430115490425069607),(1890,837768498281513075),(1892,98967590600851),(1895,1008905284121591904),(1896,702645114417979425),(1897,113262785183791),(1898,1008893188151312417),(1901,9150620988537844391975),(1906,11843201539279130247199),(1908,869298093987979409),(1909,12550791337),(1910,118208171548817),(1914,11806425149670160719904),(1915,87421510426759),(1916,11806208974138932191257),(1918,279794095952431733781381193750),(1919,9150688561780017922200),(1920,34155991687204313848086545),(1921,11812552750),(1928,12550791325),(1930,91284893901607603404111910),(1931,12550791207),(1932,123617129618052973334986786),(1935,7600743172038122463310),(1937,127006143865007),(1939,1695891),(1942,10671595673),(1944,11745443889),(1945,15839371434),(1946,16174915754),(1948,8412728714190879137937),(1953,720663362091032723),(1956,9150404794861318774800),(1957,15101190349),(1958,136351992602781),(1960,1080977170870698031),(1961,1974389),(1962,15839084683),(1963,132506654736553),(1965,7600716159789226647583),(1966,1999053),(1967,1693488165703065656),(1968,132506654679185),(1970,1974460),(1972,6862891440529069260833),(1974,123314123386407213708361757),(1975,927843789497942074),(1976,927843788423381039),(1977,837765197866680351),(1979,16174653597),(1980,240186664156269352916145717279),(1982,123709554942105),(1983,123709555220639),(1985,8265105217604838694970),(1987,702640713217089569),(1989,68623707732133345900019043124610875426),(1990,113643491624268673533354039),(1991,13208332681419566997542),(1992,594259581756525371023258894448),(1993,9150512902143969075257),(1995,810742502202245148),(1996,1515701),(1998,8265069192108703334433),(1999,13087752366),(2001,105565599457344),(2003,1026919682966642856),(2004,6862891410292029530143),(2007,1035907085978165295),(2008,931005871798895159290219675704),(2009,124807523311784),(2010,1085492317719601329),(2013,1008893188419747873),(2014,111611772813446),(2015,1117005966950203439),(2023,711654513232846881),(2024,132506654875817),(2027,9150422813660022513722),(2028,106114483216529),(2032,8486367031562886520896),(2033,871584749913088801011032358944),(2034,8265069192107898028065),(2036,5030631862445970944682165109637176),(2038,927847080649941023),(2041,1035941170838364191),(2042,927843785537609759),(2044,8486466127797655748697),(2045,1040449725315760209),(2048,118210050842783),(2051,1117005966950203423),(2053,34155991763778151293124625),(2054,1581229),(2056,136351925076083),(2058,8338838155103873089670),(2062,8855148809893817745441),(2065,8892357587951122907289),(2069,1035907085978165279),(2070,12953444525),(2079,106114013339694),(2082,932341339932147846),(2083,864778000343957537),(2085,878307482668359705),(2091,7600923336367873310753),(2092,16174882992),(2093,8855364983771751915550),(2095,11806425149670160793647),(2096,19647221536757595215470614),(2097,96723215973969593341706272),(2098,279805883864684250897179738129),(2099,8486322008206566809616),(2100,8892168412026620747834),(2102,132502896582791),(2104,8855473083357954695207),(2105,72844643617810174343331871),(2106,34155991682700714220716049),(2109,8855446047466539458593),(2111,8264961087019841667105),(2112,8892258482369363951663),(2123,4543735173391625697805835942592648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221419d834d0a95 0x3bc43f8889051a 0x70c0de8ac481df 0x8241ca8cea851b) (w 0x21fc444853b0a96 0x2cc1cc433b81de 0x380c2ed8c1f0602 0xed40a08e9d0552)) (q (w 0x21fc19d820906c6 0x4dc67f433b81de 0xf8c1dc8e4486bf 0xe567ec827f1a3a) (w 0x68c18dc31b1109 0x101643f8889034e 0x22240c7818b0635 0x44c602431b90fe))) (q (q (w 0xd9421e827f1c8a 0x41fc43d83bf07c6 0x21fc44486cd030e 0x203a089c18715ce) (w 0x101418d887b072a 0x44e0c381130fde 0x268c097857d05a1 0x391420a85b507ce)) (q (w 0x179c04483dd1116 0x13cc19880210076 0x120c0778b2709f2 0x2cec440888d1122) (w 0x5bc2bb8b9916e2 0x203c442826d04a2 0x67c0c481a110f6 0x61c43f88890fde)))) (q (q (q (w 0x3912077c1130f9a 0xefc5d48ee91b96 0x6b41af8884825f 0x44c3e6812f10f6) (w 0x1734345412f81de 0x221443d8bcf077e 0x4bc40781950326 0x222408987cd01de)) (q (w 0x36ea077c18710fe 0x15d41f1872b022a 0x6641df87cd110a 0x222440786dd0322) (w 0x3bc3d4818710fe 0xc5c08a87588227 0x22843458dbb0cfa 0x275c13f4115877e))) (q (q (w 0x454442412f8f9a 0x1ea40c3812f0356 0x4560898ba901de 0x2d444508b230d15) (w 0x6ac097416f877e 0x2ea408a816f110a 0x1ea40c3887f1112 0x352208ac11301de)) (q (w 0x15dc5d18547125a 0x6bc0d488850f9a 0x2224089811510f6 0x44e07787a9030e) (w 0x3ac4609820510b9 0x169c4eb827f195a 0x1f34442887b12da 0x1fbc0ce81a50346))))) (q (q (q (q (w 0x222407787a90226 0x26ca077c18710fe 0x25442de4113826e 0x22443d8ac507a2) (w 0x223414d839d077e 0x3a5c07784b91bc6 0xcec20081531e72 0x15dc444887f169e)) (q (w 0x2d4477f4115839a 0x73c1df868b0aea 0x131c0aa880e825f 0x2b1422c89771a92) (w 0x1f34448812f10f6 0x94c61a412f8042 0x21ec56285c5036e 0x4bc7018219098e))) (q (q (w 0x21fc44480211d2e 0x2cfa097c89101de 0x380c74e84d308a6 0x54c18f811a82a7) (w 0x4be097887f1112 0x2daa089c1b70225 0x203c5a7831f1e22 0x27520a9c33b06be)) (q (w 0x21fc444812f0392 0x1a342f8872a825f 0x73c1df88a1168a 0x54c05a812e82df) (w 0xd7c407811519da 0x9e4044886a822b 0x4be05a85f70d1a 0x4bc18a85ef0089)))) (q (q (q (w 0x368412d41538ca2 0x54c74583b3062a 0x167c2f04153825e 0x9e413a81530c1e) (w 0x201a0a9c5f71d16 0x22fa0c4c8bf122e 0x69c44e41ab940e 0x1f520e7c8930fe2)) (q (w 0x67e45687f7033e 0x39ca102c3470f35 0x8666dc8dff1f6a 0x232a128cb671335) (w 0x9b600580111992 0x5e4e88199002d 0x2d7213acc131b11 0x39a44594279835a))) (q (q (w 0x207213cc24b04f2 0x6743fe427f9f9e 0x67676887b70fb6 0xc5e3f881a50f55) (w 0x281460983b91d9d 0x304c736431b9252 0x20021b2c929140a 0xe5648088b9034e)) (q (w 0x12347c584e7190d 0x21fc43943b393ea 0x11450443e39112 0x1d0c504815c8803) (w 0x118426884c3016a 0x1c7c398845107f6 0x20bc4958c650096 0x46c01080ef10fa)))))) (q (q (q (q (q (w 0x392a0aec48d0ad2 0x57451987430802 0x5762b4811b01de 0x33721fdc4e5190d) (w 0x123c03087a90586 0x2d450484cb0906 0x57444680891116 0x3bc43e882f0ad2)) (q (w 0x57608d802101a6 0x94c0ae83e31109 0x222a0aec11b02e2 0x16bc0ae43e38112) (w 0xdca0aec11b0042 0x1dac41c4147828e 0x50c6718e9086e7 0x56c0b381ed0b22))) (q (q (w 0x87c11485ab04c2 0x3344c1865f028e 0x5140a488348287 0x87e1358254828f) (w 0x1b3212ac0c5133d 0x2742200c9eb13be 0x27dc33744059992 0x22ea216c5050813)) (q (w 0x1db4301443d8336 0x2b44ff81028893 0x1d02081c51100b2 0x6543e7444b802e) (w 0x7cc2f244519022 0x7bc1ac445383de 0x30ec0a48aad005a 0x2b608180ad07ee)))) (q (q (q (w 0x24fc4118b871201 0xd664f5840c8207 0x14da1fbc9eb13a9 0x27ac4d9440d93d6) (w 0x11a64f58b2688c3 0x2d1a236c9eb14c1 0x27ac2a5447193d6 0x11f64f5872a88f7)) (q (w 0x22007c9eb001d 0x27ac624400993d6 0x12864f589468937 0x21c2252c9eb191d) (w 0x27ac2a444af93d6 0xdb64f5836c8967 0x37f225bc9eb1bc5 0x27ac24e44bb93d6))) (q (q (w 0x13064f58db0893b 0x39f2262c9eb1b05 0x27ac74744d193d6 0x13664f58e6489ab) (w 0x1b321a0c9eb0681 0x27ac79c44dd93d6 0x13ae4f58a2289bf 0x24ea258c9eb0961)) (q (w 0x27ac06b44ed93d6 0x82e4f5820a81af 0x283227cc9eb1769 0x27ac36b44ff93d6) (w 0x14a64f58fa68a4f 0x1d8a296c9eb1301 0x27ac040453193d6 0x14ce4f5889a8103))))) (q (q (q (q (w 0xf6229ac9eb15bd 0x27ac2e243d993d6 0x4ce4f581328a6f 0x408a29cc9eb167d) (w 0x27ac124453b93d6 0x15064f585448493 0x1fa20ec9eb0839 0x27ac089407f93d6)) (q (w 0x5be4f5816e8227 0x418212fc0cf04bd 0x1822a1c18d01b6 0x120c4b98c4b1bce) (w 0xb8a2a2c51f0ae2 0x2fb22a3c8c501b6 0xd1477c886706f6 0x2c441bd83d08a93))) (q (q (w 0x1fd427f88c90336 0x1f4c1f4854317da 0x22521bdc8ab0a92 0x1dc43145439572) (w 0x152e1ce8f648a93 0x3d4c10245538dda 0x183c7b285b3073a 0x194446d42058bd6)) (q (w 0x1b1c37a837b068e 0x36c478873b1292 0xdee455865d118a 0x150c2b4c6810111) (w 0xb8c695873a8a87 0x231446d80db068e 0x65c130865d0ca2 0xb0445582c30f5e)))) (q (q (q (w 0xdec44a456f8a86 0xdee2a182c10ade 0x1dc46083e90175 0x1fa1bdc37b10c6) (w 0x147c3e988c9037a 0x2aea03fc3e90a4a 0x1fc28189f51656 0xfac01d88ab068e)) (q (w 0x231432888db07de 0xdec40a80890cba 0x127203fc569112a 0xdee1f48c610832) (w 0x120c2d984430f5d 0x25d423b859700ce 0x36c17187370e4a 0x23141f883ed07d6))) (q (q (w 0x26c2221c07f119e 0x11dc2cb84830b66 0x127639b872512ea 0xfc41f683eb05c6) (w 0x12722a1c07f119e 0x12761f883ed07d6 0x232428f80b511b5 0xfbc24e85031b5a)) (q (w 0x31406787d307d6 0x230422188150a86 0x1fc46788c506f6 0x110e02288da86f7) (w 0x1a041bdc11b06f5 0x150c43688948a87 0xdee03f837b062a 0x81a2a1c6811129))))))) (q (q (q (q (q (q (w 0x3d7c55d4207862a 0xa242f582970c1e 0x2254022838311b6 0x1ebc0a587648513) (w 0x11dc46084ab1876 0x12ae1f683eb0906 0x230403b8a251029 0x1d7c39384ab18c2)) (q (w 0xca4144832d018a 0x1b8c49a87850dea 0xfac1f8859d0ec2 0x233c1bd88630422) (w 0x15c46d428980fe 0x2ae416088ab068e 0xd1c3c188da8957 0x181c16081671156))) (q (q (w 0x46a2b4c2610522 0x167419282e3040e 0x120c23b87230eb6 0xfac24e85691362) (w 0x233c14483f107da 0x3094171420780fe 0x22aa192ceed0372 0xc943e983450396)) (q (w 0x1dc03488150f5e 0x16743af8739067a 0xfac1f888630422 0x22aa0e5c07f119e) (w 0x15c46d83471d12 0x12aa0e5c2890396 0x72e14481cb040e 0x3a1416083b90989)))) (q (q (q (w 0xc961a38442840f 0x120c0348bab0f5d 0x110e1f683eb08ee 0x13ac24ecc5b0b1d) (w 0x110c460853108b2 0x11445585eb0662 0x1d7c39383250d02 0xdec43182110b3a)) (q (w 0xfac14481cb112a 0x1fc46783f107d2 0x72e5ec88da80ff 0xfac04480b5119e) (w 0xfac54f428987e2 0x13743e9432587e2 0x64c1bdc7af1192 0x110e1f481970336))) (q (q (w 0x25d4192865d119d 0x1bf44fa85470e06 0x234c152844307aa 0x6d45e244ab80fe) (w 0x236c1a384ab102a 0x27d432e8546836b 0x13ae49a8325119e 0x24e4193865d05c5)) (q (w 0x13ac40a8af9049e 0xfbc1f8862505b6 0x27d44ad807f11a6 0x24d419288cf0ef2) (w 0x2894255881485b7 0xb6c30d832b018a 0xe741e786fd13c2 0xa9446d8347036a))))) (q (q (q (q (w 0x23020dac07f11a6 0xd341ac80771cee 0xf4c1ce8b090ca6 0x234c15283e90886) (w 0x218c27586fd00fe 0x17ea16dc8ab102a 0x84419287611536 0xb6c0a58651119e)) (q (w 0x234c45582a5036a 0x2d40dac86300fe 0x261c1ce8a6485b7 0x252437186f520be) (w 0xfac1088bd90ec2 0x1fc46982a507e2 0x2244674327868e 0x22ac16d88db064e))) (q (q (w 0x23220dac1b510c6 0xb6e24187af1ca6 0x120c3d781d70aed 0x24ac23b80691192) (w 0x1bea193c3ed07d6 0x28422c85611532 0xebc08d82ad062a 0xc92050c1b50076)) (q (w 0xc9c46787230eb6 0x230403f88d3055a 0x28643181b50142 0x6d640a806905b5) (w 0x225416dc6810235 0x2842a143278142 0x1f4c7be88c88957 0x3f428b851f102a)))) (q (q (q (w 0xfbc1f585030a8e 0x6d423b44eb918a 0x1cdc39280771256 0xc9c02288db09d6) (w 0x234c43183ed07d6 0x1aea0dac0a100fe 0xc9446782d585aa 0x230405088630956)) (q (w 0xc9639b8975036a 0x1f4a281c459076d 0x231417180cf0a4e 0x23041f48325064e) (w 0x2840224327836a 0xfbc1f587b88143 0x15a428188c48ad3 0x12ac19280a111b6))) (q (q (w 0xc9c46481b51182 0xc9428185468143 0x230405088150956 0x2d40e540a1836a) (w 0x314478873712ea 0x233c1f883eb030a 0x46c462807f11a6 0x2f6450784ea836b)) (q (w 0xfc41f5804511b6 0x52c0e5c07f11a6 0x6d608d88cf036a 0x151c39b89750511) (w 0x234c08d81b5102a 0x11646e941b580fe 0xc542a180a10513 0x95440a41b5836a)))))) (q (q (q (q (q (w 0x72a12ac54705c6 0x233c44a86810236 0x120c2da897e8397 0x11a4329857311b6) (w 0xc540b382a70bce 0xfa41f683eb0236 0x2304467807f11a6 0x194c46d42a78142)) (q (w 0x24ac391875b17b2 0xfb41f582a71192 0x1fc46988cf07e2 0xa9e0e581b51182) (w 0x232424882550f5d 0x1c9c39c892b08ee 0x1fc46983ed07d6 0x6d615381b51182))) (q (q (w 0x6d43af8f170b39 0xfc41f588cf0396 0x24ac1bd41b58142 0x34ac392834500ce) (w 0x36c221873b0e6e 0x50c45588150a8e 0xfb41f588c502d2 0xa1403f88d307d2)) (q (w 0x284190831d036a 0x225413081b50cba 0x1bea03fc0a10d02 0x374422c8d571e4e) (w 0x2254130807f1182 0x2240da80a10d02 0xaac43e407f836a 0x16446040a180fe)))) (q (q (q (w 0x21f409b86e48287 0x16443e416980fe 0x2e4c3d741b580fe 0xfb41f58a01091e) (w 0x23040b488c507de 0x39c17f41b5836a 0x21f40da85210fa6 0x23240b488c500fe)) (q (w 0x312c32a8d2681cf 0x156c21a88d31576 0x1a0446088950296 0x69c1f683eb00b2) (w 0x1fc43e86d31156 0x195446d41698142 0x21f40b4851f034f 0x400444a416980fe))) (q (q (w 0x1fc43e80a10d02 0x39c3fa8169118a 0x2eec0d340e79192 0x59c43685e711a6) (w 0x16446083f107d6 0x1a0444a807f10fa 0x16446085490142 0x1fc43e80e7102a)) (q (w 0x28446783151192 0x28434088951e46 0x23042a4807f10fa 0x21f4073881500b2) (w 0x2d2437d40e780fe 0x6040c18c310152 0x1a440a87af0382 0x1fc43e80e700ee))))) (q (q (q (q (w 0x218c03f887d0286 0x234c79884648153 0x233c0b3886d0bce 0x195432f88db0f12) (w 0x2a4340889504c2 0xfc403f887d0142 0x5340f6407f87d6 0x8944b8815b01c6)) (q (w 0x1f3c26e83368143 0x38bc29f8867091a 0x1a0441981231c46 0x1d8436384870816) (w 0x287c3af87390e4e 0x166c49a876d1ac6 0x40442da820d082a 0x38ba054c07f008a))) (q (q (w 0x2d643e784c70b26 0x102c34084dd0ab6 0x1832071c0452022 0x12341ad81c518ca) (w 0x2a40718337075a 0x1db43c28d63143e 0x1d7c49a87270e72 0xe1c2da84150b36)) (q (w 0x224c04786612022 0x20cc41a80451a5e 0x1a0410682250142 0x165418a89710da6) (w 0x18645f340a980fe 0x14419b40e388c6 0x39e02285950bf2 0xcd40a1c5db0529)))) (q (q (q (w 0x20d42ad8cfd09ae 0x1a1a0b4c0450d02 0x157433083130286 0x38a0a1c0070ab6) (w 0x38ba071c48d0b6a 0x61c0cd81cf1722 0x224c19b83ad01c6 0xe1c02290110d02)) (q (w 0x2cf44b29074834f 0x393c4cf8535143e 0x69c0a182090442 0x224c697840b0152) (w 0xc545fd86810da6 0x11480885b50b2a 0xc243e741438cc2 0x38bc0c68d5b09ba))) (q (q (w 0x48c4e781450fe2 0x50c41a816901ce 0x224c8088661070e 0x1b4c34080450816) (w 0x2a42ca831512e2 0x1842054c0a91306 0x4c45240e781ae 0x50e0338a1e8027)) (q (w 0x2844c141699a5e 0x1a040548012834f 0xa4a009cebb00b2 0xb0c0a141b589b2) (w 0x34bc00985eb036a 0x16418a81a7008a 0x1647fa41438cbe 0xc520a1c143019a)))))))) (q (q (q (q (q (q (q (w 0x260c51741a78cba 0x15b430d86ea836b 0xd2c064819512ba 0x249c78c87688397) (w 0x69e0d3825a8443 0xcdc0e780011321 0x1fc444f80452022 0x259403f8fa30d02)) (q (w 0x3e8c3d58e190382 0x34bc12e8e8300d2 0x140406683a9034e 0x6140a38209008a) (w 0x69e0c18681144a 0x95675d8b211d59 0xa4c3d582291dda 0x86c1ea82970562))) (q (q (w 0x4330831f1f46 0x1a0444f82090fe2 0x34bc02290110a02 0x95212ec07f1532) (w 0x404412e865d0b16 0x34bc330831f008a 0x13d475d42559532 0x197450f8fa30906)) (q (w 0x7047bf828d0ae6 0x1a0412a889d0552 0x289420580452022 0x9563308183030e) (w 0x17ac8368ad709d9 0x51c0d38255114a 0x1a04512840b030a 0x1eac161872e834f)))) (q (q (q (w 0x26dc22c8d2f00ce 0x1a042f5865d0b06 0x10bc28a4255808a 0x136c19a8363080e) (w 0x1a0415d8dcf106a 0x177c22c865d008a 0x2b5c105425d8b06 0x34bc03387ab04ba)) (q (w 0x160c6d285df08b2 0x97634081a71022 0x176c1188e4f0ab9 0xa4e10482910526) (w 0x86c3bb89490ce9 0xa5c15f8deb1f46 0x11480888110526 0x3aec34082090fe2))) (q (q (w 0x176c67e42938bce 0xaec6e78291106a 0x34bc03387ab0526 0x198432e825d0c2e) (w 0x69c40882551d06 0x33f40a842558d02 0x109c18a41518aba 0x3347b884590d76)) (q (w 0x69c12a825d8d02 0x1d0469d8a2e84ab 0x155c1e542919086 0x108c19a85150bb6) (w 0x17f2149cd75080e 0x24d43b685ff0f4a 0x23a476085b5147e 0x207214aca9311ce))))) (q (q (q (q (w 0x16d45eb897f1766 0x1dc41188251052 0x35842f385eb052a 0xa44c180cd1cce) (w 0x145402e840f005e 0xa4c236855b1c06 0x198422b844f0a02 0x197418a8da30ca6)) (q (w 0x116412a8d750522 0x425a014c1a707ea 0x297c116823b1be2 0x30b400442938062) (w 0x35841498035164a 0x4046e64035819a 0xd4775820b0203 0xd8c70185db00ba))) (q (q (w 0xaa4206850d0a16 0x69c6ba82910052 0x198422c845707ea 0x197418a8da30ca6) (w 0x7fc4a9402984aa 0x9ec04581dd0596 0x8c20ffc05d1ac2 0x8c606689831dd6)) (q (w 0x9ee586807715d1 0x34ec6e982290629 0xd2114c15b1306 0x198400582a9081a) (w 0x12dc08e8292806b 0xd428a84d30186 0xbb435982830116 0x297c11682010476)))) (q (q (q (w 0x2fec2ef8da30cc2 0x25f46b0800b062a 0x2b2411480cd034e 0x9c01782550052) (w 0x134c2ac40358cba 0x143c018803706b2 0xd432e831517f6 0x69c4be8d610016)) (q (w 0xa45648229019a 0x34f480a403584aa 0x7cc3a080771086 0x2b2411480cd006a) (w 0xa60d382550052 0x210a01acac908a5 0xde3a081ed036a 0xd601a84591aea))) (q (q (w 0x56c69e8f5b10c9 0xd601a8015102e 0x52c57e81ef0795 0xa401a80f901e6) (w 0x22e29781ca806b 0x1a0441a84db083d 0x2201ac029006a 0x19742e7824d0202)) (q (w 0x12e425a865306e2 0x15cc60b808503ae 0x30e00582a90aea 0x2b1413d873d0569) (w 0xbb2079ceb31ae6 0x84407940f990ae 0x3acc32e86530206 0x48c07d80c51aca)))))) (q (q (q (q (q (w 0xb45568d651f9e 0x50407b8dd5019a 0x120c014803501da 0x312c167800881e7) (w 0x77404380f30203 0x30c00380f9194a 0x2ab46ea80cd1ac2 0x9401580ed005a)) (q (w 0xd401480fb01ee 0x17660b814100ba 0x50402e831d03fd 0x37540668d610186) (w 0xac076802d155a 0xa407d80f7004a 0x17c4799405d806a 0x5f202ec05d010f))) (q (q (w 0x1741c7868d0a22 0x12dc2b9405d8052 0x174288855a8187 0xb94055405d8052) (w 0x2ae03f8e9b0d3a 0x3ce03f8f6d0115 0x3cc44e82a90185 0xd643d584330156)) (q (w 0x15345af806700da 0x20447568d2f0fe2 0x227c1048e4f063e 0x17402290111066) (w 0x3dc01680ed155a 0xd4005801901f6 0x2e5a014c6810052 0xa422f825d04c6)))) (q (q (q (w 0xa463a802918e6 0x364c671820a8053 0xc42016c2611dd6 0x644409403588b2) (w 0x17612b87d10f5a 0x2ae40b904b0fa9 0xeaa061c01504d9 0x1a4a076c1af1296)) (q (w 0x3ce03f807500de 0x82a07dc1b314cd 0x51a081cb411b52 0x21320adc9d9132e) (w 0x6460f281eb1f1e 0x69e58881230059 0x1b620d7c14d1d05 0x1b412341b5829a))) (q (q (w 0x27bc4bb88e9099a 0x23dc06d8b110d82 0x48c428808f0236 0x22340a288250162) (w 0x23e03f81af036a 0x62c48184dd0f79 0x200c412901d031e 0x4ec0a28015011e)) (q (w 0x23e0a68e830112 0x4ee18280b18ab6 0x30ea058c0b30161 0x2a3c7a8418b811e) (w 0x23c0c58ccd019a 0x296441241af957a 0x62c474808f035e 0x23e09d8e830162))))) (q (q (q (q (w 0xfda058c21104bd 0x1fc3cb413b8392 0xe03f8002835f 0x1a720dac07f0d35) (w 0x1fc1fe41c980fe 0x77603f8a108397 0x1a4a0f6c07f0e25 0x1fc34b41ff80fe)) (q (w 0x8a603f87328403 0x15211dc07f0605 0x1fc74d405580fe 0x93603f8d36848f) (w 0x25a04dc07f0135 0x1fc5ea409780fe 0x7a603f81e884ab 0x3db212bc07f0bd1))) (q (q (w 0x1fc04e425d80fe 0x97e03f8f8a813b 0x132a130c07f0931 0x1fc218426d80fe) (w 0x603f800084f7 0x8aa01fc07f007d 0x1fc1d9422b80fe 0x9fc0b8896280ff)) (q (w 0xa0e4ef853484ff 0xd02149c9df13d9 0x1b4c14c429593be 0xa9e4ef83d88533) (w 0xad64cd863f0ee9 0xaee06d89f11621 0x13c22d8b971d01 0xb9419742e38d9e)))) (q (q (q (w 0x63c2ba889c85cb 0x1a0404387f10a82 0x4fc0c3814f009e 0xb8a043c6cf0022) (w 0x21c717413f8112 0x1b3c0a4814f027e 0x53c0a48e2e810f 0xb8c02783910d9e)) (q (w 0x1562027c45b0d9e 0x48c0a4c2bb098e 0x13c0438481081e 0x116c02c84270042) (w 0x4fc18f82e30d9e 0x13e02c86cf029e 0x7cc0278f271665 0x772043ccfd009e))) (q (q (w 0x1874336413f83fe 0x113401842e3868e 0xc0e73783008063 0xc2634685eb0025) (w 0xc241e28c4b0025 0x367c104865f0da6 0x89615582251306 0x64c48184df0fc5)) (q (w 0x235447f86690336 0xe1a184c8bb104a 0x303428243118cba 0xfa18ec6fd13ea) (w 0x42c0488507003a 0x1bcc35b86a50e72 0x1f5a00ec0c917da 0x2e3a01fc8ed0696))))))) (q (q (q (q (q (q (w 0x38407d410b81c2 0xc9621e882481f7 0x7ba193ce8d0c99 0x1db42fe433593be) (w 0x1f8c26680fc8683 0x98e1318f5486c7 0x2e6a1b8c9e507a9 0x30da064c34b0192)) (q (w 0x1cc0ff437b852e 0xe467d4881080e7 0xea65d48f990eb1 0x3e5c6c4818f1d9d) (w 0x39cc7e883148757 0x5400b88168767 0x112a008c00b0022 0x2402007c009001e))) (q (q (w 0xa408d40158e96 0xf6667780cc802f 0x6363f8818d1021 0x332192c3251205) (w 0x2b8445f43e99512 0xfb616180cc87d7 0x824340818d1f45 0x2b60568182831b)) (q (w 0x3f219ec33d15fd 0x13f43a143ef881e 0x3221f8cb6509e2 0x22c1a5801d0456) (w 0x38bc419889f01e2 0x1a0419b8d2f063e 0x22e2418c00803b 0x3d92115c26d1701)))) (q (q (q (w 0x69c0664207840e 0xff63548a8087ef 0x3340fa8937034d 0xb601680cc834f) (w 0x272c4f782e30a09 0x374c06641f5929e 0x3e764800e85c7 0xb1616283c11bfd)) (q (w 0x22021e0c2c301cd 0x99a0aec0db02ba 0x99e1e983d10562 0x1036261839f11d9) (w 0x107e2bf81c90ead 0x2202036c06d04a9 0x95645788ed0aa6 0x2fc0f883a103ed))) (q (q (w 0x3a3205fc1ff036a 0xd5a0dacf7707c2 0x36c18841f18cba 0x7fe07e87d083ef) (w 0x41641ac89c11575 0x3d5c6c0431186ce 0x5a40a98c4b20d2 0x270c65941698d02)) (q (w 0x624687050002 0x1ce093812500e5 0x1e545c3852b04b9 0x328c34c807300da) (w 0xf541d383a5055e 0x1fc4000806d8dda 0x197c43c821b0412 0x12344548833113e))))) (q (q (q (q (w 0x5a44528899113a 0x21a039c0890d02 0x1cc043c459196a 0x322039c0891f46) (w 0x1f3c61a80f1181e 0x1eac06d84011c16 0x226443c821b00ce 0x404432e83870d02)) (q (w 0x1ce04480730286 0x15740a88c9b192d 0x11644ef85750a72 0x21c0394125809e) (w 0x632039c0891f46 0x1ce044807302e2 0x61c0b882370569 0xe7c2068920824f))) (q (q (w 0x161c2c48b9c8287 0x8de08d838682d3 0x7960f2893910a1 0x1fca12ec4dd1ac1) (w 0x339c02e42b5971a 0xf1209dc1870276 0x2abc06b8e4f03fa 0x17ac03083111eca)) (q (w 0x82483989df083a 0x54c5fd81711132 0xc542f5825b04c6 0x2a520fec68100e6) (w 0x7f60fe8073062a 0x98e0b880131edd 0x98c43c821b00d9 0x123410487f10002)))) (q (q (q (w 0x20cc44f90111132 0x1b603981fd114a 0x542076c2b101d9 0x1b402784590412) (w 0xd74645406d82e2 0x25f42ac840f070e 0x13c0c58753155a 0x1a04036418b88b2)) (q (w 0x11f408e406d866e 0x180c1388046823b 0xd3c1a983c91bd6 0x1f1c3f080478b6a) (w 0x7f61aa87e30fba 0xf12092c5410249 0x312c7b28b2910d6 0x1042ed8d2a84c7))) (q (q (w 0x2a44b8831f02a2 0x3ec4145878f019a 0x824340831512ca 0x5c42058117024a) (w 0x1a3475d8e830b6a 0x2e2a054c68b0c72 0xe74054827189ba 0x102c08b81251132)) (q (w 0x19ba054c68102e2 0x253c5258e9912b2 0x16d41e887010e06 0x4c26e8f728517) (w 0x2a4145821b12ca 0x3aec20582631d06 0x1cc80886810412 0xaf46c5406d80da)))))) (q (q (q (q (q (w 0x1b60368fa28153 0x1a2a109c21307b5 0xd4e1ce868d0b96 0x7360e684b70aed) (w 0x2e021aac06d0555 0xd9e28f848d02ea 0x36c28f831d0aa5 0x2d7c25084ba8743)) (q (w 0xe8444e855b05f6 0x21e41c388a915fa 0x147c606842c8743 0xba45c543a781b6) (w 0x5541b688990f9e 0x131c2ae8b5f08b2 0x16d41d3889d0ab6 0x21e410d83a1114a))) (q (q (w 0x228c08d838706aa 0x2bf403680731152 0x41641b641558246 0xbac177436d96be) (w 0xbbe2f58abb0d1a 0x35ac401841506cd 0x8da1d0c171148e 0x1fbc56783a781b6)) (q (w 0xb0c33c43c98dde 0x11641b682ef057a 0x156c1f0855d1eee 0x25a21edcafd02e2) (w 0x100439b89070e4a 0x19c20a87c10a12 0x398406d88ed0fce 0x2474490889108b2)))) (q (q (q (w 0x390c659440d889e 0x27d44a487430dda 0x116428f843b0e76 0x2cdc08a8884883b) (w 0x103420e845902ba 0x157414784c7070e 0xd541e4855b07b6 0x55409483850702)) (q (w 0x1b403981710246 0xa3e24b8f0082ab 0x24043f084dd0f75 0x17e02f80be8703) (w 0x81205fc5eb0939 0x2b3409c42c38586 0x11ac17785588793 0x416403080e708e2))) (q (q (w 0x3321edc5eb0662 0x1dc803840d8782 0x1b44ef85eb0662 0x454131441d88ea) (w 0x57444581c5110a 0x1b044f784750aa6 0x1afc37e811b070e 0x8da211c07300da)) (q (w 0x5dc23a806d02ba 0xd540aa841d0846 0x14c405f8b62883b 0x95603989df04aa) (w 0x46c1c380bb02b9 0x1afc0bb842393be 0x1b420e82550dfa 0xd8212ac35502aa))))) (q (q (q (q (w 0x241c0a18411091a 0x2c4c7a484e30802 0xf2403382bb173e 0x22a44908891082a) (w 0xd540398915123a 0x1b0c392847504aa 0x5540bb86bf0e86 0x7147258918883b)) (q (w 0x1b141e444278a3e 0x99a217c89d110a 0x22343e6835309ba 0xbf465142679116) (w 0xf5444f88a50d96 0xd1c37683c9139a 0x109c217821704ce 0x1bf43a18191083a))) (q (q (w 0x253c4f7875b1496 0x5dc36086c30d7e 0x11d408d838702ba 0x277c1aa815500e6) (w 0x142210bc25500da 0x27bc4bb84c7188a 0x36c58882558d82 0x22444768503070e)) (q (w 0x128c0ae83c884cf 0xbf603688811132 0x32ca12ac25502ed 0x3d2c092435398d6) (w 0x1ea420c852c8793 0x1d344a4805f18c2 0x20bc1e4888506a6 0x36c0698879110e)))) (q (q (q (w 0xe1c17e825501b2 0x55410b82670236 0x5c403689df06aa 0x3664a4880a80bf) (w 0x46a0aace310199 0xcc425d421780da 0x99e623817684ab 0x2a217ecc3d1621)) (q (w 0xdb42ad82ef1eee 0x4a43f988ad058a 0x8da054c8930246 0x5dc36089ef038a) (w 0x22fc05483550846 0x22cc03680731172 0xd9a054c05f115e 0x46c45783870882))) (q (q (w 0x147c1368b8685df 0x9b410b838684db 0x2a445d824105de 0x22fc41b806d115e) (w 0x17c45980731172 0x131c15d887a8153 0x3c9c4bb838708f2 0x2ab4091840f076e)) (q (w 0x2a402784591876 0x1182054c05f00da 0x22b40918129056a 0x32c29289f2842f) (w 0x19c3d684010fa2 0x46c1c38441042e 0x22fc03688af1126 0x32e02f80a900e6))))))))) (q (q (q (q (q (q (q (q (w 0x11d4630841913b9 0x17c03680a90196 0x1eac26e87ce80bf 0xcc406b406d912e) (w 0x37a054c5eb0786 0x5c44cd8135107e 0x1a1c31c810c8197 0x28cc2f3894f0eda)) (q (w 0x37e23b897f0e46 0x1e142fe8ab50219 0x142439b89f51496 0x37c2278559098e) (w 0x10540b980cb0906 0x5400b80b911c2 0xdac6f48405134a 0x3b3c0548903127a))) (q (q (w 0x266c10183e11056 0x66c0b8818d0186 0x14b2065c07300be 0x4364bb8c6105f6) (w 0x634061899b0196 0x2fea061c05f02e2 0xa4c065cf5d05d6 0x2d442ba8e2106b2)) (q (w 0x6344ef81870aee 0x156422780de82e7 0x91417d85b5082a 0x734184848307d6) (w 0x2e40c385770802 0x5cc06fc203002e 0x277c1c0818d024e 0x64c0cd81710186)))) (q (q (q (w 0x4ec039805f032e 0x5c410180c313be 0x2a46c540c380be 0x5ce4568f7707c2) (w 0x1db43b7807f1a35 0x30343c341938a3e 0x1a1c346863902be 0x179c0b180170172)) (q (w 0x64c33885fd052e 0x5cc45d82410b6a 0xdac6f488390066 0x20dc4578441031a) (w 0x4d403988b9043a 0x22cc28f81711336 0x5c05c80c3117e 0x634086403380be))) (q (q (w 0x17c0b8899b0066 0x2f8a019c0c3115a 0x179c1a040cb8196 0xd64270833104be) (w 0x15d424185170196 0x16d40c6857716a2 0x61c45781271176 0x20dc45680170172)) (q (w 0x30c03988b9117e 0x4ec019817100be 0x17c10e88ad0066 0xf52019c0c302e2) (w 0x9cc44c405f855e 0x17e1a1805e8187 0xca093c4b30fad 0x12c4030413b808a))))) (q (q (q (q (w 0x2fec557415f8bd6 0x75c3d541638bd6 0x65e091806708c2 0xa9c3e780f10192) (w 0x1a0444b88a91132 0x15d2064c029070e 0x32419d88810532 0x32602280890da6)) (q (w 0x281415f8d0f0989 0x3ab450f81d11826 0xe1c1ab8067003a 0x22a40b886d30cba) (w 0x34bc0648681145e 0x49200ec0450112 0x32620583370716 0x11641a9896704cd))) (q (q (w 0x32210bd011024b 0x85c32e801d02e2 0x740fb865d070e 0x224369831f008a) (w 0x3260ea853a803b 0x24920fbcf1f11d9 0xe4210bd00700ce 0x8760b8889d0412)) (q (w 0x61c1a685410ae9 0x1a0410e4245802e 0xacc128800e843b 0x61c1f382b9057e) (w 0x87610e801c84a3 0x87434088970489 0xafc2624245803a 0x280c6888c13001e)))) (q (q (q (w 0x2d4425f400f830e 0x61c124425f8aee 0x91410e8681112e 0x3b0200ec089003a) (w 0xa740f4421d80ee 0x33ec67b41e98542 0x304c48542458902 0x9ce6098ebe84cf)) (q (w 0x156c6888d270d15 0xa4e40387e7077e 0x156c29084c708c5 0x30ec48e829311da) (w 0xa66187868a8527 0xe8414ec55b077e 0x11400e8293024a 0x35b2149c3870246))) (q (q (w 0xe1c06d8293053a 0x1a0409181710236 0xa743fe42938252 0xa743f742a18246) (w 0x48c09482a10526 0x8a2149c6810da6 0x10447258c6309d2 0x23b40a1848d082a)) (q (w 0xa644bb429d922a 0x393c34a4299877e 0xa7422c8c3b0532 0xe1c00e8171123a) (w 0x13942da823a853b 0x2db4249849511ce 0x4946598427073e 0xe1c022829d0a3e)))))) (q (q (q (q (q (w 0x714474423b803a 0x8ec48c89210316 0x253c4f787250e86 0x2c4436086c30d7e) (w 0x7408d838701b6 0x74418d418b808a 0x10543db89f31ad2 0xa640a841d180ce)) (q (w 0x238411dc04f08b2 0x46c1c380db03a2 0x5c40c58901120e 0x8ea0c5c045003a) (w 0x390c13641d182e2 0x22441c381d11102 0x222c41788850236 0x1a0402282930316))) (q (q (w 0x261a0c5c01d0da6 0x7ac20f41e983d2 0xcbc2da875c83d7 0x239c76088ed03d6) (w 0x5c403b80711ea2 0x5d41c28045187a 0x4ae340812d0256 0x7a2096c681074d)) (q (w 0x3d441c188e711c6 0xcbc03b807100d6 0x3b6c2138ec082eb 0x27bc4e5817102ea) (w 0x1d0c36186df0d82 0x16720bac1770d7e 0x247476d81e9988a 0x5d435d81250afa)))) (q (q (q (w 0x11406682db070e 0x5d60bb86c10eb6 0x1c403582e103d5 0x354c49e832f0b32) (w 0x5d434089011206 0x5dc36089cb0eb6 0x334369812b025a 0x4ae022801d0316)) (q (w 0x402c3d4810d19b1 0x224408d85b51412 0x222c43f8885111a 0x33434080450256) (w 0x4ae00e86d30316 0xefc262836904fd 0x61c49482511682 0x3c7dd412d857e))) (q (q (w 0x5c4816812d1daa 0x358473b8358825b 0xefc5f4829b0be2 0x3340b88fbb0022) (w 0x460958681025a 0x20ac1ef80091085 0xefc1b58de907ba 0xd620bac7d70ff2)) (q (w 0x62e69e8e770832 0x1dc0ba823b88aa 0x3340c781950022 0x460958681025a) (w 0x194630849f0315 0x4b406680111aca 0x460b8812b0d02 0x4ae36983d70615))))) (q (q (q (q (w 0xe1c36981d102b9 0xb04103415d8236 0x11400e8da102eb 0x3a320c7c0110317) (w 0xb341638fb30852 0x1a042f5825b07b6 0x2ec008818f1f3e 0x46008818f1f3e)) (q (w 0xf0455d81db02c5 0x63e2f583310582 0x1942d98b7d0f55 0x11440078390832b) (w 0x11640a841d1913a 0xc54104845d02a3 0x36c1c3811b040f 0x1b4c43c801d02e2))) (q (q (w 0x5c410342518022 0x81c0928236840f 0x114454889d04a2 0xe1a103c01d0022) (w 0x4443c80db0052 0x8de008837f0da6 0x1b4c128c0290615 0x38fa136c045003a)) (q (w 0x9b408d838706ae 0x81c44c80c3046e 0x11400e88a3113a 0xc5435d426d8022) (w 0xd461c87608527 0x4942be83870b32 0x22a444e82930d76 0x228c0668211008a)))) (q (q (q (w 0x5c411b8f71006b 0x11445488a50b6a 0x1b4c43c826d019a 0x8de00e80111146) (w 0x746008817103a1 0x1ce4136cc450a0d 0x1aec2be85990ebe 0x7440668211053b)) (q (w 0x7445188a50b6a 0x36c02283571152 0x1b4c43c80170172 0x3320e8c011046e) (w 0x74444c8077025a 0x21e2096c011046e 0xa4c00886d3074e 0xd20e8c01d040e))) (q (q (w 0x81c06681d1032a 0x443698879003a 0xa40954035825a 0x3dbc0c5812c8257) (w 0xd60088171006a 0x8445be85b30539 0x3dc43698879019a 0xd5c06d87ab019a)) (q (w 0x6641c88451001e 0x5c401a80170172 0x1b4c43c801d1146 0x4b40088045113a) (w 0xe1c29e8574801f 0x3c06d804105e6 0xf22008c6d310f2 0xd60b8800f112e))))))) (q (q (q (q (q (q (w 0x30cc360819702ed 0x3c1538ead0696 0x22a43698879112e 0x3a008c011008a) (w 0x3f2096c89704e2 0x6561a5818b8812 0xe1c45487cf15a6 0xe1c20a812d032f)) (q (w 0x21e400e88a30236 0x226400880450da6 0x11445485b5006a 0x4600e88a3114a) (w 0x5c400789df0791 0x4b616d8010806b 0x5be36983dd02dd 0x66600789df008a))) (q (q (w 0x4a46b588e508c1 0x5c400789df0246 0x2f8a0e8c6810332 0x15d412f85170486) (w 0x3c4ef81d509ba 0xd4096838703a2 0x81e008868102ba 0xe3411bc5d705a1)) (q (w 0x1a1c17d8d910ab2 0x2d4477f85550d16 0x2ac2121c4610aea 0x239c476803f03ee) (w 0x85c4f9425f91d2 0x90c0eb902b082a 0x1b044a7825f02e2 0x6640e8820702ee)))) (q (q (q (w 0x11400e812d070e 0x277c008868102ba 0x1ea2096c035001e 0x27cc03385170182) (w 0x1fbc1c38129082a 0x222c08a88810236 0x743698035025a 0x44340815d001e)) (q (w 0x4400e812a8023 0x17ac0268254803b 0x3c064811b006b 0x7600e80450022) (w 0x741fc83f5136d 0x3d2c2a040118022 0x5ba033c575003b 0x5bc12140c1816a))) (q (q (w 0x924022817109ba 0x440c3801700ce 0x32c23e40c9801e 0x32411e80c11492) (w 0x61c03381710492 0x3e4ef800f0022 0x4603c82010d55 0x1e622c80ad0ab1)) (q (w 0x120428980e52089 0x2b60668183132a 0x3060a2811902fd 0x265c0c185131559) (w 0xa1435d80c103e6 0x13c3698459015a 0x26540029044815b 0x38b460984c48183))))) (q (q (q (q (w 0x402c14b80cd1682 0x16d43d18abf148a 0xe1c412810d0a3e 0x38e428188230176) (w 0x3c36988291c5e 0x3c056881d008a 0xb0408183e68193 0x37940c1410384b6)) (q (w 0x46636980c10582 0xd82094c00f1c5d 0x1234261841502d2 0x1f8a095c51d0a32) (w 0x4b60478753132e 0x3b146098d0b1b69 0x40345908ead1a1e 0x1a0475d8e832022))) (q (q (w 0xcdc06480451a5e 0x40e0a9810282bb 0x5720b4c06920cd 0x1dca0aec3150206) (w 0x56c7564171932e 0x31428286190df2 0x27d44a786810306 0xeb472587430e8a)) (q (w 0x4a46978e832022 0x57432e83870ca2 0x37fa0adc3370192 0x40c7d98e8d10de) (w 0x5740ad81531fa2 0x6045fc81468207 0x576816827482b7 0xe1c2af851f0455)))) (q (q (q (w 0x208c40c88090236 0x666007905b1c72 0x20740cc80451051 0x74600781030192) (w 0x76c1668fb31bfd 0x4bc0c78e7307b6 0x40c06481d1025f 0x746609884a831f)) (q (w 0x33520ebcd0f04e5 0xfc75a8fe9041a 0x16d481681d70fae 0x75e47488ed11ce) (w 0x3f646858d0f1d7d 0x402c75a87b30fae 0x147c0eb80cd1d82 0x23b42da811b070e))) (q (q (w 0x80636988e711d2 0x1fe28f807f06b5 0x17ca103cd0f04cd 0x139c084832b012a) (w 0x33c37c834b012b 0x81c084c7e102f2 0x24d44a7819100fe 0x1d1435c86f513ea)) (q (w 0x1b4c725874d0e86 0x33543de42178a3e 0x33c0c1802b0472 0x23c48c812d0ea6) (w 0x1b4c002902d042e 0x3ef4410402b8a3e 0xda45d48a7903f2 0xcf460541f99432)))))) (q (q (q (q (q (w 0x7e448582f91932 0x1fc084851f1a1e 0x27d449a894f0322 0x1d0c3a286b90dea) (w 0x147c3698e4b0e9a 0x1bd4058407f8056 0xd8c3f181098e76 0x5845a487531c32)) (q (w 0x214448c84cd0456 0xac066807f011e 0x80408d83870a3e 0xae0648103031e) (w 0x38aa03fc00502e1 0x1a43e08fd91a16 0x343c50c807f019a 0xe1c20a822b1c4a))) (q (q (w 0x2164490848d0236 0x804369802b123a 0xae0648103031e 0x3b3a0e8c28503a1) (w 0x7440e98fd91a16 0x35a40ca41d19a1e 0xe1c20a81d10fb6 0x2384483893d0236)) (q (w 0x32401589031202 0x224022818f0206 0x324081812f0206 0x38645a487528057) (w 0x14a081c161091a 0x1b4c18f418f8da6 0x2d450441958056 0x46c1c384150456)))) (q (q (q (w 0x1b4c4458885105e 0x221472181950112 0x1b4c01580c91102 0x3ecc4bd8cac832b) (w 0x4bc0c7825b0766 0x3c4078a130bd6 0xac06481950da6 0x3f5a064c9df0057)) (q (w 0x16320cace010ca6 0x19b475d86190cba 0xd2c4fa894f1b6e 0x11480887430e8a) (w 0x1f3c3d581951332 0x6fc0dd8681114a 0x29da0cac0c90252 0x1f5c01f80cf1506))) (q (q (w 0x6560ca8336807f 0x6ec0e3804f02a1 0x2ad42fe41518192 0x292c3f385b517ce) (w 0x5b20e3c5710e8e 0x71c3f041d3988a 0x15c43a189f503a6 0x71c0e987e2838f)) (q (w 0x2242b8874313ea 0x65408d8e25070e 0x65405a8c6b02a2 0x3c0cc882882a3) (w 0x8aa0ccc19502a2 0x25453b41c7882a 0x1f8448e834b019e 0x97c0c881c702f2))))) (q (q (q (q (w 0x1bd44fa8935129e 0x1d343a187450d72 0x2561c38e250ae2 0x6ec36981918236) (w 0x3240cc81bf02c2 0x224022819502a2 0x131c4bb4151832a 0xe1c71280cf085a)) (q (w 0x24f448387db0236 0x10540c541999206 0x3fa408d83871c4a 0x6fc0dd87db0332) (w 0x3c40e8aab120e 0x224481893d1202 0x6540648151016a 0x5467178e388193))) (q (q (w 0x2aea0bac17504b5 0x54c0ba831503b6 0x312c74641958192 0x6540a98fd102ea) (w 0x205c03340c98192 0x169c0ae4067801e 0x13743d18069019a 0x90a0aec00f102e)) (q (w 0x4a40b7815d0236 0x3c40b80671032 0x3c40b83c880cf 0x14942af818a82bb) (w 0x38bc0ae811b070e 0x19c0ea87c50696 0x20a441288230b6a 0xaa42ba4067801e)))) (q (q (q (w 0xc2c03381c313be 0x70c056415d8da6 0x13cc11b855882df 0x11f41ac8eff16a6) (w 0x11840a280cb05ea 0x277c1ee857516a2 0x39720bac1c30da6 0x16d43f141958b6a)) (q (w 0x16d41b140b18162 0x74e15f80cc8333 0x312c6c486810425 0x756007881102a6) (w 0x7e625084ad0b1d 0x7540e185751392 0x5bc12441d58bd6 0x8b20b7c0890386))) (q (q (w 0x96406641c3850a 0x85e15e80cc8403 0xb4a116c2c10199 0x2ce40664239850a) (w 0x92651580cc8487 0x33212acd3b0199 0x379c06642599b42 0x99e6ef80cc84bf)) (q (w 0x332138cd9b0199 0x131406642739306 0xa7626880cc84eb 0x332150cd130199) (w 0x2adc06642a79bca 0xace75b80cc855f 0x1aea15ac2851f3d 0xa1412d42b9850a)))))))) (q (q (q (q (q (q (w 0xaee4b880cc84b7 0x33215ec9290199 0x304c066420b8416 0x14e02980cc857f) (w 0x3320b3c1670199 0x21b406642c19b4a 0xb4683680cc858f 0x332169cd850199)) (q (w 0x4cc06642db88de 0xbae14283508267 0x332031c0630199 0x375406642ef975a) (w 0x89e11380cc85e7 0x86217ac3650199 0x269c0664219850a 0x1600280cc8613))) (q (q (w 0x332187cdd10199 0xa24066431b8a8a 0x28605080cc8513 0xeca009c0130199) (w 0xa14063432f850a 0x89611280cc818f 0x33219dd02d0199 0x1ed4066418f831e)) (q (w 0xd0614283da867b 0xa4a16ac28505a9 0x75c0664285850a 0xa4e16180cc83af) (w 0x33203fc07f0199 0x91406640c18182 0x46608c80cc848b 0x2e2066c2070199)))) (q (q (q (w 0xbe419340b9802e 0x9fc6948d0f1a16 0x4a422c81870532 0x81e064800f103a) (w 0x39744b784870441 0x9fc69482f50422 0x180c2f3826f17d2 0x157c82d8193173a)) (q (w 0x20240c382071032 0x16d405c851f103e 0x4a44118829104a 0x4a6064800f103a) (w 0xeac17a832f0151 0x2fa456b827f1a52 0x3240c381530bd6 0x4a4007881d102e))) (q (q (w 0x61c0564129808a 0x9d2056c1290192 0x74c71180a30772 0x28e0c0903f057a) (w 0x16d413a81931519 0x343c0e8812d03c6 0x286403f82bf132e 0x5843698005020a)) (q (w 0x1fe19d89df0146 0x4b60c383a90339 0x28c096807f0199 0xc2c19d80b9030e) (w 0x75c4ef80170da6 0x4a406480b9030e 0x6543a9407f815a 0x38646858ebf0ee6))))) (q (q (q (q (w 0x3f645a48a191a1e 0x24d408186668147 0x3afc3b987531c56 0x386468581d10146) (w 0x3f645a48a191a1e 0xc140a2855a8147 0xb2c1ee8008819b 0x2d340c180251b8e)) (q (w 0x61c5a483a9019a 0x36bc75640099fb2 0x99400486810412 0x5c0c386d30146) (w 0x2609480c90172 0x61c50c899713a5 0x2409681871692 0x1fc05681290192))) (q (q (w 0x286470c874e8013 0xea440040259692 0x1fe0c387e10342 0xbfc1df810f02d5) (w 0x6944008137175e 0x240403f80250f76 0x4a406481870012 0x3ecc1668bd28013)) (q (w 0x96c0ed8dff0432 0x25e4185812f0232 0x61c36981530bd6 0x2409480c9002e) (w 0x3c0a88009808a 0x286470c8834804b 0xc5c3f881a11d5a 0x31cc3408209066e)))) (q (q (q (w 0x224064807f830e 0xf8a004c0250012 0x402c44885b5063e 0xae44468d150f06) (w 0x6fc3d488850176 0x21fc01581bb0f9a 0x3c407818f01de 0x63c68f80090da6)) (q (w 0x21fc01581bf0f52 0x1b4c007880f01de 0xbec29c40098012 0x240ea8066804b) (w 0xae022800f02a2 0x5c015815d02e9 0x5bc00481d50012 0x277c02280090056))) (q (q (w 0x203c08d81748057 0x24369800f0056 0xac36988790d02 0x8ec4cd4009808a) (w 0x3e343c689c306a6 0x207419085030042 0x208c2da80091026 0xcc41488251c5e)) (q (w 0xfec04d400f8012 0x270c725856b0172 0x1e143c68a3313ea 0x206a015c5b50cde) (w 0x416c015851f0236 0x2094717800f1032 0x208c414881d1012 0xc84004803310d2)))))) (q (q (q (q (w 0x240198e2e801f 0xb1412f820480cf 0x28e40b80ba8137 0x266c1628def01cd) (w 0x204c40e881703f6 0xc6c01040ad8bd6 0x270c40e82930236 0xcc405685530e0a)) (q (w 0xc8400780670bd6 0x2401988291026 0x15f457d80208193 0x24d4064825b0236) (w 0xcc405685530dfa 0x20642f588130642 0x208c00780670146 0x3e00480331052))) (q (q (w 0x6cc65f89450ae1 0x26240c1802f0362 0x1d0c1ea8297054e 0x247d140a38dfa) (w 0x3261908250815b 0x324147810d0f55 0x86c449889d1a7a 0x22a42da80090642)) (q (w 0x265c06040e79146 0x24073818712aa 0xd5a060c00f0642 0x86c4498bff0236) (w 0x39e45480090642 0x103c5258bf708fd 0x3e0c7c6896f0f16 0xa9407380170172)))) (q (q (w 0x86c2da80c10422 0x228c45288a91126 0x3240048321113a 0x40e00482da8183) (w 0x22c43d6851f2015 0x16d40048503021a 0x11645a58694821f 0x5c05c8eb50fa2)) (q (w 0x16d40818211021e 0x22e445f88b31176 0x3c69e80c90012 0x15642078c8c8207) (w 0x11641a98aad0e86 0x46c010810f8a3e 0x8cc3210192 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,794794079396672052970484138013),(1,1787947744971800582),(2,126456052146222),(4,1581242),(7,9150621011632018669623),(8,23575307996200166655868934),(9,8855473085561743237166),(10,8486511185786645037089),(11,215),(13,15839084658),(14,123709622444226),(16,14362787926),(17,100615985504289),(18,8302007726701180108914),(20,1761395),(21,20106885910747251165514141654466363426),(22,12550619182),(24,8597088070736544972935),(25,136352328269855),(26,74962293160178113758560370),(27,62266837889114003339296902),(28,927842139155988527),(29,14362878139),(30,36572404367797585294180384),(31,4605615709386669192257265234823796636101754935),(32,1013393482733314071),(33,86748064946293707244830742),(34,2039994),(35,7464226349789276661827273373458466),(38,1117025213303406744),(39,1695883),(40,9150666050926625734753),(41,100066228879406),(42,2028369718219765427300904573444102),(43,16712081486),(44,1695927),(45,123708548309149),(46,864778000075456545),(47,11806425149669825126432),(48,16174940336),(49,127007485648942),(51,136351925387379),(54,1013412174632255504),(57,1117019714067316767),(60,13892845727),(63,1008908581783625761),(64,1013429226190348403),(65,16175079584),(67,1892559),(68,1892466),(69,596758430023418982762189094944),(70,102816283877533),(71,16107331696),(72,708186330525489717430808944659),(73,849263441162063704976221536281),(74,185597556991179318878414486924902473513708950164791328),(75,1823983689890258962),(77,40046198382487714182957333228722323486),(78,34456525915544701768908806),(79,927825095786094616),(80,1017916332405219374),(81,37636432780383661794289218399121152250230943891488),(82,134702389682331),(83,9187428918740993122419),(84,1085474174166769778),(85,878307491057958945),(86,12483190848),(88,6288141234294520544311937390272559),(90,2039922),(92,704545),(93,16174932162),(94,299615645498780756036223762457),(95,1117025214175772871),(96,614090803521236688135308918839),(97,8855364999164914704442),(99,8707773033831969407023),(100,136354877825079),(101,1679474),(102,10671513714),(107,1085484072456175761),(108,15975173134247602159645),(111,2765619113078757408683234586851698806882836513),(113,2454456322406842629050850762940448),(115,41210611589631763203641525556438491168),(116,118210385412143),(117,279805884528870633537433624608),(118,4169401060404111015953),(119,12214255649),(120,4464630027627306311705),(121,1751943688910815250),(124,100067571810419),(125,716158662683549841),(126,12618117929805699014681),(127,13758849181),(128,1085464828519260295),(129,614090803521236688135308967991),(132,103669853607938883508887577),(133,87421443268753),(134,113812473782386),(135,932311649829445664),(136,1008889883777048600),(137,123708078547101),(138,123707273224246),(139,1679475),(140,74961887250692565054709792),(141,1761394),(142,557134680053386916845965181064),(143,11437274089914821189654),(144,130568453148416927244681254),(146,62566375714019892261019670),(147,75263639085792342514974744),(149,61151628041264717739068668394278084640),(152,67706930164301101020610593),(153,1085466478256726062),(154,1008911880251703329),(156,19647258430245742634549270),(157,12886425631),(158,19647258394225192691089440),(159,247613398103517339262421909510),(161,871584749913088770774127009824),(163,837756952268292154),(164,61053963939289811418079258),(169,1974445),(170,11812298798),(172,8855365002462174257199),(173,968376185204760634),(175,1121528811386962065),(176,1080987069696835665),(177,8892348580202917789840),(178,6899902026121064046707),(179,129757540212782),(180,8486322008208714358823),(182,12618009843414642122777),(184,74959304490367059078758520),(185,8892195420977853513792),(188,846820506821127387566534443087),(189,720663361889706119),(190,15906521259),(196,1116998271174115361),(197,299612924825390815511258259481),(198,864793393640661025),(200,22655951781149819036716410282632434966082871549984),(203,614082943879771398753428652087),(204,56829365167624713326879770717276790839),(207,878307490923741217),(211,463015871227637802397853810719),(213,9150593972439249518625),(215,14942407690241203429452),(218,1085492316041617522),(225,1035927981128998959),(226,103367622153040725921095702),(227,2312449739784081361135499582128160),(228,1841990940500246534),(229,1824012830304206920),(230,1013426477411311761),(231,8265006138415385100321),(238,1747451636638908488),(239,1121528809910419486),(242,11142914320168420458531),(244,1612402472965128230),(245,513464784553852934),(246,1837523629186318408),(247,873792345753075846),(248,9150625515231645474874),(249,124804368777350),(250,1042382087327481035551121268758),(251,9150512885652033036366),(252,614091105974079552172567625922),(254,911196412949403647650807914553),(255,846809020918896792027456340023),(256,11611234350),(257,105563720744993),(260,12483534963),(261,98967590600750),(265,9150670551778212520050),(267,132503030800430),(269,9150449853955188408377),(270,8486430115488344629279),(271,1342132616232787978),(274,12282028078),(275,824250549150687278),(276,826974172487537725151187107910),(277,18943588268311194510422012579209822240),(278,132504104607790),(279,16175087789),(280,1035930730847322158),(281,13624639659),(282,20106906153538239719257918478580187158),(283,9003078576544293470322),(284,7084346956007787855919),(286,15101263905),(287,1292589724481404966),(288,8855365002463449587776),(289,11141210158),(290,8486434630092149047342),(291,15089589791726120427526),(292,129755929600046),(293,1008911879848075288),(294,411077715827796721407849408258558233034758),(296,136354878374003),(297,963870386419859479),(298,873778601320824878),(299,490943492311810092),(300,1117025214175485998),(301,132506319274031),(302,8301962681355768897583),(304,247617025176164644919093821456),(305,9150670554526857511068),(306,5030631862445970836595770831593519),(307,765704855117422638),(310,1540344877920477206),(312,101716235460654),(313,12550717486),(315,8855256894083166822423),(316,1008911880117485601),(317,2292159902540046377447467346436130),(320,5030631860934444735308793803636880),(321,123708749635737),(322,1035941726231879727),(323,2040001),(324,124258707005486),(325,557109591853892533395273482272),(326,9150598470542459920441),(327,34155991763765507513384977),(328,7600932343567262761094),(329,72843130732534076277112864),(330,1117016413384679539),(333,14295728242),(334,106114953125934),(335,122105197422654854925770786),(336,7158160946752423804974),(340,123709622509762),(341,1499250),(342,15503728827),(343,932356185352364078),(345,8375664084310824402990),(346,13087752239),(347,102816485367922),(348,124258706997295),(349,15167741998),(352,15168020526),(354,132503299137650),(355,132506319282222),(360,132502493650990),(361,851283145722650670),(362,1040445325859242031),(363,15235440754),(365,932350686652792878),(369,124258371461166),(370,11437499269896189689875),(371,15235178610),(372,123708548259985),(373,1085481872291659823),(374,819754100241612915),(375,72844938689145368904605742),(376,1008911880251736097),(377,102814471741486),(379,16443416690),(381,14295916658),(382,10552469903117176274975),(383,87421711753366),(384,963886882650996851),(385,594279228830492691171216851059),(386,14161174642),(388,132503701921838),(389,1117019165787865203),(391,127005002620974),(392,9150670534734574207091),(393,1103499570611110003),(394,15436898419),(398,1445740148687560726),(399,102266796138550),(401,16712040562),(402,8855446067260836151329),(408,15839436914),(409,7158160953350030549130),(410,94018043199622),(411,123157785501792),(414,132506654679086),(416,72845381564140370214666287),(420,111063224967282),(422,14362976371),(425,12987440139541353783328),(428,116561924391106),(429,113643491678320666228826199),(430,9150666047630171045977),(431,15100797085),(433,6937178365188563638535128731017271),(437,10537295986),(439,279794095989347741577211330592),(440,36574286084320138245832736),(441,58034195383254618657792033),(442,864753805920100416),(443,255044967790932805512935850016),(445,53499136950526345413591072),(451,14362820694),(452,16711647346),(458,8486511185786510819361),(463,12987052816778924843040),(470,9150593984536695955545),(477,16442933362),(478,12550742062),(481,16174940329),(484,1013423728632479902),(485,6899902032168378056819),(486,1121515068297052238),(492,132502560841774),(498,134706013749362),(500,1035927981263085614),(502,132503030603822),(503,12618469229269472436249),(504,20106906153539448682002546451022028822),(505,837736058795597913),(507,86445095576572960602062879),(510,299608088273422509768731525142),(516,1544801199621603384),(518,8892393609601316167726),(520,3579060206902842753046),(523,869297544567799922),(525,1417387),(528,1080969475833340048),(530,8560329705973458714759),(533,91277921235013572783104045),(539,8265069192108837552161),(543,11806758416042317692960),(544,8486466157489234174016),(547,911198830801286066893874798640),(548,1855545175863590960),(560,123708078555290),(569,9150296712868308394014),(573,1121520016837673154),(574,1013429226861772953),(579,13245271208861257801798),(589,1121526063279177922),(593,9150512907648506642489),(594,1085491219684409504),(599,1085495068646342850),(600,9187564045973952413841),(601,1121515617918664857),(603,1013426478418247825),(608,8892375602350840627376),(612,2332724718724998253256490438705158),(614,8855473096552094556231),(615,1085497268072161425),(618,842273747646120104),(622,123708078497937),(631,36574175471421784959868953),(636,918844288166781075),(637,279803768576604373966018437152),(639,1085491218274820249),(641,14430101618),(659,1013423728632258713),(660,98967926169768),(662,954878033860771985),(665,1067469673812541634),(667,1013416581336924317),(677,1974333),(681,11807001641209125330976),(687,8486430102296889712670),(688,111063292403859),(691,100616522227758),(700,127005405274158),(703,23757471843),(706,851283144514666529),(711,9150670557827942711496),(721,34154552728566677006180377),(735,299616552525281456820524163089),(736,8892195431967533416464),(739,1013396787845799966),(745,1117020816129196200),(770,257522661221303457866307723295),(783,7626800098753644282063944331755574),(800,8892393598605663240348),(839,8486322015906839584791),(842,1035945575932575878),(848,279805884750272098667825020966),(849,279807093454649707523289243680),(854,3481873),(858,3449113),(862,3416349),(863,3383583),(866,9150593972441799458873),(867,3547423),(868,26576044090),(873,1581239),(874,11031603344631304355874),(879,3481903),(881,3547439),(886,11806461178467179749408),(890,3547447),(902,2810167),(915,3514703),(918,3252579),(922,1998957),(924,3514711),(926,16926990787607296603275286),(927,12323911273100780077126),(932,3023201),(935,1035908187906162790),(937,1080944184179867760),(953,1116972981198831736),(959,222109201236019),(960,1080969473349263407),(961,2040035),(979,123708950913169),(1013,1035928528602734689),(1029,11806208973589243494429),(1052,864771402066083904),(1053,1445717610041311280),(1054,34156139261156903793066016),(1063,11806208971939305021472),(1067,1482931),(1069,124807254859944),(1072,1085462078800461854),(1076,9150449851754554531870),(1146,871584749544235018415329902624),(1159,1080980472493310064),(1175,13893189713),(1178,3383655),(1180,11142342363015744405542),(1182,9150621011627119288416),(1183,9150621011629736509529),(1184,69518842983037269615321177),(1185,36573843362457421347078166),(1188,3547457),(1191,3449209),(1197,3383599),(1199,299615645461932312132623532057),(1200,36574286124865180886564896),(1202,9150422813657874776121),(1204,100949475365906288218857546),(1205,12550758446),(1207,36573843430029008950460454),(1211,1720527),(1219,11142297321521979711530),(1220,11812519982),(1223,3023151),(1224,11806425149669892284448),(1225,8855301932278463569979),(1227,87971601784967),(1229,1008911880251637793),(1230,123708951281809),(1231,123705729663121),(1232,11437526296992653131814),(1234,9150593972440189042721),(1238,13577312604387119996975),(1239,9150296712869919252510),(1240,16175136976),(1243,16175087818),(1245,9150666030035837517881),(1246,11409866798),(1249,3514721),(1250,2892097),(1251,16174194749),(1252,132506252288160),(1253,3449143),(1256,1008886590141939808),(1257,7600716163088030679087),(1263,195),(1264,3383607),(1265,36574286156372784414244886),(1267,2629943),(1268,19647073926779507122053142),(1273,26599578080260235488083990),(1274,3383639),(1277,7158178974346951868550),(1280,26599578134329822517215302),(1284,9150593984536427307062),(1285,11437373171306787553299),(1291,10671571091),(1292,87971601784979),(1296,106115422896282),(1298,12550660246),(1302,118209782218911),(1305,3383631),(1308,2744607),(1309,8486340029205837258813),(1311,13208413754460270542886),(1317,3481969),(1318,7084369463005371957271),(1334,12550668447),(1335,7158160953350030573706),(1336,15168282794),(1338,41210936217157393979016444960349552672),(1345,1022573837773095336522956595222),(1346,1302675),(1347,1008893738108371040),(1349,1116976274834137143),(1351,14094393503),(1355,118208171557011),(1358,100615985512595),(1359,13208332681418425950255),(1362,1072087206259336866963938205728),(1366,1695942),(1369,16175087786),(1370,958573),(1373,1999089),(1378,1116998272919207993),(1385,9150548933144977547322),(1386,14094393491),(1387,1933493),(1401,8855148803290908991518),(1404,102816283967647),(1405,108202661326189092844003375),(1412,16711852220),(1414,41210936217151951820151936521968410656),(1415,1080943079768596527),(1416,10551929453568162258970),(1421,10671538323),(1423,927847086018789423),(1434,31435871654542306642878486),(1438,702645114417717281),(1444,10738720907),(1447,123709554925713),(1448,15101141152),(1452,123705729695889),(1455,1679514),(1460,819734300642893855),(1462,26599578134303431016529942),(1465,1098983874678390940),(1466,864778550032515136),(1467,36574286084320138514333728),(1479,87421443293329),(1480,10738720925),(1484,123709554942097),(1489,123709554942109),(1490,100615985512583),(1491,107212048482320),(1501,299615645646426784365235789894),(1509,123158188392481),(1511,123708816728209),(1515,34156139369260888311283782),(1520,96718234826095207838384153),(1527,100616052662425),(1529,36573843362462369485094944),(1533,1851597),(1535,299615645461891771489036132384),(1536,596758433233301074223644999712),(1551,14295728282),(1557,12655011418502538395680),(1560,100616052662407),(1563,34155991687204313848217632),(1565,1695898),(1570,1695815),(1573,1974453),(1580,13209463093723271061574),(1584,1704143),(1589,1695825),(1593,1302667),(1594,1532043),(1595,106115422830746),(1603,12618036865563303231567),(1618,106115422896298),(1625,12987052816778589241376),(1630,15237406969485557424159),(1632,118208171556999),(1652,12550750365),(1658,10671562899),(1687,113262180851790),(1689,873796744135131270),(1694,1695939),(1695,11806208973588706598929),(1697,15168299178),(1700,13557293213),(1704,824246153319104598),(1705,8486511180284925698087),(1710,1080977169931173935),(1711,86871082917935),(1712,113260302041135),(1714,1008919576832639023),(1721,927847086958313519),(1728,837768498281513018),(1732,810742502202261534),(1759,7158142932354115649670),(1781,13577348635934797389872),(1782,111225640025577860217970735),(1783,8892141388778314014750),(1787,136905036882101),(1793,14094393501),(1801,74959009283906837427200087),(1803,1117015863091470423),(1804,87421443252359),(1807,326709291443578763060133405436107263696928),(1810,1117015867252736089),(1815,102265185525790),(1820,127004197142558),(1825,8855364996965891448886),(1829,12987016787981637378080),(1838,108202698242195238399959087),(1840,26296534923593984359268377),(1851,1695945),(1855,1116991675178483832),(1856,126458200187019),(1857,131953878524016),(1862,124806650757288),(1867,9150548930945954291766),(1868,13872496542763753201720),(1870,13557522589),(1871,100616052662419),(1877,13208413754460270772262),(1878,102264782872600),(1881,927841589400092719),(1882,4464580488031405129753),(1884,102816485359770),(1887,927840490828922958),(1888,8486430115490425069607),(1897,113262785183791),(1901,9150620988537844391975),(1906,11843201539279130247199),(1914,11806425149670160719904),(1915,87421510426759),(1918,279794095952431733781381193750),(1919,9150688561780017922200),(1920,34155991687204313848086545),(1921,11812552750),(1930,91284893901607603404111910),(1942,10671595673),(1946,16174915754),(1953,720663362091032723),(1957,15101190349),(1958,136351992602781),(1960,1080977170870698031),(1963,132506654736553),(1968,132506654679185),(1970,1974460),(1972,6862891440529069260833),(1980,240186664156269352916145717279),(1982,123709554942105),(1987,702640713217089569),(1990,113643491624268673533354039),(1992,594259581756525371023258894448),(1993,9150512902143969075257),(1998,8265069192108703334433),(2001,105565599457344),(2007,1035907085978165295),(2015,1117005966950203439),(2032,8486367031562886520896),(2033,871584749913088801011032358944),(2034,8265069192107898028065),(2038,927847080649941023),(2041,1035941170838364191),(2044,8486466127797655748697),(2045,1040449725315760209),(2053,34155991763778151293124625),(2056,136351925076083),(2083,864778000343957537),(2091,7600923336367873310753),(2093,8855364983771751915550),(2095,11806425149670160793647),(2097,96723215973969593341706272),(2098,279805883864684250897179738129),(2099,8486322008206566809616),(2104,8855473083357954695207),(2106,34155991682700714220716049),(2109,8855446047466539458593),(2112,8892258482369363951663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575636 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54241837b055d 0x24f408d845918c2 0xd1c06481191206 0x61c03c41298206) (w 0x30da094c00f0252 0x24f4152812d98d6 0x40c1a381191206 0x31144b741198252)) (q (w 0x35241ca85b50422 0x4be1a3800908b2 0x4bc83d84591a91 0xf3a097c0b90a3e) (w 0x16641d187611292 0xae46a4857d0ffa 0x354c49e82a508b2 0x46409789011206))) (q (q (w 0x3c19083470252 0x1a4208cc1030182 0x14cc21083e5078a 0xbc17d89890a5a) (w 0x91434a85590402 0x11646308aad1a92 0x4a669e80090236 0x4be00780c90642)) (q (w 0xae43b0857d03d1 0x54649082a5154a 0x3a0408880fb02e1 0x5c0d58189035a) (w 0x4bc76d8151030e 0x40c08c8907123a 0x3c19080090182 0x71c08d88b08183)))) (q (q (q (w 0x22cc12088af07e6 0x3ee00488371172 0x2e3c70c80e104a9 0x257c14787cf0f56) (w 0x30e45180c30b6a 0x252437a884f1341 0x3e345f9878f06fa 0xc8408d80210a3e)) (q (w 0x4662da8103868e 0x3cb43a680d91001 0x32408d809511ea 0x239c246800f0642) (w 0xd1c06181190182 0x144ef80c901f6 0x30e00780c10642 0x95454383050ab5))) (q (q (w 0x58478087b681b3 0x1f6c712818a8233 0x386406c412f91de 0x23bc20a8119025e) (w 0x2404470893d0236 0x277c07d83470186 0x3240608321000a 0x202c40140c3801e)) (q (w 0x1cec4fa89490146 0x71c0b08e190332 0x40c1f9811b0042 0x23c48c88e90ea6) (w 0x30c452890310a2 0x30406480fb068e 0x28e0078321000a 0x60c13c80e506e5))))) (q (q (q (q (w 0x244598b91019a 0x286412a40c3830e 0x61c0d68111132e 0x5fc5c78130819b) (w 0x4bc4cb89d101c2 0x240c470893d082a 0x30c1a380cd1202 0x28c0c380170172)) (q (w 0x1406080c90012 0x28e4ef800f0642 0x12343b98cf50321 0x14490890711da) (w 0xc8400780c90182 0x28cc11440c38146 0x202c07686fd0aca 0x3cb470c88070f82))) (q (q (w 0x10540e385190a3a 0x30c08d8021012a 0x245442c8009117e 0x248448388ed091a) (w 0x3c06480c1123a 0x25605188a90642 0x82061ccf50ee5 0x15c4066c11b0256)) (q (w 0x1c145198a4b1386 0xac469f86fd0e06 0x386479687c1100e 0x32404a8a8b0186) (w 0x22a40078321000a 0x123448e8009117e 0x248448380c111da 0x3cb408840958146)))) (q (q (q (w 0x25406cc189035a 0x2405188bf120e 0x147c0e34095801e 0x261c1c1836e8147) (w 0x256c152821101ce 0x23d2070c9910dfa 0x384473848d0236 0x3244c887051386)) (q (w 0xd8a073c0950182 0x386448c80b10e1a 0x10540e3896f02c2 0x1d4c1f9811b0042) (w 0x24640478851068e 0x31cc474832120e2 0x3ec1a3800f01ce 0x2c604a80c10192))) (q (q (w 0x2c448080e11205 0x30406480fb068e 0xc38d40b1812a 0x1bd4393873f1416) (w 0x1d43b0875f090e 0x8443508a3f0096 0x90445784410b6a 0x20dc45c88b31176)) (q (w 0x2682001c0091126 0x226482f804b86fa 0x1e3c20a89490dea 0x16d41088f8d12de) (w 0x1d3a03ac51f068e 0x4dc639836b02f6 0x3860c38009072a 0x41ec09b8c731f21)))))) (q (q (q (q (q (w 0x4440708075011e 0xc0c3800f035a 0x25405880170172 0x4fa03ac0c90182) (w 0x1bc243851b0a46 0x39744b780d501ba 0x238449e8415166a 0x23f448089031aa6)) (q (w 0xc1a380751092 0xc8405880170172 0x392a001c0950182 0x1ca43a68777019a) (w 0x23b44548321154a 0x22fc49082a5123a 0x22fc48380d90012 0x2406080950006))) (q (q (w 0x2ea001c0c9001e 0x256001807593be 0x120c24785c100c1 0x22bc220851f0456) (w 0x2441b88b91166 0x147c0458cb280c3 0x26dc16b85588117 0x8420a8477089e)) (q (w 0x1d5462c40b18236 0x26c460081af0b66 0x105405884830912 0x23f448088e10f6e) (w 0x28cc49a89c30116 0x154c14986fd0e0a 0x17ac04a8061068e 0x324001811b0042)))) (q (q (q (w 0x10345e540618642 0x18406489df0662 0x18600480030bd6 0x265c7c38f4304a9) (w 0x61c0d6811105de 0xb44625820a8163 0x123c0e38e170186 0x23b4198840d0f82)) (q (w 0x216448e80b100ea 0x8403088bf120e 0xc8400480050236 0x17ac0a980c9001e) (w 0x772030c00313be 0x321c1cf80f309ca 0x270c242848b1416 0x1d7c0e386f50e72))) (q (q (w 0x8457d851f0ec2 0x84403a88af01d2 0x22d445c88bf1166 0xc840048893106e) (w 0x18412d857d0192 0x32408d40b18006 0x240457d88e08183 0x25406080210116)) (q (w 0x1bf438289351386 0x17ac1908553068e 0xc030825b0afa 0x1d8457d40c18162) (w 0x46c14b8021154a 0x247403a88ed0682 0xc8405880c11152 0x96c2be89df0192))))) (q (q (q (q (w 0x2dd2058c00300c2 0x2fc2c781c30062 0x35c167817f1362 0x1eb406283310682) (w 0x1d7c39c8069038a 0x22cc03a88af15f6 0xc8400488b9117e 0x277c2f580c9001e)) (q (w 0xc030825b0afa 0xc605880b9030e 0x3f9416282cf1d7d 0x271c33640759f3a) (w 0x24d44a48785079e 0xa5c03a8afb0ec2 0xd041a380b902a6 0x6b428f811101c2))) (q (q (w 0x15f405c89df0012 0x12c1e7407584b6 0x1d8414b89490dea 0x354c4708afb0682) (w 0x25403a889d1202 0x3240078321068e 0x18412d857d13be 0xc405880b90006)) (q (w 0xb140548e7e801f 0x2c400781ab0312 0x324001815313be 0x2bcc83240038012) (w 0x1fa417b81cd0f46 0xa2c1ce83a30d16 0x3e40b88250b6a 0x2064007809b04c5)))) (q (q (q (w 0x20440018e2f0792 0x21a44098823102e 0xc619080090066 0x2d4406f80cb097d) (w 0x63404185770792 0xc018804b830e 0xcc4098823102e 0x6d413140318012)) (q (w 0x2064007825b0426 0x20440018e2f0792 0xc844348813102e 0x2401988230062) (w 0x205c41188130096 0xc600180090066 0x6dc25284ff0099 0x137458f404b9746))) (q (q (w 0x11040ff404d8a4e 0x2b14204850680c3 0x60c4cb8517018a 0x149420440758aea) (w 0x6f414687d101fa 0x1104542883900ea 0x16d408d82db0042 0x2445c88bb1f46)) (q (w 0xc40018321000a 0x20e158812c80eb 0x228c45287ab0b6a 0xa2c17d890e812b) (w 0x26e7a58e7712ee 0xe8c2da80830f41 0x1a04004809b1326 0x2ab461583ee8107))))))) (q (q (q (q (q (q (w 0x8404187e11ff2 0x70404a86810236 0x277c190852700f2 0xd1c001803106be) (w 0x56c185408380ea 0x41483a806c812b 0x46c0108415032e 0x229444c85b5012a)) (q (w 0x1b61a383211146 0x265c14181f317f5 0x1a2c1ce828a812b 0x30ac04a8eff06c6) (w 0x11842ba81450a2e 0xd1c4ef800516a2 0x1a0408d83210042 0xc03a808300da))) (q (q (w 0x5f4343409b8062 0x60c77f84c707d2 0x145c4fa809502f2 0x11842ba86fd028a) (w 0x239c51d86ed16a2 0x1a0408d80210136 0x277c190800500da 0x1d4001803106be)) (q (w 0x16d483a406d8106 0x228c45288990f56 0x179c29285be8137 0x1a343e187a10c72) (w 0xa2c1ce83a30d16 0xd8c2928c2a8163 0x26c1a380b10fc6 0x1cd441e40b1868e)))) (q (q (q (w 0x2ddc15884910c72 0x239c51d8ff90f76 0x46c01080b11232 0x6f40e0809b0d02) (w 0x1d41a3808300da 0xc018832106be 0x3ad402687d080db 0x8442da811b0042)) (q (w 0x22b445c88bb1f46 0x3aaa026c3210012 0x12404c88a503d6 0xf41968383003e) (w 0x27844ad8211130e 0xd1c1ea86fd126a 0x740128976803f 0x9669e8285003b))) (q (q (w 0x16d44c889490241 0xd8c010403d9d06 0x137408d85171856 0xa9458788d51732) (w 0xc84108803d003e 0x7e012804d068e 0x120c5bb8ab51359 0x292c2ba85770a2e)) (q (w 0x3eba01ec9910e06 0x44c51d803d0382 0x7c468891911ce 0x1b40268347004a) (w 0x98a00fc0030062 0x7c4ef80258096 0x7e01880030012 0x12ba01ec11b0041))))) (q (q (q (q (w 0x84c4e483310ba6 0x5f41f4406d8bd6 0x1554343899f09e6 0x51404a8eff0502) (w 0x14230857516a2 0x61c03c801713be 0xc840018031003e 0xc844ef830b00da)) (q (w 0xc00f8017030e 0x8241418f68800b 0x8da036c1170d02 0x1a2c5b98559061a) (w 0xd6477f84f30662 0x15d45a880cb0506 0x61c03ac0090226 0x14026806d002e))) (q (q (w 0x277c0018031003e 0xad40fc85748063 0x1401885eb1392 0x1600f81870006) (w 0x1244283810700f9 0x1544768157082a 0x261c10a820f0252 0x256c4fa86bd0d5a)) (q (w 0xb8416e838513d2 0x1bf437f87030706 0x202c0678e610562 0x201c3f387c10746) (w 0x61c0de81c1051a 0x46c03a81130042 0xc19089212022 0xcc41488bf1152)))) (q (q (q (w 0x237448a88590012 0x23740128005123a 0xcc00180051052 0x2f3c82340038012) (w 0x8f42a7847b00ba 0x8f42a780aa800b 0x1140014005800a 0x30ec03181468007)) (q (w 0x1a0400480731022 0x51c50b401f8006 0xa5c0aa857904aa 0x8243f8800107aa) (w 0x86c45288991022 0x225c44e88a91126 0x1a040048073113e 0x7e1908003003e))) (q (q (w 0xc00480731c5d 0xc632e8002804b 0x2b4c07880cf07f9 0x86c1a682831d5a) (w 0x7c00488a91126 0x9419080310042 0x1fc012401f8d02 0x51c5ac404d803e)) (q (w 0x1fc44cb81a30f56 0x2444982091ed2 0x7c012c187004a 0x3df200fc681009a) (w 0x2714045404d8102 0x154a031c02100ab 0x312c6c0405580aa 0x7c0018153067a)))))) (q (q (q (q (q (w 0x3fec010401f8d02 0x7c41a984590ae2 0x227c44e80011132 0x1e638289c31152) (w 0x2b4c03ec0cf03e9 0xa0c756865d0042 0x1c043f88079022e 0x86c45289910412)) (q (w 0x38bc19088a91126 0x240018073003e 0x8240e7401f8d02 0x1a0400f80798012) (w 0xc0398e2f00da 0x7e056801f0012 0x17ac2a9803100c5 0xc84454821b113a))) (q (q (w 0x2b400f86810012 0x17ac02586408063 0x2044018801f02a6 0x1a04004800300e6) (w 0x7c3408078803f 0xc4012801e8063 0xc04489df0d02 0x1a3463980c6803f)) (q (w 0xa012c5f108ae 0xc02001c01f0ca2 0x156c0b584f7016e 0x1a8c2f38322803f) (w 0xc41ce83888063 0x12e0dc81808063 0x61c59e805b0501 0x164029405b802e)))) (q (q (q (w 0x203a031c0670006 0x2401980030556 0x14a03cc06300e7 0x18c00180790556) (w 0x1e6001831e80c7 0x203a031c04500c5 0x206004807f8276 0x434504900b0f51)) (q (w 0x3bc43f8063110a 0xc08d88910b6a 0x20c14187cc8107 0x46c0128387017a) (w 0x203c44585b500f2 0x21ec077888d1122 0x18c00480330006 0x384c70f402580b2))) (q (q (w 0xc43f80ba8107 0xb52012c059004a 0x164012806300f2 0x195403f4025808a) (w 0xc004806700c7 0x24031807300cf 0xc04040638006 0x38c32f88a280e7)) (q (w 0x404434083ad1a5e 0x1e43308387004a 0x1fe19b80451d06 0x18c029c00300a5) (w 0x25603f82ab0103 0x282204cc07f0235 0x390c44581c70062 0x2443d882f1102))))) (q (q (q (q (w 0x25403f80250006 0x22fa018c099070e 0x22bc12088b90146 0x28e0128009106e) (w 0x16d470c816101d5 0x23b458688e70a3e 0x389470c8fbe8157 0x16d442c40b18a3e)) (q (w 0x123405881c701d6 0x28ec17f81fc8163 0x13ec4a48a4b1dea 0x23d428f874d0e8e) (w 0x2ac24680b1123a 0x1fc02880f50146 0x2641c38025012a 0x22402280630062))) (q (q (w 0x1fc155403180fe 0xc60018031111a 0xc01882ab1109 0x4c03c403180fe) (w 0x25940de82948027 0x9401888a90136 0xaac039407f8d02 0x3d45ba40738026)) (q (w 0x14a04ac99f16b2 0x4e00980730556 0x14e00180251d65 0x1d4448828d0515) (w 0x14c43f811b008a 0x1fbc1d1888b0d02 0x2443d8879022a 0xc40098003111a)))) (q (q (q (w 0x3c12e847280a7 0x208c40888131032 0xc400480331052 0x1140338013004a) (w 0x3e00980251da6 0x940048095163d 0xe1c26e80828067 0x2d245168c310ee6)) (q (w 0x3c00481c11d3e 0x1fc018801300a6 0x4c029800f0066 0x11402982ab0062) (w 0xc7c044400f93be 0x3c32f800f0006 0x3c004818c801f 0xc615580ee8027))) (q (q (w 0x4e00780130006 0x30c40288a870301 0x3c0778013030e 0xce412140538006) (w 0x4c029899f0542 0x19e001800f01de 0x3c001803301dd 0xcc036800e8067)) (q (w 0xaac033801300a6 0xce001800f01de 0x94056804d00b5 0x3c009803300a6) (w 0x3c00180ef0556 0x3bc01180128067 0xca011c003001e 0xc00780ef0cbe)))))))) (q (q (q (q (q (q (q (w 0x2fbc1254033808a 0x22b40c388cb035a 0x8c2aa8b4e809b 0x13420183ff002e) (w 0xc07780330026 0x67a011c009001e 0x4c0c3802317de 0x3c00180ef0066)) (q (w 0x2fbc3ea40238012 0x2c0c38ba70352 0x2c02280228017 0x22b400180ef0026) (w 0x2e019800f0012 0x5541998b1b0669 0x262403c856707b2 0x3e00583ed00c6))) (q (q (w 0x58c10b8ad70415 0x2c01282590bd6 0x8e3f589d08027 0x3e00783150025) (w 0x3c18a825b0015 0x4e0e5829e801f 0x3e007865f00f1 0x98a019c35f00c5)) (q (w 0x1e400480330cbe 0x3e022800f0016 0x2a41648ad71d19 0x1ea41a085eb04b6) (w 0x282420a822b091e 0x20bc005811b070e 0x221404080251102 0x2a012c00f0006)))) (q (q (q (w 0x222c012811504c6 0xaaa004c0030012 0x222004c009001e 0xc0188009001e) (w 0xe4ef8045001e 0x2bc07c400986f2 0x2e0018c77194a 0x22bc5eb80290881)) (q (w 0x22ec45f88b31fc2 0x179c22784590016 0x25ac18a81670bca 0x46c01d400f8006) (w 0x90422440258006 0xa5c2cc8aad126a 0x8c42bf820d005e 0x1cb42da89bd1e06))) (q (q (w 0x22ec45f88b31172 0xc4b580250d92 0x9ca007c00f0012 0x1b4c45f88b3044e) (w 0x9ea007c003001e 0x111c2fe863d0c76 0x1c0c4a78a4b1d32 0x238421f85b50e02)) (q (w 0x23a4476884111c6 0xc540b385e71f26 0xa4010402f8006 0x16d45eb84150063) (w 0xc60d380308067 0xf1c44688251376 0x1b1401840458006 0xbc40198885103a))))) (q (q (q (q (w 0xfda018c003078e 0xa43bb88fb0d8e 0x3c0c24682970c02 0xc44488829120e) (w 0x113c22c8045005e 0xbc40b385e70bca 0xf1c4b5831519d2 0x10fa017c003001e)) (q (w 0x640083470002 0x247448488e71202 0xbc4022802f1116 0xc542f28ce908b2) (w 0xc00783c712d6 0x25ac22c8244805f 0x46c46f40318006 0x128c4408819034e))) (q (q (w 0xce0018031078e 0xf65dd84150079 0x20944dd81a711ed 0xc1e3888d0236) (w 0x8428f8376808b 0x179c124844f0236 0xf6001803d091a 0x1b1408d81a70041)) (q (w 0xc1e38885103a 0x105411f83f6809b 0x26f408d820d0042 0x25ac01e88911052) (w 0x201ec003008a 0xf4445891d1212 0x15fc0198045009a 0x33a436482f10e5a)))) (q (q (q (w 0xbc00783c712d6 0x9ca000c0090006 0xc00083150142 0xc2000c0010556) (w 0x116417183150556 0x28e44b4400f8006 0x204c45988b907ee 0xc457887b1176)) (q (w 0x22041fb8818805f 0x2cc56a40318006 0x82a019c00301f2 0x11dc0b0803704ce) (w 0x5da01bc00312d6 0xdc20a855f0d1e 0x1bf435f8a330062 0x48c0a6829707a6))) (q (q (w 0xe6c1ce83b105a6 0x8401780330726 0x113c00582f10ca6 0xaec2f282c119d2) (w 0x3c000896b062a 0xb4001402f8006 0xbc05a8000805b 0xa000c0010caa)) (q (w 0xadc001402f9e9a 0xce1d880028063 0xa01bc96b0005 0x534001403d829e) (w 0x14e0a08002809b 0xa02dc14b0005 0xe5c00140638726 0x1b61cc800280cf)))))) (q (q (q (q (q (w 0xa039c3b50005 0xebc00140758736 0x1fe1c7800280f3 0xa040cc750005) (w 0x31dc00140838692 0x2661398002812b 0xa04dcdf70005 0x33a400140a19c06)) (q (w 0x2a626a80028147 0x3c52055c5610005 0x3ae400140ad8012 0x2c61598002815f) (w 0xa04ec0090139 0x2a3c00140b39d3a 0x2fe5368002816f 0xa060c1670005))) (q (q (w 0xef400140c3858e 0x3260b28002818f 0xa066c85b0005 0xf2c00140d985a6) (w 0x236046800281bf 0xa049c0090125 0x161400140e18a6e 0x3a620b800281cf)) (q (w 0xa076ca210005 0xec00140f385e6 0x3d657c80028077 0x87a07cca250005) (w 0xc2400140098012 0x3fe07f800281f7 0xa081c2ad0005 0x27ec00141058512)))) (q (q (q (w 0x1cc11980b28007 0x21a428f802a820f 0x2064411882920b6 0xea015c8251012) (w 0xc54061410d802e 0x33455941118002 0x21ec5888812819b 0x44e4a486c707a6)) (q (w 0x1d406c82170199 0x4cc781407580c6 0x408880750062 0x8c3b94001806e) (w 0xc602288ba8047 0x392a022c20d0131 0x24c07e40758256 0x36602d802c819b))) (q (q (w 0x41c05140018002 0x44617d855a820f 0x15d404280c705b1 0x2c18582a90ae6) (w 0x30413e80010186 0x2e01b8f03062a 0x4e44f98375115d 0x145c23e8253158a)) (q (w 0x1ddc30084830ae6 0x1a2a061c0210226 0x20a2052c063014a 0x30c3bb88231bd6) (w 0x179c052839d0226 0x32c01880210036 0x48c00080250236 0x3c0c14b800f0016))))) (q (q (q (q (w 0x1cf200dc02d006e 0xc65628041008a 0x15cc2bb847d03b1 0x3cd402980c10c12) (w 0xdc78183ed045a 0x9e01380988083 0x2b14018813910f5 0x157c07e87c48063)) (q (w 0x94c018880f1052 0x9c089811d0e76 0x18c0798319073a 0x2c417381f31d1a) (w 0xa5c11682170082 0xf40268f031e6a 0xdc007802d0246 0x6c08d802101f6))) (q (q (w 0xa72005c00b0002 0x14c781820301d2 0x2c00b830b005a 0x6e143800b806e) (w 0x19fa013c3150209 0x12fc22282d904e2 0x15cc2ba8685010a 0x3c0c23d827d014a)) (q (w 0x9c01b8a710182 0xc5400d800b0002 0x40168041005a 0x600580b5062a) (w 0x22fa005c61f1119 0x364000401b80c2 0x13401e82908003 0xb40078001044a)))) (q (q (q (w 0x3e1ce80668003 0xf42000c0d90001 0xc3c12a40279dca 0xdc016804d007a) (w 0x176c05540018002 0x3b417680790d1a 0x35cc000402d812a 0xde03b84a28063)) (q (w 0xf613486d50159 0x40168c3b1ae5 0xf342a887d68083 0x307c1ac80771876) (w 0x8442d1813d073a 0x11600082a516be 0x93c0228c3b1fe5 0x40208251005a))) (q (q (w 0x1dc09383cc808b 0x8740008b5f0b46 0xb418a80451a86 0x116000804104a2) (w 0x1140008c3b1d65 0x1f14053855a808b 0x1bf460f8be106b2 0x4f46c4895b073a)) (q (w 0x944127841b130e 0x84402082a516be 0x4022880f1046 0x1f14174881c809b) (w 0x307c5f0807506b2 0x1c9c4e186fd0eda 0x4f4370895b073a 0x410882a5130e))))))) (q (q (q (q (q (q (w 0x188449a8a9e80c3 0x8444c8836f0dfa 0x9ac36a800880c7 0x2400786a28013) (w 0xd143e284dd103a 0x184031833f0686 0x358403780210abe 0x1346a188190052)) (q (w 0x202440f8823101e 0xc545af8041008a 0x30ec7a8400f8002 0xca2007c00f0002) (w 0x7a020c2df067e 0xbc409a801f80e6 0x11600b8187000a 0x3e0168251001e))) (q (q (w 0x4128807700ad 0xb40ef8250805b 0x3e18a800f045e 0x1b2016c0d105c9) (w 0xcc42b8ad70bb6 0xea007c00f0aba 0x103c0a4404d8052 0x11640148aad0042)) (q (w 0x1fc34640578246 0x932030cab30bd6 0xa9402f8041005a 0x3b0447188411dea) (w 0x1dc0388f511ae6 0x1afc4e586df0dfa 0x8458886c10d86 0x13402b81230002)))) (q (q (q (w 0xa418a800f00c2 0x24e401e8ef4805b 0x180201ec2a500be 0x120c2f38987131e) (w 0x350c63085df049e 0x2441d404188b2 0x261528939007a 0x1c9c4e1876d00e9)) (q (w 0x416c00486e112b6 0xcfc3e284dd103a 0x157c0318343068a 0xa46b0806f0042) (w 0x209415280411032 0x844026881300c2 0xb4404881f1046 0x2600783150002))) (q (q (w 0x2c24442810f1121 0x350c29684a900fe 0x3acc5b48c610042 0x4004880f0052) (w 0x20da004c00f062a 0x26ba007c1e703ca 0x129c1758c010f4e 0x197440d808b103a)) (q (w 0x17ac08188130002 0x36246f78f56805b 0xb440c8d5f1896 0x21a42a987051386) (w 0x40a981df10c2 0xb600481031026 0x3bf2020d05b1965 0x13743e2825301e2))))) (q (q (q (q (w 0x1c144e18041103a 0x204c43488291322 0x40c014881b1ac2 0x24000802d104a) (w 0x2404380090ca2 0xcc7b08ebe805b 0x403b8d611eca 0xce0a9802d0012)) (q (w 0x7dc28f84dd11c1 0x8438080db03ea 0x23b4251802907aa 0x1dc6b98d6102b2) (w 0xcc01680090206 0x188c65e40418002 0x1f5c5f08efd0dfa 0x8428b84b301b6))) (q (q (w 0x3d4401483cd069a 0xcc02080771ae6 0xb400481030002 0xce207899c805b) (w 0xb601680870011 0x21c0168eb30001 0x1dc00040098012 0xbe01780a2805b)) (q (w 0x91c0e480d316d9 0x158c24a81ed0992 0x147c0a18cb30aca 0x2401c80008083) (w 0x13632f80088073 0x38a02bc6550011 0x22cc458805f8a3e 0x22e445d88af117e)))) (q (q (q (w 0x111c55a835a80c7 0x102033c7770f1e 0x3bd403580470e92 0x645ff80671292) (w 0x237c3fc80510a3e 0x238c42088e111da 0x4152802d11ce 0x1063698063005e)) (q (w 0x11e1a783a507a1 0x2400080411ea1 0x10602b8029009a 0x16d405e825d0fad) (w 0xb447388ed11be 0xa402680010072 0x47a8804100ae 0x195402f88288073))) (q (q (w 0x208c00480291036 0xe44128819009a 0x1f142e38d608083 0x19842da881b017a) (w 0x13441186551052 0x243698813104a 0xe4020881d0002 0x10605480ae8073)) (q (w 0x18418890811d7e 0xe4004822f005a 0x4026831500ae 0xb3c0208dee80a3) (w 0x2403083111ac2 0x8bc02b800100a2 0x16401c804d062a 0x14c17840098012)))))) (q (q (q (q (q (w 0x7a002c005008a 0x384823401f80a6 0x5c0c3803b052a 0x7c09a40398012) (w 0x5c0c3803905e2 0x43400480050012 0x260f780de800b 0x16c6a886530041)) (q (w 0x2200fc081000a 0xe600280c9142e 0x126c2038301016d 0x1c06f855d0bb6) (w 0x14040028b5f0072 0x7e002805b003e 0x240468cf503c1 0x10600281811b7e))) (q (q (w 0x2200fc655003d 0x11600280c9152e 0x2600280c90011 0x29345628a8312c1) (w 0x147c3a180410216 0x21ec12088bf1966 0x3400f80051166 0x22044a7803e809b)) (q (w 0x13ec37e870111da 0xa9470b8ac520c6 0x221403e87da807f 0x418c01f8701120e) (w 0x7c02682a51c2e 0x40028cf5011e 0x13454b8020809b 0x8d2026c0050012)))) (q (q (q (w 0x3940108e25158a 0x22fc0c280c501ee 0x146459887b0482 0xfe0288ef7007d) (w 0x38640628e1703e9 0x1c0403487b7030a 0x241c36288851322 0xa4010803f11c2)) (q (w 0x13400f80510002 0x33040264029800a 0x11c009403f800a 0xc742b2856320c6) (w 0x9dc3f1841107e2 0x4e4908851121a 0x200c0098e191ab9 0xfc010835d005e))) (q (q (w 0xa447489031376 0x7c02680510002 0x1402d8c3b000a 0xc53780f48027) (w 0x4c0028c730007 0x4e0098005174a 0x4a00fc65f0045 0x12009c00500b6)) (q (w 0x4e0098187017e 0x8e760811f0fad 0x57c05782cf0a51 0x340028d3301ea) (w 0x340208005030a 0xf0c29440298026 0x17ac55984b10136 0xa4004402f82be))))) (q (q (q (q (w 0x2d7c26784f88053 0x4c00280410bd6 0x2a5c1858009001a 0x2600280090052) (w 0x41c01781e10301 0x3bdc00280130f06 0x12006c0050012 0x88c21240299982)) (q (w 0xbac11c860b097a 0x4188830b0202 0x177422b841b0026 0xa400380df0aba) (w 0x7a004c00d0012 0x31cc5d28655153a 0x16c61d8009000a 0x1b4c0224009800a))) (q (q (w 0xec01480090076 0x26002805b0012 0x1463980030071 0x156a006c0290007) (w 0xc4c2ad40138606 0x3400985eb0d0e 0x240018b59000e 0x1402d8c3b000a)) (q (w 0xaaa002c0b50007 0xc08d40078006 0x3600180888013 0x99458684fb1ea1) (w 0x22409a8ac514ea 0x400480211c4a 0x5b2009c0050006 0x203c2af88290126)))) (q (q (q (w 0x300200fc7c5103a 0x1ecc476833101ae 0x35cc00f806500ee 0x240108e25001a) (w 0x409a80130bd6 0x4e0028ac50006 0x7e4d7807703ed 0x278475980770045)) (q (w 0xa67a889910dfa 0x20944118bff1051 0x2b146b9801f0052 0x39c14d81cc803f) (w 0xa6001820300ba 0x94c0148035003d 0x4c00680090042 0xaac00280030002))) (q (q (w 0x42400d40138006 0x22fc04487d11172 0xc0048021000a 0x6e003887b0002) (w 0x224200fc1ad0495 0x10e44a082570856 0x111c61b893f09d2 0xa947f1848d09f6)) (q (w 0x1c0c52586fd12b6 0xbe4c887051386 0x1f8c26680cd1241 0xc586802f111a) (w 0x99400f800104ca 0x2b1400480210112 0x400d8003000a 0xc1dd8aba803f))))))))) (q (q (q (q (q (w 0x7e009805b003e 0x401181690659 0xbe067809e8047 0x8e83189e70045) (w 0x2b1400d8781005e 0x70405f402f8002 0xc08d8021005e 0x4c00f8005001a)) (q (w 0x419c2d98eb4805f 0xa5c15184c10f82 0x44406780230002 0x2d6404f800300b6) (w 0x46c010800d005e 0x4c001800100b6 0x14562801f0036 0x8c0c380be8047))) (q (q (w 0xd444640138026 0x408d8e9717fe 0x224445889101de 0x1456280130006) (w 0x4e003801f0036 0x22cc290804305f9 0x8440987d110f6 0xc00982ab04a6)) (q (w 0x1bf44fa826c8037 0x494490401f8042 0x99400f8991104a 0x2b1471282530042) (w 0xaac000801b000a 0x24009800d0006 0x22e427788be8037 0x7e3e8887b1176)))) (q (q (q (w 0x139c04880970efd 0xdc441187e10a0a 0xcb476d82111ff2 0x1ad4007800b0656) (w 0x256c4f089f5129e 0x264437e87010d7e 0x2b1400f8253054a 0xcc3de400b8042)) (q (w 0x1f8c4908065019a 0x140058825111a 0x400480210036 0x4c00680030556) (w 0x207402a88288017 0x2a007c5eb101e 0x4d2005c0130176 0x30ea005c00b0052))) (q (q (w 0x4c005801b80b6 0x4e00180248017 0x4946a9400b8016 0x8747bc401f9db6) (w 0x967a880008047 0xc415280370045 0x8e01080011aca 0x94011802b1039)) (q (w 0x3400180090042 0x8e0008eb3000a 0xf2012c0030a05 0x1cf436f86fd067e) (w 0x248409186c30d7e 0xbf445f891510b2 0x36c00081251876 0xc1c035809c8053))))) (q (q (q (q (w 0xdbc39e89e30032 0x240c49e89d1004e 0xa445986c5120e 0x13c00080db003e) (w 0x8400184590106 0x147c5ff4019804a 0x207441188251052 0x3aa00fc81310d2)) (q (w 0x223444585b5125e 0x21ec44288911412 0x94010801f0032 0x34000802308b2) (w 0x152c0134019800a 0x3fb401684a31d82 0x6400480210002 0x3a00fc00d000a))) (q (q (w 0x8400f881310d2 0x3acc00280190012 0xaac00c80bb0002 0x97400540098006) (w 0x24001801d0002 0x9042208a008013 0x30ec263844f086e 0x14c05080b302e6)) (q (w 0x22cc28f899b002e 0x80c00289a50172 0x3e00680090006 0x37b4301846704c1) (w 0x104c378851b1496 0x2cd419689430c0a 0x3400a8d53127a 0x66c1a382a511fa)))) (q (q (q (w 0x266c03d80db001e 0x144d280b901de 0x80c0398f65064a 0x42006c0010012) (w 0x105437189870092 0x25bc3c780dd01aa 0x8442da8f8d1286 0x208c43482a50a3e)) (q (w 0x20244098e39103a 0x26947b28325001a 0x80c0008073000a 0x3bc4cd807b0006) (w 0x415a002c0090172 0x11642bd84b71abe 0x3fc059811108fa 0x140c3800100a6))) (q (q (w 0x24101800b000e 0x12c00540038006 0x274a002c00300b6 0x6000800b19ea) (w 0x31cc00080e501f1 0x600280030016 0x4c000801b0005 0x13be)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h59 h61 h95 h109 h110 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575636 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z907 82),(R u98 Z1731 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z395,Z4038,Z395,Z395⟩,(R u82 Z1120 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R u18 Z1299 18),Z2170,Z3616⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u61 Z1457 61),(R u117 Z2525 117),Z3849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z951,Z1779,(R u61 Z2930 61)⟩,⟨⟨Z429,Z4058,Z429,Z429⟩,Z1189,Z2042,Z3333⟩,⟨⟨Z617,Z4163,Z617,Z617⟩,Z1341,Z2230,Z3680⟩,⟨Z790,Z1502,Z2623,Z3896⟩⟩,⟨⟨⟨Z185,Z3993,Z185,Z185⟩,(R u82 Z1000 82),(R u98 Z1829 98),(R u126 Z2992 126)⟩,⟨⟨(R Z509 u66 66),Z4079,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1217,Z2061,Z3463⟩,⟨(R u109 Z654 109),Z1398,Z2258,Z3756⟩,⟨Z812,(R u126 Z1545 126),Z2679,Z3916⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4019,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u117 Z1064 117),(R u34 Z1910 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z539,Z4105,Z539,Z539⟩,Z1247,Z2117,Z3542⟩,⟨Z709,Z1428,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3792⟩,⟨Z829,(R (R Z1654 u95 95) u128 128),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 Z1739 98),Z2901⟩,⟨⟨(R Z401 u71 71),Z4043,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1151 u31 31) u55 55),Z2015,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z588,Z4141,Z588,Z588⟩,(R u18 Z1308 18),(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨Z778,(R Z1468 u31 31),(R u34 (R u18 Z2560 18) 34),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1790,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z2046,Z3341⟩,⟨Z621,(R (R Z1363 u31 31) u59 59),Z2236,Z3688⟩,⟨Z794,Z1527,(R u123 Z2634 123),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3999,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1010 82),(R u98 Z1839 98),(R u126 Z3004 126)⟩,⟨⟨Z518,Z4085,Z518,Z518⟩,Z1224,Z2067,Z3488⟩,⟨(R u109 Z659 109),Z1403,Z2265,Z3762⟩,⟨Z816,Z1617,Z2691,Z3921⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4023,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z545,Z4110,Z545,Z545⟩,Z1260,(R u34 Z2128 34),Z3561⟩,⟨(R Z719 u110 110),Z1437,Z2435,Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z1659,(R (R Z2778 u53 53) u62 62),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3965,(R u65 Z30 65),(R u65 Z30 65)⟩,Z935,Z1751,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2021,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z597,Z4147,Z597,Z597⟩,(R u82 Z1323 82),(R u123 Z2212 123),Z3639⟩,⟨Z782,Z1490,(R u98 (R u82 Z2586 82) 98),Z3865⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3984,(R Z139 u71 71),(R Z139 u71 71)⟩,Z967,Z1796,(R u123 Z2952 123)⟩,⟨⟨(R u65 Z450 65),Z4068,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2053,Z3422⟩,⟨Z645,Z1370,Z2245,Z3706⟩,⟨Z804,(R u126 Z1533 126),(R Z2643 u119 119),Z3905⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4009,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1025,(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z524,Z4092,Z524,Z524⟩,Z1228,(R Z2089 u45 45),Z3500⟩,⟨Z665,Z1411,Z2269,Z3769⟩,⟨Z820,(R (R Z1629 u31 31) u64 64),Z2696,Z3925⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4028,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1094 18),(R u98 Z1944 98),(R u123 Z3099 123)⟩,⟨⟨Z550,Z4116,Z550,Z550⟩,Z1274,(R u34 Z2137 34),Z3577⟩,⟨Z724,Z1443,(R (R Z2460 u47 47) u64 64),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R u126 (R u117 Z2787 117) 126),Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3969,Z88,Z88⟩,Z940,Z1765,(R u61 Z2918 61)⟩,⟨⟨(R u1 Z420 1),Z4053,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1184,Z2033,Z3321⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,(R u82 Z1331 82),Z2224,Z3661⟩,⟨Z786,(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3872⟩⟩,⟨⟨⟨Z175,Z3988,Z175,Z175⟩,(R u18 Z985 18),(R u34 Z1813 34),Z2965⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,Z1213,Z2057,Z3439⟩,⟨Z650,(R u123 Z1387 123),Z2254,Z3722⟩,⟨Z808,(R u126 Z1539 126),Z2656,Z3911⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u117 Z1053 117),(R u117 (R u109 Z1892 109) 117),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z530,Z4098,Z530,Z530⟩,Z1234,(R u109 Z2102 109),Z3536⟩,⟨Z698,Z1423,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3784⟩,⟨Z824,Z1644,(R u117 Z2733 117),Z3929⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4034,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u82 Z1113 82),Z1985,(R u123 Z3107 123)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1286,(R u98 Z2157 98),Z3596⟩,⟨Z751,Z1447,(R (R Z2486 u111 111) u128 128),Z3833⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1695 65) 98),Z2859,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1732 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z396,Z4039,Z396,Z396⟩,(R u82 Z1121 82),Z2011,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨⟨Z564,Z4137,Z564,Z564⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u61 Z1465 61),Z2538,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,Z953,Z1781,(R u61 Z2931 61)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,Z2043,Z3335⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1344,Z2231,Z3683⟩,⟨Z791,Z1503,Z2624,Z3897⟩⟩,⟨⟨⟨Z186,Z3994,Z186,Z186⟩,(R u82 Z1007 82),(R u98 Z1836 98),(R u126 Z2997 126)⟩,⟨⟨(R Z510 u66 66),Z4080,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1218,Z2062,Z3464⟩,⟨Z656,Z1399,Z2259,Z3758⟩,⟨Z813,(R u126 Z1546 126),Z2680,Z3918⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4020,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u117 Z1065 117),(R u34 Z1911 34),(R u123 Z3068 123)⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,Z1248,(R u34 Z2119 34),Z3543⟩,⟨Z711,Z1429,Z2342,Z3793⟩,⟨Z830,(R (R Z1655 u95 95) u128 128),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1740 98),Z2904⟩,⟨⟨(R Z402 u71 71),Z4044,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1176 u71 71) u95 95),Z2016,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,(R u82 Z1316 82),(R u123 Z2199 123),Z3632⟩,⟨Z779,Z1478,(R u34 (R u18 Z2561 18) 34),Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z964,Z1791,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2047,Z3384⟩,⟨Z630,(R (R Z1364 u31 31) u59 59),Z2240,Z3691⟩,⟨Z795,Z1528,(R u123 Z2635 123),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4000,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1011 82),(R u98 Z1840 98),(R u126 Z3010 126)⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,Z1225,Z2068,Z3491⟩,⟨(R u109 Z660 109),Z1404,Z2266,Z3763⟩,⟨Z817,Z1623,Z2692,Z3922⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4025,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1083 18),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,Z1262,(R u34 Z2131 34),Z3572⟩,⟨(R Z720 u110 110),Z1438,(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R u126 (R u117 Z2781 117) 126),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,Z1754,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4050,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2025,Z3317⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,(R u82 Z1325 82),(R u123 Z2216 123),Z3641⟩,⟨Z783,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨Z172,Z3985,Z172,Z172⟩,Z970,Z1799,(R u123 Z2953 123)⟩,⟨⟨(R u65 Z452 65),Z4070,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1210,Z2054,Z3428⟩,⟨Z646,(R u123 Z1371 123),Z2250,Z3716⟩,⟨Z805,(R u126 Z1535 126),Z2647,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1037,(R u109 Z1880 109),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,Z1229,(R u109 Z2091 109),Z3506⟩,⟨Z671,Z1412,Z2270,Z3771⟩,⟨Z821,(R (R Z1630 u31 31) u64 64),Z2697,Z3926⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4030,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u123 Z3100 123)⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,Z1280,(R u98 Z2145 98),Z3578⟩,⟨(R u7 Z729 7),Z1444,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1689 65) 98),(R u126 (R u117 Z2788 117) 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,Z1768,(R u61 Z2919 61)⟩,⟨⟨(R u1 Z421 1),Z4054,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1185,Z2039,Z3325⟩,⟨⟨Z614,Z4155,Z614,Z614⟩,(R u82 Z1332 82),Z2226,Z3665⟩,⟨Z787,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨Z176,Z3990,Z176,Z176⟩,(R u82 Z997 82),(R u98 Z1826 98),Z2968⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,Z1214,Z2058,Z3445⟩,⟨(R u109 Z651 109),(R Z1388 u95 95),Z2255,Z3724⟩,⟨Z809,Z1540,Z2665,Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4014,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1057,(R u109 Z1893 109),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,Z1235,(R u109 Z2103 109),Z3538⟩,⟨Z700,Z1425,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3787⟩,⟨Z825,Z1646,(R u117 Z2736 117),Z3931⟩⟩,⟨⟨⟨Z353,Z4035,Z353,Z353⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z3111⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,Z1288,(R u98 Z2158 98),Z3613⟩,⟨(R (R Z771 u71 71) u95 95),Z1453,(R (R Z2487 u110 110) u128 128),Z3842⟩,⟨(R u82 Z902 82),(R u34 Z1723 34),Z2878,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1735 98),Z2897⟩,⟨⟨Z399,Z4041,Z399,Z399⟩,Z1129,Z2013,(R u126 Z3221 126)⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R u18 Z1305 18),(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u61 Z1466 61),(R u34 (R u18 Z2551 18) 34),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3977,(R u65 Z116 65),(R u65 Z116 65)⟩,Z960,Z1782,(R Z2936 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2044,Z3337⟩,⟨Z619,Z1349,Z2233,Z3684⟩,⟨Z792,Z1512,(R u123 Z2629 123),Z3899⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,(R u82 Z1008 82),(R u98 Z1837 98),(R u126 Z2998 126)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1222,Z2063,Z3465⟩,⟨(R u109 Z657 109),Z1400,Z2261,Z3760⟩,⟨Z814,Z1547,Z2681,Z3919⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4021,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u117 Z1069 117),(R u34 Z1916 34),Z3071⟩,⟨⟨Z543,Z4107,Z543,Z543⟩,Z1251,(R u34 Z2122 34),Z3553⟩,⟨Z714,Z1432,Z2344,Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1656 u95 95) u128 128),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u98 (R Z1745 u66 66) 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z404 u71 71),Z4046,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1177 u95 95) u119 119),Z2019,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z593,Z4145,Z593,Z593⟩,(R u82 Z1319 82),(R u123 Z2204 123),Z3633⟩,⟨Z780,Z1479,(R u98 (R u82 Z2577 82) 98),Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,Z965,Z1794,Z2946⟩,⟨⟨(R u65 Z447 65),Z4066,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,Z2051,Z3395⟩,⟨Z632,(R (R Z1366 u31 31) u59 59),Z2241,Z3699⟩,⟨Z796,Z1529,Z2636,Z3903⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,(R u98 Z1841 98),Z3015⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,Z1226,Z2080,Z3495⟩,⟨(R u109 Z663 109),Z1406,Z2267,Z3764⟩,⟨Z818,(R Z1627 u31 31),Z2693,Z3923⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1087 18),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z547,Z4112,Z547,Z547⟩,Z1268,(R u34 Z2134 34),Z3574⟩,⟨(R Z722 u110 110),Z1439,(R (R Z2458 u47 47) u64 64),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R u117 Z2782 117),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z937,Z1763,Z2912⟩,⟨⟨(R u1 Z415 1),Z4051,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2028,Z3318⟩,⟨⟨Z607,Z4149,Z607,Z607⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3642⟩,⟨Z784,(R (R Z1496 u95 95) u125 125),Z2594,Z3868⟩⟩,⟨⟨⟨Z173,Z3986,Z173,Z173⟩,(R u18 Z973 18),(R u34 Z1800 34),(R u123 Z2954 123)⟩,⟨⟨Z472,Z4071,Z472,Z472⟩,Z1211,Z2055,Z3434⟩,⟨Z647,Z1381,Z2252,Z3719⟩,⟨Z806,(R u126 Z1536 126),Z2652,Z3907⟩⟩,⟨⟨⟨Z249,Z4011,Z249,Z249⟩,(R Z1048 u53 53),(R u117 Z1881 117),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,Z1230,(R u109 Z2096 109),Z3517⟩,⟨Z677,Z1413,Z2273,Z3773⟩,⟨Z822,(R (R Z1631 u31 31) u64 64),Z2699,Z3927⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4031,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1107 82),Z1958,(R u123 Z3101 123)⟩,⟨⟨Z555,Z4118,Z555,Z555⟩,Z1282,(R u98 Z2151 98),Z3579⟩,⟨(R u7 Z735 7),Z1445,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3831⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1692 65) 98),(R u126 Z2793 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3972,(R u1 Z92 1),(R u1 Z92 1)⟩,Z949,Z1770,Z2922⟩,⟨⟨(R u1 Z423 1),Z4056,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1186,Z2040,Z3327⟩,⟨⟨Z615,Z4156,Z615,Z615⟩,(R u82 Z1334 82),Z2228,Z3668⟩,⟨Z788,Z1500,(R (R Z2620 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z177,Z3991,Z177,Z177⟩,(R u82 Z998 82),(R u98 Z1827 98),Z2969⟩,⟨⟨Z498,Z4076,Z498,Z498⟩,Z1215,Z2059,Z3452⟩,⟨Z652,Z1394,Z2256,Z3726⟩,⟨Z810,(R u126 Z1541 126),Z2670,Z3914⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4017,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1058 117),(R u117 Z1894 117),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,Z1236,(R u109 Z2109 109),Z3539⟩,⟨Z703,Z1426,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3789⟩,⟨Z826,Z1649,(R u117 Z2745 117),Z3932⟩⟩,⟨⟨⟨Z379,Z4036,Z379,Z379⟩,(R u82 Z1115 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3113⟩,⟨⟨Z561,Z4133,Z561,Z561⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3614⟩,⟨(R (R Z772 u71 71) u111 111),(R u61 Z1454 61),Z2488,Z3847⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1736 98),Z2898⟩,⟨⟨(R Z400 u71 71),Z4042,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u7 Z1135 7),Z2014,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,(R u18 Z1306 18),(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨Z777,(R u61 Z1467 61),(R u34 (R u18 Z2557 18) 34),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,Z1789,(R u123 Z2940 123)⟩,⟨⟨(R u65 Z441 65),Z4062,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,Z2045,Z3339⟩,⟨Z620,Z1355,Z2235,Z3686⟩,⟨Z793,Z1514,Z2630,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1009 82),(R u98 Z1838 98),(R u126 Z3003 126)⟩,⟨⟨Z513,Z4082,Z513,Z513⟩,Z1223,Z2064,Z3467⟩,⟨Z658,Z1401,Z2262,Z3761⟩,⟨Z815,Z1606,Z2690,Z3920⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4022,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1070,(R u34 Z1917 34),Z3086⟩,⟨⟨Z544,Z4108,Z544,Z544⟩,Z1259,(R u34 Z2125 34),Z3560⟩,⟨Z718,Z1433,(R (R Z2354 u45 45) u62 62),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1657 u95 95) u128 128),Z2753,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3964,(R u65 Z29 65),(R u65 Z29 65)⟩,Z926,Z1746,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R (R Z1178 u71 71) u119 119),Z2020,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z594,Z4146,Z594,Z594⟩,(R u82 Z1322 82),(R u123 Z2210 123),Z3635⟩,⟨Z781,Z1481,(R u98 (R u82 Z2583 82) 98),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,Z1795,Z2948⟩,⟨⟨(R u65 Z449 65),Z4067,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,Z2052,Z3403⟩,⟨(R Z643 u45 45),(R (R Z1367 u31 31) u59 59),Z2242,Z3704⟩,⟨Z797,(R u126 Z1530 126),(R u123 Z2640 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,Z1852,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,Z1227,(R Z2085 u45 45),Z3496⟩,⟨(R u109 Z664 109),Z1407,Z2268,Z3765⟩,⟨Z819,(R (R Z1628 u31 31) u64 64),Z2694,Z3924⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1089 18),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z548,Z4115,Z548,Z548⟩,Z1273,(R u34 Z2135 34),Z3575⟩,⟨(R Z723 u110 110),Z1440,(R (R Z2459 u47 47) u64 64),Z3828⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R u117 Z2783 117),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z938,Z1764,(R u61 Z2917 61)⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2031,Z3319⟩,⟨⟨Z612,Z4150,Z612,Z612⟩,(R u82 Z1329 82),Z2223,Z3649⟩,⟨Z785,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3869⟩⟩,⟨⟨⟨Z174,Z3987,Z174,Z174⟩,(R u18 Z983 18),(R u34 Z1810 34),(R Z2963 u125 125)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1212,Z2056,Z3437⟩,⟨(R u109 Z648 109),(R u123 Z1383 123),Z2253,Z3721⟩,⟨Z807,Z1538,Z2654,Z3909⟩⟩,⟨⟨⟨Z261,Z4012,Z261,Z261⟩,Z1051,(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1231,(R u109 Z2097 109),Z3524⟩,⟨Z692,Z1421,(R u109 Z2320 109),Z3774⟩,⟨Z823,Z1643,(R u117 Z2732 117),Z3928⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4032,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1109 82),(R (R Z1979 u47 47) u55 55),(R u123 Z3106 123)⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,Z1285,(R u98 Z2152 98),Z3591⟩,⟨(R (R Z747 u31 31) u47 47),Z1446,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1694 65) 98),(R u126 Z2794 126),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z1777,(R u61 Z2929 61)⟩,⟨⟨(R u1 Z426 1),Z4057,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1187,Z2041,Z3328⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,Z1337,Z2229,Z3670⟩,⟨Z789,Z1501,(R u123 Z2622 123),Z3895⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,(R u82 Z999 82),(R u98 Z1828 98),(R Z2990 u62 62)⟩,⟨⟨(R Z507 u66 66),Z4077,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1216,Z2060,Z3460⟩,⟨(R u109 Z653 109),Z1395,Z2257,Z3745⟩,⟨Z811,(R u126 Z1542 126),Z2671,Z3915⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4018,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1063,(R u117 (R u109 Z1898 109) 117),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z534,Z4103,Z534,Z534⟩,Z1239,Z2114,Z3540⟩,⟨Z705,Z1427,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3791⟩,⟨Z827,(R Z1653 u95 95),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z391,Z4037,Z391,Z391⟩,(R u82 Z1119 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3123 u128 128)⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,(R u18 Z1297 18),(R Z2166 u110 110),Z3615⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1456 61),(R Z2513 u53 53),Z3848⟩,⟨(R u82 Z906 82),(R u98 Z1730 98),(R (R Z2881 u55 55) u64 64),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
