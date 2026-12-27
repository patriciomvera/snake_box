import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2088326 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1679437) (lf 68727329415221) (lf 14362001475)) (node (lf 47832447049751) (lf 133604958691475) (lf 3522847) (lf 16107143280)) (node (lf 1384489) (lf 68725987057749) (lf 3178857) (lf 1384489)) (node (lf 4228341791) (lf 15638012073) (lf 10604216350) (lf 4228341791))) (node (node (lf 11208351879) (lf 61028331806791) (lf 8389615723) (lf 1597564)) (node (lf 50029859659795) (lf 48934106587159) (lf 3473723) (lf 50029859659795)) (node (lf 25841409253391) (lf 53332287299617) (lf 3424627) (lf 25841409253391)) (node (lf 1745101) (lf 129207784521898) (lf 15704342563) (lf 1745101))) (node (node (lf 43432789811215) (lf 62127843434573) (lf 1056887) (lf 131955757547606)) (node (lf 10551816850933027127310) (lf 14430036119) (lf 3457359) (lf 10551816850933027127310)) (node (lf 1974417) (lf 860261) (lf 86871082516496) (lf 1974417)) (node (lf 127007486173319) (lf 7449960495) (lf 126455514972206) (lf 127007486173319))) (node (node (lf 5570224147) (lf 123709085556881) (lf 3260675) (lf 15033401440)) (node (lf 1368103) (lf 1777865) (lf 3490139) (lf 1368103)) (node (lf 65424633159703) (lf 127558852821158) (lf 9664692240) (lf 65424633159703)) (node (lf 50033081294923) (lf 65428794531939) (lf 133053121708086) (lf 50033081294923)))) (node (node (node (lf 1204363) (lf 5167996941) (lf 7986896983) (lf 15033172035)) (node (lf 12282224791) (lf 5973385299) (lf 3309863) (lf 12282224791)) (node (lf 1384615) (lf 1843415) (lf 3391851) (lf 1384615)) (node (lf 581699) (lf 59930565173323) (lf 12215148598) (lf 581699))) (node (node (lf 13356032135) (lf 61028197556239) (lf 8255332443) (lf 15369617486)) (node (lf 50031738707987) (lf 65426781003799) (lf 3547567) (lf 50031738707987)) (node (lf 91277957943849737030778894) (lf 12987084341976047943712) (lf 3187075) (lf 91277957943849737030778894)) (node (lf 47834058006599) (lf 68726792478765) (lf 16241680498) (lf 47834058006599))) (node (node (lf 43432789794823) (lf 53331750412305) (lf 1007727) (lf 14630559834)) (node (lf 53328528793617) (lf 53332287348809) (lf 3342675) (lf 53328528793617)) (node (lf 32439284424723) (lf 1941733) (lf 9664151568) (lf 32439284424723)) (node (lf 8486466154191170060422) (lf 1974385) (lf 11677958190) (lf 8486466154191170060422))) (node (node (lf 12013707411) (lf 1728595) (lf 3449251) (lf 16241279077)) (node (lf 56628540203047) (lf 12765696388745191374922) (lf 3408225) (lf 56628540203047)) (node (lf 100617327796375) (lf 62129454243913) (lf 10603675678) (lf 100617327796375)) (node (lf 58829174300683) (lf 111830139851395719213236274) (lf 13825065018) (lf 58829174300683)))) (node (node (node (lf 1597587) (lf 14832771277) (lf 7986667575) (lf 15436636262)) (node (lf 100615985488007) (lf 16443416787) (lf 3457327) (lf 100615985488007)) (node (lf 1400875) (lf 1794255) (lf 3375473) (lf 1400875)) (node (lf 1630403) (lf 109412288176133265261412394) (lf 13825761358) (lf 1630403))) (node (node (lf 5033385995) (lf 12322920480632667160590) (lf 8255135803) (lf 133054732320846)) (node (lf 120956615032972) (lf 12618104419557713690646) (lf 3342661) (lf 120956615032972)) (node (lf 1433769) (lf 106993846205060452603936802) (lf 3416479) (lf 1433769)) (node (lf 56630151012359) (lf 130307833233612) (lf 11677491246) (lf 56630151012359))) (node (node (lf 113809185431691) (lf 62128917192721) (lf 14093889000144529899582) (lf 131956025983066)) (node (lf 811043) (lf 14564384969) (lf 3473751) (lf 811043)) (node (lf 100067571941522) (lf 108203214782563847118798918) (lf 119856431841296) (lf 100067571941522)) (node (lf 7047094345) (lf 13577380161132323242088) (lf 113261912113206) (lf 7047094345))) (node (node (lf 14161240211) (lf 63228026216531) (lf 3383707) (lf 128658296356966)) (node (lf 127005338443943) (lf 14698569931) (lf 3539297) (lf 127005338443943)) (node (lf 100617260679318) (lf 13282160193960214593576) (lf 117658348077086) (lf 100617260679318)) (node (lf 129206509478091) (lf 134706483585203) (lf 1876026) (lf 129206509478091)))) (node (node (node (lf 4764852231) (lf 1695823) (lf 1999064) (lf 16107724912)) (node (lf 14496743560) (lf 16443416725) (lf 3424567) (lf 14496743560)) (node (lf 129204361715851) (lf 1695903) (lf 3506545) (lf 129204361715851)) (node (lf 630857) (lf 129207851638955) (lf 15033172003) (lf 630857))) (node (node (lf 1171471) (lf 13893165199) (lf 14020102025499227619436) (lf 14362124374)) (node (lf 17044242358287) (lf 14564384967) (lf 3244363) (lf 17044242358287)) (node (lf 16174669969) (lf 8634112179769926238370) (lf 3441023) (lf 16174669969)) (node (lf 127007486189767) (lf 7584211023) (lf 119858445107246) (lf 127007486189767))) (node (node (lf 7600770206283894702214) (lf 114912858316945) (lf 3162371) (lf 126458870415456)) (node (lf 1859747) (lf 1777877) (lf 3359067) (lf 1859747)) (node (lf 30239992635415) (lf 128108608643271) (lf 126453501706256) (lf 30239992635415)) (node (lf 14564335817) (lf 16175177961) (lf 15369420854) (lf 14564335817))) (node (node (lf 30238650327059) (lf 102157552558725185994768402) (lf 3408159) (lf 131957099724906)) (node (lf 127005875298439) (lf 53332555817037) (lf 3408231) (lf 127005875298439)) (node (lf 11585104751532957843482) (lf 15638257865) (lf 126454441230366) (lf 11585104751532957843482)) (node (lf 129206509461643) (lf 134156727763122) (lf 16241279034) (lf 129206509461643))))) (node (node (node (node (lf 1138823) (lf 5436448843) (lf 16443662549) (lf 14362894422)) (node (lf 47832446984199) (lf 133605361377491) (lf 3178789) (lf 16241361010)) (node (lf 3825541159) (lf 68725987057741) (lf 3309929) (lf 3825541159)) (node (lf 4228309039) (lf 8855486620552901755048) (lf 11677319203) (lf 4228309039))) (node (node (lf 13355835527) (lf 44535523106831) (lf 8389615707) (lf 117661569302606)) (node (lf 32437673615371) (lf 65426915254343) (lf 3506491) (lf 32437673615371)) (node (lf 11142328850567594852390) (lf 12987084341976316444752) (lf 3539315) (lf 11142328850567594852390)) (node (lf 1876173) (lf 1941613) (lf 15704809578) (lf 1876173))) (node (node (lf 43433863553039) (lf 53331750412361) (lf 1056879) (lf 133055269191766)) (node (lf 10551816850933027094542) (lf 972895731106496662) (lf 3490127) (lf 10551816850933027094542)) (node (lf 131953073651856) (lf 958565) (lf 10939924496) (lf 131953073651856)) (node (lf 127008023044231) (lf 7449927759) (lf 128654538260526) (lf 127008023044231))) (node (node (lf 3422773267) (lf 132505178579089) (lf 3293443) (lf 15436914790)) (node (lf 30239724216359) (lf 1794139) (lf 3539291) (lf 30239724216359)) (node (lf 93696104730989123407855654) (lf 127558852591782) (lf 10940039198) (lf 93696104730989123407855654)) (node (lf 58829979623499) (lf 64329148555347) (lf 12214829110) (lf 58829979623499)))) (node (node (node (lf 1335435) (lf 6241787981) (lf 7986896951) (lf 15033983072)) (node (lf 12282159239) (lf 7852433491) (lf 3359023) (lf 12282159239)) (node (lf 15637749927) (lf 1843407) (lf 3457387) (lf 15637749927)) (node (lf 614467) (lf 67627146371115) (lf 1335354) (lf 614467))) (node (node (lf 1812062219) (lf 12322920481182758551622) (lf 8255332411) (lf 126457662455886)) (node (lf 50031738707979) (lf 65426780905495) (lf 3178821) (lf 50031738707979)) (node (lf 11745452199) (lf 123709823844560) (lf 3219847) (lf 11745452199)) (node (lf 56630151028807) (lf 68727060930637) (lf 1335420) (lf 56630151028807))) (node (node (lf 43433863536647) (lf 62127843434513) (lf 974959) (lf 15369715802)) (node (lf 319523) (lf 1549287205854937160) (lf 3359063) (lf 319523)) (node (lf 63225878470707) (lf 2007269) (lf 13087408144) (lf 63225878470707)) (node (lf 1646665) (lf 62129856946257) (lf 12214288438) (lf 1646665))) (node (node (lf 14161191059) (lf 50033618231379) (lf 3482023) (lf 16242221170)) (node (lf 56628003266567) (lf 12765696388745191374874) (lf 3473761) (lf 56628003266567)) (node (lf 12282380454) (lf 62129454243881) (lf 10603749406) (lf 12282380454)) (node (lf 58829979607051) (lf 111830139851395168316571698) (lf 14362001466) (lf 58829979607051)))) (node (node (node (lf 873787397950750854) (lf 15906513101) (lf 16443580633) (lf 15704342595)) (node (lf 118209782145159) (lf 14832836821) (lf 3506479) (lf 118209782145159)) (node (lf 32438747504683) (lf 1794207) (lf 3408241) (lf 32438747504683)) (node (lf 1663171) (lf 109412288176132714901618730) (lf 14362001443) (lf 1663171))) (node (node (lf 11476787339) (lf 14027448519) (lf 70926889558125) (lf 13825441870)) (node (lf 1302559) (lf 12618104419007622332438) (lf 3211591) (lf 1302559)) (node (lf 16174669993) (lf 106994141352965631956762658) (lf 3359103) (lf 16174669993)) (node (lf 56630687883271) (lf 131957302001868) (lf 13087653934) (lf 56630687883271))) (node (node (lf 113809185431687) (lf 101553901283135817486237712) (lf 8658067569) (lf 133055537627226)) (node (lf 1368227) (lf 1777879) (lf 3490135) (lf 1368227)) (node (lf 133052920774802) (lf 108203214782563847118798886) (lf 123154966773776) (lf 133052920774802)) (node (lf 7047159881) (lf 13577380161132323242064) (lf 117659958689846) (lf 7047159881))) (node (node (lf 14161436819) (lf 50033618214931) (lf 3244303) (lf 131956831289446)) (node (lf 100616656707719) (lf 990912328639266970) (lf 3309923) (lf 100616656707719)) (node (lf 32439015923739) (lf 16175145191) (lf 119857371365406) (lf 32439015923739)) (node (lf 129207314784459) (lf 133605898215603) (lf 15435874362) (lf 129207314784459)))) (node (node (node (lf 2617434119) (lf 44535523139655) (lf 1900760) (lf 16241279043)) (node (lf 14496727176) (lf 1761367) (lf 3522871) (lf 14496727176)) (node (lf 95668988559498) (lf 1008926177661403294) (lf 3539313) (lf 95668988559498)) (node (lf 11953940565911115726914) (lf 129758144512202) (lf 15033720928) (lf 11953940565911115726914))) (node (node (lf 17043571204107) (lf 936862535504150670) (lf 14020102025499227619420) (lf 15369683030)) (node (lf 34636696870935) (lf 14564384919) (lf 3342667) (lf 34636696870935)) (node (lf 1384593) (lf 8929260084949279064226) (lf 3473791) (lf 1384593)) (node (lf 127008023060679) (lf 7584210991) (lf 123156980039726) (lf 127008023060679))) (node (node (lf 7600842263877932630150) (lf 123709085573321) (lf 3187075) (lf 128657893703776)) (node (lf 10773348927599370633250) (lf 15101272265) (lf 3391835) (lf 10773348927599370633250)) (node (lf 65424633258023) (lf 128108608413863) (lf 128652524994576) (lf 65424633258023)) (node (lf 15638077641) (lf 16175145169) (lf 126456051843126) (lf 15638077641))) (node (node (lf 47830836371475) (lf 102158438002440724053245970) (lf 3440927) (lf 133056611369066)) (node (lf 6715398561535624495238) (lf 68725987057755) (lf 3424615) (lf 6715398561535624495238)) (node (lf 94905178124557991190806554) (lf 15638257833) (lf 128653464518686) (lf 94905178124557991190806554)) (node (lf 129207314768011) (lf 133605831098546) (lf 1015866) (lf 129207314768011))))) (node (node (node (node (lf 1204359) (lf 6241755211) (lf 134706416615636) (lf 14630469699)) (node (lf 10671546515) (lf 133605092909203) (lf 3309861) (lf 10671546515)) (node (lf 7046766631) (lf 15101305037) (lf 3342697) (lf 7046766631)) (node (lf 4228309023) (lf 1925227) (lf 11678277678) (lf 4228309023))) (node (node (lf 11208417415) (lf 61028331806735) (lf 8389615675) (lf 119860592590926)) (node (lf 50029859659787) (lf 65426915254295) (lf 3522875) (lf 50029859659787)) (node (lf 11142328850567594852366) (lf 12987084341976316444704) (lf 3252619) (lf 11142328850567594852366)) (node (lf 1026937276964864194) (lf 68727060930667) (lf 16107462768) (lf 1026937276964864194))) (node (node (lf 43432789794827) (lf 62127843434569) (lf 1056831) (lf 14362312790)) (node (lf 10551816850382935736334) (lf 1777753) (lf 3211601) (lf 10551816850382935736334)) (node (lf 1466419) (lf 1876195) (lf 95667175669776) (lf 1466419)) (node (lf 7896134315035445444742) (lf 7449927727) (lf 131953073193006) (lf 7896134315035445444742))) (node (node (lf 5570256915) (lf 132506252353737) (lf 3326211) (lf 15705350250)) (node (lf 56628540153895) (lf 51133398212635) (lf 3318163) (lf 56628540153895)) (node (lf 93696104730989123407855638) (lf 127008761233574) (lf 95668115193886) (lf 93696104730989123407855638)) (node (lf 58829979639883) (lf 111830139851395719213367378) (lf 548922) (lf 58829979639883)))) (node (node (node (lf 1597579) (lf 14027432139) (lf 7986798679) (lf 1876163)) (node (lf 14429905047) (lf 6241853525) (lf 3408175) (lf 14429905047)) (node (lf 1384585) (lf 1843359) (lf 3539307) (lf 1384585)) (node (lf 680003) (lf 109412288176133265261609034) (lf 1597603) (lf 680003))) (node (node (lf 5033287691) (lf 12322920481182758551566) (lf 8255266907) (lf 128656685744206)) (node (lf 10671579283) (lf 12618104419557713788998) (lf 3195205) (lf 10671579283)) (node (lf 11745419407) (lf 1859683) (lf 3375485) (lf 11745419407)) (node (lf 56630687948871) (lf 132507057873101) (lf 100067235512366) (lf 56630687948871))) (node (node (lf 43433863667727) (lf 62128917192781) (lf 974911) (lf 126458467762266)) (node (lf 352291) (lf 14564384981) (lf 3408215) (lf 352291)) (node (lf 92484965266054652776169490) (lf 1892455) (lf 113259361976336) (lf 92484965266054652776169490)) (node (lf 5973286983) (lf 62129722695761) (lf 12214362166) (lf 5973286983))) (node (node (lf 12013723795) (lf 63227757764691) (lf 3514795) (lf 1015909)) (node (lf 88858040197222780681601030) (lf 12765696388745191309338) (lf 3490145) (lf 88858040197222780681601030)) (node (lf 12282380438) (lf 57731273269289) (lf 13087522846) (lf 12282380438)) (node (lf 99740291179273090748661770) (lf 134706483716307) (lf 14630469690) (lf 99740291179273090748661770)))) (node (node (node (lf 1543626759) (lf 15906611405) (lf 16376463576) (lf 15705071722)) (node (lf 10067542152) (lf 16443449557) (lf 3522863) (lf 10067542152)) (node (lf 32438747488267) (lf 1761487) (lf 3457393) (lf 32438747488267)) (node (lf 1728707) (lf 130307900334283) (lf 14362632278) (lf 1728707))) (node (node (lf 11476885643) (lf 13893198023) (lf 68727329366109) (lf 119861129461846)) (node (lf 18144022454287) (lf 14564384979) (lf 3342663) (lf 18144022454287)) (node (lf 1433745) (lf 106994141370980030466244642) (lf 3383707) (lf 1433745)) (node (lf 98530627489893313900199942) (lf 7584211051) (lf 113261375242286) (lf 98530627489893313900199942))) (node (node (lf 113811198697611) (lf 123709085573325) (lf 8658067553) (lf 14630748250)) (node (lf 1400995) (lf 15101272277) (lf 3539287) (lf 1400995)) (node (lf 7852204085) (lf 108203214782563847118569510) (lf 9664503824) (lf 7852204085)) (node (lf 14564270279) (lf 13577380161132323209296) (lf 119858981978166) (lf 14564270279))) (node (node (lf 1745045) (lf 63227757748243) (lf 3522833) (lf 133056342933606)) (node (lf 127005875314855) (lf 1810525) (lf 3342691) (lf 127005875314855)) (node (lf 11585104751532957909034) (lf 132506789404873) (lf 123155906297886) (lf 11585104751532957909034)) (node (lf 129206375243915) (lf 134156727894226) (lf 15704342586) (lf 129206375243915)))) (node (node (node (lf 4764917767) (lf 61028331806795) (lf 16376463576) (lf 16241942642)) (node (lf 1269787) (lf 48934106587207) (lf 3359035) (lf 1269787)) (node (lf 128654337392778) (lf 1843297) (lf 3359091) (lf 128654337392778)) (node (lf 1679561) (lf 129758144512170) (lf 15435874339) (lf 1679561))) (node (node (lf 17043571204103) (lf 1712209) (lf 14020102025499227553884) (lf 126458199326806)) (node (lf 10551681742394114621454) (lf 14430134471) (lf 3359055) (lf 10551681742394114621454)) (node (lf 1974441) (lf 8929278099347788546210) (lf 3506559) (lf 1974441)) (node (lf 127007083520135) (lf 7449960551) (lf 11677769774) (lf 127007083520135))) (node (node (lf 10035389081661512712200) (lf 132505178595529) (lf 3195139) (lf 131956428636256)) (node (lf 1876137) (lf 15101272265) (lf 3440987) (lf 1876137)) (node (lf 65424633258007) (lf 127008828350631) (lf 131951059927056) (lf 65424633258007)) (node (lf 15638143177) (lf 132506990739664) (lf 128655075131446) (lf 15638143177))) (node (node (lf 30238650327047) (lf 102158438020455122562727954) (lf 3473695) (lf 15704490090)) (node (lf 8486285992611741450374) (lf 68725718605909) (lf 3457383) (lf 8486285992611741450374)) (node (lf 4228341815) (lf 16175145161) (lf 131951999451166) (lf 4228341815)) (node (lf 8043708269824413548682) (lf 2007157) (lf 13825065027) (lf 8043708269824413548682))))) (node (node (node (node (lf 1335431) (lf 7315497035) (lf 7986896999) (lf 14631329882)) (node (lf 12282159251) (lf 8043744303020015894674) (lf 3326245) (lf 12282159251)) (node (lf 7046766601) (lf 1843419) (lf 3359083) (lf 7046766601)) (node (lf 4228243487) (lf 61030211084363) (lf 12214255651) (lf 4228243487))) (node (node (lf 13355901063) (lf 61028197556295) (lf 8255332459) (lf 123159127523406)) (node (lf 50031738740763) (lf 65426781003847) (lf 3350935) (lf 50031738740763)) (node (lf 11142328850567594819598) (lf 12987084341976316379168) (lf 3449251) (lf 11142328850567594819598)) (node (lf 1630279) (lf 68726792478797) (lf 16241279011) (lf 1630279))) (node (node (lf 25840603750407) (lf 62128917192783) (lf 1007735) (lf 123159932829786)) (node (lf 87421510402190) (lf 53332287348821) (lf 3162451) (lf 87421510402190)) (node (lf 32439284441139) (lf 1908965) (lf 100065222246416) (lf 32439284441139)) (node (lf 8486430125394151096454) (lf 7449731119) (lf 133052584837166) (lf 8486430125394151096454))) (node (node (lf 5570453523) (lf 8265082710607389065360) (lf 3350935) (lf 16108003440)) (node (lf 30239724199943) (lf 50033349713947) (lf 3375457) (lf 30239724199943)) (node (lf 93696104730988573316399126) (lf 1908841) (lf 100066161770526) (lf 93696104730988573316399126)) (node (lf 50033081278475) (lf 111830139851395719213367346) (lf 1597498) (lf 50033081278475)))) (node (node (node (lf 1335443) (lf 15906480331) (lf 7986798647) (lf 15435874371)) (node (lf 118209782145171) (lf 14564368595) (lf 3440943) (lf 118209782145171)) (node (lf 1908905) (lf 1794263) (lf 3285391) (lf 1908905)) (node (lf 811075) (lf 109412288176133265261609002) (lf 13825064995) (lf 811075))) (node (node (lf 2885902347) (lf 12322920481182758518798) (lf 8255266875) (lf 131955220676686)) (node (lf 1269909) (lf 12618104419557713788950) (lf 3293509) (lf 1269909)) (node (lf 96218677297294) (lf 63229100089443) (lf 3391869) (lf 96218677297294)) (node (lf 47834057990151) (lf 131957302051044) (lf 11677417518) (lf 47834057990151))) (node (node (lf 81605370723237347941498886) (lf 62128917192777) (lf 909375) (lf 128657491050586)) (node (lf 417827) (lf 14564384969) (lf 3424599) (lf 417827)) (node (lf 133602945163411) (lf 61029808365639) (lf 117657408552976) (lf 133602945163411)) (node (lf 5973352521) (lf 111225898279995991999184976) (lf 13087719478) (lf 5973352521))) (node (node (lf 14161207443) (lf 63228026200147) (lf 3547567) (lf 1876092)) (node (lf 88859811084653856798556166) (lf 12765696388194831515674) (lf 3514795) (lf 88859811084653856798556166)) (node (lf 12282282134) (lf 13282128667113555558440) (lf 113260301500446) (lf 12282282134)) (node (lf 99740291233316286277107722) (lf 134706483716275) (lf 15033172026) (lf 99740291233316286277107722)))) (node (node (node (lf 2617368583) (lf 15906480269) (lf 1999080) (lf 16107044931)) (node (lf 14496743572) (lf 16443482325) (lf 3277107) (lf 14496743572)) (node (lf 58827831894059) (lf 1761439) (lf 3482023) (lf 58827831894059)) (node (lf 1859779) (lf 130307900334251) (lf 14631067738) (lf 1859779))) (node (node (lf 13624500363) (lf 13893197967) (lf 114852675792889672658419804) (lf 123159664394326)) (node (lf 34636831121435) (lf 119311441748167) (lf 3162443) (lf 34636831121435)) (node (lf 1974447) (lf 133606435250403) (lf 3408255) (lf 1974447)) (node (lf 98531217785703672605851654) (lf 7584211047) (lf 117659421818926) (lf 98531217785703672605851654))) (node (node (lf 113811198697607) (lf 132505178595533) (lf 8657969249) (lf 15369764960)) (node (lf 1466531) (lf 15101272277) (lf 3178841) (lf 1466531)) (node (lf 1499191) (lf 108203214782563297027211302) (lf 15369109520) (lf 1499191)) (node (lf 15638012103) (lf 13577380161132188991568) (lf 123157516910646) (lf 15638012103))) (node (node (lf 1237015) (lf 63228026183699) (lf 3359007) (lf 15436054630)) (node (lf 100617059360903) (lf 53332555817045) (lf 3359079) (lf 100617059360903)) (node (lf 11585104751532957909018) (lf 132506789404841) (lf 15369224222) (lf 11585104751532957909018)) (node (lf 129207314800843) (lf 134156727894194) (lf 16107044922) (lf 129207314800843)))) (node (node (node (lf 13355786375) (lf 44535523139599) (lf 8389615731) (lf 1015875)) (node (lf 32437673615379) (lf 65426915254355) (lf 3391803) (lf 32437673615379)) (node (lf 1433647) (lf 53332555735073) (lf 3391859) (lf 1433647)) (node (lf 1876169) (lf 129758144315562) (lf 15436374118) (lf 1876169))) (node (node (lf 25840603766799) (lf 53331750412365) (lf 1056891) (lf 128657222615126)) (node (lf 10551816850933027127318) (lf 14430134423) (lf 3408207) (lf 10551816850933027127318)) (node (lf 16174620817) (lf 827491) (lf 3539327) (lf 16174620817)) (node (lf 127008023109831) (lf 7449960527) (lf 15369355310) (lf 127008023109831))) (node (node (lf 1812127763) (lf 132506252353741) (lf 3227907) (lf 133055940280416)) (node (lf 15302197410) (lf 1843417) (lf 3473755) (lf 15302197410)) (node (lf 34638307581975) (lf 127558852821190) (lf 133050571571216) (lf 34638307581975)) (node (lf 1663051) (lf 1990771) (lf 131953610063926) (lf 1663051))) (node (node (lf 47830836371463) (lf 133605361361107) (lf 3490079) (lf 133057014022256)) (node (lf 8486322021408760414342) (lf 68725718605901) (lf 3506535) (lf 8486322021408760414342)) (node (lf 4228341807) (lf 16175145129) (lf 133051511095326) (lf 4228341807)) (node (lf 8634058123378647646346) (lf 68727329415253) (lf 13826023502) (lf 8634058123378647646346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1612383b90455 0x1a1e1db83b90c55 0x17020ecc1d90349 0x1712344c6730776) (w 0x1a2634483b7078a 0x123a23bc53508ed 0x29c2f7468b8a4e 0x1a3e19b835e8d1b)) (q (w 0x122a168c2d10349 0x11dc273448b8a6a 0x1142349c0c30d23 0x139a238c4710a66) (w 0x14d429946958a6a 0x1a66228869789ce 0x14d424e469b8652 0x1a7e23584fc8d3b))) (q (q (w 0x8340ec46a186ae 0x1a8e29a851083b3 0x11bc24046a58a66 0x1aa607481228d4f) (w 0x1142355c48b0a21 0x11bc29f46ad8a7a 0x11f2357c48108a2 0x17b2358c4910a2e)) (q (w 0x302359c42d085e 0x45c09246b5814e 0x1ae62b285690d6f 0x106a27bc6a309ed) (w 0x13bc27646bb85a6 0x1afe28b84c08d7b 0x114411786c18a76 0xd2c16f841c8d87)))) (q (q (q (w 0x13bc261441d868e 0x1262362c4930987 0x1a44193446988d2 0x5f42b440bd817a) (w 0x1b2629a84d88d8f 0x108c2fd46cb89ce 0x14c424f46cd8bda 0x4a367c479093f)) (q (w 0x4a2cbc6070b2e 0x4a2cdc59b0c16 0x11422c5c5e70b16 0xb3416845e78a72) (w 0xb462358490859b 0x5da12ac2550349 0x149c2674607828a 0x1b4e29a84ca8da3))) (q (q (w 0x1b562b384110ae1 0x16262e785890025 0x114424885170a75 0x11bc24a4491824e) (w 0x1b5e36984e6892b 0x11fa36cc5310a5d 0xb4c20c447f88da 0x1b7608580de8db7)) (q (w 0x11b623684ed064d 0x37a36fc41f0875 0x66a2cac63b0b2a 0x16ac06f46e18956) (w 0xee42b745ab8cde 0x119c243466f8afa 0x4c406f446781b6 0x106c1a586dc890f))))) (q (q (q (q (w 0xe7236ec0d30832 0x14d425e46e3866e 0x1b9e29884da8dcb 0x1ba617584cd899a) (w 0x1bae11786bf08f9 0x1bb632083730c79 0x1bbe2e083730b89 0x37a24cc68b0931)) (q (w 0x5aa345c41b021e 0x1a2c378c0d301ae 0x30a20ec2df083a 0x10c432746eb8dd6) (w 0x16ba359c6b30bea 0x15a2379c5650302 0x1bcc37ac18702fe 0x121e37884868de7))) (q (q (w 0x1bc62c084250ad1 0x1bde2c285b30025 0x16462ff85910025 0x17fe2bf832f0af5) (w 0x1be61a2834b07e9 0x61c09386b10185 0x3f606980fc8d63 0x30a29ec4ef0a79)) (q (w 0xd2c20b46fb8d5e 0x11ac28a46fd868e 0x19e41e085c488d7 0xeec1da85c28a2b) (w 0x14d428345158a2a 0x148629385208a0f 0xec228ec5350a39 0x126409443b18692)))) (q (q (q (w 0x1bfe29484588933 0x120e06d80010906 0x13e2380c5310a3d 0xfac1ab851f0a62) (w 0x116c22c800089f3 0x1c0e36c851288b7 0x1232382c3fd0871 0x11bc25247078a62)) (q (w 0x1296196839a88df 0xcea384c0e906ad 0x12f219dc0d9068a 0x1c1c28f46a38d46) (w 0x142e28b850a8a3f 0xe42383c14b02ed 0x14c42844391822e 0x1c2e23781748a13))) (q (q (w 0xf72355c6ab0249 0x14a4263470d8746 0x12da387c4ab098f 0xe9421e47118a52) (w 0x1c561d283d28e27 0x69238bc52709f5 0xff420a471983aa 0xd9c20d471b86ce)) (q (w 0x1c7e087841a8e3b 0x12aa12ac25b04a9 0x96e0cd80010dfe 0x1bfe0a381490905) (w 0x952132c2650349 0xd9c20b425585ae 0xce61a283388e43 0x1462391c2510651)))))) (q (q (q (q (q (w 0x24c009451989de 0x1a44192408f811e 0x1c9629884788127 0x14da34cc6990649) (w 0x1c9e22882e90dce 0x96a394c45505f6 0x174a395c1e103ce 0xc4c18b85d504e2)) (q (w 0xed41d2838c8e5b 0x1b5c194472f8842 0x60405f47318562 0x1c9426d4733814e) (w 0xf41da82528e4b 0x12dc262800103da 0x12b4294852b08b2 0x80c016819b0956))) (q (q (w 0x9ac12d4253844a 0xac4156807b08b3 0x11661398458895b 0xd5c1a8836b01d9) (w 0x114405d82ea81db 0x13f428b853b09be 0xa34272848901da 0x12b4000872b08c6)) (q (w 0x10341dc807f08b2 0x1ec0f081e7035a 0x5c1b484590566 0x13041ab8351045e) (w 0x149c28b84cf09f6 0x10341dc85390a76 0x2ee0f081e7035a 0x3b616e82d70349)))) (q (q (q (w 0xca2132c25f04c9 0x10412480c10d22 0x108c17d82ec85af 0xdae084812e85bb) (w 0x12b617586cb0649 0x7b423284a70975 0x146427644c58002 0x171c14185b88a33)) (q (w 0x1062365c41f0846 0x69420183f5051e 0x13cc19a83508e6b 0x1ce620183f48e6f) (w 0x14f6228853d09a5 0x14dc228473b8562 0x3ce079816e8e7b 0x14da39fc2fb0d31))) (q (q (w 0x10dc228852f0a62 0x12c6258819a8e83 0x132c1ab815f0561 0x139c277853509fe) (w 0x14b421c474389da 0x1cfe211873e8e8b 0x1d1e20182d90831 0xc8a3a4c2d50831)) (q (w 0xd4234ac5330d2a 0x134a27bc3cf09ee 0x61439d44d389de 0x2408d474b8102) (w 0x11bc29f474d82a2 0x1d46228817b0e9f 0x10e23a9c691017d 0x12a424d47558846))))) (q (q (q (q (w 0x11440b2853f0937 0x1d2620187488eaf 0x1d66158851709a1 0x14661e785190645) (w 0x106a3adc49b02cd 0xc8c1b3875d858a 0x1d7e2da8247079e 0x1a4619386910181)) (q (w 0x1c8616287210a31 0x10621c1c10f0705 0x72411d47218e42 0x144c3af81c9862a) (w 0xcc297853109d2 0xff408d84370006 0x114c2d983f50742 0x10f2019c5850b92))) (q (q (w 0x114429985350a5a 0x16dc379840d0ec3 0x108c22983150632 0x91c390476385f6) (w 0xcc1f787630b6a 0x114c109820f0746 0xeb434485c10b8a 0x6942e482fb0846)) (q (w 0xce2df85b30e8e 0x16dc20686f308a1 0x144c3af83150632 0x14bc298853709d2) (w 0xcc1fc83fd086e 0x171422983a305f6 0x108c1d686890b82 0x16cc3a381a50b92)))) (q (q (q (w 0x9407e40338b7e 0xcaa012c16b02da 0x3f6211874b058a 0x16bc37980a70ea1) (w 0x159421183a10222 0xb7c20c4513828a 0x114c28983ef0e43 0x170420686890b8a)) (q (w 0xb143ac84fc8a27 0x38436e807706ae 0x13f6206816b02da 0xfec19680fd0b5a) (w 0x16dc20681ad0a26 0xc3418485b50aca 0x83c01985bb0616 0x17142298213042a))) (q (q (w 0xeb434485c10b92 0x16fc2d98747034a 0xe8401a811a8067 0x144e21285ae806b) (w 0x1c5c1a847598e96 0x109422883670a72 0xfbc2d786f3082e 0x103434485c508a6)) (q (w 0x1d7e19685c10b6e 0x106c27bc36709ed 0x13f42d68759058a 0x91c01a832d0ebe) (w 0x16d42b2840d035a 0xc4418985b70b76 0x16e4179830f060e 0x83c1d185850066))))))) (q (q (q (q (q (q (w 0x17242e28453042a 0x6941d686890b82 0xce2df85b30e8e 0xdec1b080f50e99) (w 0xcdc1fd83a101be 0x1d1c0d2820f0066 0xce2d985bf0b0a 0xa3c01ac2910831)) (q (w 0x1d361d684fd834a 0x132c29a851107a5 0x13da3acc247055a 0x1394279841b066a) (w 0xb24163819b095e 0x91c0d68759058a 0x3b401a44f78b6a 0x1a942284035834a))) (q (q (w 0x10641f8816c8d4b 0x16dc2d682bf056a 0x1704019840d081e 0xc9c05b82ea87e3) (w 0x14dc27484d908a2 0x14bc29685310a6a 0x14be1fe8418816f 0x1b2c05b8759886e)) (q (w 0x16e412385c905f6 0xc3c15a85650b6a 0x9a41d18317062a 0x115c1f886890066) (w 0xb1429740b78b8a 0x1c403580b08d97 0xcc2d98311050e 0x85c10a81a1016e)))) (q (q (q (w 0x160c2d8820109ee 0xe8c1c283df0b7a 0x1a242e0803304d2 0x16dc2e2845707e2) (w 0x16cc2df84fd016e 0x1b2c15640718066 0x149c29684cf0eaa 0x114429985390a6a)) (q (w 0xe8c2e484230de6 0xfc4344803304d2 0x6b418385b9061a 0xc242db830b0b6a) (w 0x1c62e080710b76 0x1c4058c4530b91 0x16fc2d9874d0b8a 0x5042a240338066))) (q (q (w 0x106a05bc0c900e3 0x3d41b0421786f6 0x4241b043f186f6 0x37c27ec37b09ef) (w 0x16142df8033066e 0xf3c38184368067 0xd8401481c48e9b 0x1d8e1b3875586be)) (q (w 0x16ba3b2c3730829 0x77c1cf4767814e 0x29c0bd47698222 0x5ec0a2816c8ed7) (w 0xc5c2b285af014e 0x111c226830f0b72 0x4442e0840f0b5a 0x71c014816e82f7))))) (q (q (q (q (w 0x139c19182c50586 0x16cc0bd849d0a6a 0x170420785ad062a 0x16e418485bb05f6) (w 0x1b740b5417b861e 0x5ec15d841907de 0x91c019839b073e 0xc242dd83150b6a)) (q (w 0x170420785ad0b8a 0xb140d382c2838f 0x139c25f83230d0a 0x136426d85350a62) (w 0x23c2d780a705da 0xbec0e381df03ea 0xc5c2b285b30b0a 0x16d4123830f0b72))) (q (q (w 0x171418485bb062a 0x170420785ad088e 0xb14345408f8b92 0x14d42738323038f) (w 0xbec21184510a66 0x172415dc5bf0b0a 0x136618b86f2893b 0x16e4123808f093a)) (q (w 0xc5418785bb0b6a 0x16fc2d981a50612 0x106a047c6890b8a 0xff439043838706) (w 0x1a2e2728736893b 0x422c846306d2 0xac40f38273002a 0x132c342822f055a)))) (q (q (q (w 0x13bc29a84ff097a 0x103419184ed09ce 0x1d621b4c247035a 0x1d2c1a882c5079a) (w 0x13ec29985350a5a 0x61422885390a4e 0x116415744bd881a 0x30c0628321014a)) (q (w 0x69c0d9823b0072 0x149c24084cf097a 0x14e411e824f0952 0x61422882bb0a7e) (w 0x16f42c185b10102 0x170420686890b8a 0x105a127c2fb0846 0x120621b832187fa))) (q (q (w 0x5c236ec367079a 0x144009814f010e 0x69c070823b00a6 0x13ec36e835106a6) (w 0x14d429385450a5a 0x14cc29c823d04a2 0x17142c284510576 0x108c2e0840d0d12)) (q (w 0x16ec12785ad05f6 0x16cc0d282010b6e 0xe6c19686f30b7e 0xc6418581f10aca) (w 0x2c42df85b3034a 0xe0a028c0330b8a 0x16ec17d8369058a 0x16fc2de85830b62)))))) (q (q (q (q (q (w 0x16dc34485c50b82 0xcb41a840538b6a 0x77c395839b03a6 0x5c6117822b0092) (w 0xcd425e82f501f9 0x66c25784e509e6 0x9ac0b8823d048a 0x13ec26082b304e6)) (q (w 0x14ec2938517099e 0x6143a584510a72 0x108c20683850102 0x29c17640fd835a) (w 0x77c0e9c5af02e3 0x2ec115424f8736 0x93c1968351079a 0x16f42c185b1086e))) (q (q (w 0x14b40d68423081a 0x14c426d85330a6a 0x14e429384fb0a6e 0x93e29d85170982) (w 0x2ea1b4c23d0655 0xda411581df094a 0x10641fe824f05ea 0x14ec28b84c105be)) (q (w 0x159407e86f308a2 0x16d40d68053061a 0x160c2d8842300a2 0x8041c283df0b7a) (w 0x1a242df85b3034a 0x2c404785b7081a 0x1462e080330b8a 0x8bc25b802d03dd)))) (q (q (q (w 0x12ac26085290d0a 0xb1c29d819b0a2e 0x91c3a584510592 0x1b5c1914053830a) (w 0x144c02940bb8562 0x1a241c285bd0b62 0x6b42e2840d0162 0x3840b540538b82)) (q (w 0x149c27d83570ebe 0x16bc21284510a72 0x6b402985ad0de6 0xe6c2da8565065a) (w 0x7cc18883130b76 0x80402885b9060e 0x1a242df85b3034a 0x2c404785b7081a))) (q (q (w 0x17242e080330b8a 0x14e257819a80a3 0x16b2047c42308a1 0x4141b840fd82de) (w 0x1142127c35106ae 0xdfc06f43838d2a 0x14412b84ab87ba 0x16fc01985b3034a)) (q (w 0x161425544b78b0a 0x1d9c05e44bd8b7e 0x5ec064804100ee 0x834131839f0a8a) (w 0xbec22a84bd047a 0x16cc0d280510b92 0x12dc2da85bf0066 0x12f205ec3170aca))))) (q (q (q (q (w 0x136405e82bb047a 0xcc02885c908aa 0x170425b85b50786 0xd9c34584ae817b) (w 0x90c13583dd0336 0x13ec19182ad047a 0x14d429384e7099e 0x10341e185330a72)) (q (w 0x57c07e417b835a 0xd5415880e100ee 0x13bc29a84ff0996 0xd9c20684ed09ce) (w 0xc8c124807081fb 0x6b41e183dd01fa 0x3f6070816e80e3 0x1d0c27f85ad06ae))) (q (q (w 0x1dc276832d09de 0x83405d83230736 0x5ec2288071047a 0xf7c2de85830b62) (w 0x11542118201070a 0x6942e485bb05f6 0xf0c2df80330b66 0x71c2db81ad081a)) (q (w 0x16ec25b85b5017a 0x16142df80510b82 0x1c412f84aa80e3 0x16cc0d280330b0a) (w 0x302038c0510b7e 0x130428b847d0de6 0x2740648041045e 0x84413182f30a8a)))) (q (q (q (w 0x6b41e184bd047a 0x16dc2dd85b50aca 0xc3c18383110626 0x1c3c0cd40bb83e6) (w 0x1c405d85b8817b 0x16cc2df81a500a2 0x1382028c5c10066 0x1d1c028407189de)) (q (w 0x2ee3a7845080a3 0xe741cd803703f9 0x2ee05d817682bf 0xbec0478697064d) (w 0x5ee0d6822a811f 0x46a0cdc1ad0d09 0xe6c2c286e3006e 0x1460288033066e))) (q (q (w 0x11420e3c37307b9 0x10406042118d82 0x16cc2df803484c7 0x65c19d403580a2) (w 0xce606c83388677 0x3ea0a9c0d702a5 0x65414340fb81a6 0x10161a58404850f)) (q (w 0x71219ec0d90679 0x35408d41c58322 0x47606a811c8237 0x3fa0fec19303f9) (w 0x35c0a840ff81a6 0x7fe0c981fe82a3 0xeca0ecc19303b1 0xd241d743b38692)))))))) (q (q (q (q (q (q (q (w 0x7be0c581ee875f 0xdba0f6c18b03d9 0xd041b8436f8682 0x536067814c86e3) (w 0x9e213ec18d04f9 0x63413d4279831a 0x3be06580ee84f7 0x6d20dbc189036d)) (q (w 0x34419941b58312 0xcc606883308667 0x3ca19ac0d10669 0x115c391408b8116) (w 0x12ae211872881e7 0x1ae2257c18b0989 0x62c39544b78de6 0x11660c68458897b))) (q (q (w 0x1d2a260c4570a31 0x118c00044c58822 0x1196232800088c7 0x222ec45d0001) (w 0x1184000445f88be 0x36e24280da8003 0x1142230c53f08a1 0x12a423a44518a76)) (q (w 0x1176295845c88eb 0x222fc52508bd 0x139423140018a1e 0x14e272805288c7) (w 0x4a232c4a708c9 0x36400940d381a6 0x35606a801281b3 0x4a06bc0d70025)))) (q (q (q (w 0x167c00944858ac6 0x12a62d48012894f 0x4a265c5a50025 0x150c00944cf8b46) (w 0x1e00380de8027 0x37a005c00b01bd 0x163406f400f801e 0xcce0c7833281bf)) (q (w 0xcd2198c18f0661 0xcfc1994335831e 0xcc619f83308667 0xce219ac33f0669) (w 0xd1419e44d9832e 0x3660cb80d8867b 0x121206fc60d01bd 0x184425344858ada))) (q (q (w 0x12a630e84a8894f 0x133a265c6190995 0x152c00944cf8c2a 0xb5e06482d68027) (w 0x23a26dc4550e7d 0xc34379408f88aa 0xb141b3841489c3 0x1b4438b82ad06a2)) (q (w 0x172419684230bce 0x144270826907ee 0x8c2272c5c1081a 0x1afc17782b30172) (w 0x179c22886e70da2 0x108c2e440b98e7a 0xfb41cd81df0172 0x1384134803309ca))))) (q (q (q (q (w 0x103418685650b72 0xd40d0828700e6 0x16d40d683c300a2 0x170418485b70616) (w 0xf74087800e89c3 0x138405885c504be 0xcc2df8309050e 0xc1c01a81a100a2)) (q (w 0x42c0b680fa806b 0x1bc03981c506ca 0x7f40d08287000a 0xc2418583070eaa) (w 0xcdc371839b006e 0x16cc0198051006a 0xef40f2817a806b 0x138624f817682f7))) (q (q (w 0x1396005800701ad 0x1712276c6a507a5 0x11e2277c25f0162 0xac22c44e189c2) (w 0xfdc14883fa89f7 0x2e4134873889ff 0x10342b283bd0de6 0x143e21681ad03ca)) (q (w 0xd542d6807701f9 0x73c0e884c50562 0x8c4022804908b2 0x1afc34f84d302f6) (w 0x1bcc05c84510d5a 0x16fc28781a50402 0x16cc19c85830b7a 0x10341868565077a)))) (q (q (q (w 0xc2c2da81ad03ca 0x10b42e083090b6e 0xd42e183070b72 0xce42df873481fb) (w 0xc140e7c0350b66 0x13bc16f832a83a3 0x74407e81cf098b 0x16fc3a481a481fb)) (q (w 0xec41ee41cf8b66 0xec6285845083a3 0x170c2e285150e5e 0x1fc03d846489df) (w 0xcb43b1450b8186 0x1424288872f079e 0x12fe1d284bf0dca 0x1042a282610655))) (q (q (w 0xc141b484bf045a 0xc240e780fd0b66 0x7941df830d0aca 0xd42e1830b0b6a) (w 0x97c182832a806b 0xd60e780350b8a 0x73a130c073050d 0xb7c01a4305860a)) (q (w 0x12fe3818438806b 0x2c00780070ded 0xfe613483f88a1f 0x172228bc10f0a1d) (w 0xe942764035806a 0x149618385b88a33 0x13140e74035806a 0x2fa01ac305006a)))))) (q (q (q (q (q (w 0x10ea0e7c6ad08fe 0x1c9417543058a5a 0xf3c351822a898b 0xe8c1cd45278772) (w 0x14ae02985028a53 0x106a282c4650a09 0xf9228bc5bf0a2e 0xdcc20d45318a5e)) (q (w 0x14d60d686c28a67 0x69428bc2d50a2d 0xf3a29bc5b30b7e 0xc5c2b24539874a) (w 0x143e2df850e8a77 0x1c9a13dc0bd04f5 0xc8a29fc3bf03ca 0x1af415682e90436))) (q (q (w 0x1cf435686d10dce 0x88419145438bce 0x1b9c36884e9055a 0x1b5c156422189ba) (w 0xba410e82270646 0x96a110c5430442 0x91c1c142278092 0x9c411043838772)) (q (w 0xe6c0ef82e889bb 0x14419b82690a87 0x6ec1ba835e8a97 0x158e05b85648377) (w 0x57a2b6c33107cd 0xcdc0dd4585833a 0xd922c6c0330377 0xa1437b81c301f2)))) (q (q (q (w 0xe6c0af805103ea 0x70e2d983370376 0x16cc19b85850a95 0x10dc2e441f585c6) (w 0x8c2142c3a30516 0x12f422d82ed0056 0xcd415883570036 0x8fc02986e109e6)) (q (w 0x1b9c26186bd0646 0x1cf435686d10e2e 0x88413582730bce 0xa2e2e083c3035a) (w 0x6bc15880150461 0xe4c0d683328b0b 0x16340e1459f8462 0x163619b839a8387))) (q (q (w 0x8aa0ddc1bb0b85 0x1192105c20b040a 0x8bc115802d002a 0xac4030827c8b47) (w 0x168c26445a5855a 0xab4158806104fa 0xcc1ba868e80c3 0x9f41c685c284fb)) (q (w 0xccc2d281a70436 0x14c37084f3098e 0x17042d885bd0486 0x169213ec5c70746) (w 0x9fc02840bd817a 0x9fe2df85b3034a 0x143a1bac3130ac5 0x19c13c44c98276))))) (q (q (q (q (w 0xe6a033c3e707ca 0x7ba13cc3ad03e6 0x158e117822b005a 0xeca2d2c1f304fd) (w 0x16a62c68033033a 0xfda0dec1bd06c9 0x3e40de460d87fa 0x53e19b814f0dee)) (q (w 0x6f61b281d706c1 0xd7a308c04504b5 0x6b41564615834e 0x187613482ac8c33) (w 0xf0c1df81bb0b81 0x1836196860c8377 0x106a262c4c5017d 0xc4c2b2468b85c2))) (q (q (w 0x158c38886e08d2b 0x66c16481ad040a 0x1a5e14682470786 0x16e2236c46d0d59) (w 0x14ac1b746958d2a 0x10d621a838c8a57 0x3ea351c75d0651 0xa61b0835f0052)) (q (w 0xaca352c41f0b91 0xe6a35cc27500f6 0x8fc30846c1875a 0x8ac118826d0486) (w 0x6b42c286b9055a 0x1b0e1bc835e8c23 0x1b5e18082c70645 0x114436ec46b07a9)))) (q (q (q (w 0xee4123871d0812 0x16dc2dd85330b8a 0x1c0e2e385b9061e 0x1c3e1af81d50ea9) (w 0xb84391c2d90349 0xb6420284168e4b 0x13242a2472786e6 0x1af419484c98192)) (q (w 0x17141dc82470d5a 0x102438182c50e4e 0x16e42e3830f0b6e 0x89a381c6950b76) (w 0x184411882c7008a 0x101c0d686b90786 0x7ba113c23f0486 0x304018850b0976))) (q (q (w 0x8fc113821f06ea 0xe142c185b10b7a 0x7be2dc830f0b6e 0xdd42b18303064d) (w 0x114024845f0972 0x160c2d881ef045e 0x6b435c83c3070a 0x101c2dc830f0b6e)) (q (w 0xecc100856283df 0x1241cd845f0972 0x66c11781df008a 0x1ae40f785c5048e) (w 0x1af418785b7035a 0x1ab436886bf08fe 0x101c1e185e708a2 0x16c438185c10676))))))) (q (q (q (q (q (q (w 0x1a542dd85c70b06 0x66e2e485b9070a 0x106a0f7c3a30901 0xeb41ee421f86fa) (w 0xc0e1bc841a844f 0x1024240c2d30b6d 0x12ee19685308973 0x11c4288871d079d)) (q (w 0x14c618785b68a17 0x1714123850b0812 0x17141d285c70a66 0x142e2e483bf0a66) (w 0x8641b982d30e1d 0x170c2d9833d0a16 0x16dc20484ec8ac7 0x17141d2824705a6))) (q (q (w 0xefc2e3850b0ac6 0x14c2276c5c90b86 0x106c1b38351035a 0x101c2f38717065e) (w 0x171c2dd84ed0b82 0x1c52285c5c3077e 0x14442e28531848e 0x170c1df840708e2)) (q (w 0x86c21a80668ac7 0x140c263824f035a 0x8fc18080530dc2 0xcbc19486990486) (w 0x148438b847109ce 0x101c39e85090bce 0x142c16280b7077e 0x13b42e085630792)))) (q (q (q (w 0x171c2d885bd0b92 0x170c34a85bb0b72 0x1a942e340678336 0x19e2dc830700ce) (w 0x66e2f3852107c9 0xee42e085330b89 0x168c15944358786 0x12f42e281af048e)) (q (w 0xfac1fe80630eca 0x160c1a6833107ca 0x12c413884090852 0x16f40f0805309e6) (w 0xd9c1aa44c78b62 0x12f41fe801b082a 0xacc1d1805f086e 0x170419d81ad0736))) (q (q (w 0x14840ef82eb098e 0x130c26980710e2e 0x1ab42f384ab0a5a 0xb24163843508e2) (w 0x16f4204827109ba 0xe142e384290b06 0x16ec03385c905f6 0xa441ad82c2898f)) (q (w 0x23420d841902de 0x10dc38d83ce8523 0x13a436c84eb08d6 0xa44202841889db) (w 0x91c15d840b0b5a 0x16dc21a85330b8a 0x19c2dd85c9098e 0x14bc36f42918b8e))))) (q (q (q (q (w 0x10a423884c78a5a 0x91c0a085c48a17 0x19c15d82490a8a 0x10d414885c1080e) (w 0xa462dd85c90b8e 0xcaa15dc37f0835 0x1ab4038854305ea 0xdcc2e0833b0786)) (q (w 0x14dc1d6825f0836 0x10241488429043e 0x97e03385c704e2 0xee417a836907a9) (w 0x854109832a8a5f 0x102425d839a842b 0x9c421482e903be 0x1c41818537042a))) (q (q (w 0x1ab42f385210a5e 0x10a41dc84710a22 0x171420d83670812 0x171c033829104be) (w 0xffc12284bc842b 0xee42148437079e 0xd5402f801b0a52 0x170419d81ad0566)) (q (w 0xbac17481df042a 0x134c03887170a5e 0x1ab42f385110a5a 0x17141b383b908e2) (w 0x160c2de825f0836 0x10242e482910852 0x6e03385c704e2 0x8561e183b90ddd)))) (q (q (q (w 0x6c12fc3090b6d 0xe04287401b8522 0xe941f1874c8523 0xefc2e284ef048e) (w 0x10a417d853f03ca 0xc0e2e185c700ce 0x6ac01783a704b5 0xd441c9838d0362)) (q (w 0xc0c1b985c1065e 0x1c438b850905ba 0x179c39e826f04ee 0x16c42de853f0d5a) (w 0xefc2e384290b06 0x19c17d85c303ca 0x141c39741ab86ce 0xf3c3a6851107c2))) (q (q (w 0xdcc2e28247074a 0xd9c0d584070b82 0x7941df85c70852 0x106c03382fb0b86) (w 0x6ae00d85bb0b92 0x10da0d8c2f506d1 0xf3c0d8853f07c6 0x11c427785110a5a)) (q (w 0x7941df85c70852 0x17141d281ab00ce 0x97a0d8c01b0b86 0xd9c1b981b10812) (w 0x17240d585c70836 0x97e0d6825e8363 0x97c1a8836707b9 0x1424132838d0746)))))) (q (q (q (q (q (w 0x179c39e84ef0e2e 0x6c42e08407065e 0x10a42df85b30b92 0x170c0f283bf0b8e) (w 0x6ac28b80670036 0x10a426e84808037 0xbec00d82c50b8e 0x6c2e384b900ce)) (q (w 0x1862033c5bb0b92 0x89a0d5c40704e2 0x14f40d541b184ca 0x6ae20484290786) (w 0x6e00d82df00cd 0x1b9c12384e90645 0xcc1b9854b0b8a 0x103415a85b680cf))) (q (q (w 0x111c17d80670b82 0x19e0ee8051058a 0x16dc206858d0b81 0x19c2dc828303e6) (w 0x144019828f034a 0x19e2df85b303ba 0x75438782b700a1 0x97e2d9868f066e)) (q (w 0x142132c3f302d9 0x10342db82cf056a 0x6c033825f0b82 0x1b7426f40678432) (w 0xcc2a5824704df 0x112c1b983790b8a 0xd9c2e482fb088e 0xafc14880508507)))) (q (q (q (w 0x1440eb82c28523 0x74a0ebc29104ca 0x112c18b856504de 0x74e1238367088e) (w 0x74c0ef81d70735 0x17141bf850e83a7 0xeca0e9c1d303af 0x74c019819d06fa)) (q (w 0x103c2d685c905f6 0x172403382830b82 0x10342db41d38036 0x6c14185c103a6) (w 0x99610b802883a7 0x106a137c03303e9 0x74e2e4806703a6 0xa0e1bc85a50b51))) (q (q (w 0x16dc20685c106e6 0x74c2dc841b061e 0x6c2dd85c900ce 0x16dc20685c080cf) (w 0x91c1d284c083a7 0xb4c1b981d28523 0x112c1b382910b8a 0x74e17d82c50b86)) (q (w 0xfbc18d808902d9 0x10442d682e3082e 0x170400d81d30e1e 0x172416985b7081a) (w 0x16cc10c85bb00ce 0x1a1415382e883a7 0xc8c27386e50d92 0x14ea148c247088e))))) (q (q (q (q (w 0x1b2411682ed016a 0xf3c19385110dca 0x79412383a509da 0x111c22581d705f6) (w 0x172420d83670b86 0xa441518526816b 0xdcc2e28247074a 0x170417d81e506ce)) (q (w 0x2d42db841b081a 0x16ec0e985c30b92 0x3d4287406780ce 0x1c3c20b83ef02d6) (w 0x143a05ac2190b66 0x10340e9c5c106f6 0x16b2148c2d30b6e 0x10342e08411016a))) (q (q (w 0xa4400d82d30b6e 0x10340e9841a816b 0x2d418785b703a7 0x13ea033c0670b72) (w 0xb741188243047e 0x6b40f283230b0a 0x139c26184d300e2 0x11c435685c10b86)) (q (w 0x77410a837300a2 0x171400d85830b7a 0x16dc11082690706 0x108c2dd82fb05a6) (w 0xa2a05ac067058a 0xe14028825f0396 0x8642c185b10b7a 0x884134801b07be)))) (q (q (q (w 0x72e03382c50b76 0xbc01584f30b3d 0x90c11f845900a6 0x1424191858505ba) (w 0x139c26184d300e2 0x79423886ad0e7a 0x2d40e585c3077e 0xb4c2db822104d6)) (q (w 0x16c42de842305f6 0x16ec00d83df0b06 0xd4205ac2c500ce 0xab4268869f094a) (w 0x7cc2c685c1035a 0x144019827f04d2 0x91c29c40338b72 0x6b430e83f48397))) (q (q (w 0x17141b985c10672 0x1ab428884d30396 0xcc2e1842108e2 0xd9c0ee8413042a) (w 0xb1403385bb0b66 0xb4c2db801b016a 0x134c18080608067 0xf0c35683830986)) (q (w 0x1420f9c247035a 0xb14156826905c2 0x1b4428985e68443 0x17041e181ad0442) (w 0x6c033821904be 0x88601982d30b6e 0x108423885110a61 0xdd4194425f877e))))))))) (q (q (q (q (q (q (q (q (w 0xab213fc5b9058a 0xe34180821b050a 0x8fc1ee83a304fa 0x1c3c196827f047a) (w 0xf7c10c85b30b82 0x172421085b7058a 0x18210dc5c3077e 0x1c3421b40618dae)) (q (w 0x8f403384710a5a 0x9f418080bc84fb 0xff40308243047e 0xce4156826907ea) (w 0x171410d834d035a 0x130c269850904be 0x1ab439e84e70a5a 0x170c21083bf08e2))) (q (q (w 0xb4c2db80330442 0x16f42d985c9016a 0x6c1ef85830b62 0xce16280670b76) (w 0xc8c21b823d0e19 0xbec21184e70a5a 0x6ec13785c280c3 0x1843648471077e)) (q (w 0x17141b9876507fa 0x19c00d82190706 0x16ec17d84230066 0x170c1d181f480c3) (w 0x1c412381cb079e 0x11c435685c50a22 0x8641b3821506e6 0xbec21180670036)))) (q (q (q (w 0x73411540b58b76 0xa24032827b0486 0x79429f83a705ba 0x10dc1d181f50b86) (w 0x130c038841507fa 0x16f423886ad0a5a 0x6c1ef82190b62 0xbec211803300ce)) (q (w 0x2d42db80610b76 0xcdc0e1826480c3 0xee41df85c50b86 0x6c10c80b500c2) (w 0x1862db82e30066 0x10ea032c0330831 0x19603280bd87fa 0x11c429685bb05f6))) (q (q (w 0x108c03085c10786 0x14a030c5c900ce 0xba416482c703c2 0xfd42798269055a) (w 0xcb41ef8385066a 0xac00b825a8377 0x9ac1398243047e 0x14fc0bd82dd0462)) (q (w 0x1c426182fb03ca 0x5e0d684230d5a 0x5c2e180bd0375 0x1c5c0d6835106aa) (w 0x170429684d300e2 0x2d423886ad0bce 0x16c42de8367042a 0x108c033801b0b06))))) (q (q (q (q (w 0x106a00bc5bb05f6 0x18400b802b8066 0x1942e440178b92 0x18603384710a5a) (w 0xa0c2e0869703e5 0x16f41e481cb0b86 0x16ec1ef85830b62 0x130c23885110b92)) (q (w 0xc3c2db80670d5a 0x5c2dc843500c2 0x75c1b380330036 0x144c2e440178056) (w 0x9841fb4017802e 0xb6c20c402b87ea 0xce00d8017006a 0xe94196815f0b85))) (q (q (w 0x1c5c21b83510746 0x6b423885e70a5a 0xb8c18485b7081a 0x17240ce82190b66) (w 0xde42e083670772 0xff400d8017006a 0xce00b85250066 0x5c01984230a49)) (q (w 0xd416d841b0b92 0x1712019c0170036 0xd416d8033043e 0xcaa019c0170036) (w 0x6c01a82db03b6 0xbd416d841b002e 0xcc00d8017006a 0x14541b985c0802f)))) (q (q (q (w 0x6da00dc5c3077a 0x119425784b50332 0xbac00e803100be 0xce15782ad05d2) (w 0x7b201ac4d70595 0xe6a030c6e10e22 0x6cc1a840658676 0x18c20a845b06ce)) (q (w 0xcbc1f283eb07fa 0x1d62033c6e100c7 0xe943ac40b58796 0x14b420d83730b8a) (w 0x2f62e1842708e2 0x192019c2710065 0x1b02032c1df069a 0x10a4019415f83e2))) (q (q (w 0x5ee04080c28067 0x9c4019806505d1 0x19636486d3070a 0x9a4028814f07f5) (w 0x7dc0fc85b905d2 0x16b419b85a903be 0x53e20684110b82 0x1bdc02882810349)) (q (w 0x16fc2d981c10372 0x6ee0fb85a8836f 0x1a3c134837900a1 0x3e42d641c385d2) (w 0xa0425586f70822 0xde402881a504d2 0x16e40db868f06ca 0x6ec0ef81f103f2)))))) (q (q (q (q (q (w 0x16fc2d983370b52 0xdf40e840f98b92 0x1ad20dbc1a504ba 0x14cc2e041bb8126) (w 0x105a0ebc40d0397 0x20439941db86e6 0x1b4c364803283c3 0xce204832509ce)) (q (w 0x13a429680b5064d 0x12ac17486e70d92 0x85c28740b58846 0xe141a68033058a) (w 0xc542db85b10b06 0x5c2da83110b72 0xbac052806083db 0xb1c038824d00c3))) (q (q (w 0x1ab404784ab0592 0x9c420484230d32 0x7cc0f6868883e7 0x15942dd85b10b7a) (w 0x172418885b90632 0x16d418a85b70b8e 0x7b61c285c5002e 0xbac37080630b81)) (q (w 0x1c5c12681eb017a 0xb2416380710e02 0x179c04784ab058a 0x145434c86ad0e7a) (w 0x16c42de81ed0b86 0x9c420484230b06 0x17242e385c50b6e 0x16d418a83110b72)))) (q (q (q (w 0x16ec26485bb002e 0x5c2da83190aca 0xfac24b814c80c7 0xd3c04084010002) (w 0xabc1d18437003a 0x147403286d9055a 0x29c27384e90da6 0x136c01980a1014a)) (q (w 0x102421184ad064a 0x1d62000c38504e2 0xba40ef839b0746 0x139c27486c90db2) (w 0x80c257401d8846 0xba403f807b014a 0x11dc36480c30182 0xbac050825280cb))) (q (q (w 0x131c364806505d2 0x14cc19d801d064e 0xb1c28584230b7a 0x160c00082c50592) (w 0x102413883850b62 0x17242e383150b6e 0xc642b283110b72 0x18c2dd80170b6a)) (q (w 0x170430a82ac803b 0x139c1de801b0da6 0x9c4204832509b6 0x19c17540658b86) (w 0x1c0438b81e303d6 0x1cf42f384ab00e2 0x14cc2e083bd0d5a 0x19416282c9058e))))) (q (q (q (q (w 0x16cc00e85c3067a 0x16ec2c185b10b7a 0x9c420485c90846 0x16dc18885b90b8e) (w 0x18c00b85b5062a 0x15942dd8063016e 0x7600b85b50632 0x16a40ef82350385)) (q (w 0x1b240a784db0d12 0xc542db832509ce 0xc442dc85c90846 0x142031c0170b6a) (w 0x77c1bc80b504d2 0x3e42d4841b0896 0x17142e480170b6a 0xa7403082e880cb))) (q (q (w 0xf34279833506a2 0x1c5c126843d00a6 0x179c04786e70db2 0x1704344840d0e7a) (w 0xb1416482c700ca 0x16c42de838500c6 0xc642b283150b6e 0xc442dc85c90846)) (q (w 0x17141ef80170b6a 0x13a436c843c80c3 0xe942dc8423064a 0x74a031c5c90b8a) (w 0xe940318761058a 0x16dc03085c30a2a 0x16e42e48423062a 0x171400b85b50622)))) (q (q (q (w 0x1441be868a80c3 0x1963b384ac80c7 0x1724211806304d2 0x19e0af81a480c7) (w 0x14420c840307da 0x18c162841b06fa 0x5c2da85bf0b66 0xaa439985ae80a3)) (q (w 0x108c03284f10d4e 0x7bc1ee4063864a 0x16cc16c81b704ae 0x16e42e484230b7e) (w 0xc9427486d90622 0x108c03186990036 0x7403080510b92 0xc642b283110b72))) (q (q (w 0x5c2da83150b6e 0xef42e085330b76 0x172421180630d32 0x7403080510b86) (w 0xc642b283110b72 0x5c2da83150b6e 0xef40e5401b8b76 0x1d9c0e740638b86)) (q (w 0x93a032c4230542 0xe2428184650366 0x28421e80530962 0xba417581e303d6) (w 0x1c5c29985c100ca 0x1ab42f3852d00e2 0xb1c0eb806308e2 0x170c00d82c50592))))))) (q (q (q (q (q (q (w 0x160c2d885bd00a2 0xc642b283150b6e 0xc442dc85c90846 0x1841e480170b6a) (w 0x16ec26485bb003a 0x5c2da83190aca 0xcc1db86988037 0x16e200ec4290812)) (q (w 0x16d42e482fb0622 0x6e00d85bb002e 0x3ea028c1b90d85 0x9c415640538212) (w 0x16d4185801a80c3 0x5140b54017802e 0x16ec22a85c88037 0x196237817880c7))) (q (q (w 0x18e00b82df00c5 0xcaa058c0b1002d 0x2c42e2806307b6 0x2d600b84550b76) (w 0x2de20c82970809 0xdcc1be80b501fa 0x172422a85bb0836 0x2c42e28063002e)) (q (w 0x16b4044816e802f 0x42437985af02fa 0x1c52031c0170a1e 0x108438940b1876a) (w 0x27c0518464816b 0x3e62188170817b 0x1764007800b0b11 0x17642e7872481fb)))) (q (q (q (w 0x4b4029414d833a 0x176c1b180218042 0x8ea029c5dd077a 0xdcc02983dd041e) (w 0xef42ed83b50bbe 0x4b62ee83bf0ba2 0x7fc01b836b0015 0x3f20a7c311046e)) (q (w 0x8ec02b805306ee 0xf042d685d9029e 0xef42ed83b50bbe 0x4b42ee83bf0ba2) (w 0x15e00380fc80a7 0x3f606481410a8d 0x6c41e183730bb5 0xc2c16a80ed0ba2))) (q (q (w 0xb32096c5d90b9e 0x176c2e98373044e 0x17642e783c309ba 0x11242278443058a) (w 0x3f4000414f8896 0xc6418a85670ba6 0x175c17d814f0ba2 0xb142c385cd025a)) (q (w 0x1784029844f0886 0xa4c14782f28003 0xe5416b81a5013a 0xf741af8547075a) (w 0x17642e783730272 0x5342278443058a 0x159c18385d700a6 0x16b41e185db0626))))) (q (q (q (q (w 0x175418885d1078e 0xfd2000c5e30002 0x694096c295051e 0x174209cc33704f2) (w 0x176c1e1814f8622 0x5342ec85cf0272 0x1c07f413980a6 0xfd41cc836b025e)) (q (w 0x7c40d28295051e 0x5342ec85cf046e 0xf0c2e883c50b5a 0x6ec2e541718bb6) (w 0x110c16285e305f6 0x5c411d8039089e 0xc2c2b385d701fa 0x176c1e185d10632))) (q (q (w 0x409c85d500a6 0x4ac1e385ac8273 0xeb40af86e30ba2 0xcdc1b2812d034a) (w 0x17642e780010272 0xa1a000c053029a 0xfd403983150622 0xcdc096841307ee)) (q (w 0xbec2f141398d1e 0x151a0b8c3110baa 0x5c400e80c9026a 0xc542b385d70ba6) (w 0x161c2e683190616 0x16b41c2844f0886 0x178418885d50776 0xb141db85db0272)))) (q (q (q (w 0x177c1dc85d100a6 0xbec01940018002 0xdcc0958362803b 0x4109820d073e) (w 0xee42ef83c30bb6 0x176a019c3c70b5a 0xee42ef83c303b6 0x53401981a5052a)) (q (w 0x1742019c5cf0bb2 0x2029c0330632 0x17442e785d904aa 0x742f141398066) (w 0x4b619b812c803b 0x1ec13884af05dd 0xc542c685d30bc2 0x1ccc053803b007a))) (q (q (w 0x1a9c36485cb0d6a 0x3cc2ed84f109ce 0x177c2a383b70192 0x80412b821304b2) (w 0x17642e781a503b2 0x112422782c50b0e 0x17441c28001029a 0xb6402985670066)) (q (w 0x53a01dc1390bae 0xec2ea40338066 0xa540ed40338066 0xefc2e88257034a) (w 0x177c1de85db029a 0x401985dd076a 0xa1a000c5cf0bb2 0xd740974033851e)))))) (q (q (q (q (q (w 0xed42ee81190742 0x8cc0e481370bbe 0xc000814d0b9e 0x4dc2ef400380aa) (w 0xc0fc85dd076a 0x173400e85e08007 0x7622182c50b0e 0x7419b812d00cd)) (q (w 0x17542b385d701fa 0x173c18883190616 0x177c10c814d0bb2 0x174c1e085dd0776) (w 0x16b41e285db037e 0x16b2001c0010006 0xee2ef801d826e 0xf62ed83b7078a))) (q (q (w 0x95c1d6835907b9 0x19426a405382be 0xc442ea80a700c2 0xe7c2f081110b96) (w 0x6fc2e981a70b1a 0x4ba02ac3190ace 0x19e1cb835d0472 0x18603082710dd1)) (q (w 0x104c1b080f1001d 0xbec03085e10056 0xc2c2ea85d7014e 0x112416285d90622) (w 0x174c0d081a70896 0x40e08589037e 0x178c03385cb0006 0x113c18c856700aa)))) (q (q (q (w 0x16b40f8844b0892 0xf402985df0776 0x5343918001058a 0x12ba000c5cf0bb2) (w 0x4740974003805a 0xf041da803a8057 0x72000c0010bba 0x17441dc85df078e)) (q (w 0x3c41b040018002 0xe7410781fc803b 0x176402b403b8742 0x2c408b86aa807b) (w 0x15603680d680a7 0xfea02bc35b0835 0x46c1d0406182a2 0x35e0a583e880cf))) (q (q (w 0xd9c1fe84bf07a1 0x1052079c41b0832 0xfa207ec3fd058a 0x1254091411d8e02) (w 0x4be0a58162825b 0x48c0ba80e10035 0x15200dc49508de 0x2460b7816b0122)) (q (w 0x4e61328295082d 0x51e0be814702e9 0x5361ce820f0741 0x58e021804d0a81) (w 0x58c2b7803f0a99 0xfd4039815082c7 0x13437d407387ee 0x1754208863482e3))))) (q (q (q (q (w 0x6863858460833b 0x19ac00580070951 0x2c003858a8363 0x1b1c2b341b38be2) (w 0x6140c085ca836f 0x6ce00781b28373 0x12120dbc1b9036d 0x3c2bb80070016)) (q (w 0x6f40e241b98aee 0x6fe19b83608377 0x18ba0e0c1a706c9 0x176a0e1c24904a2) (w 0xff41fc41c9865e 0x74e29083ea8397 0x15ca0ebc117071d 0x75434741d985f6))) (q (q (w 0xdec1b041d583ba 0x776362812683b7 0x6e20f1c42508a1 0xe720f6c33709fa) (w 0x6e20f7c14d0766 0x1a8422841f3821e 0x54a0fac427065e 0x54e0b7816b00da)) (q (w 0x15ea0fcc1310371 0x12dc092822d0ed2 0x15bc0b183c70492 0x7fe37985650a82) (w 0xd040c481a90a55 0x83e09e803c8403 0x1ada10ac13b0079 0x65c19e421b8782)))) (q (q (q (w 0x2c622980b0843f 0x51a110c00f09c9 0x114c05a4147884a 0x75e21781d6816b) (w 0x1d32100c1ad0401 0x115c1c1422788a6 0x8de216853e8467 0x14a0fac3bd03e9)) (q (w 0x114c07940538782 0x6e0bf801a81e7 0xe6c1ce803703f9 0x88606f822083fb) (w 0x1ad211cc4550dad 0x102435c423b8302 0x5ee0c2817a849b 0x7d20ebc3c103ad))) (q (q (w 0x114c02941f5880e 0x924021822e80a7 0x11cc027424f835a 0x17c40d9404f88be) (w 0x94e098803c8367 0x5f60be817f0b5a 0x7f212ac1ad06a9 0xd1412bc1a30692)) (q (w 0xde01b811a84b3 0x163208dc39d0736 0x18a01bc6e3006e 0x3dc069417f82fe) (w 0x92c31340918122 0x7e40bf40f78aa6 0x6ec1b241818302 0x3c06f80908377)))))))) (q (q (q (q (q (q (w 0x4c40c0817d0dfa 0x1bf4005409182fe 0x5fc098809102fb 0x5fe00784ca8123) (w 0x5b20c0c0910ad1 0x9c41f2425d811a 0x2c00780d884bf 0x34a06cc345000e)) (q (w 0x3d40dd4261801e 0x72e0e5843a81eb 0x1c4296826b85d6 0x9be21186ad08e2) (w 0x9ce21184710609 0x10842bf81ed0af5 0x52c0b24279883e 0xc3c18881c482cb))) (q (q (w 0x99409c871884f7 0xaac061413986e6 0x1c267427d889a 0x9fe332800f0016) (w 0x356007800701a9 0xa0618783150c49 0x3c00580070b21 0xf0433842838c52)) (q (w 0xdcc0144285878a 0xf9c28f81228513 0x2440c185ca8517 0x10ac21385f4851f) (w 0xa4e20786748523 0xa562e581170bb9 0x2c00780070b35 0x4be048812e852f)))) (q (q (q (w 0xa5a14ec00b0025 0x1c25342978cae 0xa9e331800b001e 0x11820d8c00f0361) (w 0x114c0f1412d825a 0x13411841e38122 0x2ea155c3c5035a 0x5240b340bb8122)) (q (w 0x36a156c09100be 0x40e1a1810302aa 0xc3c2ba80810c6d 0x9c406b41558626) (w 0x102c208864281af 0xd2c1a38414856b 0x17740748670856f 0x18b215fc1270436))) (q (q (w 0x75a165c3c70782 0xf0c11742cf874a 0xfc06042d5835a 0xbec31a42d7814e) (w 0xcdc31e42d98876 0x146216dc40f056a 0x28c22d42e9876a 0xcdc07881da8603)) (q (w 0x196032846081e3 0x7dc31a80a705b9 0x2b406341db83be 0x13fc1434085810a) (w 0x14b40e540ad87f6 0x72e17d84710956 0x7de36c86e704d5 0x12ba135c1310b29))))) (q (q (q (q (w 0x8a40168203070e 0xc9c21e807900fa 0x14b4399823b05ba 0x1a7423f80710d7a) (w 0x109404881770946 0x8ee17d80a70886 0x2440bc86cf0189 0x29c18386348607)) (q (w 0x2442158706860b 0x48c0ad81748673 0xcee185862282b7 0x56a19ec5b7078e) (w 0xe8c382415b8122 0x10f21a0c6e300e6 0x57c09c434f85f6 0x2ea09cc3370d1e))) (q (q (w 0x118424d8149055a 0x1a740ad415f8122 0xcdc1a0415b8916 0xcc420083e6855b) (w 0x119423184f501b6 0x59407380e300be 0x52c2128091025e 0x8ec188863480bf)) (q (w 0x190c0a586450b26 0xf0431f863d0272 0x3242e9863b0c06 0xf1437681410a9e) (w 0xeec32083c70c46 0x15c413585eb0b6e 0xc4431140db8c6e 0x4be0538635009a)))) (q (q (q (w 0x16dc0bc8091024a 0x1184237849504d6 0x19140488455084a 0x13410d41398bd6) (w 0x76c116862282cb 0x30c2c6831f03be 0x10e421d815d0746 0x1b6423f84c302ea)) (q (w 0x1234249849f0dce 0x18f422a84250122 0x76e0488125081e 0x19c004828700c1) (w 0x1440d281f10622 0x100c0ed804d0c46 0x18ec16d807307fa 0x9ac2db85eb0c06))) (q (q (w 0x4e4207863d0c8a 0x183421c40518ba6 0x19020ebc42503ae 0x153c0eb83a50282) (w 0x5140ae80c30192 0x142436c847f02ea 0x2442468493093e 0x4943228455084a)) (q (w 0x4ec2ca415d8122 0x18fc0ae803f0a9e 0x17ac13585b700a2 0xc02028c5d30272) (w 0x2442484139813e 0x109431b845501d2 0xd5c1b681b482bb 0x12cc37f833506a6)))))) (q (q (q (q (q (w 0x118c22e817709e6 0x574023804d025e 0xab431e80e902be 0x174c2c986390c02) (w 0x44c08a811107be 0x118423781170c7e 0x179c38b84710a5a 0x24431b8455084a)) (q (w 0x17ac31b80510c8a 0x992023c26b0b6e 0x5340d2837903aa 0xb6c31e80730806) (w 0x45c31f8047081e 0x180c31d80510222 0x9ac2db85d30bd6 0x10940d040478c6e))) (q (q (w 0x109424840518122 0x40c2b6415d8122 0x17c05e846309ea 0x4bc0ae80e901ce) (w 0x11bc24d8339013e 0x10942f3852108c2 0x45c08981150122 0x15c422a814b00a2)) (q (w 0xad430086390b26 0x18dc06d80470c86 0x191413585b70ba6 0xcea023c5710bd6) (w 0xb44092805f809a 0x2440bc85710942 0x2f62b88305084a 0x12840b082d10251)))) (q (q (q (w 0x36e04881790606 0x4be279833506a5 0xb7c20d846306ce 0xab403e81590c7a) (w 0x11fc2968717018a 0x180435684710bce 0x18fc1ef85d30b26 0x39c07186fe82b3)) (q (w 0x49c0aec113022a 0x2442c986390c02 0xdfc2ca415f8ba6 0x114c32082df0836) (w 0x58618284250176 0x118c1b3812f0dd9 0x31403e82df0836 0x124c229871708fe))) (q (q (w 0x5740af8159091e 0x18e430081610292 0x10942e980910b26 0x454088830507be) (w 0xcf405e8571022e 0x16dc2f58645008e 0xde4132411584d6 0x100c0a680ed034a)) (q (w 0x103c16d863d00e6 0x3b62e986030c76 0x18fc076805f0229 0x16dc05e8111022e) (w 0x11c19e85710c8a 0x101205ec5eb04d6 0xb7c04b87210532 0xc1427080c500ee))))) (q (q (q (w 0x52c32284250122 0x15c42e9805f0c86 0x17ac02380bd0b6e 0xc64311404784d6) (w 0x9c063405f878e 0xd9418c81c50046 0x2f604e8337037a 0x51422a82fb04dd)) (q (w 0x115421280910176 0x1634354863c81db 0x72c21e81df0746 0x125436c85d305f6) (w 0x127c0ba814508c2 0x24422a84250e7a 0x4be1898634822b 0x165208ac05f022a))) (q (q (w 0x2d43208149827a 0xc4c0acc63505f6 0x1cf436c81150c7e 0x24422a842500be) (w 0x49c01c80c6822b 0x3a401cc16700ee 0x5cc31f82ad0c7a 0x27408a8111022e)) (q (w 0x125439e86d90ba6 0x109402f84610936 0x456048863708aa 0x45402f80ed025d) (w 0x11c32286370bd6 0x76c26b0b6e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119309226336310),(1,262466865186225991416331493382),(3,15302197383),(5,15302197387),(7,15302197395),(9,657604719695413264),(11,11677450286),(13,130872972031114217496371242),(14,1044962122311000233),(16,12215181455),(18,1035928531555958952),(20,8560329705972183711912),(21,1053938531213361290),(25,981904030141407378),(26,1747445589459238984),(27,1094504467595583662),(28,422000316564089023448872368045393627701286),(29,8670987648019868237962),(30,12215189558),(35,117659959279702),(39,1582191371073917348503010435743750),(40,38690238445171794107580458),(41,309519165923712735831820460046),(42,873796744135131270),(43,127008090153127),(47,963857738881482799),(48,1094498968359321746),(49,1425454),(50,316949526648482628007289503770),(51,1058470170803421322),(56,3514715),(57,134156727894198),(66,10671513742),(69,12282306695),(71,309520677191744295698539462688),(72,516155),(73,10589007612394074734624),(86,8966135553199758000274),(88,1657393389933256784),(90,1711436585461702748),(91,16242155736),(92,1427413770109361527243751217473391537794039839),(93,38690127764707351850270746),(94,73450914551752538660790299),(105,873790146729820294),(106,1026927379145359498),(107,7504793646388295530868210397569079),(108,1859752),(109,20273140814827443938540024032674398222),(111,1597608),(118,8966126543799332028502),(119,10847144907794660253702),(120,1094503917570875561),(121,7969556456873741107308),(122,69823804974949733793865862),(123,8265069165717538734161),(124,12765561280205473407007),(125,819750800968704134),(126,15570215001),(127,1035927981128999046),(129,14905496164052754554914),(141,129758144512174),(142,126035018231867612016033842),(150,316949526648482628006484197414),(151,117658415218774),(156,117570471193471488694116358),(163,11585118260682304167978),(164,16174989398),(166,129207784546474),(167,120408737693750),(168,12215279762),(169,16241844390),(170,1008926719497134103),(172,114855996607644955877056598),(173,1022575349078042871197673578538),(177,927828394320977935),(178,91277847339954735916900383),(184,21270122678717397116506594371317260310),(189,10551929453568162258958),(190,1376395),(191,8855464068463864103024),(192,10603716638),(205,2596450522304591288283421685203006),(206,981902378725728346),(208,316949526648482628007289569322),(213,316947410474810426097557692478),(216,133056209158258),(217,1376314),(219,12215107647),(220,11275583518),(221,8523413693231168536710),(223,1094503917638443174),(224,127008760971335),(225,1080977166776803345),(226,963883583378350214),(227,132506990731472),(228,8486321992267675230262),(231,2596450522304369688620871469711382),(232,1085496168627699916),(233,127243944051481690294075442),(236,8043492053604476100638),(238,12359813959432425226254),(240,86441553801713007995387935),(241,15643401989337891323963),(246,1094503917570736158),(247,131957167767722),(249,15637659678),(250,38689869460746876463071270),(251,8458366497383761163950502485647386),(252,11745345566),(254,8707921672962785788108),(255,6775072594737610490819116889022494),(256,31737512876698645807292456),(261,12322920488329584156742),(263,16174727222),(264,12359895057215832047678),(266,12215001142),(267,15503917225),(269,11142315339769518088206),(271,16242262243),(272,15302287528),(275,2535603292889062664220725840937040),(281,302093037066712479041694851134),(283,316948317316753594907674402878),(284,12987070831177098764368),(294,12618090908207934595091),(295,826977195503139602116999766033),(297,12215246902),(298,886400735498763035596462612518),(299,1058471821681836238),(300,129207985979598),(301,2028448957264014187361744988487686),(302,14429905074),(303,916112505662633731795905634391),(304,8412589088309450457222),(305,86441110967250403264249873),(309,14362730582),(313,316950433342874386967428816958),(316,1040418383730794526),(317,120409946644614),(318,86442586819387731256533006),(319,15704850538),(320,14429143118),(321,13825802318),(322,128658296397871),(323,981902380739747986),(324,8892371099298955641000),(325,166077403523400071160957426713367188684838),(327,12214329391),(328,15704481907),(329,1089997561647743031),(330,1053942371987087403),(331,15033761888),(334,8412471982622967382032),(339,15436415078),(341,100949106358957323512569887),(342,7707917359279642573783673550643322),(346,133055269232695),(347,1876184),(349,16175005865),(351,6125867125761139764114778331930638),(357,128656685785135),(358,1026940026482163906),(359,109412398870107956040917039),(360,3481903),(362,12322888959833724805134),(363,708129207821295753414693871633),(364,7707855455927017465782373414871126),(365,8670992149414633193527),(366,12765709902292852490266),(372,316950433490457348406633955390),(385,36874414403215116080431118),(400,1900661),(408,194620672491619),(409,194621209362531),(412,1414193508872806426),(423,114852675792889672121458779),(439,1621353597059530792),(440,1621357445551554600),(456,896305464738883709021490470959),(471,16108069098),(472,13392912725343566938174),(504,127008761110697),(526,1843383),(552,15643415502336132235326),(557,14351864145614343323654),(560,15938563407515485061182),(561,14942159955973048975366),(562,15089733908562725388294),(563,15089887040847405711394),(564,3449143),(565,3481969),(566,2596450522304369846279847065141280),(567,3547451),(568,15237587132714522099774),(570,3547409),(571,3383583),(575,3514655),(577,2028404384168011861222355525255174),(578,711649014735487006),(579,15302320303),(584,316949526648482628006484164622),(586,3547439),(588,93998041037982652673867790),(589,3547447),(590,1843317),(591,3416379),(595,1035908187906162790),(596,1089951383434608754),(597,309520677191744295698673778750),(598,2596450515956845183492593700569114),(599,262466865186225991416331452422),(600,15052993570294320398402),(609,3514703),(610,2474681780118820243193819350384662),(613,1080944184179867760),(614,2842967),(615,1053922586415644778),(617,3514711),(620,15705358563),(624,10588980571552642121754),(635,127558852821161),(636,20273120544812656255040626006354706470),(638,15503999145),(639,133605831123122),(642,13318846477486608433158),(644,3416427),(650,131957100232815),(656,3449203),(665,16175128792),(666,21270122678717398002062918045156229134),(709,80273610948666),(715,981864992377716826),(717,1008886590141939808),(725,1376380),(755,15495841549746455822398),(767,8929278060856559296542),(771,11585361489697268260890),(823,1080977170870689822),(834,12322934001327489499206),(835,126457662546031),(836,131956831797359),(838,1008859099196284955),(840,2596388617443280787467614304813070),(841,13023680556810107011086),(844,2596450522304369846279847602012192),(845,2596450522304369846277648041885728),(846,3383611),(847,3481959),(849,12987552733380328685600),(851,3547423),(854,15790989454925808648254),(855,10589007626139715092542),(856,33247194204499611108950030),(857,15705260155),(861,1900759),(862,3514721),(863,3481935),(868,3383643),(869,958553),(870,14630740026),(872,3449175),(874,963870386419589150),(876,3416445),(877,1999063),(879,14020102025498824958044),(880,14315123807345938333762),(882,3383631),(883,3416411),(885,2231263150686837168278198202581006),(886,1049456368438526038),(888,10604208158),(889,11678236735),(890,10603716655),(892,16309330130),(893,2596450522304369688620871469678606),(894,229),(896,3416435),(900,886400735498758529246915125295),(903,70126220951343373106135234),(907,3449191),(910,1769577),(911,1769641),(914,125358889861314),(918,819742551074037814),(920,2596440612436383308479007469862934),(925,2596450522304369805744700968648726),(926,15348267597156779409470),(928,2596457951153826611659595391402046),(930,15200693646216638922860),(936,2596450522304369688635716151885850),(937,13023680556810107043862),(939,2596450522304369688634067220054038),(941,130870573684138420438614038),(949,777463220266303735857462722591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2088326,get4 s2088326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2088326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc010c021018d 0xfec27f8313050e 0x103c31e80bd05b6 0x14b208ac09d0ba6) (w 0xc4c212815902b6 0x17e2e9805f0c7e 0x4540a8806d0041 0x103c31e8047017a)) (q (w 0x17a010c09d0ba6 0x17ac010863f022e 0x18dc023826b0b6e 0xb62010c0ed0c8a) (w 0xb6c039831307fa 0x105a02fc5d308aa 0x2d405ec3fd0dda 0xbec09740b58876))) (q (q (w 0x14b402f863f016a 0x109404881790d3a 0x17e2e9840f08aa 0x77c31a86c905b9) (w 0xab41d083130a5a 0x44408b863f05b6 0x115421285b700be 0x842e9840f0c7a)) (q (w 0x191413585eb01da 0x682010c637008e 0x17e04883c1022e 0x1b7c1dd83c50179) (w 0x1a7424f852d0e7a 0x39c0718482816b 0x126c36f84010072 0x1cf423082d10db2)))) (q (q (q (w 0x52432083bb03c6 0x2a405a81750226 0x180431a82fb0156 0x109404885930c72) (w 0xc4c04e814b08aa 0xe631b82b50c86 0xc4431a82fb0169 0xce405d83c70c46)) (q (w 0x115421280910072 0x190c0a582b50c6e 0x16dc2e985eb0042 0x86023864504d6) (w 0x7da01cc047061a 0x11e21282fb014e 0x109404880a70c0e 0x10c40f28390813b))) (q (q (w 0x24c16b40b5878e 0x2f622a809105f6 0x1a6a076c41f0ca5 0x17741248421077e) (w 0x1040bd41158ba2 0x45608a85e2825f 0x19420a4c6930651 0x53a0acc62f0622)) (q (w 0x53e2a385d50492 0x56e0c4818d0565 0xfc0b183110aa1 0xc94154875282bb) (w 0x13120afc447095a 0x57e0af829f054a 0x1a9c372827d045d 0x58622584f109ce))))) (q (q (q (q (w 0xca415282a30dd5 0x1744020816182c2 0x112c1718311029e 0x17820a7c4110a8e) (w 0x3b20bcc4110812 0x6b438440ed8846 0x24e049817a8343 0x148415786cb07d1)) (q (w 0x104435685e709a6 0x5c61e38170834b 0x6d61df83b50c5d 0x6f62ed83730bbd) (w 0x70c2a682470ab9 0x195421486828397 0xf1431540ed81da 0xcdc1fd41d5878e))) (q (q (w 0x76e229865c83af 0x78e208840d0bb5 0x7c61bf837b0d11 0x5620fbc2fb04e5) (w 0x3520acc3c70776 0xbaa06ac0df0016 0x124211dc0710542 0x99620783c501d2)) (q (w 0x1a64356823b039d 0x8ec223815e8477 0x3a40d681f482bf 0x6c633581b08477) (w 0x9ae1e383bb0c5d 0x1c00580d302d5 0x158417d855084df 0x7660ec858084e7)))) (q (q (q (w 0x616280930001 0x73a049c1f10835 0xb520f8c0a70862 0x19520eec0e903ba) (w 0x8d41b2427d884a 0xa66050825a846b 0x6460cb819106bd 0x11b4373820305d9)) (q (w 0x57a101c2f90e7a 0x3c14e415f85f6 0xb1404c429d800e 0x6740af85e28133) (w 0x129a0afc4470822 0x3c06c800b0512 0x29c2e5429f800e 0x10440ce815f0543))) (q (q (w 0x676110826e82bf 0x59a137c43104f9 0xcdc07a427d8932 0xe841f982f281eb) (w 0x5bc0b5805503f6 0x102c0a580ba80ab 0xc4418c85728177 0x15bc189862483f7)) (q (w 0x91c17442a383f6 0xaa63878532854b 0xab62b383130ba9 0x89a16bc38b0459) (w 0x952113c3a5048e 0x108433c425581d2 0x9c425542d98d02 0x6b41ab42db83ca)))))) (q (q (q (q (q (w 0x68620881a085d3 0x35400580d90075 0x26a180c3130632 0x103c2e9407580ea) (w 0xf520f1c1e30c7a 0x8cc28882c50e3a 0x5fa119c24708e2 0xfaa0bfc00b000e)) (q (w 0x193a182c14b04e2 0x19c218fc67d05f6 0x19a12ac5dd04aa 0x360cb800d0326) (w 0xaa2033c0ab08c5 0xcbc27c40ab86e6 0x9c40a58409035a 0x2a40334193885a))) (q (q (w 0x6ac07e80d680cf 0xb1404b40d78862 0x9a4035806f055e 0x1ae14d83fb015a) (w 0x1be1b280e1024d 0xc8c0ef82f505e5 0x3840e040fd845a 0x2ac16985328357)) (q (w 0x41428283708157 0xd440f4824301d6 0xaac16a824d03ea 0x1a7c35f832f035a) (w 0xf142f386d108a2 0x96a075c427080e 0x45c3b5410584da 0x7a612380528383)))) (q (q (q (w 0x10b405281eb05dd 0x7d608780d483d7 0x2c007840b0951 0x159a121c03d000e) (w 0x101c2ed424d8816 0xa4c2f0425b8816 0x52c02f425b84b6 0x17b4329864f04db)) (q (w 0xa4e0598313055a 0xaa60d9842f04fd 0xa442fc842f0cf5 0x70623781c08523) (w 0x204155c04d04f9 0x5541558574855f 0x15d2155c6470626 0xe4c18b850d0382))) (q (q (w 0x9541b380d685e7 0x35e16585f50c5a 0x35c11d81170bd1 0x1c5c18b8021025a) (w 0x3a416585e70a42 0x17fc026862c81af 0xd9c1a98265065e 0xb8c06b831b0d76)) (q (w 0xb2c14885e70e2e 0x8206bc0e904b6 0x52c18781670102 0x9562fa857b0c9e) (w 0x6841f3814b0bd1 0x1aec20b802107fa 0x954197835306ce 0x11a407480d70526))))) (q (q (q (q (w 0xa442f385210e2e 0x8206bc25b0596 0x1754026830f01d6 0xb3c1c981e5055a) (w 0x17742f18117065e 0x172c2c385cd0ba2 0xa4439e850901ae 0x4b206bc25b0596)) (q (w 0x178433d811701d2 0xb2c14880d70bf2 0x9b433a40d784b6 0x96c2f985db0ce2) (w 0xb9c1f540eb8522 0x45c0a587510726 0x1cf428485e70a42 0x5c06b80ea825b))) (q (q (w 0x191c09685ee81af 0x109c1978637061e 0x175c32f86590476 0xb2c06b86270cb6) (w 0x160206bc25b002e 0xe4c18b850d0382 0x3a40c981e50072 0x17ec0a58117065e)) (q (w 0xabc2c040eb8bc6 0x195418783130042 0x17ec08b814b01d6 0x18cc33e85e301d2) (w 0xb2c22a86770d06 0x18da075c43f04b6 0x3a40c981e505e6 0xaac0a58117065e)))) (q (q (q (w 0x17bc07481170296 0x196c2eb865f0cb2 0x35c21f80eb0c4e 0x35e00b82cb04b6) (w 0x7ca075c2910525 0xc3c2ea412d809a 0x69404184628327 0xcc40f380a909e6)) (q (w 0x9c418284ab05d6 0x1cf437385e70a42 0x20e0a585a10c26 0xc5c2bd80a70671) (w 0x19f418f80830072 0xb8c2fa85dd0c5a 0x20e165873d093e 0x2a608b814b02e9))) (q (q (w 0x5c0f284ab0bf6 0x5d6138873d093e 0x840ba80a90bd1 0x1cf424f8017062e) (w 0x5d613680168153 0x13411881a700dd 0x15a42f4801703ca 0x118424a80a902ea)) (q (w 0x159a037c4510d7e 0xbec25580f90e5a 0x172c2e885e303ca 0x1cf4373808300de) (w 0xd3410f80170596 0x6f2037c29101ae 0xbec1fe8367044e 0x17742f186db0d76))))))) (q (q (q (q (q (q (w 0x5e420580390ba2 0xd3400b82cb00de 0xac2037c29101ae 0x69c013801f0132) (w 0x20407083650376 0xc4c010857b04aa 0x11a42ee864f061e 0x7e16585e70da2)) (q (w 0x1524041c13b0365 0xc3c010817b0192 0x5d42b485ed009a 0x8623086a7002e) (w 0x18cc08b814b00a1 0xb2c07580210bd2 0x35c148806f003e 0x492010c017043e))) (q (q (w 0x17441568117009a 0x125400f80210b96 0x87c00b82cb08c2 0x7e037829101ae) (w 0x5e420581930071 0x4a200fc06f003e 0x119c03380e30096 0x1a0c0a382dd0752)) (q (w 0xe4c19984f309ea 0x17841a681e5016a 0x45c2d3861b0cd2 0x127c00b867b0bf2) (w 0x125439e85090dce 0x15fa010c29108c2 0x84329831302ca 0x35c1658461092a)))) (q (q (q (w 0x19ec2fc82910c62 0x36a010c017003e 0x15fc329804d014e 0x8415a8317061e) (w 0xb2c14885f9022e 0x19ec31885e1002e 0x9b42f7401f803e 0x102c00b865b084e)) (q (w 0x7e00f865f0bae 0x115c31080ab0d01 0x7c06b821f08aa 0x114c055865c8043) (w 0x87c010860b0cc2 0x2b200fc01f01ae 0x15a2010c221001e 0x772025c57b085e))) (q (q (w 0x19c42ad863f0086 0x14616585dd0c5a 0x125437282d70249 0x2b2033c4f109ce) (w 0xc5c010406f8442 0x58c13240218626 0x83c154829f0042 0x3640a0813d002e)) (q (w 0x26600f86fd027a 0xca421780670bd1 0x78c16580510d36 0x115409e85aa80cf) (w 0x54405640998132 0x212054c313062e 0x16002800900b6 0x1bf4010813b0152))))) (q (q (q (q (w 0x25405780c68013 0xd8c0e28023004e 0xdec086810905c2 0x2426c80d9042e) (w 0xa942654009862e 0x16ac00780070016 0x86154828304fe 0x7fc15f80c90a91)) (q (w 0x118422884950d7e 0x8e00b81630596 0x8c21784210bf5 0x106c02882c500ce) (w 0x4ec08781cb02c6 0x1bf400b81e30042 0x10440104023875e 0x8637e813b042a))) (q (q (w 0xac40ff80810ba1 0x1b4424a86bf01fa 0x179c230845109ce 0x14600b816308e2) (w 0x15342ad81e90ac1 0x20408a405b8a92 0x12c02d80c90e62 0x72c165805105b2)) (q (w 0x151a025c01702c6 0x1b54208814f0192 0x254057804b00a3 0xfb40d3827b004e) (w 0xb14170841706c6 0x85c1bd810d0212 0x8c010814309fa 0x2641d780390636)))) (q (q (q (w 0x1232010c01f0012 0x4b410d8597008e 0x1c110800b0372 0xa0c13f85ab001e) (w 0xc3c35d810f0366 0x7c00b80090042 0x115434040098dfa 0xcc03a401f88ae)) (q (w 0x14c2ae4021850e 0x8e2a4855b0ac2 0x2604c801f0011 0x68c1a3826703a1) (w 0x146c0584027833e 0x11e09e82968067 0x154c07b804300a5 0x4ec14b404b8c4e))) (q (q (w 0x11c32e86610096 0x12e32d80170bde 0x3c0ce40098012 0x4f4013805b81be) (w 0xca013c0090282 0x45c333801b048e 0xa0c13f82a90b56 0x4ec165808300b6)) (q (w 0x17a402685688037 0x2400d80168067 0x58437d401b804e 0x15ec31f84250192) (w 0x19e2fa862d0cfa 0x15a42c080530af9 0x1d4064814880eb 0x8c033841b058a)))))) (q (q (q (q (q (w 0x1dc046808902c6 0x50c087810902de 0x72c00f80170596 0x19e084816e8047) (w 0x8a03ac0890286 0x12c00480270036 0x6e14780628013 0x2240b7810900b5)) (q (w 0x8e04886f30be2 0x2600480278036 0x364025c3490235 0x4f400480838602) (w 0x2c01484a6810b 0xf641328007001e 0x46c22a84250692 0xf40d980d90b56))) (q (q (w 0x58c09e801b002e 0x6c00b8141010a 0xa609e82970012 0x1a8a042c42b0175) (w 0x2260bd847709ce 0x157413984110465 0x19ca04ac01f0a8e 0xe7c1b183a307a6)) (q (w 0x4940ef81a70222 0x11ac127822d045e 0x118422884c3092a 0x78a04cc0430d5a) (w 0x252054c17903ae 0x1b3204ac01f0132 0xc840fb40ab84de 0x2ac04a86330546)))) (q (q (q (w 0x1401081510152 0x43408781090396 0xc4c01c80830276 0x9ac00480b3062e) (w 0xa400f801b002e 0x861a480d4800b 0x25606c811b03de 0xf4c1ea83ab0401)) (q (w 0x15842ae822f0472 0x26426186bd08d6 0x2a600f86ad08a2 0x1604044c0c90111) (w 0x2a2056c5e30ac2 0x2242b440a9884a 0x2a2044c5cb0a92 0x58c056808900a2))) (q (q (w 0x4ec08781090396 0xc6c01c80950202 0x6c00b826b0012 0x1460028029003e) (w 0xf4c2ef82650ce5 0x4441b1839f0746 0x8bc09281df034e 0x130c24a846b045a)) (q (w 0x226356846108a2 0x254056c10f0d75 0x146014800900a2 0x58c2a680c902f5) (w 0x1ab423f82830276 0x272058c56f0822 0x1094230873d08de 0xb4c1d180f2816b))))) (q (q (q (q (w 0x2d4207862b006e 0xa0405380850c62 0x18bc21280b10072 0x17a42e886330ade) (w 0x2400f800500a2 0x6c00b802904d6 0x3dc0218088800b 0x4ec08781090aa6)) (q (w 0xc5c01c84110106 0x6c00b826b0012 0x17bc21285d70c4e 0xde32e866108a6) (w 0xcb419b83e70cbd 0x118c3ab81ef0206 0x5cc088811301ce 0x49409380a3013e))) (q (q (w 0x11fc24a8521018a 0x104435684610bce 0x9ac18d803902aa 0x99432c86090b32) (w 0x114c3138575009a 0x17bc21285d70cba 0x13f404a40518cc2 0x29c042865f066e)) (q (w 0x1964028830f0c8e 0xdc2ba804d04ca 0x198432e842508a6 0x1431385d70bde) (w 0x5c004802904d6 0x10942d540058036 0x95c06a40298366 0x155a01bc0d90076)))) (q (q (q (w 0x12c11040518192 0x1440ce404b81b2 0x102422840518372 0x7b413c857f08aa) (w 0xb4435885810ae2 0xf1c1414085824e 0x5040b18051010a 0x1dc04380e1052e)) (q (w 0x9740b6816b004a 0x8c031800d0096 0x3600480050106 0x3600680950011) (w 0x9609d813d00e9 0x9418d808d00cd 0x262025c005001a 0x15c43788579081a))) (q (q (w 0x7c135856f0a82 0x103405440518396 0x15342a785610ab2 0x72c02880c90a92) (w 0x14d2033c26b02c6 0x3dc2298425081a 0x197431b86610cb2 0x15203ac6270bde)) (q (w 0x7bc04d8197015e 0xca408882f5058a 0xb442738125064e 0x19c061847d08ee) (w 0x1d400f81cb00a2 0x5bc0a9807701ea 0x434087810904d6 0x58c0458101027a)))))))) (q (q (q (q (q (q (q (w 0x24025830f0276 0x8c031800d004a 0x29c1814005800a 0x191c0408117007e) (w 0x175c2f785750aa6 0x1ac32940098cb6 0x5140a584d3014e 0xf0402f86ad00ca)) (q (w 0x2042088455022e 0x16ac0d9827f01b2 0xe4359803d0372 0xc6400d8017001b) (w 0x2400283150622 0x6c00b83190282 0xc4435983150072 0xc540064009800a))) (q (q (w 0x192006c3110632 0x45c20880a708a6 0x15d432e86470cc2 0x3432d85d70bde) (w 0x5c18c80090a2a 0x1acc18a80390036 0x165a004c0050622 0x1c007852d069e)) (q (w 0xd241d184710016 0x10442d5811b08aa 0x2ac00d803d01b2 0x2418883150072) (w 0x8d4253400d800a 0x1c00783a101f6 0x46c1a480d50016 0x5c00683c501b2)))) (q (q (q (w 0xa5c00280090036 0x1b540fb85808013 0x3618c831503f6 0x1944011c41103ed) (w 0x9600f86810bbe 0x8e2b080230a8d 0x324128815f0d35 0x8c2a8404b8156)) (q (w 0xb1400680250096 0x43c20b841b07fa 0x4ec18883150072 0x6c002813d003e) (w 0x4049400d8012 0x157417d80c9007e 0x564340857d0c82 0x3422183bb027a))) (q (q (w 0x5c0028319062a 0x6004813b0036 0x1ab423f868d0189 0x4f432e84530776) (w 0x10440408423007e 0x18dc32386610aa6 0x4ec00085d70aea 0xc5400d80170012)) (q (w 0x600283190622 0x4004c6fd00b5 0x15e420681f6801b 0xc540fd85710b02) (w 0x103405a401b8632 0x8e2b085490ab2 0x17cc33b849f0139 0x1bec061840d08f2))))) (q (q (q (q (w 0x8e01180c9007e 0x1934064840d0df5 0x1bd4011855102ba 0x32405e40238156) (w 0x191431a85eb0a9e 0xfc4344801b0046 0x105c16283fd07de 0x1bd418883150836)) (q (w 0x5ac0a980770632 0x4f4087810902de 0x14000800d0276 0x1bf409e805a801b) (w 0x36000800d003e 0x1dc0a284e10189 0x154c0b7816b007e 0x29c14b813b0212))) (q (q (w 0x191c33084230bde 0x437a85750622 0x1418c8063001a 0x3c06c806e8003) (w 0x2c0038596800b 0x199c0bf400d801e 0x36325800c8037 0x17a2011c5570539)) (q (w 0x2012c5eb062a 0x14618e804b823e 0x19f202ac6fd0441 0x98202dc5fb022e) (w 0x17e00580df000e 0x1d02011c0c90045 0x2440bb4065874a 0x14e048805280cf)))) (q (q (q (w 0x1d42035c18304c9 0x24415f406f8122 0x1de0c1827c80eb 0x1d2041c3c303b9) (w 0x61c0b84075850a 0x20e0c18082810b 0xb52043c24905a9 0x92c16a40898d7e)) (q (w 0x14e12580528117 0x6ea046c15b0c01 0x1c005800f01a6 0x18ba049c0d901be) (w 0x25634386730786 0x26632c83c30c4d 0x18a04dc3b70035 0x10ac0d8409d826e))) (q (q (w 0x26c15340a98366 0x129c1de84ce8137 0x2be13a81048157 0x13da029c04300a5) (w 0x182058c28906e6 0x460cb81950022 0x2d60da83b90cf1 0xa9a05dc2690955)) (q (w 0x2d431640bd881e 0x4c406c40b5836a 0x1be415e835e818f 0x15f2069c345068e) (w 0x6ca06bc56f048e 0x76c33040db8262 0x874348401f803e 0x89419340df8452)))))) (q (q (q (q (q (w 0x1b2435384e70182 0x37e06f82ed09c6 0x6c2070c4550d05 0xc1c00240e3827a) (w 0xb7c15d82b70612 0x114c2d540e381c6 0x10406140eb8036 0x96c10b82428187)) (q (w 0x19ac15a82d302ae 0x3cc20e85e081e7 0x3ee026822e81eb 0x14400b866b090d) (w 0x178422680f50cbe 0x1abc062405181e6 0x3ce109839e818b 0xaca07ac3070001))) (q (q (w 0x11a436881670356 0x40639282ba81fb 0xa2a081c27105dd 0x110421f80e90296) (w 0x642082c4450886 0x1ac2e5410d86e6 0xaca035c0750be6 0x8340fe407584e2)) (q (w 0x11bc03341118736 0x19e05383eb0a46 0xc2c16f871f0505 0x45626982b28227) (w 0xa6208dc11d0e79 0xbfc17e82ef03d6 0x8dc0d781a90dce 0x4760f280b90e7a)))) (q (q (q (w 0x4a61a1833f0335 0x4b606680d10725 0x2e409481890239 0x1cf4284812d04e2) (w 0x1d1208ec42303ca 0x10841d2845308e2 0x4b618580008253 0x12c20a2c0910b95)) (q (w 0xea0a3c2c70592 0xec41c9403b866e 0x194405385f68293 0x5463ad8460829f) (w 0x1be205814b00dd 0x1a0c22980e30cfd 0x5560c2818082a7 0x1d20acc40900a1))) (q (q (w 0x8340794075835a 0x56e0ec857481e7 0x3de0e580f70cb9 0x2600081310011) (w 0x31605981550189 0x50a0aac1590e75 0xf1c07d41598212 0x37606e810081f7)) (q (w 0x192080c09103e1 0x634057406588a6 0x37e22180de815f 0x4a208ec3bf0239) (w 0xed40324129876a 0x37e22780de80cb 0x179208ec4090239 0x2a0aec613085e))))) (q (q (q (q (w 0x22005c03704b2 0x8440454009883a 0x240db4037881a 0x2c1bb801c8117) (w 0xc3c098800a803b 0x113c1e38017062a 0x57c09b80b482bf 0xc5422783c7002e)) (q (w 0x57c099828282bf 0xc541658017016a 0x3c406a40b5889e 0x57c314830f0076) (w 0x2d418a8137012a 0xec08c81ee8077 0xc5409b8095066e 0x7d41ee403b816a))) (q (q (w 0x2d60a683ad0222 0xee184803b0001 0x3561fa84130585 0x15bc31280a70bd1) (w 0xd7c085805e81e3 0x34e15e836501a6 0xb040b7410b87f6 0xae402b411186ca)) (q (w 0x35606a835e80af 0x42c088816900ae 0xae404b405781a6 0x184034806d01aa) (w 0x15e08580d300ae 0xc3c12c81f503dd 0x372034c6bb062a 0x96405a800b0022)))) (q (q (q (w 0x2418a830f00d2 0xaec05e803c8023 0x4f400f406985a6 0x103c17d806480db) (w 0x16ac153800d0036 0x2b4359803d04fe 0x6e18b81b7061e 0x175c32e840f0251)) (q (w 0x6c32c86610cb6 0x6e18b81b70612 0x125400b816300d5 0x1b42308133027e) (w 0x2ec0304065836e 0x3c2d5828303ca 0xd2c0db806504fe 0x1a4032800d00e6))) (q (q (w 0x1cc1fe801b008e 0xc5400886b30012 0xec1848317061e 0xbec319401180ae) (w 0x15f4026862e8037 0xc2406380008077 0x6c31240118022 0xe6c01083a08037)) (q (w 0xb7c09880008043 0xa6014871f0052 0x11fc2e882630a8d 0x11e0e786ad0102) (w 0x9fa02bc1a701f5 0x186141800b077e 0x362032c2a10ba9 0x7242ee4069827a))))))) (q (q (q (q (q (q (w 0x104044847c80d7 0x3b2036c0c30492 0xbba039c30f0022 0x97c31c4089814e) (w 0xd0c19f86490cd2 0x4401c409781da 0x102c02881570822 0x9c04880da815b)) (q (w 0x3840a9865e804f 0xf1c1858630816b 0x20418486428177 0x29c01f80bb018a) (w 0x242f080510afe 0xc342af865301da 0xfe2e385f9016a 0x401f813b0361))) (q (q (w 0x14618e8000807f 0xfc02883070cbd 0x71c09580f2807f 0x4c40d84051875a) (w 0x4241b1403f807e 0xbe437040b5821e 0x1042e840bb85ee 0x4f413f40bd8a8e)) (q (w 0x114c33e40c38cf2 0x115402d40d38186 0x35606981170bde 0xcac021823d0105) (w 0xc2c05b85490bd2 0x38c1ef82df0282 0xe2021c1170be6 0x87c05880430612)))) (q (q (q (w 0x114c2fb80e307be 0x47c004829500b6 0x16aa021c0d3022e 0x35202dc29708aa) (w 0x1a405840438086 0x4f402d40698012 0x2c409e82a680b7 0x16c07183df043e)) (q (w 0x83a041c11f0012 0x2de004808301d2 0x17540f2830b0ba1 0x177403583070726) (w 0x38c0048443087e 0x6cc219810480d7 0x10fc197838f0b56 0x48c246850901c6))) (q (q (w 0x30c0418443088a 0x48c246850900d6 0xf7c10f80b1016e 0x24222844301c6) (w 0x16c09e83c9023e 0xfec01f40438086 0x20e16f871e80d7 0x2c616f871f0285)) (q (w 0x47c058813b01d5 0x2a021c043003e 0xc1c09e80430616 0x10c38f80ea8087) (w 0x7c02d804385be 0x4dc00b401f8086 0x4c40758445003e 0x7e222801f002e))))) (q (q (q (q (w 0x10e184830b0125 0x340dc811d04fd 0xc1c185800b0b56 0x16e00f830d0116) (w 0x4c405a8057002d 0x33c065807680af 0x4840a84077819a 0x60c037840b0296)) (q (w 0xcdc01f406f803e 0x24e1ef821e8117 0xc9a058c01f07ad 0x7c37d40b7803e) (w 0x2e600f80b88187 0x1182066c01f08e1 0x7c2f340d3803e 0x36e00f873c81ab))) (q (q (w 0x114206ec01f0d59 0x7c0e740e1803e 0x3ae00f869a81c7 0x212079c01f08d9) (w 0x7c1014085803e 0x2a61ef80a881f7 0xfa080c01f0201 0x6fc01f4005800a)) (q (w 0x42600f8148820b 0x552062c01f0189 0x3b2085c3df003e 0x7c08d40ed87be) (w 0xde00f80368223 0xfa00fc01f008d 0xf7c04b40118022 0x113c1e08016807f)))) (q (q (q (w 0x11e129812c802f 0x38204bc2530001 0x15c08286bf0812 0x92c01b85dd0bb6) (w 0x43c2ef83c700a6 0x4f42d681590b96 0x4ec2a380bd0262 0x159c02385d1028a)) (q (w 0x108c1848039061a 0x178c04b83070baa 0x3240094037807a 0x1bc06240138b36) (w 0x382023c40b0776 0xee42fb40538052 0x16ac16d827e80df 0x2c14b8061001a))) (q (q (w 0x102400081310506 0xc3418c8313004e 0x18618b80090072 0x37204bc2710221) (w 0x4c24240c9822a 0x3540a581d28027 0x2ac253858b065e 0x29c02340ab899e)) (q (w 0x176c32686730be6 0xb32070c0ed0af2 0x1bf400741058dfa 0x1e37e8006801f) (w 0x17a002c6fd0009 0x1bf4021405f8dfa 0x43e09882968087 0x232088c0090b99)))))) (q (q (q (q (q (w 0x422046c6010102 0x62c0318017022e 0x2441c2815d031e 0x5e05681370bca) (w 0x102c20880110c01 0x45609b80008213 0xf1c2d881330015 0x180430284230172)) (q (w 0xc2418385fd0c3e 0x62408481150616 0x5c309818d0316 0x62c044400b830a) (w 0xf1c2554089831a 0x181400e85b10c3e 0xc3418985fd0c12 0x179404880ad0632))) (q (q (w 0x184c0c6818b0116 0x184005856b002e 0x222005c00b0ad6 0xc642b540178862) (w 0x1a7c029401d802e 0x16c41e280e906ae 0x103c0c78189026e 0x1792005c00b0c1e)) (q (w 0x2e00580538122 0x234044c30d0ad5 0x246046856a8117 0xc5400e84cd0119) (w 0xc642b583110c0a 0x2c30b83b90bfa 0x1794029802901ba 0xc5418c8090803b)))) (q (q (q (w 0x222014c01d09a6 0xc3c0454017802e 0x1c426980170c0a 0x1a1430485e5003a) (w 0x62c0c480290bfa 0x74261800b0c2e 0x302005c1110212 0xc6a00bc045014a)) (q (w 0x20c00040118022 0x10a404b401d8262 0x344174859c8053 0x88c07540458196) (w 0x3ca029c0270216 0x3bc11f81ad0416 0x118c2328489028e 0x30c051804900a6))) (q (q (w 0x374261808501c6 0x312029c00b004e 0xee2be826b0076 0x492041c027024d) (w 0x9c05f4085804e 0x22e01380c08113 0x30a046c02702cd 0x9c0664091804e)) (q (w 0x28e01380d2812f 0x36a052c02701a9 0x9c06e40b9804e 0x3060058464817f) (w 0x116a061c00b0961 0x9c13140cb8016 0x34e01380ea819b 0x4e206ac02701e5))))) (q (q (q (q (w 0x9c07d40db8016 0x38e01380fc81bb 0x7a027c00b009d 0x9c036401f804e) (w 0x2e00580ba80db 0x2aa02bc02700ad 0x9c06440ab804e 0x23e013808e8177)) (q (w 0xa200bc027002d 0x101c03a4027804e 0x1d605680aa8053 0x82055c3b90d01) (w 0x24126402181b2 0x4406b866f01aa 0x15d418a830f00e6 0x272056c309062e))) (q (q (w 0x241268097078e 0xc3c00884e7015a 0xc5c2b780730612 0x5042a04097862a) (w 0x25c05b824901ae 0xc5c2ba83150ade 0xc24187815b0612 0x1bc0124097862e)) (q (w 0x18941dc8650804b 0x2761e3806280df 0x1bc17d80ab0035 0xdba00dc315061e) (w 0x824058805d020e 0x70c2808199040e 0x9dc02780cb095e 0x3e41758015005a)))) (q (q (q (w 0x1b24235808b0112 0x139c27586a708ea 0x163c31780a709e2 0xb609a80f6802b) (w 0x29c06f8015016e 0x18c04a834d036a 0x1bc00d802504d6 0xc3c18a80110536)) (q (w 0x25c0398309062e 0x561848001026e 0xd8c1af80510125 0x4429982b9020a) (w 0xc2418b830f062a 0x19740318373021a 0x189c04c83b9078e 0x561848315002a))) (q (q (w 0x4420580090ba1 0xc541848317061e 0x17a407883388037 0x242e880a308de) (w 0x4403980150036 0xc5418b830f0612 0x8b410280d48037 0x9605f84c3047e)) (q (w 0x640e680cb0015 0x284172822b045a 0xa3401a400b802e 0x5c06d85ec802f) (w 0xa6c04b801b0092 0xc40604017861e 0x8b403e80790186 0xa3400b8091004a))))))))) (q (q (q (q (q (w 0x2fc23f84c30016 0x6c03980d501a6 0x154200bc097002a 0x7341178041026a) (w 0x6c000800b002e 0x354184830f012e 0x2fc261847f01a6 0x9ca005c01500e6)) (q (w 0x400580cd026a 0xc2418780970036 0x5406a80bf08fe 0x23c2f1400b80e6) (w 0xc3c004800b0baa 0xff436d400b802a 0x4406780d107ce 0xc2418b830f062a))) (q (q (w 0x23c336401780e6 0x148400b800b0c92 0xc3c0398015014a 0x2c20580368017) (w 0xc3c18b80110012 0x452005c309062a 0x2c000802d0612 0x18a005c309062a)) (q (w 0x46184804b021e 0x8c0fc400b8016 0xc5c0008131026a 0x2e008800b0612) (w 0xec02380330189 0x4a008c40b04d6 0x232009c00702fa 0xc04540158296)))) (q (q (q (w 0x1c423f80dd0206 0xe140328409017e 0x2042c3807f00f6 0x11ec19680e28007) (w 0x20413881e100ce 0x20400a40178296 0x176c0978558802b 0x151c05e80868033)) (q (w 0x3942aa80528037 0x6c040801500da 0x126c38b80450032 0x29404f847f0986) (w 0x6600f80bf0146 0x6e07f80590055 0x2406384fd0079 0x31c27e81b2803f))) (q (q (w 0x3b4204801f002e 0x5e00580090072 0x5c06384fd0019 0x1c02f81ba802f) (w 0x7e00580c70262 0x4a00bc0170622 0x4e09a8131001e 0x7a00bc0b3002e)) (q (w 0x1a400bc0170616 0x39c05780ba8047 0x69c1208245005e 0x2d402b80850106) (w 0x44c02680770086 0x2fc2618001029e 0x20400880a3092a 0x1c0401f80370166))))) (q (q (q (q (w 0x18c011826b0172 0x5c07a80ed025a 0x2c00480390812 0x40400180748023) (w 0x3c003803d04e2 0x3414b817d0366 0xc6c10c81310136 0x2401c840901da)) (q (w 0x400880b30016 0x4d400c4003822a 0xa0c14b81b30152 0xc18880950262) (w 0x2c00480390812 0xe08a80010022 0x2cc00180130001 0x4c402d81128007))) (q (q (w 0x2c00480390006 0x4f402d8282801b 0xc2c00580090072 0x3a400a85ec801f) (w 0x3c08980e10052 0x2fc05184d30936 0x204006806303aa 0x2401c8409006e)) (q (w 0xc2c00880b30016 0xe001830701da 0x36001806103f1 0x4624e800f8002) (w 0x52c006809d004d 0x15cc00580390812 0x15bc0048567060e 0x3c18680030616)))) (q (q (w 0x3c18685690022 0x2c00240038006 0x1aa006c01d0006 0x36402a802105e2) (w 0x7c000400f8006 0x6a008c00d0622 0x4c40be8007001e 0xc4c1888001026a)) (q (w 0x60088009001a 0x4183801d0009 0xb0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h76 h78 h96 h111 h124
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have good : Claims4 f s2088326 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1905,Z2972,Z4081⟩,⟨Z531,Z2100,Z3467,(R Z4164 u126 126)⟩,⟨Z970,Z2341,Z3793,Z970⟩,⟨(R u63 Z1569 63),(R u124 Z2693 124),(R Z3980 u126 126),(R u63 Z1569 63)⟩⟩,⟨⟨(R u65 Z126 65),Z1964,(R u63 Z3126 63),(R Z4102 u126 126)⟩,⟨Z631,Z2174,Z3594,Z631⟩,⟨Z1141,Z2453,Z3837,Z1141⟩,⟨(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z4007,(R u98 Z1739 98)⟩⟩,⟨⟨Z309,Z2014,(R u63 Z3233 63),Z4120⟩,⟨(R Z748 u47 47),(R u111 Z2214 111),Z3684,(R Z748 u47 47)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u34 (R u18 Z2557 18) 34),Z3897,(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1791,(R u63 Z2821 63),Z4028,Z1791⟩⟩,⟨⟨(R u1 Z421 1),Z2052,Z3323,(R Z4140 u126 126)⟩,⟨Z917,(R u124 (R u76 Z2269 76) 124),Z3739,Z917⟩,⟨Z1361,(R (R Z2642 u119 119) u123 123),(R Z3917 u126 126),Z1361⟩,⟨Z1854,Z2914,Z4047,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1912 34),(R u63 Z3030 63),Z4085⟩,⟨(R u76 Z544 76),(R u34 Z2119 34),Z3505,(R u76 Z544 76)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u127 (R u111 Z2414 111) 127),Z3803,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2706,Z3984,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z130 65),Z1974,(R u63 Z3136 63),Z4107⟩,⟨Z637,Z2186,Z3620,Z637⟩,⟨Z1155,(R Z2460 u47 47),Z3866,Z1155⟩,⟨Z1751,Z2762,Z4012,Z1751⟩⟩,⟨⟨Z318,Z2020,(R u63 Z3238 63),Z4125⟩,⟨Z786,Z2228,Z3706,Z786⟩,⟨Z1247,(R u98 (R u82 Z2586 82) 98),(R Z3902 u93 93),Z1247⟩,⟨Z1796,Z2859,(R Z4033 u126 126),Z1796⟩⟩,⟨⟨(R u65 Z440 65),Z2064,Z3333,Z4147⟩,⟨Z935,(R Z2297 u47 47),Z3759,Z935⟩,⟨Z1381,Z2653,(R Z3965 u93 93),Z1381⟩,⟨Z1868,Z2935,(R Z4053 u93 93),Z1868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1942 98),(R u63 Z3037 63),Z4092⟩,⟨Z555,(R u98 Z2151 98),Z3540,Z555⟩,⟨Z1023,(R u127 (R u111 Z2422 111) 127),Z3826,Z1023⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2724,Z3994,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1984 u47 47),(R u63 Z3140 63),Z4111⟩,⟨(R (R u78 Z719 78) u80 80),(R Z2195 u47 47),Z3641,(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2511,Z3875,(R u96 (R u88 Z1213 88) 96)⟩,⟨Z1765,(R (R Z2804 u86 86) u126 126),Z4020,Z1765⟩⟩,⟨⟨Z330,Z2031,(R u63 (R Z3247 u47 47) 63),Z4129⟩,⟨(R u18 (R u1 Z840 1) 18),(R u76 Z2258 76),Z3721,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1282 u90 90) u93 93),Z2615,Z3908,(R (R Z1282 u90 90) u93 93)⟩,⟨(R u34 Z1811 34),(R Z2881 u24 24),Z4038,(R u34 Z1811 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2076,Z3341,Z4153⟩,⟨Z950,(R u111 Z2313 111),Z3764,Z950⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2673 u60 60),Z3970,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1881,Z2948,(R Z4058 u93 93),Z1881⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1958,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4096⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u98 Z2163 98),Z3575,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1065,(R u127 (R u111 Z2428 111) 127),Z3831,Z1065⟩,⟨(R u34 Z1719 34),Z2745,Z3999,(R u34 Z1719 34)⟩⟩,⟨⟨Z300,(R u111 Z2002 111),(R Z3199 u30 30),Z4116⟩,⟨Z735,(R u111 Z2201 111),Z3665,Z735⟩,⟨(R u88 Z1218 88),Z2537,Z3883,(R u88 Z1218 88)⟩,⟨Z1778,(R u63 Z2814 63),Z4024,Z1778⟩⟩,⟨⟨Z348,Z2041,Z3317,Z4135⟩,⟨(R u82 (R u65 Z866 65) 82),(R u124 (R u76 Z2265 76) 124),Z3733,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1355,Z2623,Z3912,Z1355⟩,⟨(R u98 Z1836 98),(R u88 Z2898 88),Z4043,(R u98 Z1836 98)⟩⟩,⟨⟨Z524,Z2086,Z3462,Z4158⟩,⟨Z963,Z2331,Z3786,Z963⟩,⟨(R Z1471 u30 30),(R u124 Z2681 124),Z3975,(R Z1471 u30 30)⟩,⟨Z1894,(R (R Z2961 u123 123) u125 125),(R Z4062 u93 93),Z1894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1906 34),(R u124 Z2994 124),Z4082⟩,⟨Z532,Z2102,Z3488,(R Z4166 u126 126)⟩,⟨(R u18 Z972 18),Z2343,Z3799,(R u18 Z972 18)⟩,⟨(R u63 Z1571 63),Z2696,Z3981,(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z127 65),Z1965,(R u63 Z3127 63),Z4103⟩,⟨Z632,Z2178,Z3595,Z632⟩,⟨(R Z1151 u24 24),(R Z2456 u47 47),Z3841,(R Z1151 u24 24)⟩,⟨(R u98 Z1740 98),Z2753,Z4008,(R u98 Z1740 98)⟩⟩,⟨⟨Z310,Z2016,(R u63 Z3234 63),Z4121⟩,⟨(R Z749 u47 47),(R Z2220 u123 123),Z3686,(R Z749 u47 47)⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u34 (R u18 Z2561 18) 34),Z3899,(R u88 (R Z1231 u86 86) 88)⟩,⟨Z1792,(R u63 Z2823 63),Z4029,Z1792⟩⟩,⟨⟨(R u1 Z423 1),Z2053,Z3325,Z4142⟩,⟨Z922,Z2276,Z3741,Z922⟩,⟨Z1363,(R (R Z2645 u119 119) u123 123),Z3962,Z1363⟩,⟨Z1860,Z2920,(R Z4049 u126 126),Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1916 34),(R u63 Z3031 63),Z4086⟩,⟨(R u76 Z546 76),(R u34 Z2125 34),Z3536,(R u76 Z546 76)⟩,⟨(R u82 Z1000 82),(R u127 (R u111 Z2416 111) 127),Z3806,(R u82 Z1000 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2720,(R Z3986 u93 93),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1979 u47 47),(R u63 Z3137 63),Z4108⟩,⟨Z638,Z2190,Z3632,Z638⟩,⟨(R u88 Z1156 88),(R (R Z2487 u80 80) u128 128),Z3868,(R u88 Z1156 88)⟩,⟨Z1752,Z2767,(R Z4016 u126 126),Z1752⟩⟩,⟨⟨Z319,Z2021,(R u63 Z3241 63),Z4126⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2247 u12 12) u60 60),Z3716,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),Z3905,Z1248⟩,⟨Z1799,Z2862,(R Z4034 u93 93),Z1799⟩⟩,⟨⟨(R u65 Z441 65),Z2065,Z3335,Z4148⟩,⟨Z936,(R Z2299 u47 47),Z3761,Z936⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2654,Z3967,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z1872,Z2938,(R Z4054 u93 93),Z1872⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1943 98),(R u124 Z3111 124),Z4093⟩,⟨Z558,(R u98 Z2154 98),Z3542,Z558⟩,⟨Z1025,(R u127 (R u111 Z2424 111) 127),Z3827,Z1025⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2726,Z3995,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u111 Z1989 111),Z3188,(R Z4113 u126 126)⟩,⟨Z724,(R Z2196 u47 47),Z3644,Z724⟩,⟨(R u88 Z1215 88),Z2512,Z3880,(R u88 Z1215 88)⟩,⟨Z1766,(R (R Z2805 u86 86) u126 126),Z4021,Z1766⟩⟩,⟨⟨Z333,Z2034,(R u63 Z3266 63),Z4130⟩,⟨(R u82 (R u65 Z859 65) 82),(R u124 (R u76 Z2259 76) 124),Z3722,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1286 u90 90) u93 93),Z2616,Z3909,(R (R Z1286 u90 90) u93 93)⟩,⟨(R u34 Z1813 34),(R Z2883 u24 24),Z4039,(R u34 Z1813 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2077,Z3385,Z4154⟩,⟨Z951,(R Z2327 u125 125),Z3773,Z951⟩,⟨Z1464,(R u124 Z2678 124),Z3971,Z1464⟩,⟨Z1886,Z2958,(R Z4059 u93 93),Z1886⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1959,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4097⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2170,Z3579,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u111 Z2430 111),Z3832,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z4000,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z302,(R Z2007 u119 119),(R Z3200 u30 30),Z4117⟩,⟨Z736,(R u111 Z2203 111),Z3670,Z736⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2538,Z3884,(R u96 (R u88 Z1225 88) 96)⟩,⟨Z1780,(R u63 Z2815 63),Z4025,Z1780⟩⟩,⟨⟨Z349,Z2042,Z3318,Z4136⟩,⟨(R u18 (R Z900 u2 2) 18),(R u124 Z2266 124),Z3735,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1356,Z2630,Z3913,Z1356⟩,⟨(R u98 Z1837 98),(R u88 Z2904 88),Z4044,(R u98 Z1837 98)⟩⟩,⟨⟨Z525,Z2088,Z3463,Z4159⟩,⟨Z964,Z2332,Z3787,Z964⟩,⟨Z1473,(R u124 Z2682 124),Z3976,Z1473⟩,⟨Z1898,(R (R Z2964 u123 123) u125 125),(R (R Z4064 u93 93) u126 126),Z1898⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1910 34),(R (R Z3016 u90 90) u126 126),Z4083⟩,⟨(R u76 Z539 76),Z2106,Z3495,(R u76 Z539 76)⟩,⟨(R u18 Z974 18),(R u78 Z2370 78),Z3800,(R u18 Z974 18)⟩,⟨(R u63 Z1572 63),Z2700,Z3982,(R u63 Z1572 63)⟩⟩,⟨⟨(R u65 Z128 65),Z1968,(R u63 Z3128 63),Z4104⟩,⟨Z633,Z2180,Z3596,Z633⟩,⟨(R Z1153 u24 24),(R Z2458 u47 47),Z3854,(R Z1153 u24 24)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z2755,Z4010,(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z315,Z2017,(R u63 Z3236 63),(R Z4123 u126 126)⟩,⟨(R Z750 u47 47),Z2223,Z3690,(R Z750 u47 47)⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z3900,Z1235⟩,⟨Z1794,(R u63 Z2824 63),Z4030,Z1794⟩⟩,⟨⟨(R u1 Z424 1),Z2054,Z3327,Z4144⟩,⟨Z926,Z2285,Z3756,Z926⟩,⟨Z1364,(R (R Z2646 u119 119) u123 123),Z3963,Z1364⟩,⟨Z1866,Z2933,(R Z4051 u93 93),Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1932 98),(R u63 Z3035 63),Z4090⟩,⟨(R u76 Z548 76),(R u34 Z2128 34),Z3538,(R u76 Z548 76)⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u127 (R u111 Z2418 111) 127),Z3809,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2721,Z3992,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1982 u47 47),(R u63 Z3138 63),Z4109⟩,⟨(R u78 Z645 78),(R Z2191 u47 47),Z3633,(R u78 Z645 78)⟩,⟨(R u88 Z1161 88),Z2488,Z3873,(R u88 Z1161 88)⟩,⟨Z1763,Z2782,Z4017,Z1763⟩⟩,⟨⟨Z320,Z2025,(R u63 Z3243 63),Z4127⟩,⟨(R u18 (R u1 Z836 1) 18),(R u76 Z2253 76),Z3718,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1256,Z2594,Z3906,Z1256⟩,⟨(R u34 Z1801 34),Z2871,Z4036,(R u34 Z1801 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2067,Z3337,(R Z4151 u126 126)⟩,⟨Z938,(R Z2300 u47 47),Z3762,Z938⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2657,Z3968,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z1875,Z2946,(R Z4055 u93 93),Z1875⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1948 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4094⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u98 Z2157 98),Z3543,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1037,(R u127 (R u111 Z2425 111) 127),Z3829,Z1037⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2732,Z3996,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),(R u111 Z1995 111),Z3194,Z4114⟩,⟨Z726,(R u111 Z2197 111),Z3651,Z726⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2513,Z3881,(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1768,(R u63 Z2808 63),Z4022,Z1768⟩⟩,⟨⟨Z342,Z2039,(R u63 Z3267 63),(R Z4132 u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u124 Z2261 124),Z3724,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1303 18),Z2619,Z3910,(R u18 Z1303 18)⟩,⟨(R u98 Z1827 98),(R Z2884 u24 24),Z4040,(R u98 Z1827 98)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z2080,Z3399,Z4155⟩,⟨Z952,Z2329,Z3774,Z952⟩,⟨(R Z1469 u30 30),Z2679,Z3972,(R Z1469 u30 30)⟩,⟨Z1888,(R (R Z2959 u123 123) u125 125),(R Z4060 u93 93),Z1888⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1961,(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4098⟩,⟨Z618,Z2172,Z3589,Z618⟩,⟨(R (R Z1074 u86 86) u93 93),Z2435,Z3833,(R (R Z1074 u86 86) u93 93)⟩,⟨(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z4005,(R u98 Z1735 98)⟩⟩,⟨⟨Z305,Z2011,(R Z3201 u30 30),Z4118⟩,⟨(R Z746 u47 47),(R u111 Z2207 111),Z3680,(R Z746 u47 47)⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2539,Z3885,(R u96 (R u88 Z1226 88) 96)⟩,⟨Z1782,(R u63 Z2817 63),Z4026,Z1782⟩⟩,⟨⟨(R Z379 u24 24),Z2043,Z3319,Z4137⟩,⟨(R u82 Z909 82),(R u76 Z2267 76),Z3737,(R u82 Z909 82)⟩,⟨Z1357,Z2636,Z3914,Z1357⟩,⟨(R u98 Z1839 98),(R (R Z2906 u119 119) u128 128),Z4045,(R u98 Z1839 98)⟩⟩,⟨⟨Z529,Z2089,Z3464,(R Z4161 u126 126)⟩,⟨Z966,Z2335,Z3789,Z966⟩,⟨(R u63 Z1566 63),(R u124 Z2690 124),Z3977,(R u63 Z1566 63)⟩,⟨Z1900,Z2965,Z4079,Z1900⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1911 34),(R u63 Z3029 63),Z4084⟩,⟨(R u76 Z541 76),Z2112,Z3496,(R u76 Z541 76)⟩,⟨(R u18 Z986 18),(R u127 (R u111 Z2411 111) 127),Z3801,(R u18 Z986 18)⟩,⟨(R u63 Z1573 63),Z2703,Z3983,(R u63 Z1573 63)⟩⟩,⟨⟨(R u65 Z129 65),Z1970,(R u63 Z3135 63),Z4105⟩,⟨Z634,Z2184,Z3613,Z634⟩,⟨(R Z1154 u24 24),(R Z2459 u47 47),Z3861,(R Z1154 u24 24)⟩,⟨Z1746,Z2761,Z4011,Z1746⟩⟩,⟨⟨Z317,Z2019,(R u63 Z3237 63),Z4124⟩,⟨(R (R Z771 u80 80) u95 95),Z2224,Z3697,(R (R Z771 u80 80) u95 95)⟩,⟨Z1236,(R u98 (R u82 Z2583 82) 98),Z3901,Z1236⟩,⟨Z1795,(R u63 Z2826 63),Z4031,Z1795⟩⟩,⟨⟨(R u1 Z426 1),Z2059,Z3328,Z4146⟩,⟨Z934,Z2294,Z3758,Z934⟩,⟨Z1367,Z2647,Z3964,Z1367⟩,⟨Z1867,Z2934,(R Z4052 u93 93),Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1937 98),(R u63 Z3036 63),Z4091⟩,⟨Z554,(R u98 Z2145 98),Z3539,Z554⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u127 (R u111 Z2420 111) 127),Z3823,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2722,Z3993,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1983 u47 47),(R u63 Z3139 63),Z4110⟩,⟨(R u94 (R u78 Z703 78) 94),(R Z2193 u47 47),Z3639,(R u94 (R u78 Z703 78) 94)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2499,Z3874,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1764,(R (R Z2801 u86 86) u126 126),(R Z4018 u93 93),Z1764⟩⟩,⟨⟨Z323,Z2028,(R u63 Z3245 63),Z4128⟩,⟨(R u18 (R u1 Z838 1) 18),(R u124 Z2257 124),Z3719,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1277,Z2606,Z3907,Z1277⟩,⟨(R u34 Z1810 34),Z2880,Z4037,(R u34 Z1810 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2070,Z3339,(R Z4152 u126 126)⟩,⟨Z940,(R Z2302 u47 47),Z3763,Z940⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2671 u60 60),Z3969,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z1877,Z2947,(R Z4056 u93 93),Z1877⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1950 98),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4095⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u98 Z2160 98),Z3559,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1038,(R u127 (R u111 Z2427 111) 127),Z3830,Z1038⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2733,Z3998,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z239 65),(R u111 Z1999 111),Z3198,Z4115⟩,⟨Z727,Z2198,Z3661,Z727⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2525,Z3882,(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1769,(R u63 Z2811 63),Z4023,Z1769⟩⟩,⟨⟨Z345,Z2040,(R u63 Z3272 63),Z4134⟩,⟨(R u82 (R u65 Z864 65) 82),(R u76 Z2262 76),Z3725,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1341,Z2620,Z3911,Z1341⟩,⟨(R u98 Z1828 98),(R Z2885 u24 24),Z4041,(R u98 Z1828 98)⟩⟩,⟨⟨Z512,Z2083,Z3460,(R Z4157 u126 126)⟩,⟨Z960,Z2330,Z3784,Z960⟩,⟨(R Z1470 u30 30),Z2680,Z3974,(R Z1470 u30 30)⟩,⟨Z1892,(R (R Z2960 u123 123) u125 125),(R Z4061 u93 93),Z1892⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1962,(R u63 Z3125 63),(R Z4101 u126 126)⟩,⟨Z630,Z2173,Z3591,Z630⟩,⟨Z1129,Z2450,Z3835,Z1129⟩,⟨(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),Z4006,(R u98 Z1737 98)⟩⟩,⟨⟨Z308,Z2013,(R u63 Z3232 63),Z4119⟩,⟨(R Z747 u47 47),(R u111 Z2209 111),Z3682,(R Z747 u47 47)⟩,⟨(R u88 Z1227 88),(R u34 (R u18 Z2551 18) 34),Z3886,(R u88 Z1227 88)⟩,⟨Z1789,(R u63 Z2820 63),Z4027,Z1789⟩⟩,⟨⟨(R u1 Z417 1),Z2051,Z3321,Z4138⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u124 (R u76 Z2268 76) 124),Z3738,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1358,(R (R Z2641 u119 119) u123 123),Z3915,Z1358⟩,⟨Z1852,Z2912,Z4046,Z1852⟩⟩,⟨⟨Z530,Z2096,Z3465,Z4162⟩,⟨Z967,Z2337,Z3791,Z967⟩,⟨(R u63 Z1568 63),(R u124 Z2691 124),Z3978,(R u63 Z1568 63)⟩,⟨Z1903,Z2971,Z4080,Z1903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
