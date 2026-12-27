import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s878853 : Store4 := (node (node (node (node (node (lf 1138823) (lf 15638143177) (lf 139104060407996) (lf 1138823)) (node (lf 123708011454617) (lf 8929206032956583854226) (lf 3441021) (lf 123708011454617)) (node (lf 166029410254886) (lf 123709823778976) (lf 13825998912) (lf 166029410254886)) (node (lf 12550824091) (lf 139104396091565) (lf 12550824091) (lf 12550824091))) (node (node (lf 900812294652559497) (lf 8634058123378647646346) (lf 3359035) (lf 900812294652559497)) (node (lf 1876137) (lf 14497276102) (lf 13825671192) (lf 1876137)) (node (lf 62126769446929) (lf 1892455) (lf 16241942642) (lf 62126769446929)) (node (lf 1532079) (lf 132506722107568) (lf 1532079) (lf 1532079))) (node (node (lf 113811198697607) (lf 114363102445710) (lf 3342691) (lf 113811198697607)) (node (lf 11879653543) (lf 136904298930329) (lf 1753251) (lf 11879653543)) (node (lf 7852171315) (lf 136904835915977) (lf 1876182) (lf 7852171315)) (node (lf 1663171) (lf 66528306159669) (lf 1663171) (lf 1663171))) (node (node (lf 972878685320454292) (lf 123709085524113) (lf 3539313) (lf 972878685320454292)) (node (lf 129205167022219) (lf 139103053766861) (lf 15033810990) (lf 129205167022219)) (node (lf 66524816023577) (lf 1062978719843958954) (lf 1876192) (lf 66524816023577)) (node (lf 113812943986823) (lf 1693419988130136120) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 1204363) (lf 1663051) (lf 3383707) (lf 1204363)) (node (lf 352291) (lf 14832804051) (lf 95667175669776) (lf 352291)) (node (lf 97318524477583) (lf 106994141352965631956762658) (lf 15369502784) (lf 97318524477583)) (node (lf 68723839311931) (lf 8855504637150434525356) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11476787339) (lf 14027432139) (lf 3522875) (lf 11476787339)) (node (lf 1026919682631073954) (lf 136903762043093) (lf 15369175064) (lf 1026919682631073954)) (node (lf 8855301943827497287824) (lf 1612345298024710182) (lf 1786062) (lf 8855301943827497287824)) (node (lf 175926223011896) (lf 1666395641519685682) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 97317584773263) (lf 62127843385361) (lf 3457383) (lf 97317584773263)) (node (lf 15637815465) (lf 120410684874907) (lf 1876131) (lf 15637815465)) (node (lf 16443154611) (lf 8855486620552901755048) (lf 16242098290) (lf 16443154611)) (node (lf 1646787) (lf 136905641320661) (lf 1646787) (lf 1646787))) (node (node (lf 120409073885339) (lf 1522262859110170642) (lf 3539315) (lf 120409073885339)) (node (lf 4094009387) (lf 139103322218701) (lf 14362787894) (lf 4094009387)) (node (lf 136901614280857) (lf 1941613) (lf 16242180210) (lf 136901614280857)) (node (lf 118211393151111) (lf 136905574121656) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1597587) (lf 113813212455051) (lf 3326245) (lf 1597587)) (node (lf 1466531) (lf 14564368533) (lf 14362476560) (lf 1466531)) (node (lf 1450033) (lf 8929278099347788546210) (lf 1753283) (lf 1450033)) (node (lf 139100906021045) (lf 1657386792527921232) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13624500363) (lf 15906513101) (lf 3473729) (lf 13624500363)) (node (lf 56628540153895) (lf 123709622509721) (lf 14631010332) (lf 56628540153895)) (node (lf 63225878470707) (lf 127558852591782) (lf 15705161834) (lf 63225878470707)) (node (lf 12953559201) (lf 133605898215603) (lf 12953559201) (lf 12953559201))) (node (node (lf 12013756563) (lf 123709085573321) (lf 3441003) (lf 12013756563)) (node (lf 58827026571307) (lf 120410617757850) (lf 16241680498) (lf 58827026571307)) (node (lf 16443154581) (lf 1630362445917470794) (lf 1876186) (lf 16443154581)) (node (lf 1876169) (lf 139104933028053) (lf 1876169) (lf 1876169))) (node (node (lf 981886983751221386) (lf 133605361361107) (lf 3424633) (lf 981886983751221386)) (node (lf 15906250925) (lf 139103053652125) (lf 13825949754) (lf 15906250925)) (node (lf 9150449853405299277976) (lf 68727060930605) (lf 15705350250) (lf 9150449853405299277976)) (node (lf 8486466154191170060422) (lf 2072701) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 13356032135) (lf 120410416439435) (lf 3440943) (lf 13356032135)) (node (lf 1417379) (lf 119311441748167) (lf 128652524994576) (lf 1417379)) (node (lf 35737416622121) (lf 1876195) (lf 1876163) (lf 35737416622121)) (node (lf 1581243) (lf 132506990739664) (lf 1581243) (lf 1581243))) (node (node (lf 113809185431691) (lf 113813078204559) (lf 3342661) (lf 113809185431691)) (node (lf 127005875364007) (lf 136904298930389) (lf 12886237248) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 66527500755017) (lf 16913121404) (lf 6863008549520194945170)) (node (lf 614467) (lf 133605831098546) (lf 614467) (lf 614467))) (node (node (lf 450585) (lf 132505178595473) (lf 3408241) (lf 450585)) (node (lf 90067113590792198824411146) (lf 139103322218715) (lf 13087653934) (lf 90067113590792198824411146)) (node (lf 1515577) (lf 130307900334283) (lf 16242131058) (lf 1515577)) (node (lf 1026937276964864194) (lf 9298262528114529304756) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 123705863938201) (lf 133605092909203) (lf 3187075) (lf 123705863938201)) (node (lf 1433647) (lf 123709890961569) (lf 15369453626) (lf 1433647)) (node (lf 172627352576042) (lf 139104127639757) (lf 16913309820) (lf 172627352576042)) (node (lf 15638012103) (lf 1711436585126035516) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1204359) (lf 14564270217) (lf 3350935) (lf 1204359)) (node (lf 123708011454609) (lf 1744981) (lf 3473789) (lf 123708011454609)) (node (lf 97318524510375) (lf 123709555343520) (lf 14362869824) (lf 97318524510375)) (node (lf 12550758555) (lf 132507057627309) (lf 12550758555) (lf 12550758555))) (node (node (lf 5033517067) (lf 1679437) (lf 3391803) (lf 5033517067)) (node (lf 1482925) (lf 14430126278) (lf 14362542104) (lf 1482925)) (node (lf 132504104607919) (lf 1612345848116297798) (lf 16644595832) (lf 132504104607919)) (node (lf 1499311) (lf 1085497268139327664) (lf 1499311) (lf 1499311))) (node (node (lf 783705509597364358) (lf 113813011087502) (lf 3359079) (lf 783705509597364358)) (node (lf 12416524455) (lf 9150562459341049888920) (lf 1786019) (lf 12416524455)) (node (lf 12416622771) (lf 136904835915945) (lf 15436791910) (lf 12416622771)) (node (lf 1728707) (lf 68727597867093) (lf 1728707) (lf 1728707))) (node (node (lf 972878684850651272) (lf 132506252353681) (lf 3359091) (lf 972878684850651272)) (node (lf 6862972516324592599178) (lf 121510733389981) (lf 15369355310) (lf 6862972516324592599178)) (node (lf 66524279021593) (lf 129758144315562) (lf 15436873830) (lf 66524279021593)) (node (lf 127008023060679) (lf 1693419987324829752) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1335435) (lf 1486229663507824650) (lf 3178789) (lf 1335435)) (node (lf 811043) (lf 16443416787) (lf 102264245534736) (lf 811043)) (node (lf 11879702671) (lf 133606435250403) (lf 131954281152576) (lf 11879702671)) (node (lf 68723570860061) (lf 9298226494919463764140) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13624270987) (lf 14832738507) (lf 3375425) (lf 13624270987)) (node (lf 1368103) (lf 119311441764505) (lf 102265050841116) (lf 1368103)) (node (lf 1466419) (lf 128108608643271) (lf 1835214) (lf 1466419)) (node (lf 175926223011888) (lf 1666395090623021106) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 5570453523) (lf 123709085573325) (lf 3539303) (lf 5570453523)) (node (lf 12416524425) (lf 120960977617098) (lf 15436374118) (lf 12416524425)) (node (lf 12685090997) (lf 9150634525732254580904) (lf 16644751480) (lf 12685090997)) (node (lf 1679555) (lf 136905641320629) (lf 1679555) (lf 1679555))) (node (node (lf 120409073868947) (lf 120410953392339) (lf 3252619) (lf 120409073868947)) (node (lf 11879686315) (lf 123709890863261) (lf 14631223350) (lf 11879686315)) (node (lf 136902151184537) (lf 68727060930667) (lf 16644833400) (lf 136902151184537)) (node (lf 127007486173319) (lf 136905573990584) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 873787397950750854) (lf 129207314784459) (lf 3162411) (lf 873787397950750854)) (node (lf 1859747) (lf 16443482325) (lf 14630912016) (lf 1859747)) (node (lf 35737416622125) (lf 827491) (lf 1786051) (lf 35737416622125)) (node (lf 139100906021037) (lf 1657386792527921200) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7453250302387237781643) (lf 15906611405) (lf 3522881) (lf 7453250302387237781643)) (node (lf 56628540203047) (lf 136903762043081) (lf 15033663516) (lf 56628540203047)) (node (lf 133602945179827) (lf 127008761233574) (lf 16107815024) (lf 133602945179827)) (node (lf 12953526433) (lf 134156727894226) (lf 12953526433) (lf 12953526433))) (node (node (lf 14161240211) (lf 132505178595529) (lf 3457387) (lf 14161240211)) (node (lf 58827831877675) (lf 1810525) (lf 16644333688) (lf 58827831877675)) (node (lf 31339772796967) (lf 1630362445917470762) (lf 15436824678) (lf 31339772796967)) (node (lf 1745101) (lf 139104933028021) (lf 1745101) (lf 1745101))) (node (node (lf 103914654638235) (lf 120410819158163) (lf 3449251) (lf 103914654638235)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 14362820666) (lf 15906349229)) (node (lf 1531963) (lf 139104396091627) (lf 16108003440) (lf 1531963)) (node (lf 5973286983) (lf 1711436585663037532) (lf 5973286983) (lf 5973286983)))) (node (node (node (lf 891803995215036551) (lf 129206509461643) (lf 3457327) (lf 891803995215036551)) (node (lf 1482915) (lf 118761685926086) (lf 131951059927056) (lf 1482915)) (node (lf 35737416622097) (lf 1908965) (lf 15436636262) (lf 35737416622097)) (node (lf 1581239) (lf 132506990739632) (lf 1581239) (lf 1581239))) (node (node (lf 113809185431687) (lf 114363102478534) (lf 3244363) (lf 113809185431687)) (node (lf 127005875298439) (lf 123709622493337) (lf 1597603) (lf 127005875298439)) (node (lf 8929061901273753084066) (lf 66527500754985) (lf 1786070) (lf 8929061901273753084066)) (node (lf 680003) (lf 2007157) (lf 680003) (lf 680003))) (node (node (lf 101715631349909) (lf 132506252353741) (lf 3441009) (lf 101715631349909)) (node (lf 129204361732267) (lf 123709890977949) (lf 13825851438) (lf 129204361732267)) (node (lf 35737953558553) (lf 129207851638955) (lf 16644784248) (lf 35737953558553)) (node (lf 1630279) (lf 9298276040562678857908) (lf 1630279) (lf 1630279))) (node (node (lf 123705863938193) (lf 133605361344659) (lf 3375485) (lf 123705863938193)) (node (lf 26941189349415) (lf 123709622460577) (lf 131953878499386) (lf 26941189349415)) (node (lf 172627285393450) (lf 139104127639725) (lf 131957099724906) (lf 172627285393450)) (node (lf 13490512009) (lf 139104597410012) (lf 13490512009) (lf 13490512009))))) (node (node (node (node (lf 1335431) (lf 15638012041) (lf 3482023) (lf 1335431)) (node (lf 864779649611399312) (lf 6241820755) (lf 3539325) (lf 864779649611399312)) (node (lf 11879702699) (lf 1859683) (lf 14631305280) (lf 11879702699)) (node (lf 1548349) (lf 139104127393965) (lf 1548349) (lf 1548349))) (node (node (lf 10403029131) (lf 6241755211) (lf 3440955) (lf 10403029131)) (node (lf 1876141) (lf 1777753) (lf 14630977560) (lf 1876141)) (node (lf 7084346957107568115856) (lf 1612345848116297766) (lf 16913031292) (lf 7084346957107568115856)) (node (lf 105565600006318) (lf 1666395641519816786) (lf 105565600006318) (lf 105565600006318))) (node (node (lf 927837190414786698) (lf 1712209) (lf 3408231) (lf 927837190414786698)) (node (lf 15637749927) (lf 121510733439179) (lf 1835043) (lf 15637749927)) (node (lf 12685058227) (lf 136905372803273) (lf 15705227370) (lf 12685058227)) (node (lf 1859779) (lf 68727597867061) (lf 1859779) (lf 1859779))) (node (node (lf 972878685320454280) (lf 8855378520966094717072) (lf 3391859) (lf 972878685320454280)) (node (lf 8633913990596238000266) (lf 139103322218709) (lf 131953073193006) (lf 8633913990596238000266)) (node (lf 136901614297269) (lf 1062978719843958954) (lf 15705309290) (lf 136901614297269)) (node (lf 118210990497927) (lf 136904835801273) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 1597579) (lf 120410416455883) (lf 3227941) (lf 1597579)) (node (lf 1368227) (lf 14832836821) (lf 105562780467216) (lf 1368227)) (node (lf 11745452175) (lf 8634112179769926238370) (lf 1687747) (lf 11745452175)) (node (lf 68723839311901) (lf 9298240007367613317292) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11476885643) (lf 15906480331) (lf 3408193) (lf 11476885643)) (node (lf 30239724216359) (lf 123709622509769) (lf 13825703964) (lf 30239724216359)) (node (lf 63225610018867) (lf 127558852821190) (lf 1876174) (lf 63225610018867)) (node (lf 175926222979120) (lf 134706483716307) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 10403094675) (lf 132505178595533) (lf 3359083) (lf 10403094675)) (node (lf 15637881001) (lf 120960977617050) (lf 15704809578) (lf 15637881001)) (node (lf 16443187381) (lf 9150666052578913616040) (lf 16913186940) (lf 16443187381)) (node (lf 1679561) (lf 139104664576213) (lf 1679561) (lf 1679561))) (node (node (lf 120409073868939) (lf 133605092925651) (lf 3375481) (lf 120409073868939)) (node (lf 15906218155) (lf 139103322218653) (lf 15033876534) (lf 15906218155)) (node (lf 136901614182553) (lf 68726792478765) (lf 16913268860) (lf 136901614182553)) (node (lf 127008023044231) (lf 136904768684216) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 11208351879) (lf 120410282221707) (lf 3359023) (lf 11208351879)) (node (lf 10773348927599370633250) (lf 16443416725) (lf 15033565200) (lf 10773348927599370633250)) (node (lf 26941189365777) (lf 860261) (lf 1835075) (lf 26941189365777)) (node (lf 139100906021021) (lf 1657386792527724592) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 918820095555379338) (lf 114912858300615) (lf 3178821) (lf 918820095555379338)) (node (lf 100616656707719) (lf 119311441666201) (lf 138548935098396) (lf 100616656707719)) (node (lf 133603213631667) (lf 1908841) (lf 16242032754) (lf 133603213631667)) (node (lf 12953460897) (lf 134156727894194) (lf 12953460897) (lf 12953460897))) (node (node (lf 14161436819) (lf 132506252353743) (lf 3539307) (lf 14161436819)) (node (lf 58827831894059) (lf 123709890978005) (lf 16912769148) (lf 58827831894059)) (node (lf 1396146674501828646) (lf 1630362445917274154) (lf 15705260138) (lf 1396146674501828646)) (node (lf 1876173) (lf 136905641074869) (lf 1876173) (lf 1876173))) (node (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3473785) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 9298154428528259072156) (lf 14631256122) (lf 15906218125)) (node (lf 1414163272303001642) (lf 132507057873101) (lf 16242221170) (lf 1414163272303001642)) (node (lf 14027399367) (lf 1711436585663037500) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 92919001325703) (lf 129207314768011) (lf 3522863) (lf 92919001325703)) (node (lf 1417385) (lf 118761685926086) (lf 138548129792016) (lf 1417385)) (node (lf 62126769446959) (lf 1941733) (lf 15705071722) (lf 62126769446959)) (node (lf 1581231) (lf 1085497268139327664) (lf 1581231) (lf 1581231))) (node (node (lf 113811198713999) (lf 936862535504150670) (lf 3162451) (lf 113811198713999)) (node (lf 6715398561535624495238) (lf 136904298930377) (lf 1687715) (lf 6715398561535624495238)) (node (lf 8929061900174174208146) (lf 136905372803303) (lf 1835222) (lf 8929061900174174208146)) (node (lf 811075) (lf 68727597867123) (lf 811075) (lf 811075))) (node (node (lf 101715631349897) (lf 123709085556881) (lf 3457393) (lf 101715631349897)) (node (lf 129205167055019) (lf 139103053766869) (lf 14362722350) (lf 129205167055019)) (node (lf 66524816023607) (lf 129758144512202) (lf 16913219708) (lf 66524816023607)) (node (lf 118211393167559) (lf 1693419988130267224) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 123708011454621) (lf 8043744303020015894674) (lf 3391869) (lf 123708011454621)) (node (lf 166029477404714) (lf 123709823844560) (lf 138550948364346) (lf 166029477404714)) (node (lf 12685107355) (lf 130307900154029) (lf 138554572243056) (lf 12685107355)) (node (lf 14564335817) (lf 139104597409980) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1597575) (lf 8560262142083443769480) (lf 3547567) (lf 1597575)) (node (lf 319523) (lf 14564368595) (lf 3383707) (lf 319523)) (node (lf 97318524510351) (lf 63229100089443) (lf 15033958464) (lf 97318524510351)) (node (lf 35738222026781) (lf 9298240007368016167116) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10403045515) (lf 7315628109) (lf 3473723) (lf 10403045515)) (node (lf 1876149) (lf 123709622509781) (lf 15033630744) (lf 1876149)) (node (lf 8855301943827497320592) (lf 1612345848116068390) (lf 1753294) (lf 8855301943827497320592)) (node (lf 1441187618913452080) (lf 1666395641519816754) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 927837190414786694) (lf 62127843418129) (lf 3424615) (lf 927837190414786694)) (node (lf 12416589993) (lf 121510733439131) (lf 1835171) (lf 12416589993)) (node (lf 12148170901) (lf 136904835670185) (lf 16107880560) (lf 12148170901)) (node (lf 11953940565911115726914) (lf 139104933028083) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 120407060603027) (lf 1728595) (lf 3424627) (lf 120407060603027)) (node (lf 8633913991695749628042) (lf 123709890928797) (lf 13825916982) (lf 8633913991695749628042)) (node (lf 136901614297257) (lf 129207784521898) (lf 16107962480) (lf 136901614297257)) (node (lf 127008023109831) (lf 136905574121688) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1335443) (lf 129206509478091) (lf 3309861) (lf 1335443)) (node (lf 1400995) (lf 16443449557) (lf 13825605648) (lf 1400995)) (node (lf 11745419407) (lf 8929260084949279064226) (lf 1753155) (lf 11745419407)) (node (lf 139101174472891) (lf 1974385) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13624369291) (lf 14832771277) (lf 3440961) (lf 13624369291)) (node (lf 56628003282983) (lf 136904298930391) (lf 14362574876) (lf 56628003282983)) (node (lf 63225878454323) (lf 127558852821158) (lf 15436726374) (lf 63225878454323)) (node (lf 12953559217) (lf 134706483585203) (lf 12953559217) (lf 12953559217))) (node (node (lf 12013707411) (lf 114912858316945) (lf 3391851) (lf 12013707411)) (node (lf 1400875) (lf 120960977551514) (lf 16107462768) (lf 1400875)) (node (lf 16443220149) (lf 1925227) (lf 1835226) (lf 16443220149)) (node (lf 1745097) (lf 139104664576181) (lf 1745097) (lf 1745097))) (node (node (lf 837755303000948874) (lf 118211795902611) (lf 3408249) (lf 837755303000948874)) (node (lf 12685025453) (lf 139103053717661) (lf 13087752250) (lf 12685025453)) (node (lf 7084382990303170461848) (lf 68727060930637) (lf 15436914790) (lf 7084382990303170461848)) (node (lf 8486430125394151096454) (lf 1121530463204868280) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 13355835527) (lf 129207314800843) (lf 3408175) (lf 13355835527)) (node (lf 1384611) (lf 9003002018649834406036) (lf 15369109520) (lf 1384611)) (node (lf 62125695688749) (lf 893029) (lf 1835203) (lf 62125695688749)) (node (lf 7084401006900703232156) (lf 1657386792259289136) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 918828891648401546) (lf 114912858300559) (lf 3293509) (lf 918828891648401546)) (node (lf 127005875314855) (lf 136903762043033) (lf 12483584058) (lf 127005875314855)) (node (lf 133602945163411) (lf 66528037642343) (lf 16644685944) (lf 133602945163411)) (node (lf 581699) (lf 134156727763122) (lf 581699) (lf 581699))) (node (node (lf 954862087519248530) (lf 123709085573265) (lf 3375473) (lf 954862087519248530)) (node (lf 58827026554891) (lf 123709890977997) (lf 105564793733166) (lf 58827026554891)) (node (lf 101167352135846) (lf 1630361895557480490) (lf 16107913328) (lf 101167352135846)) (node (lf 1876181) (lf 9150688575524852891828) (lf 1876181) (lf 1876181))) (node (node (lf 8117414157133615890572) (lf 120410953375891) (lf 3539321) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 123709890961617) (lf 15033909306) (lf 8707709976289488486540)) (node (lf 172627352576050) (lf 132507057873069) (lf 16644874360) (lf 172627352576050)) (node (lf 14564270279) (lf 1711436585662906428) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 900812294115631238) (lf 8634004080183119200394) (lf 3473719) (lf 900812294115631238)) (node (lf 1482921) (lf 14497276114) (lf 13087473688) (lf 1482921)) (node (lf 62125695688721) (lf 2007269) (lf 16107724912) (lf 62125695688721)) (node (lf 1532087) (lf 132506990543024) (lf 1532087) (lf 1532087))) (node (node (lf 113811198697611) (lf 114363102478478) (lf 3318163) (lf 113811198697611)) (node (lf 8486285992611741450374) (lf 123709622395033) (lf 1753123) (lf 8486285992611741450374)) (node (lf 8929061901273685835922) (lf 132506789404873) (lf 1753189) (lf 8929061901273685835922)) (node (lf 1630403) (lf 66528306159701) (lf 1630403) (lf 1630403))) (node (node (lf 119309428007049) (lf 132506252353737) (lf 3482023) (lf 119309428007049)) (node (lf 129204361715851) (lf 121510733455517) (lf 14631157806) (lf 129204361715851)) (node (lf 66524279136281) (lf 129758144512170) (lf 1835109) (lf 66524279136281)) (node (lf 127007486189767) (lf 1693419988130267192) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 123705863905425) (lf 8929188018558074372242) (lf 3416479) (lf 123705863905425)) (node (lf 166029477404710) (lf 123709823844512) (lf 13087801408) (lf 166029477404710)) (node (lf 103916399648923) (lf 139104396091597) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638077641) (lf 139104597278908) (lf 15638077641) (lf 15638077641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fe24a811f09c1 0x135e08f812109ad 0x135c244811d0919 0x6dc0de83228913) (w 0x21c0458324836f 0x12360fe81d8810f 0x135e12181f5047d 0x110a2c0c489072d)) (q (w 0x11cc20c4583890e 0xcdc2b54419888e 0x121c21544478ac6 0x161e01480428b0b) (w 0x11c2219c4070865 0x162e217858988e6 0x11c6238847308b5 0xcb22c6c1210359))) (q (q (w 0xad40ec458f8616 0x16462438414856b 0x11b22c9c33707b9 0x164c19185958b06) (w 0x121c2104597866e 0x10dc21f840e8b33 0x1122207c1c7012a 0x161420a4437880a)) (q (w 0x10fe10b82ca882b 0x12322c2c0c50699 0x1676120859b8452 0x7a40ec82110025) (w 0x121c22b459f83ba 0x168e2c884568b43 0x90a2d2c11d0359 0xcdc2c0459d8b3a)))) (q (q (q (w 0x169e06a80fc8b03 0xa820d3c189034d 0x110a2d4c1f503fa 0x11c41c944438b42) (w 0x16ae1b5833707c6 0x7bc2d6c24d03b1 0x166421545af83ea 0xc04143859a8b63)) (q (w 0x16ce16782cd05fe 0x4a2dac2550605 0x11ea2dbc5110982 0x11fc21645b98812) (w 0x130c00945bb88fa 0x149400944c38a26 0x12e400944d589aa 0x145c009451389fe))) (q (q (w 0x12dc00944c7898e 0x9440ec44b789de 0xc0c17482e509df 0x79c11d452585fe) (w 0x13be16b84ee8b7b 0x764174824b0601 0x16fe29282bf0576 0x170617482e503b1)) (q (w 0xa6a15ac2ab0569 0x16fc29345c384ea 0x106e202841a8b8b 0x7622e3c43101fe) (w 0x142428085c98496 0x132626480128b97 0x70c16545cd83b2 0x162c1f045cf8382))))) (q (q (q (q (w 0xc7418f83fa8ba3 0xc04165859b0ba7 0x101c23045d585b2 0x101c20e45d7872e) (w 0x152a2edc0ff0bb3 0x177628184e902ba 0x11f22efc2e103b1 0x5742b5447d88fe)) (q (w 0x2a22f0c4ed0a0e 0x1042260c5410982 0xfaa201c0950806 0x9dc14f4411878e) (w 0x6fc0e182a28bc7 0x179e185835e8bcb 0x17040ec825b05f9 0xfac1f683d1068a))) (q (q (w 0x151c19e85428bd3 0x8ec01580428bd7 0x6fc0f845ed8482 0x70411581d88bdf) (w 0x92c2f8c3010476 0x17d610c82ca8be7 0x12d60c481870969 0xe5a2fbc337064d)) (q (w 0x12f400945f98886 0xc1c2b244bd8a1a 0x51c02b450d8ad2 0xc6418f83b2828f) (w 0x16be2d783a08bf7 0xe8205fc08d017d 0xfa22fec0c1018a 0xe822ffc31b063e)))) (q (q (q (w 0x1172300c1fd0402 0x8c41c64603880a 0x121c2264605863a 0x902304c46d0c0f) (w 0x10840bc460b83d6 0x3540bc44098812 0x171c0d644218316 0x119a306c11b0b8f)) (q (w 0x11ce212846788e6 0x118a226c5a10899 0x31c0924487890e 0x16860f4801a818f) (w 0x1832307c5bb0351 0x181c23d46118166 0x115a30ac3510c27 0x16e42314617890e))) (q (q (w 0x16e618e838a88c7 0xfcc30cc47d08dd 0x16c40bb461b87be 0x11fc232461d8352) (w 0x1886243846c8c3f 0xe7a311c39f0acd 0x11fc22246258222 0x10540d5446588ca)) (q (w 0x46c0c4841581fa 0x17be0fa85ee8c4f 0xea222cc47d08b1 0x17bc11f4629877a) (w 0x11fc20b45ef8486 0x5e2211c42308ff 0x2cc08045b18b62 0x101e20384288c57)))))) (q (q (q (q (q (w 0xc3a214c18b0961 0x11ea187c0930632 0x18be0bb862d8b32 0xd9a20fc405083d) (w 0xfda318c02d005e 0xda41fa462f8c5e 0x18d610b82428c67 0x18de014802b06cd)) (q (w 0x10c231cc33707c5 0x85c2954405880a 0xeec1fd463b8a9e 0x18fe0c3861c8c7b) (w 0x6b4202c40508b9 0x19060c283fe88bb 0x177a321c1310c7d 0x177e16582dd85ba))) (q (q (w 0x102a322c28f07ad 0x191e04a843d08f2 0x114a324c06b0599 0x117e213845388be) (w 0xca40aa841f0891 0x107e098817682ab 0xd4a224c45f02f1 0x9fa22fc17908be)) (q (w 0xda4200464b8516 0x168e2d180fc8c9b 0xd5c07e847f089d 0x10d423c843c889f) (w 0x14e221ac1c704d2 0xb54277443d877a 0x13be12a82fc88ff 0x474272811b0935)))) (q (q (q (w 0xdac1fc464f81f2 0x77415381d88ca3 0x9dc329c2a3053e 0x141410c820d0026) (w 0x140c25c850909fe 0x77415046558a02 0xa8232cc2ad0caf 0xa1c14482fd046a)) (q (w 0x196e32c865303b2 0x141232ac6550a0d 0xa1c15681d9041a 0x140c00c82a10546) (w 0x141c28484ff0caa 0x172c28346558a02 0x195427f823d0b52 0xa841518287002a))) (q (q (w 0x8f628085030032 0xe5232ec27505a1 0x79c121465f86d6 0x13fc12885ca8cc3) (w 0xb5c16745cb8a02 0x9ac0ee81d90cc7 0x9c11f46658476 0x144c2e586650ccf)) (q (w 0x142427f827704d6 0xb5c0ec46658a02 0x19ae16a82ca8cd3 0x194c336c2d70595) (w 0x141c28286650cdf 0x13fc32a823d0a02 0x76211ec5030a12 0x16a414f8655851a))))) (q (q (q (q (w 0x19642804665845e 0x19ce0ee823a8ce3 0xd2a33ac2d505f9 0x19de1cc839f0192) (w 0x76233cc28f03b1 0xa8a33dc2a7055a 0x194c283467d83d2 0xa8410185a08cff)) (q (w 0x9dc2cf81d90a26 0x12e428484ff04d6 0x13fc33f820d0432 0x1404106823d0a12) (w 0x12e612a839e847b 0x140a2cfc2bd03b1 0xf8211ec505047a 0x19ec14e45a18c42))) (q (q (w 0x13fc1628503053b 0x83411e82390a12 0x19ec28142398a0a 0x1414106823905fa) (w 0x8f411b850909fe 0x2740b842378a0e 0x8ac162829c8473 0x8de11b8500847b)) (q (w 0xef41f086210751 0x8dc11d85008cff 0x140c151826b0b96 0x762340c5050a0e) (w 0x5341ec46838512 0x140a342c3e707da 0xb5416b81d90ce2 0x19c6282850909fe)))) (q (q (q (w 0x19ba343c145032d 0x9c289850300a6 0x142427f823f002e 0x14042828681046e) (w 0x144c33882ce8a27 0x11da11bc2370a0a 0x27409345138bb6 0x9ac32941278252)) (q (w 0x141428085cb0496 0x8dc28484ff0a06 0x8d414d41298a0e 0xcd41dd83e6846f) (w 0xfac066834889ff 0x110c193450187ce 0x18541fc4505872e 0x172612885c88a13))) (q (q (w 0x18e22e5c2550475 0x1072289c0b30a26 0x17e4192441d8bae 0x4a2ebc3370166) (w 0x47c2894097812e 0x176e12f81d88a27 0xbfa2fcc0d508bd 0xfea30ac303045e)) (q (w 0xc64186466f851e 0xb8410982ce861b 0x1a0614983b28ce3 0xffa344c2170475) (w 0x3341f5468b85b2 0x8ac166468d87ce 0x5fc037468f85a2 0x4d41dc469180a2))))))) (q (q (q (q (q (q (w 0x20c12e8300826b 0x1a56157829e8d27 0xb6434580f307f5 0xb2c017821e8d2f) (w 0x6340d44699859a 0x17462e881a88d37 0xd421c5c2330715 0xaec0ec469d86d6)) (q (w 0xcd41d042bb857e 0x5840d683e30222 0x167e15c859e857f 0xe2a2edc25b0bb5) (w 0xe2e1d0839901e2 0x18041cd838303b1 0x1a860f382a28d3f 0x1a8e12080150bd9))) (q (q (w 0x71a333c02f0ccd 0x2042df41c78872 0xe4422183228873 0xb2c16a84e08887) (w 0xa7c26e46a589be 0xd64353c3b3051e 0x11c41c846a58d4a 0x9141c846a98b26)) (q (w 0x8fc00b823a8d57 0xa6a356c255002f 0x5c0f846af854a 0xabc28041f18476) (w 0x1ace15782fc8d63 0x8cc11682cb09bd 0x138c26c86a503b2 0x8cc11882fc8d4b)))) (q (q (q (w 0x137a35bc1d90d6b 0x1a9435cc4dd04ea 0x1aee13884de8d4b 0xfb235ec3370645) (w 0x30e1a1832f0186 0x2de1a180b7065d 0x4ce1e581330769 0xcca1a1c45907e5)) (q (w 0xf9a2c2c32d0b0a 0x5412046bf867a 0xfea360c1eb0666 0x83c0f846c3878e) (w 0x1b1e0ec85c90d8b 0xfda364c2130cd9 0x19b426f46cb8776 0x5241ed466d841e))) (q (q (w 0x136a366c3b30772 0x13640ec84e10cda 0x1b4168466d89c6 0x1b46154829e8d9f) (w 0x6a2369c2a7053d 0x1b4c26e46d58b16 0xfea336c66d09c2 0xa3418146d385ca)) (q (w 0x79c14d46d78602 0x1b6e0b085d08db3 0x51a187c1c5061d 0x24c1864147809e) (w 0x4f6048813c861b 0x9f205ec08d0179 0xc7c1eb427d8386 0xf6618f83d887af))))) (q (q (q (q (w 0xa02188c0930621 0x23c07142818386 0x39604780e481c7 0x4fa13fc1c304fd) (w 0x6fc0f7413f8122 0x4ee048813a83df 0xf6a09cc0910271 0x23c07343db863e)) (q (w 0x8860e0822081cf 0x87a1c4c31d0711 0x7042cd421f8382 0xd2618d83488b37) (w 0xe321a6c31b0699 0xc741c3438d863a 0xd2e18d834a870f 0x1912325c1c30c95))) (q (q (w 0x6e41054645863e 0x6ee0dd82688373 0xc2206cc08901b1 0x1794332408b8116) (w 0x9a62f286528417 0x17ca11ec1c10479 0x17fc2f44309839a 0x16be0df85ae8bd3)) (q (w 0x2522f9c5e50cb5 0x103404a440b8816 0x103623c8412812b 0x4a04ac46b0129) (w 0x26c009408d811a 0x24e04980128137 0x4a047c08f0025 0x26400940918122)))) (q (q (q (w 0x104e26580128133 0x4a235c4d10025 0x134c0094479899e 0x4e26680128997) (w 0x2a2002c0050151 0x3c054400b8016 0x2a625d80a8801f 0x22e18981bd0115)) (q (w 0xc320dec5190991 0xc641884313838a 0x24e0e280928623 0x104a054c5190151) (w 0x148423544138a36 0x11e628f847888d7 0x4a25dc5230995 0x9ac33540138a3a))) (q (q (w 0xc260ea83088993 0x1372265c1db0475 0x1ae433644cd84ea 0x2741a583a0899f) (w 0x19dc268c5b901e2 0x137c13886a689a7 0x136418684e303b2 0x140484519899e)) (q (w 0xcec207451b8016 0x1cc03743398672 0x138c366840102fe 0x13720bfc3b900a2) (w 0x8a4180817f0d66 0x1a3c1658215045a 0xb5c0e984d9061a 0x146426f84cf099a)))))) (q (q (q (q (q (w 0x133610681f082ff 0x1a02267c37f0ced 0xa2c1dc45198512 0xac110451d876a) (w 0x1486120823b0a3f 0x16e2291c2d509bd 0x17fe1cc83a101e2 0x194e1ff80f30711)) (q (w 0x1b6426e465b8da6 0x19ae15384dc8ccb 0x5fc26d86bb0cca 0x5fe26c84e303b2) (w 0x6aa332c3c90d7d 0x1a72336c189080a 0x11641fa4681860a 0x1a9e21581aa88b3))) (q (q (w 0x162e0d6858b07c5 0xe7c1cc8111066a 0x18b631681788d73 0xb2a35dc18f0801) (w 0x9e415146bf8452 0x1b760f682a28da7 0x9d4165820d09b5 0x5fc26f82d709ba)) (q (w 0x199615c866482ff 0x76236fc4330351 0x148e26c84e30a46 0xe32370c28b07fd) (w 0x1b961b386e381da 0x182434e46e786ba 0x18261de83070b26 0x1372374c26b053d)))) (q (q (q (w 0x8d427184d9053a 0x137c26d82fd0596 0xa7413584dc853b 0x138c0ec866b09be) (w 0x103a14ec52309b2 0xfd21b7c37106de 0x6242e8437188fa 0x194c1fd440f82c2)) (q (w 0xb2a271c3d109b3 0x1b9a291c2670412 0x10141cb4653842e 0x53c1eb466b835a) (w 0x762373c3fb0802 0x19ba177c2ef05e2 0xfca178c6e7051a 0xdac1f9466f88fa))) (q (q (w 0x78c19f832c8dd7 0x1bbe0f1832c8ddb 0x1bc60fc81f50731 0x6ea379c30b06b9) (w 0x6ee1d383a50096 0x1bd61ba821306b9 0xd4237bc1db0541 0x18ba112c227044a)) (q (w 0xef437542278262 0x1b410e82ce8c5f 0xccc0fc832e8dd7 0x1bee0be84008df3) (w 0x76237ec1ed0541 0x14c13f46ff83ca 0x84c3648701859e 0xc02381c1d305ae))))) (q (q (q (q (w 0x8042ff47058bb6 0x1c1415382fe8e0f 0x73419f85fe8e13 0xb8c16f81d88e17) (w 0xd9c11986e285c7 0x6405e46e386ba 0xd7200cc32f065a 0xd140ec470d86ea)) (q (w 0xacc15481d88e1f 0xdf401680e28553 0xcb21bec35d06ce 0xd0437747118682) (w 0x1c4e14986848ddf 0x1236146822f0919 0x1c560e783450d09 0xfb2380c7010595))) (q (q (w 0x6240d4471782d6 0x1c6e0c481aa8e33 0x6461e9819107fd 0xf4e33883790df5) (w 0x19c60e781ff0d09 0x366205840d01b1 0x102e114822b0d65 0xf62206c66d072d)) (q (w 0xfda1ecc349013e 0x60409c466d8c1e 0x8cc11682ca8e3b 0x1c8611781d88e3f) (w 0x1c02391c2090995 0x1c9632986e303a6 0x1c9e21f82870e01 0xcb2394c37503b1)))) (q (q (q (w 0x7dc0f8472b83ce 0xa1c21f472d8476 0x1cc610687008e5f 0xfaa399c0ed01c5) (w 0x7a415043d587aa 0x73c1e885008e6b 0xa4c145843e8e6f 0x138e27181d88e73)) (q (w 0x1b9a392c2170e49 0x8fa39dc1d906f2 0x86c1b380298052 0x1cbe146872e8e7b) (w 0xfda386c20f0e19 0x2c4192473f877a 0x54c1ef40b18676 0x1d06115865482a7))) (q (q (w 0xa7a3a1c1f90475 0x1ac168474584f2 0x8b41cc474784f6 0x1d2e107823a8e93) (w 0x76412983450bfd 0x94e1298672868b 0x902362c1cd0d89 0x147e0f385bd0a3e)) (q (w 0x7343a6c1dd0a41 0x134611684d08e9f 0x19da3a4c7490bfd 0xeec1db44d189a2) (w 0x1d4e11586828ea3 0x1a823aac1e70541 0x8042c2475780a6 0xdfc3734759865a)))))))) (q (q (q (q (q (q (q (w 0x77c388475b83a6 0x30606080bc8e23 0x9023aec23103b1 0xef42e8475f83c2) (w 0x161e02485868ec3 0x167c15782d70e01 0x1cee2e0873a8ec7 0x167a3b2c1b307d9)) (q (w 0xf0c1b747678496 0xac4150436f878a 0x1da60c381aa8787 0xfe23b5c30b06cd) (w 0x101432f476d8316 0x6242d8871a8edf 0xbac17381d88ee3 0x42406042e785fa))) (q (q (w 0x1441db40c1802a 0xa3c14383b28213 0x1bd637a86e285d7 0x19a23b9c2170e4d) (w 0x14c1654669851a 0x95c1804775859e 0x47419b858a8eef 0x3bc07884008b17)) (q (w 0x1bcc18586e481df 0x1de608f80fc8dcb 0xd8a3bdc1df03b1 0x18ec0ec80cf0466) (w 0xc341478179087e 0x10ac1dc83b70b32 0x158432181a90ad2 0xa7c3ab80510022)))) (q (q (q (w 0x14ac13b82a303ba 0x19c25981870a7a 0x190e2a7806b09ee 0x56c2f082b7094d) (w 0x9dc14f81290c86 0x1786276853d0a9e 0x159c0718123073d 0xf6c2cb83630146)) (q (w 0xedc182830d0776 0x89a091c56b0772 0x62c0918569077a 0xb4c16e848d0ada) (w 0x83438f856b0eea 0x158415a82ab056e 0x158c02880090022 0xa8c0ee81db0eae))) (q (q (w 0x9dc14f82a50a56 0x13dc03384b30a7a 0x18b2091c54f00d6 0x89e1b183f7019e) (w 0x17840918059094d 0x16a43ae412389da 0x82155c68906ba 0x17e202fc05f0196)) (q (w 0xcd41ce42b78316 0x143407e83230222 0x109c1dc841b086e 0xd3c06a8421061a) (w 0xec120439d8ac6 0x1c1c268442183d2 0x17e6085839e8bc3 0x1402316c71307cd))))) (q (q (q (q (w 0xe421ecc68507b2 0x10426346178c2e 0x11941d24643807e 0x764118873c88cb) (w 0x15840f481dd098e 0x18ec295835d0a7a 0x181412981d88e0f 0x3b438386890462)) (q (w 0x9ac187835d06ce 0x14f42b0827704ea 0x1c4e31d854f0a56 0x10fc344848d0535) (w 0x1d5c0ee85de8eaf 0xc3c38382aa8eaf 0x1d5c13b827504d6 0x14ac29e85610c76))) (q (q (w 0x25421d47578a9e 0x14f204ac1b90282 0x14f20a0c52b0d42 0xeec11341b98546) (w 0xee41db818b061a 0x131c035805109ee 0x8bc17186670966 0x177c165856d05a6)) (q (w 0x1584106868f0e3e 0x7740f481410a2e 0x153c29e852b0372 0x10ee397829e844f) (w 0x77411381d90a9e 0x158429e852b0372 0xbac14f46a18a2e 0x89c0ec86a1061a)))) (q (q (q (w 0x7740a085170ac2 0x89e29e852b0372 0xc3629e828d053d 0x3540c3844906ad) (w 0x68c0cd84e10252 0x13dc09180670966 0xb2c32482cd0412 0x14342b2854f061a)) (q (w 0x131c0a08563044e 0x14ac29e81b903d2 0xfdc0c584b280cf 0x189a186c2d305be) (w 0x189e094844981aa 0x191a350c6d10a79 0x6ec069812f0676 0x121c0bc81770646))) (q (q (w 0x11ec0c584070b06 0xb7c18684b3090a 0xa0c262855f0a9e 0x1a842b585f5077a) (w 0x177c2b686cf09ee 0x159428680670432 0x158c28b854f0ac2 0x6e40ee81db0282)) (q (w 0x89c2b4853d0a56 0x14ac29e854f0876 0x83437a843e80cf 0x6ee0d184e081a7) (w 0x15942b681db073a 0x89c18785df01a6 0xb8c259871f0282 0x1ac27b812300a2)))))) (q (q (q (q (q (w 0xb2c1178667098e 0x76410682d103d2 0x15840dc81dd00ce 0x14f42a7852b0a2e) (w 0xdac15b81ba8507 0x48c27b82830ace 0x199c25984c700d6 0xb44165822f05c6)) (q (w 0x14342b2856d03d2 0x76410685df01a6 0x14f40dc81dd00ce 0x153c18785170ac2) (w 0x5042b182270a56 0x1ae01c84c680cf 0x34e2c986210749 0xe4c19280fb06a5))) (q (q (w 0x3ee301843708a6 0x105c30f863d0749 0x19c13a856904ce 0x13da091c53d0a9e) (w 0x2cc06a84ed033e 0x15b409180ff01fa 0x252091c57f09c2 0xe9405780d701a2)) (q (w 0x3fc07e869d0756 0x115c2ec8607090e 0x1434091865f08c2 0xc8418782ab0aca) (w 0x15a413384c50abe 0x8c4111824504ea 0xb2411d81fd03b2 0x10401d857f09c2)))) (q (q (q (w 0x167413b8027098e 0x145c2b0854f04d6 0x14ac033853d0532 0x33c2ec80fc812b) (w 0xc441cb836308c2 0x158c1988333066a 0x8c4270857f012a 0x76402080150076)) (q (w 0x9c12281fd098e 0x1584164859d0476 0x9d413b85170a56 0x14f414c854f04d6) (w 0x18ec167409580ce 0x107407f40af8a9e 0x138206bc0f90afe 0x93c12280d7007e))) (q (q (w 0xaa4263820d0476 0x1d6419a80ab002a 0x15842ce832d0666 0x9ac13b85170a56) (w 0x19c29e82990a9e 0x190c2ce40d7871e 0x9dc28b852b0ac2 0x14f414c854f04d6)) (q (w 0x864167412380ce 0x50604a854f0a56 0x9ac2b0859b059d 0x25429e854f00ce) (w 0x175c0cf84ec8373 0xaa406a856b09ee 0x8ec104820d089e 0xa6429585610372))))) (q (q (q (q (w 0x158c286856509c2 0x9d428b831101ae 0x2bc29e854f00ce 0x6e6091857f012a) (w 0x6640b1858b0251 0xefc1e081c70806 0x129c2b584f701a6 0xad415480d501a2)) (q (w 0x8ec104820d089e 0x6e412282470492 0x131c01d84950afe 0x145429585610282) (w 0x9dc13384c50abe 0x138414c82a50ad2 0x158c28685650246 0x9d428b831101ae))) (q (q (w 0x2bc29e854f00ce 0x14ac2b0859d012a 0xa642a7826b0a2e 0xe6204ac0670a7a) (w 0x141a057c35106d2 0x180415f83ff035e 0xe941dd83bd0ada 0x1144219858908ce)) (q (w 0xa942b4826708aa 0x129c2cd82a90ad6 0x1bb42b1850d056a 0x9ac295820d03b2) (w 0xc4404a85670ac2 0x153c03382750a2e 0x1434057863b0a7a 0x76437682010ac6)))) (q (q (q (w 0x8342cd85650622 0x159c13a82090c76 0x15842a7826b012a 0x19c29e85170a56) (w 0x8ec12985ac815f 0xa6404a8567015e 0x9ac28b852b0ac2 0x2562a7853d00ce)) (q (w 0x2be32f80d50b45 0x34604a82a10a79 0x110c19a8685088d 0x9ac2b083f106d6) (w 0x14f42a7806704ea 0x68c27640d38ac6 0x5dc06a813109c2 0xe94234840702f2))) (q (q (w 0xfec20083bb030a 0x19c13a856904ce 0x34c2b6853d0a9e 0x1434167806d09ee) (w 0xc3c26387070aca 0x76c0f381e90ac6 0x934118856701a2 0x9d413b852b048a)) (q (w 0x19c13581d9012a 0x145c2b0854f0a7a 0x131c01382ce81a3 0x14ac0688735047e) (w 0x14f42a7806704ee 0x14f42958657012a 0x195c0ec40d1812a 0x158404a80d1041a))))))) (q (q (q (q (q (q (w 0x19c13585170a56 0x188a04ac53d0a9e 0x176407f81110afe 0x8cc05983290896) (w 0xfc01c81d909c2 0x8fc26381db03ba 0x145c2b080170476 0x16f42b1826b04ee)) (q (w 0x19c04a82c50a56 0x1c4a068c53d0a9e 0xec03540d38eae 0x153c03382770a56) (w 0x19cc16e406b8a7a 0xb1429585170ac2 0x14f42a78067012a 0x66c31384f681af))) (q (q (w 0x15940358495033e 0x34c28680d109da 0x16f42b182750a2e 0x19c04a82c50a56) (w 0x35c2b6853d0a9e 0x3ec241406b89c2 0x14ac035823e81af 0x153c0338095058a)) (q (w 0x143406884ed0346 0x158c13a851701a6 0x254162852b0b7a 0x1ae29e854f00ce) (w 0x8bc068c5a903b1 0x14f4033826b012a 0x1ac28b85610a9e 0xb3c144872080cf)))) (q (q (q (w 0x7dc0f7406b85a2 0x9dc04ac2a3053e 0x48e13a83b881a7 0x9d41d981490771) (w 0x4843b7871a8283 0xccc06280bc82c7 0x108c0bc40bd865a 0x19f414382a0818b)) (q (w 0x108c0ba41af83d2 0x1ccc1ae41b981fa 0x80419841bb86ce 0x88e0f38332838f) (w 0x90c11f81f500d5 0x89e18383a480d7 0xcd41dd84590725 0x18e2123c3ed07d6))) (q (q (w 0x1cac2b742498b2a 0x12da126c3190636 0x7e4150424f8312 0x3d401942838402) (w 0x6a4094403381da 0xaa608d871a81eb 0x13942bd84490af9 0xb3a155c4fb0936)) (q (w 0xad6367827f0512 0x71a15bc61907e9 0x180439441c783be 0xbfc3b38300857f) (w 0xc1c1d342c980ce 0xd7c116836685bf 0x19c157852685c7 0xcee1098662861b))))) (q (q (q (q (w 0x16e215bc2b707bd 0xe3e1cd83a10462 0xe821a5c2830695 0x110404543978bb6) (w 0x1a3c10f408b8806 0x80c02f421f85a2 0x80e13781d880bf 0xbd2137c43d0a69)) (q (w 0x76217ac1cd039e 0xbca12ec25d04c2 0xbbc11785c105ba 0x146417e422f8526) (w 0xcdc1c9426185d6 0xc0a177c11d05bb 0x176c38542f38106 0x10020e4c1cf0392))) (q (q (w 0xe6a117c3fd045e 0x176c17e439d867a 0xf0603482cc877f 0xfea1fec4650645) (w 0x8041a6440385c2 0x3f2066c3e5019a 0xd4a1f2c0d50b22 0xd3400c441781aa)) (q (w 0x76200cc09d01b6 0x8fa04ec375067e 0x18540ec433f842e 0xebc02a813c883b) (w 0x118c1fa40558292 0x108e2e4823e875f 0xe3c1f4828f057d 0x7e41f642bf87da)))) (q (q (q (w 0x19341ca44378536 0xffc11886788877 0x10f60fe848d045e 0x1d02188c1c50621) (w 0x70c3a944418382 0x111e007851a8887 0x272224c1d10e29 0xacc21b409d863a)) (q (w 0xc260e983088567 0x1b3221bc5cf0d31 0x75c39b444f8bf6 0x1166052869e83af) (w 0xdba232c1cd0999 0xc5419c4317862e 0xdbe15c87628673 0x1160228001008d))) (q (q (w 0xf4a023c0a9088d 0xf6c1da40a985c2 0xc03742e18a3a 0x63433643d38002) (w 0xe6a241c4fd088f 0x38a1cdc31b063a 0x12361af835d0062 0xe321a1c3430725)) (q (w 0x153224ac35f05c6 0xa7a253c549077a 0xb1414d44b38516 0x15d41de8578896f) (w 0xd407b44c58aee 0x36607480d8898f 0x1d0a074c29307b1 0x8ea1a4c34903fe)))))) (q (q (q (q (q (w 0xbec266c72d037e 0x139613a83b289c3 0x1952276c275053d 0xa7c15185e503ee) (w 0x7fc0fe83ec89ef 0x176c1c1839e89f7 0xfd215cc59f0572 0xdac1de833701ae)) (q (w 0xebe1d783a681af 0x13f614d82c50475 0x128c0ee823d0475 0x127c25482d503b2) (w 0x8f6252806705ae 0x12a411e847f0949 0x1cfa11ec067093e 0x128224fc1ab0b76))) (q (q (w 0x101c0bd423d847a 0xb2c13383a908d2 0x2c00280128953 0x3fa005c571001e) (w 0x1a0c14f400f8832 0x39e07384c68833 0xda263c0590945 0x9603b8075004a)) (q (w 0xe8201bc4c709d1 0x7f42e1407584b2 0x1724333407783ea 0x47422e82ee84b3) (w 0x131e0ad81a888bb 0xc7e18f831b07cd 0x141e32784890a15 0x142e300828f0585)))) (q (q (q (w 0x14ea11cc0a30471 0x6d4281450d85b6 0xfe424284330e36 0xda428684af0316) (w 0xefc16981110de2 0x7e41d081f70606 0x14442ed85cb03b2 0x1c94293450d8a82)) (q (w 0xf1404545158a76 0xf161fa808b877a 0xc5a28bc5dd0351 0x99c1d2431783e6) (w 0x10d61428434874b 0x182a28dc27b0c91 0x132c191452b8076 0x153e30783f48997))) (q (q (w 0xb8201ec03d0a4d 0xdc4216455f8146 0x10401f85b686e3 0xfa619e83e88ac3) (w 0x14ec26b82710d8d 0xb041f544d78a4e 0x14442a084d68ac7 0xd6c185810d09af)) (q (w 0xd6e2a283b5076e 0x1ce410b810d0845 0x14442a085270a76 0x151429e835b0acb) (w 0x159e28b850286b7 0x5a62b381690ac5 0x128c2b382c10d19 0x5d42cc842b098e))))) (q (q (q (q (w 0x140c0c485490262 0x5a4260456789d2 0x10ac26384a30ace 0x152409881750b32) (w 0x159427485030312 0x36c067853d06b6 0x3b41c740db8a8a 0xc842a385eb073a)) (q (w 0xd6e195824082d3 0xe7a1c7c2550742 0x16da2b2c49104c6 0x172411f860b0062) (w 0x14ec13d8271021a 0x159e28885410a4e 0x15a61a783130a7a 0xeda2b5c10502d1))) (q (q (w 0x13cc06d83b50ad2 0x15b6169866c8ad3 0xc4016827d059e 0xb8405180e50012) (w 0x6241f8851d0772 0x184c1fa40e589e6 0xe3c2a3836b06a6 0xc4c2938105021a)) (q (w 0x6242ee80e5060a 0xeec1a780cf0a06 0x13cc06d85690a7a 0x14ec232834481cb) (w 0x14442a085db0a4e 0x4342f7427d87e2 0x149c10485c9002e 0xfd423d860706aa)))) (q (q (q (w 0x150413e854706d6 0xd3c06781890a22 0x159c18283b884fb 0xfd423d860706a6) (w 0xf2413e856b06d6 0x6241f8853d01ca 0x36c1a780cf0a06 0x3962b483bb09e6)) (q (w 0x145a13ec2c509dd 0xe7a170c5030312 0xb2c2a3810508fe 0x8241b4836b04ce) (w 0xeac03385270a76 0x1504183835706a6 0x119c21384530a22 0x33c0c48175084a))) (q (q (w 0x5a4081832e820b 0x1ba081c5430bd6 0xb3c3ba8079005a 0x149c29d82090592) (w 0x19441aa82d300ce 0x114c288854106d6 0x5d42cc847b084e 0x5a627980cf0312)) (q (w 0xd3c1f881050205 0x131c25182e102d2 0x4c40ba85990856 0xd3c07285490622) (w 0x62427480cf01b6 0x90206dc4f30a06 0x3962fc86770de2 0x14440f881cf0a19))))))))) (q (q (q (q (q (q (q (q (w 0x4440d3410384aa 0x12140fa84330742 0x76404e83f50b1e 0xdd41da851d0776) (w 0x6242f3830b06d2 0x3941ac8102820b 0x14442a082550d8a 0x5a610b853a81cb)) (q (w 0x14f429380e506ce 0x3962888541020a 0x16da082c55f0929 0x158426b41a78082) (w 0x149c29d821704f6 0xda415b8751039f 0x149c29d821706c6 0xc2c2a183370a7a))) (q (q (w 0x17740728547020a 0x140c0c483f10a96 0xdd4107836281cb 0x14f40e783b6820b) (w 0x7c62b682fc839f 0x150436385c9057a 0xeec1e485270a22 0x73e0c4853d039e)) (q (w 0x1a220fac2c100cd 0x14ec36385c903f2 0xfb41e480670a4e 0x56c25181f507d6) (w 0x14442a081cf02b2 0x1c4429341cf8a8a 0xc2c171851d03b2 0x14442a080e5039e)))) (q (q (q (w 0x3962a2850309d2 0x73e09881890c39 0x5a429341f58a92 0xade187836702d3) (w 0x140a15ec2570605 0x73e2748549039e 0x121c1d383050a29 0xe9c239817685c3)) (q (w 0xfd41b4835f060a 0xcf41dd82e108f6 0x19c16083ed07d6 0x5642ee815b0946) (w 0x6241f882b7039e 0x152409885450a06 0xd6a072c0e509d2 0xade12a83990bf2))) (q (q (w 0x13342ce8219034d 0x150423281d903ee 0x48424841a78a22 0x17240d381f085c3) (w 0xed428e827b0776 0x1504293853b0772 0xd3c18981890a22 0xd1c1a441a78a7a)) (q (w 0xbf41a281d9058a 0x149c29d85c908ca 0xb041f685110a82 0xee4251851d00ce) (w 0x69c0ac85dd02b6 0x140c1f884e90626 0x9642db41a7869e 0x83435682cf03e3))))) (q (q (q (q (w 0x9c413d81d905ae 0xada171c5110a82 0xedc1dc83bb0c66 0x6a4216847d05c6) (w 0xade1f885410392 0x7c2171c3bb0a9d 0x82416982cf002e 0x181c23e869d0ca2)) (q (w 0x14442e4842b085a 0x9c413d81a90a82 0xb8c1da83b7060a 0x14ec15b854706d6) (w 0x7c61a781890a4e 0x91412b81630921 0x7c60f88066856f 0x124412e807f0605))) (q (q (w 0x17ac1b582470242 0xb041f583ed0792 0x17740ad84a300ce 0x69c19081f102b2) (w 0x62427485110a82 0xd120d3c0e50a06 0x954277846505aa 0x1da20f8c5110a82)) (q (w 0x12bc32881210b76 0x1fc03c82d30922 0x151c15b830305fa 0x149c29d82c103e2) (w 0x17740ad84a300ce 0x140c0c483f103ea 0x13ba0f8c4e9069e 0x1d8433682a505a6)))) (q (q (q (w 0x7d62a483f1094e 0x124403f82bd0a4d 0x17ac1b582470242 0x128c03382c107da) (w 0x73c0ac85dd02b6 0x3940d381f10642 0x140c0c484e901b6 0x92c23240db89e6)) (q (w 0x74c16b873081cb 0x36e0ce80da82b7 0xefa0d3c07900cd 0xf242a383f705a6) (w 0x12441f581210776 0x177429e807f0582 0x11ec0d481ab02b2 0xdc0bb85990856))) (q (q (w 0x36c09585110a82 0x7c627985030312 0xbfc1f582d30d95 0x6a40ac85dd0582) (w 0x5dc2cc842b08f6 0x62406d812b0a7a 0xdc0f884f30a06 0x81403f801e83e3)) (q (w 0xb04031806107de 0x13c04f814900ce 0xdc0ac85dd0006 0x7c40e7813f0276) (w 0x7e0ce84f301b6 0x14442a085c50a79 0x13e0d3801f0a9a 0x8241ac83510a89)))))) (q (q (q (q (q (w 0xed41fd8369060a 0x36e2e482fc80c3 0x1ba09dc04f006d 0x9ec13882cf04b2) (w 0x181c03085270a76 0x15042ee81a90856 0x13cc25781870a22 0x153409d83b70a06)) (q (w 0x65c0a58563003e 0x15341ff83fb01e6 0x18609d853d003e 0xa9417e85c90a4d) (w 0xf342a585dd0ba2 0x14f403083bb078e 0x7c2a685110a82 0x4ec2578503030e))) (q (q (w 0xb6429d406189e6 0x1534030813b80ce 0x10f41804061803e 0x18401b413f85fe) (w 0x1fc170854680c3 0x177416085bf09de 0x149c0d481ab00ce 0x166421585110a82)) (q (w 0x13a42a4813102ee 0x12bc0a4c503030e 0x18400f854d009e 0x177431f406189e6) (w 0x3cc343414b8a06 0x52c1e386c307fe 0x153402784af0292 0x13cc00f80610256)))) (q (q (q (w 0x7c2a6813b006e 0x13e1e383fe803f 0x116200fc19d003d 0xfa415f83ed051e) (w 0x15042a385eb073a 0xe5a030c5430a22 0x15042a385eb0cca 0x69209dc5430a22)) (q (w 0x5640304149803e 0x52e0d48111023a 0x1c3405e82610ef5 0x7620bbc2550616) (w 0x69e1cf86010466 0x1d62a385eb00e9 0x95418586c102ed 0x64302873c82ef))) (q (q (w 0x1dac37986f90376 0x150c055830b02ee 0x14442a0862b0202 0x109c20d84dd09d2) (w 0x7c033852702d2 0xdac25c85468033 0x20c382417786d2 0x45413885470922)) (q (w 0x22c16983b3022e 0xfd41fc83050776 0x444056817708be 0x14fc31580fd0202) (w 0x106c28884bf0a82 0x5e42cc847b084e 0x149c29d80190a8a 0x7c26e84e902f2))))) (q (q (q (q (w 0x152c279814900ce 0x2bc2a240198a9a 0x151c248872f023e 0x91412a82570b92) (w 0x22e16d830105fe 0x12bc03e85270a76 0x14442a080190316 0x153400f84dd09e6)) (q (w 0x124200cc0670292 0x91408f84cd05e6 0x160c22b839105ba 0x40c2a38337064a) (w 0x39418283690166 0x1dac1b383630a86 0x1514293853b02d2 0x152c00c80cf01aa))) (q (q (w 0x153426e84e90a22 0x13cc00f814900ce 0x444059813a8033 0x167a056c0fd0202) (w 0x20c15e82c905ae 0x3f408f80ac822b 0x1f416d82c8815b 0x2b40c580c4822f)) (q (w 0x4542488117095e 0x14442a085270a76 0x81420e40ad89d2 0x158c38b80650792) (w 0x150401b82c102d6 0x47c12381b30a22 0x62c2cf81030a8e 0x124425780e506d2)))) (q (q (q (w 0x45408b876b06c6 0x1514293853b02d2 0x6405680cf01aa 0x153426e85110a82) (w 0x13cc00f814900ce 0x10fc0bb85448033 0x1cfc1fa826705a6 0x1664233847b0752)) (q (w 0x6e40ba8111084a 0x1f404540658262 0x1504032818b095e 0x129c293853b0a22) (w 0xda032c5490a9a 0x444059806102d6 0x109c20d80fd0202 0x13a4098817b09d2))) (q (q (w 0x62c08f81b880c3 0x45c08a84af0922 0x152c03085270a76 0x1534288854100ca) (w 0x18627485490262 0x1f416d872705fd 0xc141d7818b095e 0x5a41b1836706d2)) (q (w 0x153425385270a76 0xe4a032c5490262 0x180c19a85eb023e 0x107c1dd842707ce) (w 0xc3c0c583af0642 0x12bc2488369060a 0x4541b1859f06ce 0x14ec0b48703022e))))))) (q (q (q (q (q (q (w 0x1514032854b0a4e 0x4c403080cf01aa 0x150403380190a92 0x137427484f30a22) (w 0x660a4854d003e 0xda00fc0830eed 0xbf2030c5270872 0x15040304065854a)) (q (w 0x52403380190a22 0x13c17684ae8033 0x1aa027c185030e 0x1302030c637005a) (w 0x1512035c16502ce 0x3c41b1408b8b4e 0xf9421540ad81d6 0x1c3a078c1ab01d7))) (q (q (w 0x3f61cf83a10706 0x1052080c1110829 0xf7209dc547023a 0xce421a832303e6) (w 0x12c097822506da 0xb7c39f83f5050a 0x121c23e8589044e 0x10b421785830c0e)) (q (w 0x1372025c3070856 0x1592097c0190346 0xda407881110236 0x140c279818900ce) (w 0x11ec1e2841681e3 0x166408c811308a6 0x6240bc8771084e 0x132a078c0f101aa)))) (q (q (q (w 0x103421582450b06 0x47419b83050e36 0x39408185470ca6 0x44e2a685110a86) (w 0xc2c3b580610375 0x5a4293853b0226 0x140c27985110a82 0x4bc07c854b00ce)) (q (w 0x80413e844e80c3 0x134c08185ff04c2 0x149c29d80e504aa 0x153427985110a82) (w 0x101417741138626 0x151c08e836b0e36 0x140c27985430226 0x4bc2a5854d00ce))) (q (q (w 0x3c2089c0610a8a 0x13cc28184bf0a7e 0x35408983210276 0x15340c480610a8a) (w 0x4bc2a5850309e6 0xb5439782fc80c3 0x5a4293850d04aa 0x13cc033853b0e06)) (q (w 0xc141d282ca81e3 0x121c29d851502d2 0x1c6c24f842b05a6 0x6240788547023a) (w 0x4bc28184f30a9a 0x152c03084a70a92 0x1b5c0d3830281e3 0x98c251807f0602))))) (q (q (q (q (w 0x151c088849102c2 0x35c38d82a90352 0x14fc28783070096 0x62428884bf0a82) (w 0x128c15d82fc8097 0x7d40ec816105aa 0x149c29d815b04aa 0x62428885410392)) (q (w 0x3c42a2804b0a86 0x4bc0308549094e 0x140c033854d0a96 0xdc438d404b89e6) (w 0x12c2a3811d06d6 0x18425380f10a8a 0x15340c4854b025e 0x62025c50309e6))) (q (q (w 0x13fc1fa40618346 0xd8c1b4839301af 0x10c4067847d0c06 0x47438d8771085a) (w 0x3942cf81030a8e 0x3c60c485110a82 0x2dc09980ed0981 0x2de185876b0de6)) (q (w 0xbf419a86ab0bd5 0xfe41dd82d307ce 0x33c1b1836907ea 0x166423e860302f2) (w 0x40e215842d0862 0xdbc081814b0e35 0x14ec0788321016e 0x18426e81690a4e)))) (q (q (q (w 0x62403385110a82 0x12c28184f30a9a 0x35420440b78032 0xae433a80fc81e3) (w 0x3540c485b081fb 0x16e2081c54d0a8a 0xe7c07e832101ca 0x12442a3826300ea)) (q (w 0x1c6c1548111023a 0x14442a085270206 0x18426e854d0a76 0x140c279804b016e) (w 0x1e409f404b80ce 0x61c0b084af0946 0x15040d581ad030a 0x61c25740758a22))) (q (q (w 0x1ac2cf8410816f 0xf1c361869706f2 0x3f616c85110a82 0x17a2078c04f01e1) (w 0xdfc1c0859f00d6 0x1302081c5110a82 0xe7c1cc80ef0192 0xfec0a7852704aa)) (q (w 0x3be16c80c98802 0x10fc1ae83ad0dcd 0x149c1fd81690e72 0x6ac21585910116) (w 0x6140778547023a 0x137429d82d90802 0x19c28184f300c2 0x3ac03a408b8096)))))) (q (q (q (q (q (w 0xf8c0c286d481d7 0xe8428583350d16 0x128c0b080eb0222 0x95427782a50576) (w 0x13cc28885410a4e 0x14ec16c854b0a06 0xdfc03084dd00ce 0x22c02583730a8a)) (q (w 0x16fc03c80b681df 0x58421984a30356 0x1504177845d08c2 0x1dea05bc11d0a22) (w 0x15141bc86890e5e 0xe5412282fd01d6 0x150c03a84310c06 0x13cc2888541016e))) (q (q (w 0xb6404583690a96 0x47402580670a76 0x137428180ef0a8e 0x322030c52700c2) (w 0x167c06d40758206 0x1b0c1fd815b07a2 0x22e16c85110a82 0x3942cf81d701b5)) (q (w 0x2de16c85110a82 0x167c3ba864b07d5 0x3f410b843f00d6 0x14442a0837b06f2) (w 0x1a9a035c08b05b2 0x138a027c04f01e2 0x13c0ad83110e22 0x47405b806b0a8a)))) (q (q (q (w 0x68c26e80750a8e 0x18429d82d90a4e 0x13cc28885410096 0x12e03385030032) (w 0x13e06a80c50b4d 0x136026829500ad 0x3e059800f064d 0x15e000800300e1)) (q (w 0x71400681c10375 0x1274057849a80c3 0x123a035c48b0932 0x1232038c533023e) (w 0x1d641504075863a 0x22e19081e7049a 0x1672057c31b0659 0x2de0f386610382))) (q (q (w 0xf5c1c2828b086d 0xf5a062c3ff0802 0x1482064c6450966 0x79c2de839f045a) (w 0x1360a8804c81b7 0x722072c0f90a0d 0x72c23240eb83a2 0x3c6172865a81df)) (q (w 0x36207cc1d10ce1 0xe6c2d740898112 0x3f608b806681b3 0x3c2081c11500cd) (w 0x7f407c40f1879a 0x44e0c5804e81f3 0x164a027c11f009d 0x8fa08ac2dd08e2))))) (q (q (q (q (w 0x992083c363020e 0x95435141178b52 0x10fa08cc1e70446 0x1bdc191411b85b2) (w 0x4ce0b0858a825f 0xee209dc5a903dd 0xa209fc13704f6 0x133c0ec40298062)) (q (w 0x75411686768063 0x526290823b039a 0x2fa0a5c1610b41 0x7ec03140bf8bfa) (w 0x4941cd414f83ee 0x17ba092c0a1014a 0xee20a8c02f004e 0x17ba029c05100a6))) (q (q (w 0x59610c803f0cba 0x59e03382af0df9 0x3f4025416b8a76 0x1504293819f07a6) (w 0x5ac0b380fd800e 0x5ae13885c882cf 0x10c423e80d701f5 0x6341b581ab085a)) (q (w 0x15142a48307023a 0x35e2a184af0a8e 0x7641ec86b5045d 0xf4a0bbc067077e) (w 0xc7c0bb8073033e 0x9ac0f286b305fe 0xa7c27682a1058e 0x19c00380fd055e)))) (q (q (q (w 0x67c02b40fd82ce 0x8342cf405781fa 0x67c0cd804a81fb 0x76420586628097) (w 0xa8418f826b03ca 0x1c02582af053e 0x14ec02bc05700ce 0xa840f4852882cf)) (q (w 0x19c02b8167055e 0x17243af81d880af 0xdac08a4167800e 0x175403983d282f3) (w 0xf6c10f871f0802 0xa9c156867b0cd2 0x139433e81350bf6 0x19c13a84ed0282))) (q (q (w 0x12c02b80070002 0x5061068016826b 0x19640d785c903b2 0xb642e9804b000e) (w 0x974132417b80ce 0xa8417e826b03ca 0x1c033867b086e 0x14bc08a8532830f)) (q (w 0x136c0cd81290c9e 0x1a2c1dd81a30a6e 0xb3c1e9807b00e6 0x8c411682a50602) (w 0x74c37383690d6a 0xb642e9817b030e 0x4d4025805700ce 0x3ec23a417b8626)))))))) (q (q (q (q (q (q (q (w 0xcdc2c9830706d6 0x15d42b98579098a 0xa742bb856f0ae2 0x3ee15280670cf6) (w 0x1c07d824b0281 0x1964189813500ae 0x12c0f482a100ce 0x9ac37f41878346)) (q (w 0x19c33d829f0542 0x47408a41a7800e 0x14cc137853906d6 0x5e208ac2a50a62) (w 0x14cc137853900e2 0x45409486930a62 0x14e208ac067054a 0x1ac29884f102c6))) (q (q (w 0x66c07281290556 0x45417e824504ba 0x15c29b800700ce 0x136c29781d30a5a) (w 0x14b40d382d70346 0x12c033817b030e 0x1ae0cf8313026a 0x10840d3819b0249)) (q (w 0x1ab412a81a3041a 0x171a072c0670096 0x96c11683a30222 0x1834247411580ce) (w 0x45416783d300f6 0x74c00382d70e0a 0x4f208ac0670a5a 0x17c0108157013e)))) (q (q (q (w 0x45200dc0030036 0x6c05580b50696 0xa641e9807b008a 0x4a438f82cf02c2) (w 0x66c0cf867709a2 0x96c0e6853709b6 0xc4c09a875b0e0a 0xefc15884a100ae)) (q (w 0x14b40d382d703a6 0x3940258067000e 0xcca00dc1a300d6 0x1b740f682750622) (w 0x6e025801b0176 0x9d436485fb034d 0x85c1b2402180ce 0x29418e852d01c6))) (q (q (w 0xcec109837c808b 0x40338045034e 0x12c00d8021061e 0x19c2e4801680bf) (w 0x67c02f406b800e 0x67c09e405f8346 0xd34066809f02ae 0xd8c05680e2813f)) (q (w 0x176c0cf81a3073e 0x69c109809f013a 0xcc413582ad0636 0x2ec36e86fd03da) (w 0x12c00d802100be 0x1c001800100ce 0x8629d801b80ae 0xa7c150826d0dfd))))) (q (q (q (q (w 0x17e00380670cf6 0x5fc2ab81330949 0x156c0cd81a30252 0xf0c32c855300ae) (w 0xc33e828100ce 0x7a415082a5035e 0x276010801b0a52 0xc0d782810cf9)) (q (w 0x7a40a4409f8a52 0x15c02f825b0a52 0x19c04e80210036 0x14b411086ac80bf) (w 0x6000806703aa 0x6c000805f013d 0x1d202fc09d0042 0x1d2c33d8319014a))) (q (q (w 0x14a40f482550e6a 0x67c00d80070346 0x27402f80670042 0xcc4066815680bf) (w 0x2ec29482230762 0x1bf4153828103da 0x1b74001801b00ce 0x36a03ac02100be)) (q (w 0x42ed852b018e 0x14a41858067000e 0x66c0d181570472 0xa0403a83330762) (w 0x1bf40f682b1054e 0x8402f80bb0dba 0x19c00180570036 0x6e0a881648003)))) (q (q (q (w 0x17d2010c4830955 0x1794134809105ae 0x4fc2fd800100ce 0x404a82750772) (w 0x12d4336405784ea 0x19ec14f40218042 0x15c0e283130d92 0x12c13a85fb00ce)) (q (w 0x13d4027849280bf 0x113a027c55509be 0x19aa03ac5c90d66 0x13d204ec33702c2) (w 0x1f4041804f0852 0x165c2ad409f80ce 0xabc1dd830503b6 0xedc1dc82a3054a))) (q (q (w 0x19c09b82790e8a 0x13e0278556815b 0x8ea05ac1330251 0x76410880bb8532) (w 0x19c32c85e504da 0x155c05684c30aa2 0x402f853b0aa6 0x19c2e082fc819b)) (q (w 0x13c25a84f481c7 0x8fc0cf803f0072 0x844173819b0252 0x2b4261826d03b2) (w 0x38c00085530aae 0x19c32c8551019a 0xe602f853b0bca 0x68c094813309bd)))))) (q (q (q (q (q (w 0x156c027c4a50336 0xa7c15282af0562 0x130c033873d0072 0x14ec2a98557015a) (w 0x9a201cc00100be 0x33612585c904da 0x19c13682990d6d 0x66c05a40e58bca)) (q (w 0xabc158855b094a 0x1a94072829f054a 0x8ec11f8363007e 0xe4189821b0052) (w 0x196400080ad0986 0x154406685570aa6 0x19c02f853b0bca 0x152201cc05f0a52))) (q (q (w 0xdac22e405f8c12 0x2d60948161015b 0x26004806d0569 0xffc2df8079032d) (w 0x55c064819f02e2 0x174c02580390336 0x264048809b011a 0x19c16c85cf012e)) (q (w 0x1aca046c001097a 0x23415781d70b92 0x173c0258001097a 0x23603382d90ba6) (w 0x1dd404a820d04d1 0xb642e9808d04ee 0x236033804b0002 0x25e1b4816108b9)))) (q (q (q (w 0x1964008820304d1 0x137c04b86e68133 0x156c0cd81290346 0x74c2ab85530072) (w 0x92c17e82b1094a 0x14a432c85c10132 0x12c03385510022 0x170404c824b0d66)) (q (w 0x154426180110cb2 0x4033808d0a52 0x99c357408d8096 0x1af411383dd03b6) (w 0x12042c184870b12 0x25e19b830708f6 0x66c0cf824f0251 0xdac1de809707ea))) (q (q (w 0x4009847909aa 0x26e11b82ca8027 0x1acc064c5c904d6 0x39603382af0b9e) (w 0x39416a865907b1 0x12f400984bb055e 0x19c2358413037a 0x23402580390002)) (q (w 0x15e430485768027 0x15bc2b985750ae2 0x456104820d0132 0x1dd416b81a301f5) (w 0xa9415782ad022a 0x4413b85e3012a 0xe400080670026 0x1562009c08d0096))))) (q (q (q (q (w 0x3ee2ab85530c12 0x137c0cf809f0169 0x12940d180b58aa6 0x92c18082fd0562) (w 0x19c29485510132 0x4562ab804b0aba 0x137c0b0811d0b55 0x12940cd81a30252)) (q (w 0x12c03382a50562 0x15542ae85570aa6 0x2d403f823c824b 0x18540d1823f0086) (w 0x92c2ae8557024a 0x2342aa81150456 0x154400084c30132 0x19c02580130a52))) (q (q (w 0x156c15783d88087 0x196404c81d30086 0x4c29485510986 0xe40008067011a) (w 0xb641c640138096 0x23c07681cb0b9e 0x12f410b836706ba 0x46c329404380ce)) (q (w 0x10c13b86c9012a 0xe4187800100ce 0x6ea021c0130096 0x264107819f0346) (w 0x10c29485510986 0xc3c00080670026 0x108a009c04b0072 0x17d4167826b004e)))) (q (q (q (w 0xb642e9800d0432 0x3cc062402780ce 0x9ac37383890146 0x10e03382d90d32) (w 0x68c094813309b5 0xa9415884a10336 0x14dc02186e70d6a 0x14bc03382d9001a)) (q (w 0x404a826b0a66 0x12c01c8013004e 0x1acc09d82a0811b 0xb64013808d061a) (w 0x4c025800100ce 0x15e40b184f8804f 0x172424b85730ae2 0x199c094824504ae))) (q (q (w 0x1b400680670336 0x12c2fa82cf04d6 0x2360098219004e 0x15dc04cc0970c5d) (w 0x15d42b88579098a 0xfca05ac56f0ae6 0x15d42628577012e 0xc7a04bc57906d6)) (q (w 0x15cc2b88097055e 0xb5432c81d90ade 0x19c04682d305ae 0x4c006804b0072) (w 0x854165408d804e 0x1a741838534818b 0xdac1c884570c0e 0x121c133822681db))))))) (q (q (q (q (w 0xe4410484570596 0xdac19b83bd01da 0xf62076c5350a62 0x3b429b80f90dd2) (w 0x14b403382fd048a 0x3b629c85330a5e 0xef411386210b25 0x19c15282af0a6e)) (q (w 0x25413380ed022b 0x14e4299804b0002 0x14c401c8535004e 0x26208dc08d0a5e) (w 0x118c1134099877a 0xa0c316412587e6 0x3416b81d90cf6 0x14b403382d50026))) (q (q (w 0x46c16980990a6e 0x14e429880390a6a 0x12c2978533004e 0x18c41674027811a) (w 0xc3c03382d9011b 0x4c013821d0072 0x874187808c8237 0x23600980270072)) (q (w 0x232010c1610041 0x46c009821d0dc6 0x9e0138039061e 0x7c03e819b0109) (w 0x172418081330252 0xa9415882a7094a 0x155c2a98013001a 0x14a40d184df0aa2)))) (q (q (w 0x9c2ad80670096 0x9a40c286e0803f 0x160423084330356 0x17240cd81290912) (w 0xbf412282570496 0x154c009800d003e 0x14a40d185510aae 0x9c2ad80670096)) (w 0x1544009800d0b82 0x12c01385290cb2 0x1f80ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499271),(2,1026919682631073927),(4,8929210537655118815371),(5,1053941280395296874),(7,3837386676579804250159),(9,131956831871114),(11,114363102478471),(12,14362820790),(13,601708380407960443194759536774),(15,1139547061274591415),(16,5111627780967554304285267760521241),(18,544755279439118145865691332752),(19,131956832166071),(20,114363102224523),(24,5132063720829625326867595944067266),(25,8744666513181148037259),(27,14362787992),(28,133606770786487),(30,117659489411215),(33,42041866003515193292211601027133702338),(34,71032841529079147781275786),(35,1026919683100868776),(37,1753271),(38,134700644655253),(39,65893209361941939115319384),(41,133605830647955),(42,134704335896755),(43,8966153571996649840823),(47,4908873000203914869341479735328842),(48,129205704016046),(50,123709823778905),(51,224),(53,1026937277166207111),(56,1080977169930657839),(58,343045005781626944531253795080711561666754),(59,1094495120404390089),(67,196819561537571),(68,247606446115881703097323814922),(69,9150666051479267893455),(71,873792345753075846),(72,873796743799586950),(73,124804368777350),(74,1035946125889749126),(75,5111781311528168159257930807173212),(76,532352000289206517292780544092),(77,66499000725604620499034319),(78,36574175471417937340268569),(79,579421831964007943593706627185),(84,1139539913039519931),(86,309521583996834513705014591535),(87,127008962789574),(88,13208413748962376736809),(90,5111781311528574073260274955771996),(91,69823878775441777262977166),(93,8006855317922267128010),(94,8523413684433464967302),(95,8892366585803186692230),(96,100067437764751),(97,1121523315976634537),(98,990912328639291531),(99,7084382987553988771984),(100,4624946529149260003388298331021506),(102,73450656270314461604733122),(104,8412683688093700161730),(105,8486488680436113498246),(107,338961451468484933650667494018718343110703),(108,72846340956976084891861126),(109,596757829619378413292138127536),(113,9335079440773289672898),(114,9187505490383374835919),(115,321265438430319699119964784956359499186314),(116,41875732793879927379801613684080050376),(117,9298244509318174744777),(118,41875590804630883204635691627377778894),(119,8486488679886492393677),(120,76473524289237686672859340),(122,175934745837624),(124,1135044011537080521),(125,4908937404823839196400982357114954),(126,616563056637858651561319293122),(128,797172872199397418),(129,75264044972710408549310609),(130,1085496716705767594),(131,71335294263840300300902575),(132,1099011913835307155),(137,4612167936026331176989),(138,4401815260473597109662676773822546),(139,8855405544213260632208),(140,596756922740577786780485795984),(145,1094498968963571890),(146,309520072913351477514585473106),(147,1080969475564880016),(148,1572928),(151,13208841652500031135842),(156,837769598330101906),(160,986402681496641671),(163,116560246309013),(164,614091105900292572028834799814),(165,13688029102024979652633),(167,905332938857717908),(169,113643491678315715204898855),(170,31133455732197912253710374),(173,8929237562002467578061),(177,37783101309046965024546833),(179,68917073707743966403870855),(180,15772336331),(181,601707776166434084964129169602),(187,338961451265645979311364807201316941611196),(200,1139547609687875765),(211,1026941125993791623),(219,196819561537603),(227,1040450824827379878),(235,9335174029561080512725),(261,1026942225505468625),(273,1040455773166624934),(275,13651113095330943262802),(286,14832304152),(292,13245307242607689793592),(294,125908511481958),(297,1085485721589465289),(302,8412728724089973784721),(308,8412728725739308441804),(319,1089988771796639890),(321,15638126793),(345,1121514518809747640),(349,8412728726838417309849),(356,9187505490382569357472),(366,13577348635934797389872),(367,13651113095330943262770),(371,68917073725758914401157277),(373,133605831155925),(376,9335169527061367455961),(378,1135028616763613340),(388,1013423729370775712),(391,16242229475),(392,16242262243),(393,15705358563),(395,20771641895413477735217448007477035042),(399,16711983320),(413,1058469622188712090),(415,1058466322915647630),(417,37783212016548400826384432),(418,5111783787106199801156788100366530),(451,1135039063399416012),(452,1080994218401956012),(453,76171219020335037466517712),(454,1135039063399170220),(480,990912328639144093),(481,123709488152729),(490,1121515068766748853),(492,5111783787408652626005325860470984),(510,35063091988392191936053318),(513,1139544861982810317),(515,3547451),(517,1121520016703463627),(519,37783396497488939070218265),(522,292766964349526058),(524,68916926151810173283926210),(527,1414193508939948087),(537,3547457),(539,8634067138824709456076),(541,111230510447942460804562992),(543,1058466873409683663),(544,1026942225639629000),(545,1026942225236975816),(547,4612208486566060294173),(548,9298280542513911234761),(550,3023211),(551,9298276039463033012434),(558,36574175493948579860906031),(569,3039547),(574,3416445),(575,68917073748282960456048834),(579,3383667),(580,864786795631353905),(595,1135040161366614133),(596,544759813427198308464242081834),(601,134704671678677),(602,1134992872366907451),(603,8154447287659701821638),(606,113259496685702),(609,119856566452358),(610,1135043461781430389),(612,1013430327111753930),(614,8486479672687237652682),(616,5111781311226121239412233716981960),(617,5111781311226121239412233716990152),(620,9335151511563212128460),(624,69521536640073127620591777),(625,5132066196407620016681475903127746),(631,1085491220020134095),(635,1026942225505468620),(637,136903225057464),(638,66801232180508277658476742),(640,75264635363109006095352008),(642,34155991790795352554471462),(644,37782916841616125345742908),(649,299615645461891766541166698513),(652,133605831188693),(653,1094495670428459155),(654,133605831123122),(655,70730683825120790760251596),(656,8634058125577939419334),(657,120960976576587),(658,76472970819351584162988192),(704,911181903773496907051444265040),(705,3383655),(706,74962256293719262832951494),(707,6530931122447393611910),(708,3449209),(710,1441214007528062993),(712,3383599),(713,13872496542763753201752),(715,36574286196931022469922886),(717,1026940026280878283),(718,68916778559838786648817806),(719,9187505493132019597506),(722,1441214007528063023),(723,1360145915297792047),(725,309521583996834513706558095408),(729,68917073743779359821660314),(730,1085491219751624864),(731,117657543196806),(734,1040449725382910154),(736,9335079445721964413122),(737,1094495120471548102),(740,8412728724089973891266),(741,1085491219147604166),(742,64080595611984007657504902),(743,14765744323),(744,4464634531777360658488),(745,16980418780),(748,3547439),(749,8892357587952331268290),(752,41875712501564385193265023557654118603),(753,120411020517523),(754,1761475),(758,7674777888649368436870),(760,564568667813843078033297686688),(761,8412728725739107090635),(762,990912328639307915),(763,13208413754460270542886),(765,16309330130),(767,9298244509318241714380),(768,132505715417264),(769,3481969),(771,3383659),(772,309521584070648513799190675530),(776,3800322043949963665425),(779,1670897591410032720),(781,37783396497499936804012088),(786,132506990542897),(788,13651153631026661179442),(790,76171514204269013838307544),(792,129207784136843),(794,1058466322848465038),(795,129207784038539),(796,13872496541113814548536),(798,139104060407925),(800,139104597278781),(802,1117027414004408500),(804,990912328639144083),(805,1103514963975757970),(809,76171182131347190535807180),(811,118761685901513),(812,123709488226505),(815,13577366650333239574576),(819,114363102093451),(820,68917073748282960992862402),(821,4169432579004432842800),(822,4612208486566060326968),(823,1878069771875745884),(827,74962293209726508034818248),(829,8412728726839155589314),(831,37783396492985340583673906),(832,13356465095208189386826),(834,76171514204269013838266580),(836,1058466322915647686),(837,1139544861244612796),(838,136905573990569),(840,851278746333962378),(842,136904298914002),(844,70730278001252019864174786),(845,1441220604597829661),(846,13356005721448725102666),(849,7674777888649368625296),(852,299616552525281457371286798416),(856,616567892894588977933727752392),(857,1121520017039089872),(858,130307229155533),(860,72846488431799447537066040),(861,1139540462862344379),(862,13208413754460270772294),(863,990912328639324365),(864,1040455772696862855),(868,1058469622188753101),(873,133605092802707),(876,1040450275608510671),(877,4464634531777360658457),(878,127008023134343),(879,238048629981240),(881,9298240006267967611082),(882,76171292834334579537576138),(883,9335169527061367455956),(884,120411020517589),(885,1058466873409495179),(887,1121523315976626377),(888,132506990485703),(893,1139540462862295195),(894,127008090284167),(896,8929215044004330766538),(900,72846193360509896198996128),(901,9298244509318174605513),(908,1441220604597854264),(909,1441220604597854256),(910,819754100241686674),(911,130306826453197),(913,114363101438023),(914,623994928667413969166757707983),(922,118761685901447),(924,1103511116020621519),(925,5132063721132041249219137427275970),(926,1058470171206344843),(930,133605160050835),(931,1094495119531794579),(932,9298244509318241714379),(933,1058460275534569670),(934,70730204196260227071967433),(935,8634058129426297249993),(938,127008090284239),(940,74962256293719262833090758),(941,9335169527061703000269),(944,37783396492985339442855992),(946,1121523865061171361),(947,75264044999737504878420162),(950,14020088505352482938909),(953,73148683047312037668110543),(954,120960977551507),(956,1360149213027319825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s878853,get4 s878853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s878853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a046c11f0925 0x12c03382a50562 0x9c2ad85570aa6 0x63403c84b0809f) (w 0x122404e81ab094a 0x1184219819b0252 0xbfc12282570722 0x14a403381a305fa)) (q (w 0x156c027836b066e 0x155c00f855d0aa6 0x262027c0270aaa 0x7c027855d05a6) (w 0x155c2a9804b0ab6 0x9c2aa80390ab2 0x75c2e480e2803f 0x12cc1ec404f80ce))) (q (q (w 0x7c15786b1009e 0x19642a88013001a 0x9c033804b0a52 0x1541ff401f8072) (w 0x6ac0ab818504d2 0x14140ac84330156 0x122419b845d08c2 0x66c2ad81290b02)) (q (w 0xe3426f85c103ae 0x37c07081db0cf6 0x92c2e4803306d2 0xd9c121824504ae) (w 0x1cf431b863106ba 0x154432c801f0436 0x9c2a985290aae 0x19c0258013001a)))) (q (q (q (w 0x165a009c039061e 0xc1c304801f8e46 0x9e2ba8571098a 0x15e4262836b0d51) (w 0xa6a019c3370ae2 0x130a01cc1c3037e 0xe4202ac00d0022 0x89a03cc351089a)) (q (w 0x155a04ec36b0c2e 0x1914345408d811a 0xb6417880a301e6 0x2ac3b983888157) (w 0x19c0ad82d905e2 0x37e07c82648157 0x167c27081690bc1 0x95407785410a22))) (q (q (w 0xc2070c53b00ce 0x173c077c2a7055a 0xb642e984ef0d66 0xb2a079c06704aa) (w 0x46e03385cb0532 0x4ce268831b0e91 0xabc15682f90236 0x4d6079806704aa)) (q (w 0x76412981dd096d 0xb542ff831b026f 0x4d4277803905ae 0x4d6079806704aa) (w 0x4ee03382f90235 0x7642e683190e79 0x4ec2f184ef05ae 0x18410b82530992))))) (q (q (q (q (w 0x68c12a8001026a 0x4d6009819f00ce 0x4ee2ff831b09a5 0x19a418c873d0089) (w 0xab416b813b00c2 0x4d42da8301055e 0x19c0d1825501e6 0x116009804b033e)) (q (w 0x18612a82af01dd 0x954030865901c5 0x1544025801300ce 0x13d2071c00100aa) (w 0x1d842ac40ef833e 0xc4c0a4829900ea 0x19dc0b083750466 0xab433d855b094a))) (q (q (w 0xa9415782b1054e 0x15742a8806704aa 0x19dc119813a80eb 0x1a52079c14903ba) (w 0x4041cf41358512 0x3cc09a83450d6a 0x154412a855501aa 0x1d427781a309be)) (q (w 0x38c2ae80ef0312 0x4a4022800100aa 0x19c009804b0336 0x19dc1ba84188203) (w 0x13bc2a882550cb2 0x1574077818900ea 0x114000805501c6 0x4c025819b0252)))) (q (q (q (w 0x17b209dc10100ce 0x19c0ee82f500f6 0x4f62c3839e80f7 0x1ad4082c105047e) (w 0x4d403d81d90816 0x16d427781010276 0x1574077818900ea 0x1142a8805501c6)) (q (w 0x40d1819b0252 0x12c009806704aa 0x4cc1008748808b 0xe6203ac4cd042e) (w 0x149a03dc31b063a 0x1b416740e3808a 0x52c113406d842a 0x1c7c0cd82670252))) (q (q (w 0x1d840c484f081df 0x40629a853902c2 0x15c29a83bd01dd 0x14e41ba83130a62) (w 0x19ec25080310cee 0xa9415882a7055a 0x4c35982fd0a6e 0x34297852d00ce)) (q (w 0x38c29480d3097a 0x252018c001008a 0x14a4071800104ea 0x51c0ab4057808a) (w 0x17fc1bb80c7029e 0xf0c14186f101b2 0x4a4010823d00fe 0xef40cd81a3017e)))))) (q (q (q (q (q (w 0x15c29a84490a6e 0x764009867b0606 0x3429682d505ae 0x407180d3097a) (w 0xb6429c82d305b6 0x11429480670062 0x19ec3744021833e 0x34c25e800d0bb6)) (q (w 0x114000852d0a52 0x4c010825b01c6 0x199c167401380ce 0x2bc3ac40218432) (w 0x1160e080fc8063 0x15e18886d30125 0x2e406d80490231 0x15c2c287090446))) (q (q (w 0x19ec220820d0e96 0xac3aa82af055a 0x16f40f382410382 0xc840008067049a) (w 0x13c2015c04b0026 0x14c425680710226 0x9dc32440718a72 0x12f2036c06d097a)) (q (w 0x1612006c00d0022 0x4613a82990622 0x4a41dd81850db5 0x1c7c0cd83fb0802) (w 0x181c340844e80ff 0x136c2d2842b0202 0x1b416581a30412 0x3433d807f0a72)))) (q (q (q (w 0xa94153852d0002 0xac4250853702c2 0xac025806705fa 0x14c4008819b0252) (w 0x14b415685330026 0xac025806705fa 0x1cec08081288023 0x67c36482750336)) (q (w 0xab433d84a10022 0xbf415282b1054e 0x14dc296804b00ce 0x46000802b001a) (w 0xa8204ac0c5086d 0x2e60ec80af83c6 0x2fe16b82d50cf6 0x19c296800d0022))) (q (q (w 0xac02580130002 0xd042e1862c8023 0xb5c16a81d903c6 0xc7c359803905b2) (w 0x4c0338011055e 0x4601585290096 0x67c094840f09e1 0x1d6c29c83bd0336)) (q (w 0xa9435985370a6a 0x1ec000800d0cf6 0x4417e82b10942 0x316015804b00ce) (w 0x113c3a4832b00ad 0x1b2403f82cb012a 0x19ec25080c504ea 0x14dc15282b1054e))))) (q (q (q (q (w 0x1ec02586b305fa 0x14a4008801300ce 0x2fc000802b001a 0x4403d8529001a) (w 0x4033804b0056 0x1ba40ec40118026 0x96c33d852904be 0x14b42938001001a)) (q (w 0xae008806704aa 0xabc33d823105e1 0xd8a03fc2ff00af 0xda410e82cf005a) (w 0x180c32f83950a62 0x1c6c2f18431097a 0x914000806705f6 0x13c429485270022))) (q (q (w 0x66c094811d033e 0xac29981a309b6 0x12841de840e812b 0xa9415782b10a6e) (w 0x149c033809505fe 0x13c40cd81290a6a 0x115c21d4095833e 0x169c20a8591030a)) (q (w 0x474122853101aa 0xd8c35a8116817f 0xb3c135802d04ba 0x12f405f821d0596) (w 0x4403382fb0bc6 0x34294852d0a4e 0x4a401585330002 0x136c0cf84f10336)))) (q (q (q (w 0x1fc04a85390346 0x4403380950a72 0x4006852d0a4e 0x12f433d85e28057) (w 0xb34165802f0452 0x44033802b04ea 0x34294852d0a4e 0xb5405c402b8002)) (q (w 0x3401582f705ae 0x19c293852d0a52 0xae00880130002 0x1fe2a3811f0921) (w 0x172433d826b0db1 0x19c008824b0b9e 0x2560098321049a 0x25402a867b0541))) (q (q (w 0xc84000824d03ce 0x44015824b0026 0x4a000c04b00ce 0x4403382f70eaa) (w 0x14442a0847e8027 0x4403380130a76 0x139c000c0010056 0x36003800c8023)) (q (w 0x1282009c29f0a4d 0x149c03382b100b2 0x20c094402b8022 0x19c01582fc8097) (w 0x1b40f685848057 0x2562968527039a 0xbc4133867f0a71 0x166c118815f0596))))))) (q (q (q (q (q (q (w 0xa9c33d85370942 0x19c15282af0562 0x4429a852d0a4e 0x1afc34c40b9801a) (w 0x1c40ce84da817f 0xfc40b1812900fa 0x176c2998531048a 0x2fc135825d091e)) (q (w 0x19c006852d0a4e 0x1ad4021407182e6 0x107a021c0670dce 0xeec0c283a908e6) (w 0x76435a84030802 0x1f609880670dde 0x7340bb8185083d 0xeac234840701a2))) (q (q (w 0x10c03e852f060e 0x2e417f80710a72 0x14c400885350262 0x9ac2ed82670622) (w 0x340338527017e 0x14ba038c52d0056 0xabc08a82990062 0x14cc133852700ce)) (q (w 0x78c0ff832c80fb 0x176c293809503b2 0x256296800d00ce 0x25406f86fd00d9) (w 0x14d41f8807d01da 0x9742ed83110a62 0x14b429380bf04d6 0x13c4033800d0056)))) (q (q (q (w 0x1bec167407d80e2 0x1bbc0ec82290d6a 0x34296852700ce 0x5b400e8062812b) (w 0x64c0268085000a 0x1ac416786bb032a 0x8a435a806d02ee 0xbfc12e85db039a)) (q (w 0x14b4006802b00ae 0x760c880670a4e 0x1634026c1990251 0xeec11384690866) (w 0x7fc27d83e702b2 0x254297801d03b2 0x1f429c80570086 0x14c429a807109e2))) (q (q (w 0x176c29982670622 0x2fc135825d091e 0x34015852d0a4e 0x17643bc401d80ce) (w 0x33c06e847709b6 0x123c1b184f107c2 0x4c41de815f0a66 0x12842ed825d0462)) (q (w 0x19ec05c859b0a6e 0xa9415782b1054e 0x14d4296852700ce 0x74015800d0022) (w 0x19c37485da8087 0x18e006852d0a4e 0x1ad425480cf06c5 0x4a2036c0670452))))) (q (q (q (q (w 0x57425080718102 0x1f6008806702be 0xef4098806d01a1 0xcec0c18362812b) (w 0x69c03382290d6a 0x25427886eb097a 0x9dc00885350a6e 0x74021801304d6)) (q (w 0x34015852d0a4e 0xb437e808e812b 0x1ad419d83d906c6 0x25406f80f90452) (w 0x4c13b826b04ba 0x149c033804300c6 0x74015800d0a5a 0x18f4036402d87e2))) (q (q (w 0x4c406880670d6a 0x4c13580110a6a 0xac016853900ae 0x74033852d001a) (w 0x69c25e40438a4e 0x10c27886eb0152 0x14e402b801304ee 0x19c015801d005a)) (q (w 0x76006852d0a4e 0xffc0c2818f01e9 0x10cc2c483df0776 0x19ea015c46108b6) (w 0x15ca016c1c1041a 0xb2019c56f0066 0x10e033811b00f6 0x15cc2bc80270aed)))) (q (q (q (w 0x19c152802d0ade 0xb2a013c3110116 0x1acc01380638176 0x9e00e804300ce) (w 0x9c2e9802d00c5 0x10fa013c01d00ce 0x7401386890532 0x13a2013c06705fa)) (q (w 0x1b0407040438002 0x1b02031c5b70622 0x17c2a1406d8622 0x16dc031854700da) (w 0x173c2cf854b054a 0x15142a6854102b6 0x17d40338301004e 0x18e1658209003a))) (q (q (w 0x18a036c0010031 0x18e013806d0c92 0xc60fb870b0061 0x150c03a805f0a8d) (w 0x1c0416182090062 0xaec1528063050e 0x56c2e7859f0a96 0x15342a08067003a)) (q (w 0xc601385450622 0x59a02fc7730039 0x214345803b051e 0x1b40cc83c102fa) (w 0x17c01883010576 0x1504033815b0b9e 0x18e166801d004e 0x18c2db86490031)))))) (q (q (q (q (q (w 0x7401380210002 0x12408585ec80c7 0xc0fb86010482 0x18c143827f0586) (w 0x17c01880ab0602 0x15042e782bb0b3e 0x19c00e802702b6 0xca001c06705fa)) (q (w 0xc642bb86530116 0x19c15282af0cf6 0xdac1838078804f 0x92c013809a8063) (w 0xc12a85cf048a 0x272019c01d00ce 0x13142b8856f066e 0x15cc2bc85750aee))) (q (q (w 0xcc133826b0b92 0x9142e783110116 0x74033800304aa 0x9ac18c85c88067) (w 0x92c12a843f0ca6 0xcc18f80e480bf 0x91412a824b004e 0x742e7800300be)) (q (w 0x15c064402780ce 0xc2e780270ba6 0x1612013c067003a 0x150412882cb046a) (w 0xc12a80270622 0x16da019c01d00ce 0x260f582350012 0x94401982730b0a)))) (q (q (q (w 0xc442e785410b92 0x9c033800304aa 0x148c04e405f803a 0x91419b85490062) (w 0x19c00182550a8e 0x152c253854d003a 0x62018c0270a8a 0x4018854300be)) (q (w 0x5743354031804e 0xcc40cc83350252 0x10400a84dd00fe 0x1bac00480930c6a) (w 0x10c12b824500da 0x19c00182550a8e 0x7401381690eea 0x152c0188725061e))) (q (q (w 0x74033800304aa 0xf540024009804e 0x4a42d280f702b2 0xd426e80bd024e) (w 0x1a40d0819902fa 0x181c1aa80cf00da 0xe4423084570866 0x82411a832d066a)) (q (w 0x42fa82cd0596 0x17241258257048a 0x30c12a854706d6 0x19c2e785410ece) (w 0x4a4090866a800b 0xf9c0ac81b3066a 0x9cc325803187d6 0x17242a38245000a))))) (q (q (q (q (w 0x1d9c2a682570922 0x242a085cf0592 0xe1c01385450622 0x19c00182550496) (w 0x35c0944005803a 0xd60d0819909ba 0x954166806d00d2 0x173c00187670a9a)) (q (w 0x19c0048541003a 0x140202fc027000a 0x1402f82730c96 0x1d9c2e4825504a2) (w 0x150400e85cf0006 0x160338009004e 0xb2400287390061 0x151c12280090ece))) (q (q (w 0x173c2a085c904aa 0xc12b80270922 0x1b2002c01d00ce 0x5740154009804e) (w 0xcdc0d081290b02 0x2401985430332 0x95c12284d90516 0x17242a380430496)) (q (w 0x1400182550a96 0x19c01385410b9e 0x5f40364009803a 0x1ce4018c2cf07fe) (w 0x15042e4800902d2 0x7400180270b9e 0xc2004c067000a 0x2427183d102d2)))) (q (q (q (w 0x9c2a085c9000a 0xc12a82510496 0xe033801d0b9e 0x147c11680c1073d) (w 0x162de8223016e 0x222004c00109d5 0xd4401183150166 0x4b4191832907ea)) (q (w 0xda405883530262 0x19dc18382df03b6 0x11f400285530292 0x11bc2c18607090e) (w 0x12940af83e108da 0xa9415882a7055a 0x14ec000806709de 0xef400485510a52))) (q (q (w 0xc2aa85590ab6 0x7c07d401d8622 0xc1c2ab83bd0a52 0x22c03285590aa6) (w 0x14a429d8067003a 0xc4400185550ab6 0xc940a982de803b 0x116c2c184870b12)) (q (w 0xcdc183839108ae 0x155c045836b0aa6 0xc4400e824504aa 0x14a429d80670aaa) (w 0x15642ad83bd0012 0x83c33d401d8006 0xdd433d401f8382 0x16f42e58677037e)))))))) (q (q (q (q (q (q (q (w 0x8e27782ad003e 0x19c2de801f0ea9 0x8fc0868366804f 0x160c2fb80b309be) (w 0x164c11d846d03b6 0x14ec03382a5003e 0xbf429480090aa2 0x155c0138553061e)) (q (w 0x14a429d80670046 0x15642ad83bd0aa2 0x8e001855d003a 0x7c33d806b00a9) (w 0x14a429d8067054e 0x1d54294401f8aa2 0xc00f853b0063 0x57403884a48067))) (q (q (w 0x17e004806702be 0xda41ae85f300cd 0xf7c23a86030722 0x154429d82ff00be) (w 0x154c19b830f003e 0x74122824b0066 0x156c2ac855d077a 0x19c01182550aae)) (q (w 0xc200ec0030a52 0x8e29d8067055e 0x8c280828b04d1 0xe42e4824b01f2) (w 0x19c2a8853b055e 0xabc35984ef0a52 0x14a429d8067003a 0x14045401d8006)))) (q (q (q (w 0x6fc0a440058622 0xbc2018c06700c2 0x76c290823b045a 0x18e423685830d7a) (w 0x154c18380310aae 0xa94153805f000a 0x14ec00082fd0602 0x7429485590aa2)) (q (w 0xc2ad855500ce 0x1e0038054800b 0x14ec03386b30009 0x76c14d40058006) (w 0xf7c23685830d7a 0x172426c83bb0516 0x92c33d852500be 0xc1c2a88007003a))) (q (q (w 0x154c19b85590aaa 0x156c188853b0116 0x19c00282550aae 0x13a018c0030a52) (w 0x19ec01880238046 0x1412a82510496 0x742a885290a76 0x16001800700ce)) (q (w 0xbf415382ad0e75 0x1d52018c0670d66 0x14ec002803100ae 0x19c2a88007003a) (w 0x5d2019c0030a52 0xf7c09883bb0c82 0xac203858909ea 0x33c1c8846108b6))))) (q (q (q (q (w 0x15641ae836706d2 0x149402f82450012 0x154c19b830f00ae 0x9542ab855b0066) (w 0x7400380050062 0x14a4033853b0aa2 0x1b7c230402b8006 0x6140d883910252)) (q (w 0xa2c1fd83ff06d2 0xcdc01582350536 0x156c02f80330aa6 0x9542ab85c9048a) (w 0x1401880570a4a 0x1544003801d0a76 0x8c001852900ce 0xc412a825100ae))) (q (q (w 0x154400e8007000a 0x19c001853b0a52 0x1ae40da81288007 0x1b7425e4005873e) (w 0xf841dd83b700a2 0x57c15284510b12 0x4403382b10942 0x14cc0028708803b)) (q (w 0x12840af801d0d3a 0x173c03382a50562 0xb2c01782090bf6 0x440018275059a) (w 0x113c1828313053e 0x14e421b81d30e3e 0xc13a85310a6e 0x1401682fc800b)))) (q (q (q (w 0x9d416585fb00ce 0xb404d40058006 0x17ec1658005017e 0xc2e7806704ea) (w 0x4a404084a2800b 0x10c033815f02ba 0x20c28d81a4803b 0x43c00a86a30b6e)) (q (w 0xb0c0fb81c70b3a 0x15042e7800100ce 0x5600185270042 0xa3c1db81810031) (w 0xb2c10682bb002a 0x173c0008067059a 0x8e2a085270006 0x542db81410575))) (q (q (w 0x84011827104f6 0x150429380030b9e 0xae0338301000a 0x19c03f845d0095) (w 0x4a2018c547003a 0x6840ce84f30e32 0x11dc219803109ba 0x151c1b585ab0c72)) (q (w 0x74015854300ea 0x151429380670602 0xa94002854d0a96 0x1dd400b85b68057) (w 0x9200bc5270042 0x1bc09c80a3028a 0x41db80510302 0xa3c2d985f50006)))))) (q (q (q (q (q (w 0x172417d82710522 0x19c01582570496 0x150429380030b9e 0x67426e4021800a) (w 0x16341ca812900fe 0x1154303843308ae 0x1472012c4910a8e 0x1a74182806d0302)) (q (w 0x8242a3836b004a 0x7413882cd0596 0xbfc12282570b92 0x150400185cf05fa) (w 0x149c01084ef0a96 0x142a2854d00ce 0x136c06a8356800b 0x1aec0ce830509e2))) (q (q (w 0x11b409481230c0e 0x1cc1f085d10d22 0xa9403e83bb030a 0xbf418083fb0802) (w 0x14dc21b80bf0e3e 0x19c00285cf0a62 0xb34165802f0412 0xbf2010c00304ea)) (q (w 0xb2c010802d0136 0x1400185d304ea 0x9c4011402180ce 0xc0417e8003002a) (w 0x184426e402380ce 0x12408581290922 0x18042ce8025836a 0xc4c17581d903ee)))) (q (q (q (w 0x83415d80230a86 0xc2e985cf002e 0x7417e80430a4e 0x152c03380050602) (w 0x14c38e40238042 0xae00082cd0772 0x104248851309b9 0xac13d85b70076)) (q (w 0x167400a85430626 0x8642a3801d0086 0x7dc26c83cf0576 0x5c10680f103b2) (w 0x149c2a58301054a 0x174c2e780230042 0x19c00282fd0006 0x92c07885c8802b))) (q (q (w 0x84293801504aa 0x173c03380050ba6 0x26c05f40058006 0x19c13a82af0d66) (w 0x11400b40158b9e 0x542a0852705fa 0x8603380050006 0x6cc0a1805b02dd)) (q (w 0xfac3468297076e 0x17243b382710792 0x149c2a082c90042 0x40338005002a) (w 0x4a002c0030b9e 0x17ec21f86c90cf6 0xc2e7806704ea 0x5ac00b4013800a))))) (q (q (q (q (w 0x149c2a08169087e 0x19c2e780050026 0x16425240058006 0x2429d80670562) (w 0x33403382fd000a 0x1c2a8852900ce 0xe00180050a76 0xd041b581250a5d)) (q (w 0xfb429982670776 0x14dc22482b307d6 0xb4c033830300fa 0x56429c85350006) (w 0xb5c29684f6800b 0x17fa009c0670006 0x121c23683df066a 0x14cc0098267044e))) (q (q (w 0xef416b82d30132 0xc03382d90a72 0x4a2009c5310a5e 0x2bc0094015835a) (w 0x14b433d82d503b2 0x19c00182d7001a 0x14dc14186848027 0x1429a8013002f)) (q (w 0x19ec16a81d90a62 0xb6416b800d0a5a 0xfb2002c00300ce 0xc0c03e85370506) (w 0xb5c00681d90cf6 0x14b4033800305aa 0x44400a401382b2 0xcd427883a10332)))) (q (q (q (w 0x162431483df0262 0x11ec2408433090e 0xd741b483f3090a 0xb4c14f8267058a) (w 0x19ec16c8539077a 0x19c16b800d0a5a 0x13da008c0030022 0x14b416c86e3058a)) (q (w 0x44033800305ae 0x76433d80af061e 0x14b416a82d7001a 0xc0338013000a) (w 0x19ec16c80170a6a 0xb5416b800d03b2 0x1629680670006 0xab433d81bf0be1))) (q (q (w 0x1ec16a82d705f2 0x4401c81368023 0x19c16a82d700f6 0x562f2867a8027) (w 0x5e2b880970add 0xc42010c65903b1 0x8e04585bd042e 0xb6416980b50029)) (q (w 0x19c157800305ae 0x44011830f0ca6 0x19c16b82d9055e 0x13f2008c003000a) (w 0xc7c00b401583ce 0xc3c32980210ae6 0xb4c0098039002a 0x4416a82d705b2))))))) (q (q (q (q (q (q (w 0x160338003000a 0xc03382d709ed 0x1600282750bf6 0xb5416b800d01a1) (w 0x1429680670006 0x194c04b800a801b 0x2942b9831f049a 0x11fc05383190142)) (q (w 0xb5c16c82d30072 0x34033825505ee 0x762005c0050006 0x9d403b80390bf6) (w 0xb5c00282f70016 0x16033800305aa 0x150400082bb006d 0x1444033800305ae))) (q (q (w 0xb6c257400b800a 0x36002800300ce 0x664008c4470251 0xb4c2da801d00da) (w 0x2c006854d0a4e 0xc03382d9094e 0x741814013800a 0x1444001854108fe)) (q (w 0x5603380050a4e 0x1514237836b0cdd 0xc3c19b872507be 0x153429382d30a86) (w 0xc03382d9094e 0x186a00bc0050a8e 0x1514196836b066a 0x5c0ef86890622)))) (q (q (q (w 0x2c0098547002a 0xb642a682d3094e 0x15040ec852708fe 0x19c00182d505ae) (w 0x62009c0050a22 0x153416d8001006a 0x7e434483410892 0x152c2cf82d90d0a)) (q (w 0xb5416b81d90026 0x1444001854108fe 0x4e00280670a4e 0x57c00a82bb0479) (w 0x1444001806705ae 0x5600280430a82 0x7e422782c50b95 0xb6407585ff0626))) (q (q (w 0x150a00bc2d505ae 0x77c0fc80d9004a 0x85c344833f00d6 0x11fc02185b5002e) (w 0xb5c2a081d90a4e 0x1444033800305aa 0x142a580150026 0x13427940178016)) (q (w 0xc14284818b031a 0x8ec10482c5089e 0x149c23f82d303be 0xb5416b854103b2) (w 0xdac009800d0a22 0x142a680170a8e 0x66001806705b2 0x115c181803105b9))))) (q (q (q (q (w 0x137405985f70b06 0x76c0f085b70036 0x764293847f0086 0xc16a82d70a82) (w 0x150c009851100ce 0x8ec00dc0050a8e 0xc4c22782c504f6 0xb542a2836b0032)) (q (w 0x150423f82d90a9a 0x19c29385110006 0x151c005854b0026 0x13ca00cc005002e) (w 0xb4c00d876d0e8e 0x19c16c80050a9a 0x6e009800d0006 0x16dc13d810905a1))) (q (q (w 0x6c1b483630052 0x11f423683df0776 0x1af419b84450b06 0x1b9418281db0a86) (w 0x85c329868900d6 0x2c00b85470032 0x11fc16a82d705b2 0x149c28880030a82)) (q (w 0x152c00a801300ce 0x32c0b7400b800a 0xfb41f3814d00ba 0x77c1a08765040e) (w 0x603383030002 0x10cc34d87650251 0x5641dd83f3090a 0x153416983ed07ce)))) (q (q (q (w 0x167c181800d05b2 0x150423f82d70016 0x149c03385110006 0x6c40734015800a) (w 0x5e081819d0332 0x48426e803d0921 0x44400b8129023a 0xeec1e580470686)) (q (w 0xb1410c83b30772 0xb6c169823b0482 0x418983870606 0xcd423f80130b3e) (w 0xdac00a834703f2 0x151429383450a8e 0x76400582d90a9a 0xc16a82d70a82))) (q (q (w 0x6002851100ce 0x42009c11d0095 0xf9c3b281590776 0x434481f907da) (w 0x34005859f0606 0x15042a6847f03b2 0xb5400285270a22 0xb4c03382d905ae)) (q (w 0x8ac28f40018006 0x19c12a80f30b7a 0x1544294853b0006 0x2642a940058002) (w 0xc4400285570116 0x15642ad82d30aaa 0x14a432c85c10aba 0xc2a880070a76)))))) (q (q (q (q (q (w 0x19da005c00100ce 0x3611582330b7a 0x460ec828909ed 0x1c29d8255001a) (w 0x14a403380030aa2 0x8ac37140158002 0xc2a880070b82 0xc3c008800100ce)) (q (w 0xc2a88007004e 0x14a432c800b002a 0x2e00080670a76 0x2c2e482890415) (w 0x14a429d800300ce 0x2e00080070aa2 0x462e082e90e99 0x1200ac0590479))) (q (q (w 0x14ec00180670022 0x400385510a52 0xa64189844e800b 0x19ec22083090b7a) (w 0x2c294828d05f2 0x154400385c10a76 0x4600080670006 0x137c04f80ad0251)) (q (w 0x5e000805f0aaa 0x137c00b80ad0099 0x110c048823f007e 0xeec1d983b504f2) (w 0xdac169805f0c36 0xc2a885c10aba 0xcdc189855500ce 0x4439a87550aa6)))) (q (q (q (w 0x14ec29480070016 0x42ad80050aae 0x1d3c03380110606 0x33400085290a76) (w 0x1c2a8852900ce 0x16000853b0016 0x460ec826d053d 0xc17c8551001a)) (q (w 0x14a4003800b00ce 0x1b8a00bc0010a76 0x6628c844f0886 0x169409480810029) (w 0x2cc192844b0866 0x17c004800300ce 0x560008557066e 0x2c41fc83170c71))) (q (q (w 0x162404381b70d7a 0x10b4217858308fa 0x12d433681a90856 0x6840ce84f50252) (w 0x64182801509be 0x154c00b8557066e 0xbe402f875505ce 0x2c2ad800905a6)) (q (w 0x157429480050a76 0xc2a880070b82 0x16d200ac00100ce 0x1af2006c00d0cf6) (w 0x8f40ed815f0492 0xa94158801f0612 0x2429d800300ce 0x429480050ab6))))) (q (q (q (q (w 0xc1418585530606 0x5400685570032 0x154400180670b82 0x14005853b000e) (w 0x19c32c80010a52 0x33400085290a76 0x14a429d80670016 0x1600080070aa2)) (q (w 0x76c1fe8267053d 0x5641f583bb0542 0x18b419a8559060e 0x170429d8005055e) (w 0xc0008551000e 0x189407f400b80ce 0xa7c14481d90466 0x2cc192844b0bb2))) (q (q (w 0x1c00485510006 0x14ec0338005055e 0x160c097400d8002 0x4a425a81a90856) (w 0x137c0d0819d09ea 0xc1c173800b001a 0xcd42aa85530ab2 0xc2a885c10c5a)) (q (w 0x1403382af0eaa 0x429d8529000e 0x2c07485008017 0x1d5400185510b82) (w 0x1c0028067055e 0x2e000853b0a52 0x444007810b09bd 0x172c11f839f03b6)))) (q (q (q (w 0x154c004822b0466 0x15442e0838b066a 0x19c15787550006 0x14ec2948007000a) (w 0x1464001400d8002 0x3fc009808c801f 0x155c00480670166 0x1d1426140138002)) (q (w 0x176400984df007e 0xdac1dd83f3090a 0x3411f85570a02 0x2c00781d90456) (w 0x1cd43aa85530626 0xabc181852905a6 0x17042ae853b000a 0x19c0018551000e))) (q (q (w 0xd82005c0010aaa 0x8ac119823f027a 0xc3c39a83030832 0xabc294800b0eaa) (w 0x1544003853b000a 0x3603380030002 0x8ac1198107073d 0xc0068419001f)) (q (w 0x14a400580070aa2 0x14ec0338005055e 0x8cc082400d8002 0x4ac0aa40138456) (w 0xedc18281db02b2 0xa4c28c829b07d6 0x2cc00981d904da 0x242a8800309be))))))))) (q (q (q (w 0x1d542a987350606 0x1c0338005055e 0x34000853b0a52 0x3c00840098016) (w 0x1544001800d0012 0x19c00282af0016 0x429d8529000e 0xd741d6829e8013)) (q (w 0x7641ec822b0466 0x1d5400485010526 0x14a400185c10016 0x14ec15780070aa2) (w 0x195c03380050002 0x19c00282af0a52 0x1402004c0010a76 0x172414482930db2))) (q (w 0xabc004825504a2 0x14a42a88007000a 0x19c00180010a76 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h13 h15 h16 h95 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u11 := (R (R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u47 := (R (R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u31 31) u143 143)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have u64 := (R u63 (R u47 Z3235 47) 63)
  have u61 := (R u63 (R u47 Z3239 47) 63)
  have u59 := (R u63 (R u47 Z3242 47) 63)
  have u55 := (R u63 (R u47 Z3244 47) 63)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s878853 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1839 98),(R (R Z3227 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z822,Z2115,Z3876,Z822⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2485 u111 111) u128 128),(R Z4067 u39 39),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u95 Z1485 95),Z2794,(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩,⟨⟨(R Z193 u66 66),Z1903,Z3589,(R Z193 u66 66)⟩,⟨(R u82 Z909 82),(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3928 u39 39),(R u82 Z909 82)⟩,⟨Z1202,Z2594,Z4098,Z1202⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z2910 u119 119) u128 128),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨Z345,(R (R Z2009 u111 111) u119 119),Z3774,Z345⟩,⟨(R u82 Z997 82),Z2268,(R Z3996 u43 43),(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),Z2681,(R Z4117 u43 43),(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2969,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R Z614 u75 75),Z2055,Z3832,(R Z614 u75 75)⟩,⟨Z1069,Z2363,(R Z4025 u48 48),Z1069⟩,⟨Z1413,(R Z2749 u119 119),(R Z4134 u48 48),Z1413⟩,⟨Z1779,(R (R Z3094 u59 59) u64 64),Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1852,Z3341,(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3900,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,Z2512,Z4072,Z1161⟩,⟨Z1504,Z2802,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1932 98),Z3596,(R u65 Z232 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2252,Z3933,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1233,(R (R Z2620 u55 55) u59 59),(R (R Z4104 u39 39) u45 45),Z1233⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2935 u59 59) u61 61),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z387,Z2030,Z3789,Z387⟩,⟨(R u82 Z1009 82),Z2320,Z4004,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2696,(R Z4121 u43 43),(R u82 Z1323 82)⟩,⟨(R u98 Z1730 98),Z2994,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z654,(R (R Z2086 u43 43) u45 45),Z3841,Z654⟩,⟨(R u18 Z1081 18),Z2369,(R Z4039 u43 43),(R u18 Z1081 18)⟩,⟨Z1436,Z2753,(R Z4138 u48 48),Z1436⟩,⟨Z1790,(R (R Z3119 u123 123) u128 128),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1882,Z3496,(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2158 98),(R Z3907 u43 43),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2539,(R Z4082 u43 43),Z1182⟩,⟨Z1533,(R (R Z2880 u55 55) u64 64),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1943 98),Z3617,(R u65 Z239 65)⟩,⟨Z926,Z2256,(R Z3951 u45 45),Z926⟩,⟨Z1248,(R (R Z2645 u119 119) u123 123),(R Z4109 u39 39),Z1248⟩,⟨(R u95 Z1635 95),Z2958,(R u95 Z1635 95),(R u95 Z1635 95)⟩⟩,⟨⟨(R u65 Z449 65),Z2042,Z3805,(R u65 Z449 65)⟩,⟨Z1027,(R (R Z2328 u111 111) u125 125),Z4012,Z1027⟩,⟨(R u82 Z1334 82),(R (R Z2721 u55 55) u61 61),(R Z4126 u45 45),(R u82 Z1334 82)⟩,⟨(R u98 Z1737 98),Z3003,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R Z670 u79 79),Z2096,Z3860,(R Z670 u79 79)⟩,⟨(R u82 Z1115 82),Z2375,(R Z4053 u39 39),(R u82 Z1115 82)⟩,⟨Z1446,Z2768,Z4144,Z1446⟩,⟨Z1796,Z3177,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1893,Z3539,(R u65 Z130 65)⟩,⟨(R u82 Z902 82),Z2198,Z3913,(R u82 Z902 82)⟩,⟨Z1187,(R u98 (R u82 Z2577 82) 98),Z4090,Z1187⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z2906 u119 119) u128 128),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨Z330,Z1997,Z3641,Z330⟩,⟨Z961,Z2261,Z3988,Z961⟩,⟨Z1282,Z2655,(R Z4113 u39 39),Z1282⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u15 (R u11 Z518 11) 15),Z2047,Z3827,(R u15 (R u11 Z518 11) 15)⟩,⟨Z1044,Z2358,Z4021,Z1044⟩,⟨Z1394,Z2732,(R Z4130 u45 45),Z1394⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3016,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z816,Z2106,Z3866,Z816⟩,⟨Z1129,Z2474,Z4058,Z1129⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),Z2787,Z4152,(R (R (R Z1471 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1828 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1840 98),Z3328,(R u65 Z25 65)⟩,⟨Z823,Z2117,Z3877,Z823⟩,⟨Z1156,(R (R Z2486 u111 111) u128 128),(R Z4068 u43 43),Z1156⟩,⟨(R u95 Z1487 95),Z2795,(R u95 Z1487 95),(R u95 Z1487 95)⟩⟩,⟨⟨(R u1 Z213 1),Z1905,Z3591,(R u1 Z213 1)⟩,⟨(R u82 Z910 82),(R (R (R Z2222 u75 75) u111 111) u123 123),(R Z3929 u43 43),(R u82 Z910 82)⟩,⟨Z1217,(R (R Z2615 u55 55) u59 59),Z4100,Z1217⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z2911 u128 128),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z2010 u111 111) u119 119),Z3784,(R Z347 u79 79)⟩,⟨(R u82 Z998 82),Z2273,(R Z3998 u45 45),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),Z2682,(R Z4118 u43 43),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2977,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z615 u75 75),Z2057,Z3833,(R Z615 u75 75)⟩,⟨Z1070,Z2364,Z4027,Z1070⟩,⟨Z1414,(R (R Z2750 u119 119) u125 125),(R Z4135 u48 48),Z1414⟩,⟨Z1780,(R (R Z3096 u59 59) u64 64),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1874 u39 39) u45 45),Z3488,(R u65 Z29 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3902,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u95 Z1163 95),Z2525,Z4075,(R u95 Z1163 95)⟩,⟨Z1510,Z2804,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3614,(R u65 Z233 65)⟩,⟨Z917,Z2253,Z3945,Z917⟩,⟨Z1235,Z2623,(R (R Z4105 u39 39) u48 48),Z1235⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2938 u59 59) u61 61),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z426 1),Z2039,Z3792,(R u1 Z426 1)⟩,⟨(R u82 Z1010 82),(R (R Z2323 u111 111) u125 125),Z4006,(R u82 Z1010 82)⟩,⟨(R u82 Z1325 82),Z2697,(R Z4122 u43 43),(R u82 Z1325 82)⟩,⟨(R u98 Z1731 98),Z2995,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z663,Z2091,Z3854,Z663⟩,⟨(R u82 Z1103 82),Z2370,(R Z4040 u45 45),(R u82 Z1103 82)⟩,⟨Z1439,Z2755,(R Z4139 u48 48),Z1439⟩,⟨Z1791,(R (R Z3120 u123 123) u128 128),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1886,Z3517,(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),(R Z3908 u45 45),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1184,(R u34 (R u18 Z2551 18) 34),(R Z4084 u45 45),Z1184⟩,⟨Z1535,(R (R Z2881 u55 55) u64 64),Z1535,Z1535⟩⟩,⟨⟨Z244,(R u98 Z1948 98),Z3619,Z244⟩,⟨Z935,Z2257,(R Z3952 u48 48),Z935⟩,⟨Z1265,(R (R Z2646 u119 119) u123 123),(R Z4110 u39 39),Z1265⟩,⟨(R u95 Z1638 95),(R (R Z2959 u123 123) u125 125),(R u95 Z1638 95),(R u95 Z1638 95)⟩⟩,⟨⟨(R u65 Z450 65),Z2043,Z3806,(R u65 Z450 65)⟩,⟨Z1032,Z2329,Z4014,Z1032⟩,⟨Z1343,(R (R Z2722 u55 55) u61 61),(R Z4127 u45 45),Z1343⟩,⟨(R u98 Z1739 98),Z3004,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z700,Z2097,Z3861,Z700⟩,⟨(R u82 Z1120 82),Z2377,(R Z4054 u43 43),(R u82 Z1120 82)⟩,⟨Z1447,Z2781,Z4146,Z1447⟩,⟨(R u34 Z1801 34),(R (R Z3198 u61 61) u64 64),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z1894,Z3540,(R Z139 u75 75)⟩,⟨(R u82 Z903 82),(R (R Z2217 u111 111) u123 123),Z3914,(R u82 Z903 82)⟩,⟨Z1190,(R u98 (R u82 Z2583 82) 98),Z4092,Z1190⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z2907 u119 119) u128 128),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨Z333,(R (R Z2005 u111 111) u119 119),Z3665,Z333⟩,⟨Z963,Z2262,Z3992,Z963⟩,⟨Z1283,Z2656,(R (R Z4114 u43 43) u45 45),Z1283⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2965,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z603,Z2051,Z3828,Z603⟩,⟨Z1053,Z2359,(R Z4022 u39 39),Z1053⟩,⟨Z1400,Z2745,(R Z4131 u45 45),Z1400⟩,⟨Z1746,Z3017,Z1746,Z1746⟩⟩,⟨⟨Z818,Z2109,Z3873,Z818⟩,⟨Z1130,Z2479,Z4061,Z1130⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z2788,Z4158,(R (R (R Z1473 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1829 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1841 98),Z3335,(R u65 Z26 65)⟩,⟨(R Z824 u79 79),(R u34 Z2122 34),Z3879,(R Z824 u79 79)⟩,⟨(R u95 Z1157 95),Z2488,(R Z4069 u45 45),(R u95 Z1157 95)⟩,⟨Z1500,Z2799,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1910 34),Z3593,(R u65 Z225 65)⟩,⟨(R u82 Z912 82),Z2223,(R Z3930 u45 45),(R u82 Z912 82)⟩,⟨Z1229,(R (R Z2616 u55 55) u59 59),Z4102,Z1229⟩,⟨(R u95 (R Z1600 u79 79) 95),(R (R Z2933 u59 59) u61 61),(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩⟩,⟨⟨(R Z350 u79 79),Z2011,Z3786,(R Z350 u79 79)⟩,⟨(R u82 Z1000 82),Z2307,(R Z3999 u48 48),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2690,(R Z4119 u43 43),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2978,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z616 u75 75),Z2060,Z3835,(R Z616 u75 75)⟩,⟨Z1074,Z2367,Z4030,Z1074⟩,⟨Z1424,(R Z2751 u125 125),(R Z4136 u48 48),Z1424⟩,⟨Z1781,Z3117,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1880,Z3491,(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2154 98),Z3903,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u95 Z1169 95),Z2537,(R Z4080 u39 39),(R u95 Z1169 95)⟩,⟨Z1516,Z2805,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1937 98),Z3615,(R u65 Z237 65)⟩,⟨Z922,Z2254,(R Z3949 u39 39),Z922⟩,⟨Z1239,(R (R Z2641 u119 119) u123 123),(R Z4107 u39 39),Z1239⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z2946,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z2040,Z3801,(R u65 Z437 65)⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),Z4008,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2699,(R Z4123 u43 43),(R u82 Z1329 82)⟩,⟨(R u98 Z1735 98),Z2997,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z664,Z2093,Z3858,Z664⟩,⟨(R u82 Z1109 82),Z2371,(R Z4041 u48 48),(R u82 Z1109 82)⟩,⟨Z1440,Z2762,(R Z4140 u48 48),Z1440⟩,⟨Z1792,(R (R Z3122 u123 123) u128 128),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1887,Z3536,(R u65 Z126 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2163 98),(R Z3909 u48 48),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1185,(R u34 (R u18 Z2557 18) 34),(R Z4085 u48 48),Z1185⟩,⟨Z1536,(R (R Z2883 u55 55) u64 64),Z1536,Z1536⟩⟩,⟨⟨(R Z295 u66 66),Z1985,Z3632,(R Z295 u66 66)⟩,⟨Z951,Z2258,Z3960,Z951⟩,⟨Z1274,Z2647,(R Z4111 u39 39),Z1274⟩,⟨(R u95 Z1640 95),(R (R Z2960 u123 123) u125 125),(R u95 Z1640 95),(R u95 Z1640 95)⟩⟩,⟨⟨(R u65 Z452 65),Z2045,Z3809,(R u65 Z452 65)⟩,⟨Z1038,Z2356,Z4016,Z1038⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),(R Z4128 u45 45),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1740 98),Z3007,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z720,Z2102,Z3862,Z720⟩,⟨(R u82 Z1121 82),Z2380,(R Z4055 u45 45),(R u82 Z1121 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2782,Z4148,(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z1826 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨Z175,Z1898,Z3543,Z175⟩,⟨(R u82 Z906 82),(R (R Z2218 u75 75) u111 111),Z3917,(R u82 Z906 82)⟩,⟨Z1191,(R u98 (R u82 Z2586 82) 98),Z4094,Z1191⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z2908 u119 119),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩⟩,⟨⟨Z336,(R Z2006 u111 111),Z3697,Z336⟩,⟨Z964,Z2266,(R Z3994 u39 39),Z964⟩,⟨Z1286,Z2678,(R (R Z4115 u43 43) u48 48),Z1286⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2966,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z608,Z2052,Z3829,Z608⟩,⟨Z1064,Z2361,(R Z4023 u43 43),Z1064⟩,⟨Z1401,(R (R Z2747 u119 119) u125 125),(R Z4132 u45 45),Z1401⟩,⟨Z1777,(R (R Z3092 u59 59) u64 64),Z1777,Z1777⟩⟩,⟨⟨Z819,Z2112,Z3874,Z819⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R Z2482 u111 111) u128 128),Z4064,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨(R u95 Z1476 95),Z2789,Z4164,(R u95 Z1476 95)⟩,⟨(R u98 Z1836 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1850,Z3339,(R u65 Z27 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2145 98),Z3881,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,Z2499,(R Z4070 u48 48),Z1158⟩,⟨Z1503,Z2800,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1922 34),Z3594,(R u65 Z231 65)⟩,⟨(R u82 Z914 82),Z2250,(R Z3931 u48 48),(R u82 Z914 82)⟩,⟨Z1232,(R (R Z2619 u55 55) u59 59),(R (R Z4103 u39 39) u43 43),Z1232⟩,⟨(R (R Z1628 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R Z351 u79 79),Z2027,Z3787,(R Z351 u79 79)⟩,⟨(R u82 Z1007 82),Z2309,(R Z4000 u48 48),(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),Z2693,(R Z4120 u43 43),(R u82 Z1322 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2992,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z651,Z2064,Z3837,Z651⟩,⟨Z1075,Z2368,(R Z4038 u39 39),Z1075⟩,⟨Z1429,(R (R Z2752 u119 119) u125 125),(R Z4137 u48 48),Z1429⟩,⟨Z1789,(R (R Z3118 u123 123) u128 128),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1881,Z3495,(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2157 98),(R Z3906 u39 39),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u95 Z1172 95),Z2538,(R Z4081 u43 43),(R u95 Z1172 95)⟩,⟨Z1530,Z2859,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1942 98),Z3616,(R u65 Z238 65)⟩,⟨Z924,Z2255,(R Z3950 u43 43),Z924⟩,⟨Z1242,(R (R Z2642 u119 119) u123 123),(R Z4108 u39 39),Z1242⟩,⟨(R u95 Z1634 95),Z2948,(R u95 Z1634 95),(R u95 Z1634 95)⟩⟩,⟨⟨(R u65 Z440 65),Z2041,Z3803,(R u65 Z440 65)⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),Z4010,Z1023⟩,⟨(R u82 Z1332 82),Z2700,(R (R Z4124 u45 45) u48 48),(R u82 Z1332 82)⟩,⟨(R u98 Z1736 98),Z2998,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z665 u79 79),Z2094,Z3859,(R Z665 u79 79)⟩,⟨(R u82 Z1113 82),Z2374,Z4052,(R u82 Z1113 82)⟩,⟨Z1441,Z2767,Z4142,Z1441⟩,⟨Z1795,(R Z3123 u128 128),Z1795,Z1795⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1892,Z3538,(R u65 Z127 65)⟩,⟨(R u82 Z901 82),Z2166,Z3911,(R u82 Z901 82)⟩,⟨Z1186,(R u34 (R u18 Z2560 18) 34),(R Z4086 u48 48),Z1186⟩,⟨Z1547,(R (R Z2884 u55 55) u64 64),Z1547,Z1547⟩⟩,⟨⟨(R Z296 u66 66),Z1988,Z3639,(R Z296 u66 66)⟩,⟨Z952,Z2259,Z3986,Z952⟩,⟨Z1277,Z2652,(R Z4112 u39 39),Z1277⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R Z510 u66 66),Z2046,Z3826,(R Z510 u66 66)⟩,⟨Z1039,Z2357,Z4019,Z1039⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R Z2726 u55 55) u61 61),(R Z4129 u45 45),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u98 Z1742 98),Z3015,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z723,Z2103,Z3864,Z723⟩,⟨Z1126,Z2472,(R Z4056 u48 48),Z1126⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),Z2783,Z4150,(R (R (R Z1470 u13 13) u31 31) u61 61)⟩,⟨(R u98 Z1827 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z1901,Z3577,(R Z190 u66 66)⟩,⟨(R u82 Z907 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3927,(R u82 Z907 82)⟩,⟨Z1192,(R u98 (R u82 Z2587 82) 98),Z4096,Z1192⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z2909 u119 119) u128 128),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨Z342,(R (R Z2008 u111 111) u119 119),Z3756,Z342⟩,⟨Z966,Z2267,(R Z3995 u43 43),Z966⟩,⟨Z1287,Z2679,(R Z4116 u43 43),Z1287⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2968,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z611,Z2054,Z3830,Z611⟩,⟨Z1065,Z2362,(R Z4024 u45 45),Z1065⟩,⟨Z1404,(R (R Z2748 u119 119) u125 125),(R Z4133 u48 48),Z1404⟩,⟨Z1778,(R (R Z3093 u59 59) u64 64),Z1778,Z1778⟩⟩,⟨⟨Z821,Z2114,Z3875,Z821⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R Z2484 u111 111) u128 128),Z4066,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1479,Z2793,Z1479,Z1479⟩,⟨(R u98 Z1837 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
