import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319203) (lf 90119) (lf 90119)) (lf 12685025453) (lf 6241853525) (lf 68727329366077)) (node (node (lf 114910844690577) (lf 16107700336) (lf 114910844690577) (lf 114910844690577)) (lf 7852204085) (lf 105180088500219139439820828) (lf 3309863)) (node (node (lf 103914654638235) (lf 133056611369066) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 66528037642281) (lf 3162467)) (node (lf 1417379) (lf 129207314784459) (lf 1990771) (lf 15369109520))) (node (node (node (lf 11208351879) (lf 1876131) (lf 11208351879) (lf 11208351879)) (lf 97318524510375) (lf 103367511432038939215151174) (lf 974911)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 12349489302) (lf 1843297) (lf 3211577)) (node (lf 88521357615247) (lf 1597507) (lf 109412288176132714901618730) (lf 3539307)) (node (lf 11342766215) (lf 15906513101) (lf 68727597867123) (lf 10201251864))) (node (node (node (lf 1006739467) (lf 123156980039726) (lf 1006739467) (lf 1006739467)) (lf 97318524526737) (lf 66526963769369) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 14630559834) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16711622809) (lf 106994141370980030466244642) (lf 3342661)) (node (lf 53328528744465) (lf 1745101) (lf 139104127639757) (lf 3375481)) (node (lf 12416524455) (lf 53331750363153) (lf 7986896999) (lf 12886179868))) (node (node (node (lf 87420906365063) (lf 15369453626) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827363070096) (lf 120410684874907) (lf 3244315)) (node (node (lf 32437673615371) (lf 15435874405) (lf 32437673615371) (lf 32437673615371)) (lf 1548349) (lf 108203214782563847118798918) (lf 3539287)) (node (lf 123708011454609) (lf 7047159881) (lf 62129722695729) (lf 3408255)) (node (lf 129204361732267) (lf 50033618231379) (lf 16712016057) (lf 95668115193886)))) (node (node (node (node (lf 13020446854) (lf 1572899) (lf 13020446854) (lf 13020446854)) (lf 15906218125) (lf 14832804051) (lf 14020088513050675216444)) (node (node (lf 7674638256168252850312) (lf 704579) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443154611) (lf 123709890977949) (lf 3326251)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 132506789404841) (lf 3359079)) (node (lf 1876137) (lf 5436448843) (lf 111830139851395719213367346) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 103367511432038389123694614) (lf 14093861976347205419070)) (node (node (lf 116560313417877) (lf 16913031292) (lf 116560313417877) (lf 116560313417877)) (lf 1515577) (lf 53332287299617) (lf 3391803)) (node (lf 87971601793166) (lf 811075) (lf 129758144512202) (lf 3408241)) (node (lf 15503581351) (lf 14027415751) (lf 68727597867093) (lf 15369175064))) (node (node (node (lf 5033517067) (lf 128654538260526) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 1117015867454554312) (lf 3326211)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32439015923739) (lf 8929278099347788546210) (lf 3424585)) (node (lf 123705863954589) (lf 56629748359175) (lf 9298240007367613317292) (lf 3473785)) (node (lf 15637815465) (lf 12396716465226405969936) (lf 66528440393833) (lf 119857237147676))) (node (node (node (lf 10671497359) (lf 133053390143546) (lf 10671497359) (lf 10671497359)) (lf 11289668610479358230546) (lf 120410617757850) (lf 3440927)) (node (node (lf 102815008792731) (lf 16107044965) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 127008828350631) (lf 3473755)) (node (lf 1335331) (lf 15638012103) (lf 13577312605488510992432) (lf 3539327)) (node (lf 1053937981860438178) (lf 50033618214931) (lf 8389615707) (lf 13087522846)))) (node (node (node (node (lf 2617368583) (lf 1597603) (lf 2617368583) (lf 2617368583)) (lf 34637904994347) (lf 16443449557) (lf 16980549821)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 121510733389981) (lf 3457327)) (node (node (lf 18144022454295) (lf 138555109113976) (lf 18144022454295) (lf 18144022454295)) (lf 12953559225) (lf 9150666052578913616040) (lf 3506535)) (node (lf 1368103) (lf 7315529805) (lf 134706483716275) (lf 86871619387416))) (node (node (node (lf 9740205143287027277830) (lf 16644333688) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1450033) (lf 66526963769431) (lf 2072769)) (node (node (lf 47830836371463) (lf 1876054) (lf 47830836371463) (lf 47830836371463)) (lf 12953526453) (lf 12986944728738332016672) (lf 3326271)) (node (lf 18144022470681) (lf 1859779) (lf 1941613) (lf 3506545)) (node (lf 1384489) (lf 13960298694) (lf 139104664576213) (lf 133051108442136))) (node (node (node (lf 112160656195725) (lf 138550143057966) (lf 112160656195725) (lf 112160656195725)) (lf 106114751766673) (lf 67626206978075) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 15033213024) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124557991190806554) (lf 958565) (lf 3244369)) (node (lf 106113677910161) (lf 15503794375) (lf 7449960551) (lf 3375485)) (node (lf 58827026571307) (lf 15101206729) (lf 66528306077785) (lf 126454307012636))) (node (node (node (lf 11745222791) (lf 1597632) (lf 11745222791) (lf 11745222791)) (lf 133603213615283) (lf 53332555816989) (lf 3178789)) (node (node (lf 102265185861787) (lf 16644874360) (lf 102265185861787) (lf 102265185861787)) (lf 106115557187741) (lf 127008761233574) (lf 3318163)) (node (lf 811043) (lf 15638143177) (lf 16175177961) (lf 10939924496)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 8255332411) (lf 10604027934)))) (node (node (node (node (lf 10134560903) (lf 14631067738) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122169894) (lf 48934106587159) (lf 1007727)) (node (node (lf 5570256915) (lf 15435874371) (lf 5570256915) (lf 5570256915)) (lf 12416508055) (lf 6510338079) (lf 3326257)) (node (lf 86441664369572614550798350) (lf 12953526449) (lf 61030076801099) (lf 3391851)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 66526963769429) (lf 1974497)) (node (node (lf 10671546503) (lf 16241279062) (lf 10671546503) (lf 10671546503)) (lf 12953526425) (lf 1859683) (lf 3195205)) (node (lf 53328528793625) (lf 1679555) (lf 110016382146554406048989228) (lf 3473779)) (node (lf 7046832169) (lf 13557612686) (lf 9298276040562678857908) (lf 10469269532))) (node (node (node (lf 17043571204107) (lf 12482953274) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607889) (lf 104576584825608357357895706) (lf 3211529)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 103366643826858) (lf 2007269) (lf 3408215)) (node (lf 106113677893785) (lf 1646665) (lf 62129856946281) (lf 3473789)) (node (lf 58827831861259) (lf 15101206673) (lf 13872496543863466033208) (lf 136349911810076))) (node (node (node (lf 97316511015053) (lf 1572965) (lf 97316511015053) (lf 97316511015053)) (lf 3825639475) (lf 68725987057749) (lf 3309861)) (node (node (lf 1286173) (lf 133056342933606) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 62129454243881) (lf 3473761)) (node (lf 1859747) (lf 12175256454401242972170) (lf 16175145169) (lf 13087408144)) (node (lf 11879686315) (lf 133055135768770) (lf 2072701) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678277678) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 7852499029) (lf 68727329235005)) (node (node (lf 6493974569610265067656) (lf 16241918066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622771) (lf 123709890978005) (lf 3326247)) (node (node (lf 121506840682651) (lf 136355146301546) (lf 121506840682651) (lf 121506840682651)) (lf 7084401006900703232156) (lf 108807456308923179341512744) (lf 3195235)) (node (lf 1482915) (lf 15772377291) (lf 65428794531891) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 97318524510351) (lf 103366625961301253300994070) (lf 909407)) (node (node (lf 117108525703317) (lf 16241942642) (lf 117108525703317) (lf 117108525703317)) (lf 101167016493206) (lf 53332555800657) (lf 3277113)) (node (lf 88521357582479) (lf 581699) (lf 130307900334283) (lf 3244397)) (node (lf 15503532199) (lf 14027432077) (lf 66528306159701) (lf 119856968712216))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 66526426767385) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 15369715802) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405299277976) (lf 133606435250403) (lf 3162439)) (node (lf 88521357631641) (lf 1026937276964864194) (lf 139104127639725) (lf 3408249)) (node (lf 11342766217) (lf 62127843385361) (lf 7986896983) (lf 10469531676))) (node (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 120960977617098) (lf 3490077)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860085) (lf 108203214782563847118798886) (lf 3359067)) (node (lf 8264866511433774596240) (lf 99135754527527676485877768) (lf 62129722499121) (lf 3441023)) (node (lf 129205167038635) (lf 63227757764691) (lf 1121530463204868280) (lf 102265185058846)))) (node (node (node (node (lf 1105927) (lf 1573027) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 16443416787) (lf 14020088513050138345532)) (node (node (lf 7674638256168252833928) (lf 1597526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685090997) (lf 139103053766869) (lf 3359023)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228243487) (lf 136904835915977) (lf 3408231)) (node (lf 1482925) (lf 6241755211) (lf 111830139851395719213236274) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 1777753) (lf 2072825)) (node (node (lf 1237015) (lf 14630469718) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 12986944728738600517712) (lf 3506491)) (node (lf 87971601760398) (lf 1630403) (lf 129758144512170) (lf 3441009)) (node (lf 127005338427527) (lf 14027415695) (lf 68727597867061) (lf 126454038577176))) (node (node (node (lf 80396297311661228071944203) (lf 131953073193006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783057) (lf 1794139) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 133055537627226) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665770) (lf 827491) (lf 3162443)) (node (lf 88521357598865) (lf 56630687883271) (lf 7584211051) (lf 3506553)) (node (lf 15637881001) (lf 15101206733) (lf 66528440393785) (lf 123155772080156))) (node (node (node (lf 11745239183) (lf 136351925076026) (lf 11745239183) (lf 11745239183)) (lf 11289920812058490978322) (lf 1810525) (lf 3473695)) (node (node (lf 120407194837147) (lf 16108003440) (lf 120407194837147) (lf 120407194837147)) (lf 68723570745373) (lf 127558852821190) (lf 3490139)) (node (lf 319523) (lf 13490512009) (lf 13577312605488510795824) (lf 83572547584016)) (node (lf 1053944578930204834) (lf 63227757748243) (lf 8389615675) (lf 10603905054)))) (node (node (node (node (lf 4764852231) (lf 704547) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 16443482325) (lf 139104664395965)) (node (node (lf 3422740499) (lf 15033983072) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 9298167940976408625308) (lf 3506479)) (node (lf 18144022454287) (lf 12953559217) (lf 1925227) (lf 3211625)) (node (lf 56628003282983) (lf 5436448781) (lf 133605898215603) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 26941189365777) (lf 53332287348761) (lf 2040049)) (node (node (lf 87421443301511) (lf 15435874390) (lf 87421443301511) (lf 87421443301511)) (lf 12416622745) (lf 12986944727638820388896) (lf 3350935)) (node (lf 18144022470673) (lf 630857) (lf 68727060930667) (lf 3359091)) (node (lf 3288670247) (lf 114362766901390) (lf 134706483601589) (lf 136349643374616))) (node (node (node (lf 112161729937549) (lf 12886425658) (lf 112161729937549) (lf 112161729937549)) (lf 132503030833297) (lf 67626072694811) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 15369764960) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648939) (lf 1876195) (lf 3162451)) (node (lf 123705863954577) (lf 13490512007) (lf 7449960495) (lf 3391869)) (node (lf 32438747488267) (lf 16174948553) (lf 66528306077753) (lf 128653330300956))) (node (node (node (lf 11745353871) (lf 1572950) (lf 11745353871) (lf 11745353871)) (lf 16308986035) (lf 68725718605909) (lf 3195173)) (node (node (lf 119857371906203) (lf 16913309820) (lf 119857371906203) (lf 119857371906203)) (lf 139101174472891) (lf 1908841) (lf 3375457)) (node (lf 1368227) (lf 1663051) (lf 16175177937) (lf 95667175669776)) (node (lf 4094042157) (lf 102158438020455122562727954) (lf 8255266907) (lf 15369224222)))) (node (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 91277957943850287122169870) (lf 65426915254295) (lf 1007711)) (node (node (lf 5570453523) (lf 15436636262) (lf 5570453523) (lf 5570453523)) (lf 12013854871) (lf 6376087639) (lf 3162419)) (node (lf 86441664369572614550765582) (lf 12953526433) (lf 109412288176133265261609034) (lf 3441003)) (node (lf 11745435815) (lf 15906480331) (lf 1099011914909499570) (lf 12886147096))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 66526426865689) (lf 1974465)) (node (node (lf 86871620378758) (lf 16643981398) (lf 86871620378758) (lf 86871620378758)) (lf 16711688377) (lf 63229100089443) (lf 3227973)) (node (lf 53328528793617) (lf 1745091) (lf 139104396091627) (lf 3506547)) (node (lf 7046897705) (lf 1712209) (lf 8121147507) (lf 10940022812))) (node (node (node (lf 25840603766799) (lf 119859250413626) (lf 25840603766799) (lf 25840603766799)) (lf 8855234388183685070992) (lf 104576584825607806998102042) (lf 3490059)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826842) (lf 1892455) (lf 3424599)) (node (lf 123705863938201) (lf 5436416071) (lf 62129856946257) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 16174948497) (lf 13872496543862660726840) (lf 138548935098396))) (node (node (node (lf 97316510998665) (lf 1876160) (lf 97316510998665) (lf 97316510998665)) (lf 4094074931) (lf 68725987057741) (lf 3326245)) (node (node (lf 33537319477275) (lf 136354877866086) (lf 33537319477275) (lf 33537319477275)) (lf 106115557138589) (lf 66527500755017) (lf 3490145)) (node (lf 434221) (lf 12175328511995280900106) (lf 16175145137) (lf 9664380944)) (node (lf 12684992683) (lf 1744981) (lf 68727732084845) (lf 133051511095326))))) (node (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 7852433429) (lf 14020088513050675347548)) (node (node (lf 7674638247921714299016) (lf 16644571256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 123709890977997) (lf 3424553)) (node (node (lf 103914386186381) (lf 138554169589866) (lf 103914386186381) (lf 103914386186381)) (lf 9298010295745849426076) (lf 108807751456828358694338600) (lf 3309923)) (node (lf 1417385) (lf 1053962173263995074) (lf 64329148555347) (lf 128652524994576))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 97318524477583) (lf 103367511432038939215151126) (lf 909375)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (lf 12349390998) (lf 53332555800609) (lf 3309881)) (node (lf 720663361889681550) (lf 614467) (lf 130307900137643) (lf 3285391)) (node (lf 127004935774343) (lf 15906611405) (lf 66528306159669) (lf 123155503644696))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 106114751783081) (lf 136903762026649) (lf 3227907)) (node (node (lf 101715631349911) (lf 126458467762266) (lf 101715631349911) (lf 101715631349911)) (lf 1531963) (lf 8634112179769926238370) (lf 3211591)) (node (lf 88521357631633) (lf 1630279) (lf 130307900154029) (lf 3424633)) (node (lf 15637749927) (lf 62128917192721) (lf 7986798679) (lf 13087506460))) (node (node (node (lf 9731956871) (lf 128655343566906) (lf 9731956871) (lf 9731956871)) (lf 63225878454323) (lf 120960977617050) (lf 3359007)) (node (node (lf 50031738740763) (lf 15704342629) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860077) (lf 108203214782563847118569510) (lf 3391835)) (node (lf 8265006124671624773776) (lf 14027399367) (lf 62129454063665) (lf 3473791)) (node (lf 129205167055019) (lf 63227623530515) (lf 8389615731) (lf 12886196254)))) (node (node (node (node (lf 1006706695) (lf 1597475) (lf 1006706695) (lf 1006706695)) (lf 1433647) (lf 14295916693) (lf 16980549869)) (node (node (lf 1543675923) (lf 14630469699) (lf 1543675923) (lf 1543675923)) (lf 12416622741) (lf 121510733455517) (lf 3408175)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1432179320012783646) (lf 136904835915945) (lf 3424615)) (node (lf 1876141) (lf 7315497035) (lf 111830139851395168316571698) (lf 138548129792016))) (node (node (node (lf 13745036271623) (lf 16241680498) (lf 13745036271623) (lf 13745036271623)) (lf 96768768655502) (lf 53332287348821) (lf 2072817)) (node (node (lf 47830836387863) (lf 15033172054) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 12986944728738600517664) (lf 3522875)) (node (lf 87421510402190) (lf 1663171) (lf 129758144315562) (lf 3457393)) (node (lf 15503515783) (lf 14027382927) (lf 112434676543674628493180980) (lf 128653061865496))) (node (node (node (lf 9887797121271134814221) (lf 133052584837166) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 132504104607919) (lf 67626206978131) (lf 3416479)) (node (node (lf 7969822190145161576596) (lf 136354072559706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665754) (lf 860261) (lf 3342667)) (node (lf 106113677910169) (lf 12027664485213765386246) (lf 7584211047) (lf 3187075)) (node (lf 1400875) (lf 16174948557) (lf 66528440295513) (lf 10469810204))) (node (node (node (lf 96217938911367) (lf 138550948364346) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 53332555817037) (lf 3490079)) (node (node (lf 120409073885339) (lf 16242221170) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 127558852821158) (lf 3539291)) (node (lf 352291) (lf 14564335817) (lf 13577312605488242360368) (lf 85771570872336)) (node (lf 1417261) (lf 63228026183699) (lf 8255332459) (lf 119857371365406)))) (node (node (node (node (lf 4764917767) (lf 1335382) (lf 4764917767) (lf 4764917767)) (lf 34637904994343) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 5570224147) (lf 1597541) (lf 5570224147) (lf 5570224147)) (lf 12416606375) (lf 6510338139) (lf 3522863)) (node (lf 86441664234464075638292494) (lf 12953559201) (lf 61030211084331) (lf 3309929)) (node (lf 56628003266567) (lf 7315628109) (lf 134156727894226) (lf 10939990040))) (node (node (node (lf 110510650499207) (lf 102266258800686) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688749) (lf 66526426882121) (lf 2040033)) (node (node (lf 10671562903) (lf 15704342614) (lf 10671562903) (lf 10671562903)) (lf 16711622837) (lf 15101206689) (lf 3547567)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 68727060930637) (lf 3391859)) (node (lf 3825541159) (lf 13960298638) (lf 9298276040563618513108) (lf 138548666662936))) (node (node (node (lf 112161730035853) (lf 12482797626) (lf 112161730035853) (lf 112161730035853)) (lf 106114751733905) (lf 104576584825608357357961290) (lf 3547567)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 1908965) (lf 3277139)) (node (lf 123708011454623) (lf 15503777927) (lf 7449927727) (lf 3416479)) (node (lf 58827831894059) (lf 14027399313) (lf 13872496543863466164312) (lf 131951865233436))) (node (node (node (lf 783713206245908614) (lf 14631305306) (lf 783713206245908614) (lf 783713206245908614)) (lf 1089973376486105250) (lf 68725718605901) (lf 3227941)) (node (node (lf 119859250954395) (lf 128658296356966) (lf 119859250954395) (lf 119859250954395)) (lf 103916399599773) (lf 66528037642343) (lf 3408225)) (node (lf 1400995) (lf 58829979623499) (lf 16175177905) (lf 102264245534736)) (node (lf 7315267629) (lf 133605361361107) (lf 8255266875) (lf 126454441230366)))) (node (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 47834326425623) (lf 1007679)) (node (node (lf 1220629) (lf 15705071722) (lf 1220629) (lf 1220629)) (lf 101167016493206) (lf 6376087583) (lf 3277107)) (node (lf 86441664369572064459407374) (lf 12953460897) (lf 109412288176133265261609002) (lf 3457387)) (node (lf 96218610196615) (lf 13758980237) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 900812294652502150) (lf 11677646894) (lf 900812294652502150) (lf 900812294652502150)) (lf 11215841098488869093392) (lf 66526963769417) (lf 1843393)) (node (node (lf 1253401) (lf 16912449622) (lf 1253401) (lf 1253401)) (lf 12416524441) (lf 106993846205060452603936802) (lf 3260741)) (node (lf 53328528777241) (lf 1679561) (lf 132507057873101) (lf 3309941)) (node (lf 89464347826477860678582280) (lf 62128917192781) (lf 8121147495) (lf 95667980976156))) (node (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 8855301943827497320592) (lf 121510733439131) (lf 3326221)) (node (node (lf 32437673615379) (lf 136354475212896) (lf 32437673615379) (lf 32437673615379)) (lf 103366643761306) (lf 57731273482311) (lf 3473751)) (node (lf 106113677893777) (lf 5973352521) (lf 62129856913489) (lf 3359103)) (node (lf 90068884532266470469812234) (lf 8855446076609772716176) (lf 13872496542763149099064) (lf 10603487262))) (node (node (node (lf 114910844559501) (lf 15436611686) (lf 114910844559501) (lf 114910844559501)) (lf 7852171315) (lf 68725987057693) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557073053) (lf 66527500754985) (lf 3514795)) (node (lf 10773348927599370633250) (lf 14698520779) (lf 16174948529) (lf 119856431841296)) (node (lf 11611234445) (lf 5973385299) (lf 68727732019293) (lf 136350046027806))))) (node (node (node (node (node (lf 1597575) (lf 12483584058) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 14564368595) (lf 14020088513050675347516)) (node (node (lf 7674638256168252850316) (lf 16913006716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170901) (lf 139103322218715) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 133057014022256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228341807) (lf 136905372803303) (lf 3342691)) (node (lf 1482921) (lf 1679437) (lf 111830139851395719213367378) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 103367511432038939215052822) (lf 778303)) (node (node (lf 116560313385109) (lf 16644595832) (lf 116560313385109) (lf 116560313385109)) (lf 11946737814) (lf 53332555735073) (lf 3359035)) (node (lf 87971601793174) (lf 680003) (lf 129207851638955) (lf 3375473)) (node (lf 11745419399) (lf 15906480269) (lf 68727329415221) (lf 10201374744))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 136903761928345) (lf 3260675)) (node (node (lf 101715631349897) (lf 128657491050586) (lf 101715631349897) (lf 101715631349897)) (lf 34638710399019) (lf 8929260084949279064226) (lf 3342663)) (node (lf 106113677910173) (lf 56630687899719) (lf 139104396091565) (lf 3449251)) (node (lf 12416589993) (lf 12396716473473078755400) (lf 2039929) (lf 10469687324))) (node (node (node (lf 96217938927759) (lf 131953878499386) (lf 96217938927759) (lf 96217938927759)) (lf 63225878437907) (lf 120960977551514) (lf 3408159)) (node (node (lf 85232590957988797898440714) (lf 15705350250) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723570860061) (lf 108203214782563297027211302) (lf 3440987)) (node (lf 8265006124671490523280) (lf 14564270279) (lf 13577312605488510992464) (lf 3506559)) (node (lf 837765199746654370) (lf 63228026216531) (lf 8389615723) (lf 10603749406)))) (node (node (node (node (lf 1543626759) (lf 1335363) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 14832836821) (lf 16980549853)) (node (node (lf 3422724115) (lf 14631329882) (lf 3422724115) (lf 3422724115)) (lf 16443187381) (lf 139103053766861) (lf 3440943)) (node (node (lf 1302559) (lf 138554706460786) (lf 1302559) (lf 1302559)) (lf 106115557171361) (lf 8855486620552901755048) (lf 3457383)) (node (lf 1026919682631073954) (lf 6241787981) (lf 134706483716307) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 96218677297294) (lf 53332287348809) (lf 2072801)) (node (node (lf 47830836371475) (lf 827478) (lf 47830836371475) (lf 47830836371475)) (lf 1405154423310975000) (lf 12986944728738600452128) (lf 3244351)) (node (lf 1318945) (lf 1728707) (lf 129207784521898) (lf 3482023)) (node (lf 8486285992611741450374) (lf 13624729743) (lf 136905641320661) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 136351119769646) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 51133398278171) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550600218) (lf 893029) (lf 3211601)) (node (lf 123705863954585) (lf 12027736542807803314182) (lf 7584210991) (lf 3219847)) (node (lf 32438747504683) (lf 14027432081) (lf 66528440295481) (lf 15369207836))) (node (node (node (lf 10671480967) (lf 1572931) (lf 10671480967) (lf 10671480967)) (lf 16308936883) (lf 68725987057755) (lf 3522847)) (node (node (lf 120409073901723) (lf 16643981413) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 127558852591782) (lf 3244381)) (node (lf 417827) (lf 15638077641) (lf 13577312604388730732592) (lf 86871082516496)) (node (lf 3288703019) (lf 102157552558725185994768402) (lf 8255332443) (lf 123155906297886)))) (node (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (lf 34637904994319) (lf 65426915254355) (lf 1007735)) (node (node (lf 3422773267) (lf 1876163) (lf 3422773267) (lf 3422773267)) (lf 12416606359) (lf 6510338135) (lf 3211569)) (node (lf 86441664369572614550798358) (lf 106115288670369) (lf 59930565173323) (lf 3359083)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 134156727894194) (lf 95667712540696))) (node (node (node (lf 92919001391241) (lf 12886327342) (lf 92919001391241) (lf 92919001391241)) (lf 26941189333009) (lf 66526426882073) (lf 2040001)) (node (node (lf 10268893319) (lf 16107044950) (lf 10268893319) (lf 10268893319)) (lf 12953526441) (lf 1013430876934635680) (lf 3178821)) (node (lf 18144022437905) (lf 1646787) (lf 68727060930605) (lf 3424627)) (node (lf 3825606697) (lf 13960265870) (lf 9150688575524852891828) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 32437673631771) (lf 128657893703776) (lf 32437673631771) (lf 32437673631771)) (lf 102816351084699) (lf 1941733) (lf 3359063)) (node (lf 88521223381137) (lf 1035937878814244998) (lf 1974385) (lf 3441021)) (node (lf 58827026554891) (lf 16175079633) (lf 13872496543863466164280) (lf 133051376877596))) (node (node (node (lf 1187857) (lf 15033958496) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 68725718605853) (lf 3260709)) (node (node (lf 119859250970779) (lf 131956831289446) (lf 119859250970779) (lf 119859250970779)) (lf 139100906021037) (lf 62129454243913) (lf 3440993)) (node (lf 1466531) (lf 58829979607051) (lf 132507057660081) (lf 12886081552)) (node (lf 7315365933) (lf 119860996235458) (lf 8255135803) (lf 128653464518686)))) (node (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 91277957943849737030778894) (lf 65426781003799) (lf 974959)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 12349489318) (lf 6376054815) (lf 3178809)) (node (lf 88521357615255) (lf 869298094524989600) (lf 109412288176133265261412394) (lf 3506539)) (node (lf 127005338443943) (lf 14832771277) (lf 2007157) (lf 13087473688))) (node (node (node (lf 900812294652559497) (lf 119858445107246) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751783085) (lf 53332287234073) (lf 1135043461647171776)) (node (node (lf 31338296188951) (lf 123159932829786) (lf 31338296188951) (lf 31338296188951)) (lf 16711622825) (lf 106994141352965631956762658) (lf 3293509)) (node (lf 53328528777233) (lf 1745097) (lf 132507057873069) (lf 3252619)) (node (lf 11879653543) (lf 62128917192777) (lf 8121147479) (lf 102265050841116))) (node (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 8855301943827497287824) (lf 121510733373595) (lf 3522841)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 102816283967642) (lf 65427989127207) (lf 3490135)) (node (lf 106113677861009) (lf 7047094345) (lf 62129722695761) (lf 3383707)) (node (lf 102816082665643) (lf 1728595) (lf 16712114361) (lf 10940039198))) (node (node (node (lf 114909770817673) (lf 15705047146) (lf 114909770817673) (lf 114909770817673)) (lf 4094107701) (lf 68725718556701) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 131957099724906) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472861) (lf 66528037642313) (lf 3539297)) (node (lf 1384611) (lf 15772262603) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 15906218155) (lf 6241820755) (lf 68727329366109) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e3bf823b1081 0x1ddc48ac23b106d 0xc8c19484e0922f 0x5ac0b884e29233) (w 0xee41b283b49237 0x247e2de84e0923b 0x248647b854f108d 0x24842a685551095)) (q (w 0x248e02d821a9243 0x1992492c75f0e11 0x13d446e49278ebe 0x11043d5492991aa) (w 0x236422087ae9257 0xf3c1da492d9212 0x23ec49588d4925f 0x24c63a387449257))) (q (q (w 0x24ce3a287470e55 0x130c27549358ada 0x24e63af868a926f 0x1d1449dc7470ded) (w 0x176449fc4b1127b 0x13d42de85d49283 0x251649386f29287 0x251e32b875d0c51)) (q (w 0x252632787450bb1 0x1d724a5c75f0de5 0x253e379894d8ebe 0x254e25889518c52) (w 0x13844aac9250e81 0x16f42a684f51286 0x1a9e3af86a692af 0xf143c149598de6)))) (q (q (q (w 0xf143b7495b91ee 0x257e328870e92bb 0x8400444e789ce 0x13c4275836f076e) (w 0x25343a0496186a2 0x118a4b1c629129b 0x71428849658706 0x25a63af872692cf)) (q (w 0xf541a1496b8eba 0x19ba4b7c3cf12db 0xdfc4b649718caa 0x25b603283b9076e) (w 0x250a4b9c1e5045d 0x9cc1504935926a 0x2dc0d382a492eb 0x118c2c7852892ef))) (q (q (w 0x183e307860d0706 0xb624bcc9390e4d 0x1d9c314497b84e6 0x18a432a876892fb) (w 0x1cbc335466f8cde 0xd141dc497f8d22 0x260e1a283b69303 0x4aa4c2c0ab0541)) (q (w 0x1f943cd80710166 0x4bc09d8141122a 0x1ddc1e284b10ada 0x1cac004835312da) (w 0x250c3a2864f0dee 0x167c43e854d09ea 0x1254405862d1102 0xdfc1a1860f10ea))))) (q (q (q (q (w 0x21c443f860d0a52 0x221421884d90b62 0x18bc31888770c56 0xdfc1a1880b12c2) (w 0x21c443f860d0a52 0x183626c85b10c62 0x25861e281410961 0x1836318860d10e5)) (q (w 0x18a44b6c307106d 0x214c1db85f700d6 0x149c1a182d907aa 0xec24c3c87106fe) (w 0x261e438898712de 0x24543f280730459 0x12c42b6813b0462 0x6444c38777078a))) (q (q (w 0x1d7437b872b09c6 0xd1432b864f0e12 0x250c4ab87410e8a 0x12e424a859f09b2) (w 0x261e2de84f50a9a 0x261c4c4c43110e5 0x1834261859110fa 0x2204442860f10ea)) (q (w 0x18b4315887710fe 0x16c430886310c5e 0x16f42df88b28b23 0x152c2a888f68c1b) (w 0x125424b88aa8c1f 0x23ec2e288ba930f 0x126c45f498b8c1a 0x4624c3c987115a)))) (q (q (q (w 0x16fc41e498d81ca 0x72c14f498f909e 0x86a4c8c1a309de 0x5dc004499383aa) (w 0x265e1ec83b6932b 0x1a6a4ccc1530255 0x9ac338869b8e9a 0xa3c2dc426b82fa)) (q (w 0x16ac17186069337 0x8e42808568933b 0x25a64b48708933f 0x24cc2b449a18ace) (w 0x14cc27a89a38bb6 0x4aa4d2c5bd0aa2 0x56c43b49a78636 0x121c44349a982b2))) (q (q (w 0x1f4a243c87510ee 0x1aea4d5c7c90706 0x120419a86ef0e7e 0x1bbe0d484ec8903) (w 0x26b644382f110d9 0x26b417f82f910a5 0x1d4c3aa86f485ff 0x26be05a8126935b)) (q (w 0x224d8c0730251 0x224d9c88b102a 0x1d424dac8331152 0x1bf437d49b78cae) (w 0x26ee3af86e29373 0x17a443649bd8de6 0x1d5435449bf90b6 0x215c40380088d53)))))) (q (q (q (q (q (w 0x223c40c8008900f 0x223e40380ed1033 0x224e0c9bb0ea1 0x224e1c8711016) (w 0x1b0240ec81d1126 0x19ec19a89c58c96 0x12141e88342938f 0x1d8e3b18628890b)) (q (w 0x26ca348c6510d21 0x1d424e4c81d092e 0x1cc42049cb9272 0x21dc24b8872939b) (w 0x20f424b8840939f 0x274e1e5834293a3 0x27563f2849f10e5 0x118a410c8210011))) (q (q (w 0xb324ebc32d065e 0x1d1c36d49d984c6 0x109c4eec66913b7 0x1b5e3af86d693bf) (w 0x16fc48849e18e82 0xc243f249e3917a 0x279e397876493cb 0x27a615c80b50191)) (q (w 0xd0a34ac6550d29 0x1b5c379448f891e 0x27b63aa875293d7 0x23724f7c6530cd9) (w 0x12ba4f8c8ad0b7e 0x63a329c6530df6 0x23cc4198851047e 0x27d62f2860893e7)))) (q (q (q (w 0x27ce4f9824510a1 0x20564588815031d 0x63a4fbc6b70669 0x21aa419c8f31066) (w 0x1ff24fcc8590b7e 0x19ea4fdc7eb0b7e 0x1fba325c17d0c96 0x27a233dc49f092e)) (q (w 0x24e437949e9829a 0x125c42c49fd843a 0x3bc40c49ff90ba 0x280e0f282289403) (w 0x220a502c0730259 0x12ca503c8730b86 0x130c2954a09935a 0x283624b84ae9417))) (q (q (w 0x1b64507c7550dc9 0x1d41db4a1188ae 0x285619583569427 0x285e44d854d1141) (w 0x28663f083091069 0x286418583070fc5 0x23c42df88b09433 0x1fe42a587f69437)) (q (w 0x287e0d484ee943b 0x2312510c1a9045d 0x1f8a511c8f907ce 0x17942f587fb04e6) (w 0x1fa40044a258ffe 0x221427a8880944f 0x20da514c6350c72 0x13c2515c7e50616))))) (q (q (q (q (w 0x1392516c32b0662 0x1fd43fc8a2f89ea 0x28c44b4856c9463 0x1fd43fc854d09ea) (w 0x28ce41d80089463 0x12643f54a359006 0x1fda33dc67b115a 0x28c251bc7fb0976)) (q (w 0x22fa518c7fd0b7a 0x165251cc7cb01b2 0x46a51dc4d309b2 0x25fe185821d12fe) (w 0x23fa0d7c173035d 0x22e251ec5510a9a 0x46a51fc5c50b82 0x9b416c466f8cde))) (q (q (w 0xe5c1ee4a4185da 0x290e1db83b906da 0x212a328c6510e59 0x2122522c8ff0aa6) (w 0x2916522854f0a96 0x291e41e8431109d 0x1f2c46f8477117d 0x7ec103852c9493)) (q (w 0xcfc1a083dc9497 0x293e3af8716949b 0x24cc2ed4a518e82 0x29561aa83b694a7) (w 0x295e17381d5059d 0x1cda4e4c06f1391 0x1d7c39947378e8e 0x296e03789b294b3)))) (q (q (q (w 0x1cca52eca590e4d 0x1d042ed4733936e 0x18243278756936f 0xeec1db464f8e8a) (w 0xa0c14582da94bf 0x298e4f6874294c3 0x19c4532c74d0c81 0x75c533c17d0006)) (q (w 0x168c2ec4a6983a2 0x29ae037881c8b47 0x1cd2536c5a10ff9 0x29643a047358eaa) (w 0x19ea538c58914df 0x19ea52dc49714b6 0x181a52dca5b14d6 0x29b43ff4a6b85c2))) (q (q (w 0x190c320800294db 0x190e1b28a148c83 0x1d5a539c0b90011 0x110425949499292) (w 0x195c38b851c94eb 0x29de01383b68e2f 0xed253cc1a7045d 0x7aa321c3b90c86)) (q (w 0x75442741eb83f2 0x3bc2324a7b90d6 0x29fe1e9834294fb 0x131a32ac6550d59) (w 0x1d42263c17909a6 0x1bc09546ad8d4e 0x2a0e23e86049503 0x2a160e685310a55))))))) (q (q (q (q (q (q (w 0x261a543c3830771 0x24f42ed4a898706 0x13d42ed44b38966 0x2a361e2856c9517) (w 0x123a529ca530ad9 0x2a3e231848f8916 0x19c2548c24d0ff1 0x2a4e0be86d30e9a)) (q (w 0x8aa38ec72f0e39 0x8aa54ac1fb0402 0x1d5438c4a97837e 0x2a6e1fa84629533) (w 0xb2a54ec3d3076d 0x25e410d4a9f8caa 0xcb4197846892f3 0x1b4e3a686d29543))) (q (q (w 0x13d42594aa38d6e 0x1d3436544b3878a 0xcd41bc86b70d97 0x12162418484954b) (w 0x2a9e03780731469 0x2aa64ea8073106d 0x270a555c5330c15 0x1bc4e14aad8052)) (q (w 0x2ab4558c3b9155f 0x126c43a89d50706 0x2ac44ea4ab390e6 0x2ad601480089563) (w 0x2ade438880b1562 0x28a425c84eb10f9 0x1c642b4851b09e6 0x1a3432b864d0e4e)))) (q (q (q (w 0xebc48b821d0d16 0x15c03980691552 0x275431386230c36 0x18e4440853306e6) (w 0xebe4e7862f110e 0x4ac326c4b5076d 0xebc00480250052 0x273c0c8880b10e2)) (q (w 0x2adc559887f13aa 0x1bc012812c875f 0x1a2e230812c8caf 0x1c3238cc5330ad5) (w 0xb9c3e0470d8e8e 0x2ace03983b49553 0xece01080290765 0x21ca55bc4b50255))) (q (q (w 0xa9255cc8750936 0x8b448a4abb8552 0x2aec43e89a50462 0xedc3cd8355086e) (w 0x221444088870eee 0x18bc4cc84b5029e 0x21cc4e786350c72 0x202c43880090256)) (q (w 0xe0c43f89d5075e 0x2abc4ea43af9572 0x61416143af875e 0x2ac61d78ab0922b) (w 0x270a55ccaaf0259 0x2ac41d783b50046 0x2aee3aa86d8875f 0x97255ec4370bb1))))) (q (q (q (q (w 0x2212ec25f030a 0xeb455b425f86aa 0x273c4ea8ab1075e 0x202c4388a72875b) (w 0xeb64ea83ad075f 0x182a1e8c3d113a5 0x754299821b1396 0x202e31386230c36)) (q (w 0x6ba4e5c0730771 0x273e15382a10382 0x1e563cf87950011 0xcd40018a650d6d) (w 0x184c14885b893a7 0x5fe0bf80088c27 0xb7a4eac273054d 0x271c0be4a6584e6))) (q (q (w 0x20f424d883e938f 0x131626984c494e7 0x1cc2558c3c50961 0x104c2ca4ab78dfa) (w 0x2b061fa8465157f 0x1092561c3830761 0x186c30b811713ba 0x2b164a284ac93bb)) (q (w 0x2b1e24f80ad022d 0x131a564c2730b39 0x1d543334acb89d2 0x18a44a685d8959b) (w 0x2b3e2dd85a1129b 0x1d824a8c9510959 0x18a422a8ad1941e 0x13ba569c49508de)))) (q (q (q (w 0x175256ac36f06ca 0x13ac2ca84f30b3e 0x152c299851a95af 0xdac01e4ad98bce) (w 0x27ac258436b803a 0xc2408b4adb884e 0x2b343724add81ca 0xfa41f089d2959b)) (q (w 0xa2414882d895bf 0x2b864a284b08523 0x2b8e18480d7022d 0x13d4220893f0bb5) (w 0x2b421989de927f 0x5c01e49df958e 0x116201ec08b010e 0x8ba572c5e908de))) (q (q (w 0x845094a97952e 0x26f42564a13876e 0x1acc36649bd88ae 0xdee001837b0c92) (w 0x1b36034814b0255 0x24ba55bcab70df5 0x9cc2cb4ae786fa 0x13dc1df856695d3)) (q (w 0x2bae075812889ef 0x16bc0c7853f0a21 0x14ec4284aed8b66 0x1b6c49d84ac95df) (w 0x24ee4b88ac68db7 0x13b2578cae1022d 0x2bce0d185098a12 0x248257ac1bf035d)))))) (q (q (q (q (q (w 0x12b4314846f15de 0x1d7c37e86f30ece 0x17dc56e86650cda 0x19b63b086288ccb) (w 0x19923b3c47d12a1 0x19963f088351432 0x2bbe0d082bd0549 0x214457bc46f12a1)) (q (w 0x63c29f85431242 0x2ac056879715de 0x1f8442288030cca 0x199641a85f71432) (w 0x2be63a987550ec1 0x2bf63028afb8c52 0x16c442885e908de 0x1b0419a4aff8b3e))) (q (q (w 0x4bc06687968d83 0x109c15480cd817e 0x1bd436c85d9095a 0x18143a987550e86) (w 0x16c420a885108de 0x109a580c59f0822 0x181405587531576 0x214430e846f1602)) (q (w 0x2aee2cf85b115fe 0x63c2a481a50a11 0x13ac01484ec8a13 0x16c4284818515da) (w 0xd0426185950b66 0x15240c2850e8a13 0x18a44f3870e8b67 0x212c49084f5123e)))) (q (q (q (w 0x2bb62f48af693cf 0x13d448f89550bb5 0x2bde423884b1242 0x18124d0c9a1123d) (w 0x17a423784ab135a 0x2bfe2cf85b110a2 0x1b7a580c63d106d 0x2be430546df8dfa)) (q (w 0x19543b44b038c52 0x2c1e31482d1160b 0x20da4a2c945022d 0xeec1d84b098c76) (w 0x14c455d8aff068a 0x2aee2d7884f0b8a 0x2aec57fcb011081 0x18dc41b4abb908e))) (q (q (w 0xecc0af83dc9617 0x18fc15c82a5063e 0x63c29f8203040e 0x269a1d9c0b715de) (w 0xc7c3f08297154e 0x3d2586c12f0272 0x2a9c095812d028e 0x81c58686650172)) (q (w 0x20dc31d85490406 0x200c58583b30f2e 0x21042fc8341108a 0x29cc423883d0b8a) (w 0x1664139826f107e 0x28d441e8a731576 0xec21d9cb01107e 0x16ca332c3b50046))))) (q (q (q (q (w 0x1e5c16085e30ae2 0x211452384330b5e 0x10ac41e85f90682 0x19921d9c3b315fe) (w 0xecc2b8c9210ae6 0xd144d043b3946a 0xeec1ee80650772 0x213c2d9c4f50cca)) (q (w 0x12e449083410c56 0x14ec42585b10b2a 0x18bc2988847146a 0x212a1d9c3b310a2) (w 0x2aee4a189a19612 0x18143a987550e86 0x16bc427859f08de 0x2bfc2d888510bd2))) (q (q (w 0x2be43034753908e 0x291c57f4af98c52 0x148c2ca85af0ea6 0xece298883f0766) (w 0x14c458485b31095 0x1d4e17382cc8b67 0x2c2c42785710b65 0x104c2ca84b9108e)) (q (w 0x28d41a084630906 0xece1d983830766 0x15c62b38ab70955 0x13b21ebc3d70cc9) (w 0x142451945b38346 0xece1d98803108a 0xd5e1d8866506ad 0x200c284c6650011)))) (q (q (q (w 0x20ec1ab4a339076 0xd0c1d0839b15ff 0x2c36422883b0766 0x6ba587c9631285) (w 0xa7c1508b11804a 0x2c560728b069627 0x2c4258bc2731431 0x2c4614f82a1030e)) (q (w 0x63c2dc850d0b65 0x130c2ca859d0512 0xd0c2a08545161a 0x20ec42288030766) (w 0x15061d08afe8767 0x12c415480ab0199 0x1b7437c85db084a 0x159c396872f0e92))) (q (q (w 0x291c1ab83bb019b 0xd0c2068407107a 0x213c2de84f50a82 0x211442589211616) (w 0xecc1ef85311076 0x15064208495108e 0x35407d81090f79 0xd5a07dc12f05c2)) (q (w 0x150641d85410ae6 0x19450c8151010d 0xeec1e2877304e6 0x15c441b82030412) (w 0x17a4237854915a6 0x171427a88450bf2 0x211c24a884b1242 0xa042d6472d8a62)))))))) (q (q (q (q (q (q (q (w 0xd14260895715ee 0x1bc41db87050e7a 0xcd43b986bf00ca 0xeec1df83c5077a) (w 0x211c42188011072 0x2439680cd1096 0x2c2c4278a4709ea 0x1604401884b1242)) (q (w 0x12541ef85310a26 0x101c20683fb06e6 0x1714291840b0b2e 0x20ec1cd8343107a) (w 0x33642383b3108a 0x148e3b9813b0fc1 0xedc004806500de 0x15cc2568421068a))) (q (q (w 0x1bcc36c8633148e 0x1b8c372875f0eaa 0x21442f4846f08aa 0x20f42e280cd0a76) (w 0x200c24a854106e6 0x211c1d983df1076 0xe841ab40cd9082 0x20fc1fa83430736)) (q (w 0x211441d83b3019a 0x15064b58628819b 0xcd4380874d0d6d 0x33658080cc8d6f) (w 0x2862371c5c51079 0x247a396ca2b05e6 0x71c152495789ea 0x2bfe15b829e92d7)))) (q (q (q (w 0xfda35dc6bb0669 0x2c361d9883b0896 0x14442758ab509d9 0x9bc0c74ab5830a) (w 0x2c6e1aa84f09633 0x165c58c8009034a 0xecc5868ab50816 0x20ec06684c31616)) (q (w 0x13c20d2c803108a 0x14224b3c4eb12ce 0xfd41a1839b0742 0x20ec40181a5107e) (w 0xeda0d2c8450766 0xd5427883b38042 0x200c2b984c30012 0x33606681a51076))) (q (q (w 0xa920d2c2bb0549 0xdfc1ab45098582 0xd5a55ac34307a2 0x20fc1c08463073e) (w 0x2ad655a88408703 0x12aa586c0e508b1 0xcd258cc42713d6 0x127431446bf8d7e)) (q (w 0x12e42ca4b1d8bd2 0x167414485b8963f 0x271434142898b2a 0xd2c0da8197066a) (w 0x247c27185a9068e 0x1d2c38889430bb6 0xeec25586fb0dfa 0x291c237837f06ae))))) (q (q (q (q (w 0x20ec42188011072 0x213c27a85bd070e 0x2ad441e849b108e 0x212c490883b0686) (w 0x2c2c2fc82890972 0x20ec1a18381108a 0x18c441b4381908a 0xe0437dc851070f)) (q (w 0x271649e85d48703 0x12aa55ac1350959 0xf341ab4b218bfe 0x211441d834306fe) (w 0x2a8c19a43818702 0x20dc12c87729547 0x1bf43754b238276 0x2c1658286288dd7))) (q (q (w 0xb5c41a85eb160d 0x14b423481cd01aa 0x24845874b2584c6 0x16f44f34b0f9096) (w 0x16f458749e7908e 0x38c56f4b0f908e 0x1a45698ae50fc2 0xd5c1db877306e6)) (q (w 0x12ac1dd83c5077a 0x1d7c3aa86f30dca 0xd1c1a5875d0ec2 0x24844f38629068a) (w 0x210c40088391096 0x20f442385bd1076 0xf72372c46f0bd2 0x1d561ab83b900d2)))) (q (q (q (w 0x2ac3b986cd0f2d 0x12b421383c5017e 0x1cbc37986dd0956 0x247c384870f0ebe) (w 0x13d449085bd15ee 0x4aa05fc8471096 0xf740a886cd8172 0xd140048aa7076e)) (q (w 0x1b9431f8b17017e 0xe041a0883b1006 0x2104523846f0bf2 0x16642ca84b91602) (w 0x1b96585884f107a 0x1b92387c3bb06ad 0x1822372c6fb1612 0x1d5c2568ae501f6))) (q (q (w 0x11bc2f486f70dce 0x1d1c3a28aba81f7 0x12ac1b9870e8e5f 0x11bc41d86f701f6) (w 0x2c044208a470e5e 0x16c420a841310a2 0x213c1c086e50b3e 0xb32372c8471616)) (q (w 0x24844ab470f960a 0x1d52397c8471096 0x2c9458b80bf068a 0x20ec4b2838308d6) (w 0x211c2de8341019a 0x291c2ca84b90b32 0x20fc41e8b011082 0x2c2c1c0884f0dca)))))) (q (q (q (q (q (w 0x122c4b240bf9242 0x1b9441f80bf10a2 0x259205fcb090702 0x20fc1c080bf0826) (w 0x120c42040bf8dca 0x20f4539849712ca 0x1c2205fc381017e 0x253c25743819296)) (q (w 0x115a241c46f163a 0x259a245c62915a2 0x1b962ca85af04be 0x1c2616981fb03cd) (w 0x211440186390dc9 0xdfc1a146e59076 0x20ec42286e50eab 0x33405f84c30a52))) (q (q (w 0x1d1412f8ad68dcb 0x263c52380fb0e8e 0x16542cf883b1006 0xe0c41f8495109e) (w 0x105420985af10a2 0x14a41b985950b62 0x210405f80cd0986 0x20ec42287550dca)) (q (w 0x33405f84c30a52 0x3ee0b08a2a817f 0x10820b0c19109c5 0xcc4263425f93c2) (w 0x131e1958aca882b 0x9d2262c1790989 0x13642da427582ee 0xfde19783f68b63)))) (q (q (q (w 0x13222dac4d90b6d 0x5d40f344c982f2 0x7a60ba81e883cf 0x266a1fcc32f07f1) (w 0x13642dc45b789b2 0xe1619683848b73 0x1442287c4d50a1d 0x135c2a444d589aa)) (q (w 0x152631e8a288a23 0x184a0f5c17503d5 0x5dc38446138826 0x140e266850282ef) (w 0x26722d6c4d10b59 0xc941bc46e58bd6 0x7760b681dc86f3 0x9a2282c4cd0a09))) (q (q (w 0x5ac0cb426982de 0x14e62678538832f 0xfba1f9c32707e5 0xc9c1f843ef864e) (w 0x76e0b681da87e3 0xd3a0ccc16b0331 0xc8c1a6434f8646 0x12fe0b884be869b)) (q (w 0x130225ec1710979 0x127456e417182e2 0x1c2605b8aee8983 0x168a3a2c49515c9) (w 0x5bc13545a38b76 0x9ae2f58a5682df 0xdea3aac5e915a5 0x1f7c5134325864a))))) (q (q (q (q (w 0x1d760b68a6886f7 0x2bb23afc49715b5 0x12644ef4761892a 0x200e24b8b188fbf) (w 0x26f24a5c49915e1 0x604004494f892a 0x266e51887f48303 0x12ca241c4990905)) (q (w 0x192400144b38b7a 0x191632280028c93 0x12a001c6470005 0x19c40be404b8cb6) (w 0x196e339817c8c8f 0x5f2338c67502f9 0x19e40be46738cee 0x6f634281bc82fb))) (q (q (w 0xc3233ac6b10619 0x1ae419a430d8d5e 0xcd635e83348cef 0x18a21b1c6c906c5) (w 0x1d9431446798ed2 0x6f63a381bc8c53 0x198a1b1c74706c5 0x1bf402546638dfa)) (q (w 0x197e35a865e8097 0x1b0a342c74d0e01 0x1d3433e46af8e9a 0x1a1e3a686868cfb) (w 0x196a358c74f0e05 0x1d3c33b465b8e9e 0x191639f86448cef 0x1aea338c73f0ce1)))) (q (q (q (w 0x1c9400146b58e7e 0x19ce39286728007 0x1afa19ac7250669 0x1acc32e46b98de2) (w 0x1a0e35986828cbb 0x1a62344c6b30d11 0x1acc32446998d66 0x19d635986748c93)) (q (w 0x220b9c1730011 0x5e400441838306 0x5a60b4800882f3 0x220bac1750011) (w 0x207c00446b3901e 0x1af641280088d77 0x2235fc82d0011 0x1eec00446c39056))) (q (q (w 0x1bc641880088d93 0x2237ec8270011 0x140c740098ee2 0x63e408818e800b) (w 0x12f225fc329097d 0xca40b844bd8652 0xca626584be82e3 0x5c225ec4cb0979)) (q (w 0x225c41041718996 0x1c0619884c4897f 0x184a264c4d30991 0xcc40bc44d989b2) (w 0x5a6406816882f3 0x1aea309c3210d65 0x225c0c746b3912a 0x1aee44d86bc831f))))))) (q (q (q (q (q (q (w 0x1b0a35ec8a30d7d 0x1f1436446bf9142 0x1b2645386f08d87 0x22378c89d0df9) (w 0x153c4cf40098ef2 0x9ae183826a8dfb 0x24fa381c1390fbd 0xd141d847258b7a)) (q (w 0x171412f89428e7f 0xd540d684f084bf 0x1d3605c8a348e8f 0x1d96553874f8256) (w 0xa9a3a9c0db0ea5 0x144ca47698042 0x1de61ae89c68ee3 0x13ee27d84fd138d))) (q (q (w 0x7a227ec0f305b5 0x1eee16f82db03f6 0xd5a3e2c5410ad5 0x102455f47df86fa) (w 0x165c205859c901f 0x207e08c87e09023 0x18a207dc15301f5 0x212c5228ad90e3a)) (q (w 0x2bc32448219092 0x209e08d88258162 0x5ca415c0270255 0xd5451a482d835a) (w 0x225e1ef8b1e9063 0x165244dc59f15d1 0x1451a489d87ee 0x26761ef8598927f)))) (q (q (q (w 0x2c0a092c0ab0249 0x21244258a450a66 0x26f60d68a34933f 0xa8414f81ad0175) (w 0x1f1629987c493bf 0x278628e804906f1 0x3544f3c3df08c9 0x27bc08b4a27884a)) (q (w 0x27b43854a2992fa 0x28c629886048e17 0x115a4e0c9c108ad 0x115a52bc73b0dd6) (w 0x27044fa4a69959a 0x29ce2f782e701b6 0x11542c385170c09 0x26ec22b4abb93da))) (q (q (w 0x2b2e0ff8510957f 0x2b462948acd8a5e 0x2612569c02102e5 0x193c2ec498584c6) (w 0x1c5635c87148c9f 0x4aa56dc38308cd 0x294456c4add80c2 0x29462d084bb1286)) (q (w 0x260e21380571305 0x2be256fc4611465 0x4dc5634ae58a66 0x2bbe52a8a3495db) (w 0x271a539c47714e5 0x159a578c5370a6a 0x1b1c1a74af78a82 0x170c41e4af98c92))))) (q (q (q (q (w 0x2c1606a84649607 0x115a568c38315a1 0x24fa58bc0d908ee 0x2a8c1f8493f908a) (w 0x13cc0c884ec87e3 0x140e0dd85029547 0x25f258cc3df08a9 0x282a58ec5bb0bde)) (q (w 0x6dc2eb4b1f839a 0x1812592c5010ada 0x1c8c29c4b278a66 0x1c8e25e85888a73) (w 0x1812594c4c30511 0x130c2944b2b8b52 0x176c14085ac965b 0x2541f945ad8baa))) (q (q (w 0xcd21f9c421084e 0xf7c36a80bf06b2 0x20e4421842107e6 0xfd405f4b2f909a) (w 0x2cc6422883b0686 0x1762599c0eb08c9 0x19dc38985d50a06 0x4a40308a348a07)) (q (w 0x2cce59987e08e27 0x182459ac9ad0959 0x2ca419f80be966f 0x168459340bf908a) (w 0x7fc19e8510964f 0x130c596852f019a 0x2ca62cf8596819b 0xda6278836909d9)))) (q (q (q (w 0x2ad259cc2f305b9 0x3bc3de87e108fa 0x3544ec4ab581da 0x2c6259dc4650b32) (w 0x2c6606680bf06e6 0x208259ec1f903d1 0x78c2884b3f8972 0xb725a0c52f0a52)) (q (w 0x159a5a1c2ef03c6 0xf7c2c54b458a6a 0x12f42c34b4784c6 0x2d2e139829e9693) (w 0x45a594c4b91651 0x11f42574a6994d2 0x2d3e23d86c0969b 0x1246248848d0685))) (q (q (w 0x14a429783a51595 0x194e329897c874b 0x11e423d87150a09 0x12bc25881b906c2) (w 0x19444dc85670ad6 0x146a1b0c62912fa 0x51438945058bfe 0x14142c3471381d6)) (q (w 0x119423383df06e6 0x141623e87bd01d6 0x12bc38ac9ad0c15 0x9d2565c47d05ce) (w 0x2d4615382a50506 0x118a5a9c0b9035a 0x2bc2144b5587be 0x14f42944b5787d6)))))) (q (q (q (q (q (w 0x14bc2a281e68a7b 0x11141a145458a52 0xfe42314447888e 0x4e4056875e96b3) (w 0x191c34381da96b7 0x1d8c39b858683b7 0x2d762e288468d0f 0xca25afcab7095d)) (q (w 0x26e438f4b618d6e 0xe7e1cf834296c7 0x5c25b2c27305b5 0x9cc5894b678d6e) (w 0x2dae342864696d3 0xdcc39f4b6d82e2 0x1a40a281288e7f 0x108439f845496df))) (q (q (w 0x2d6239fc6d71376 0x2dc656883a50682 0x44406a81270fc1 0x1bac21284570156) (w 0x4a2088c12f0dbe 0x1ef43b980eb00d2 0x4e409e81410fc2 0x1245524b73825e)) (q (w 0x2dd641884ea954b 0x25425bbc40712c9 0x207a088c97d0222 0x2d6240fc057154e) (w 0xf9c0884b7986fa 0xccc1a74b7b8bde 0x24432483250d8e 0x115422b8015008e)))) (q (q (q (w 0x79a00ac4250842 0x19451a404783fe 0x104c20589648123 0xcce04883b4864b) (w 0x12ba363c34116f1 0xa7a5bcc3c5027e 0xccc3b94b7d84c6 0xe0c5b84333878a)) (q (w 0x9c00e80ce96e3 0x2adc2b54b7f942a 0x17542ac86049703 0x525c1c5bb0b42) (w 0x103c5bb401587ce 0x27b44988b82881f 0x1bcc37a86f7128e 0x14f25bbc5bb0956))) (q (q (w 0x2e0c37d453d86fe 0x1d043a88b091096 0x17bc1f38b7b0e7e 0xccc5bb4b838b76) (w 0x119a5c2c84d0bca 0x2b7e1c1896515be 0x123c4288b851341 0xe0c1d8835115be)) (q (w 0x211441d8b83107e 0x52247c83d109a 0x17945bb40158bde 0x108440f89809707) (w 0x259423383df01aa 0x2e0c37d4b858706 0x213424789a10776 0x2dec5848920891f))))) (q (q (q (q (w 0xe0c51949a18b76 0x248427a857096f7 0x2dec1dd85731096 0x20fc1c185290a62) (w 0x123c42384151342 0x2134420883d148e 0x28d2247cb0b109e 0x268627883b70042)) (q (w 0x1bea5bdc5a113e9 0x29144a38751164e 0x21242f685bb1096 0x24f649e84ac8df7) (w 0x2c2c4278b090df5 0x1b12247c84d091e 0xeec19946fb8cee 0x181453185d48667))) (q (q (w 0x16845bb855b0aba 0xf9c39f4b778b76 0x2e0e13c816e8e7f 0x11525c3c3531469) (w 0x225e2f38ad9112e 0x213a5c4c9d51069 0x114c08b4b0b9616 0x4c1a74453884a)) (q (w 0x2e362f981109717 0x22725c7c3bb0955 0x156c19f86050b3e 0x1d4441884ab12ce) (w 0x283c4dd81110dea 0x2fc58c84c307be 0x263c41e884b108a 0x2fe42885e90896)))) (q (q (q (w 0x1a421380b10fc1 0xec41da8649068a 0x1b0444b837306ee 0xef41df859f0ee6) (w 0x12ac30283bb078a 0x1d4436f86eb1532 0x19b41f083e90de6 0x14cc5c6894712fa)) (q (w 0x17a405f8849148a 0x212c40088391086 0x2fe4c7883d10a2 0x2082066c3830199) (w 0x1a14365832913c2 0xef41df85a913ee 0x1d4454c84ab0c0a 0x14cc4a3866d0de6))) (q (q (w 0x3344248a450bce 0x136c4c780bf107e 0x212c2c088391086 0x123c58588510b8e) (w 0x7cc2b440bf9082 0x6d4578817d0c16 0xef41df84e30d72 0x165425585db0972)) (q (w 0x1c9c3a087510e1a 0xf842cf85ab0de6 0x2c3c4a3876307be 0x20e442185e90222) (w 0x13d42de89211002 0x2cba088c84b108e 0xeec1de83b1068a 0x1bcc36f84ab067f))))))))) (q (q (q (q (q (q (q (q (w 0x2c3c4a3897d0b52 0x211c2de89211096 0x15c21f0c83f0706 0x250c2fd85a9067e) (w 0x1bcc37b86d71262 0x20fc1c184f50b7a 0xcfc19984aa867f 0x212c2c0838307c2)) (q (w 0xcce41f8921108e 0x176c0f981b70c95 0xef41df86c10ad2 0x16ac2d487270e82) (w 0x2c3c4a3899f0ae2 0xccc42485e70a66 0x16f427a883d0222 0x214405f88471242))) (q (q (w 0x210440088391086 0xe1c585884b091e 0x2124066883e817f 0x44642885e70bd2) (w 0xcce41889bd09e1 0xcfe1ea8b87076d 0xf3c59843e18122 0xe0c04883e1076a)) (q (w 0xfa61bf892e87c3 0x123e58585c7148d 0x29fa05fc841017e 0x20c44d043cd879a) (w 0x225e05582a49063 0x2fa44ec1470f79 0x26ec00a40bf9612 0x170c25686f30dae)))) (q (q (q (w 0x1a7634e8268802b 0x2a9239ec6b90e79 0x2a64328851d09ee 0x12ec33686291042) (w 0x179441c88430b82 0x21244258533148a 0x109c5c5866e925f 0x4624cfc76313b6)) (q (w 0x764070851f008a 0x1abc412899e808b 0x128c1df86c113ee 0xee20ecc47b08f2) (w 0x293451a809106aa 0xe0c5b88b59082a 0x2ad44f3482595be 0x1abc1a788350842))) (q (q (w 0x7644fb8001008a 0x20e442184b1077e 0x11ec23c846b1002 0x210405f846f107e) (w 0x27bc4a386f30a66 0x19b454c897d0dbe 0x2124522892f091e 0x212c41e85c3104a)) (q (w 0x20fc23d847908d6 0x179442080bf08de 0x2e12000c851109a 0x1bfc37989710dae) (w 0x2b7c1dd88410962 0x291a022c0bf08d6 0x170c02281d98c66 0x2fc237883f107a))))) (q (q (q (q (w 0x140a357c84d1082 0x1d0425885d506be 0x13cc5ba45038de6 0x26862e185d5133f) (w 0x26e425883bb1061 0x21042d089a10e96 0x132441e8633109e 0x442886af1076)) (q (w 0xd7c4fb4831909a 0x107402184e10c82 0x35451481190162 0x161c04d83df08ca) (w 0x148428d85ff0b12 0x12c41dd8a3306e6 0x27bc54c87350e1a 0x25f433687630de6))) (q (q (w 0x211c25d8551128e 0x200441c88431062 0x20fc23d847908d6 0x179442080bf08de) (w 0x1abc41e85c31092 0x764426800110a2 0xd82000c8410002 0x1bcc1e28ab10862)) (q (w 0x29144978533128e 0x179441c88431096 0x1092058c5c31092 0x1b7c0348145024a) (w 0x2914058897d0ee6 0x170c41f80eb0bca 0x2ac553812c8163 0x168428186d7084a)))) (q (q (q (w 0x210c26d8633109e 0x2c42ab85c31072 0xe0c23283df107a 0x20fc23580eb08ce) (w 0x1ef442680010fc2 0x11bc23c847b08fa 0x2c64208851017e 0x19b454c87350a09)) (q (w 0x21242f284bb0aa2 0x1ef407584670706 0x11bc41f846b08fa 0xd82092c841017e) (w 0x18cc4258a450a66 0x2c42518431148e 0x20f42e18125108e 0x3ac23383831092))) (q (q (w 0x21342f280010fc2 0x1ef423588391086 0x2144237883f08fa 0x2d72000c841017e) (w 0x20fc0008045019a 0x210405f885108de 0x6b427740b1907a 0xd0c51a850b06a6)) (q (w 0x119c232837d07ea 0x12c2092c8451076 0x25c44dc881f14be 0x207a0ecc7210e3e) (w 0x19941dc83bb15c2 0xd540ec8ad906e6 0x12e409280d5146a 0x263c2e288470666)))))) (q (q (q (q (q (w 0x2144237883f08d6 0x20f40008841017e 0x2c605888491096 0xca451983731041) (w 0x49642485e709b6 0x7660d6835509dd 0x263c0588507146a 0xefc35b81248163)) (q (w 0x251c37984b10776 0x20e4421884b148a 0x11458488490bce 0x160423d84790162) (w 0x11bc41f8001107a 0x2c605f884110a2 0x1f8441380e11711 0x15c553881f0042))) (q (q (w 0xd141a383b70d82 0x210c21284210156 0x4962e288011072 0xc1318043160d) (w 0xfcc1a186d51022 0x4641a28353012a 0x20d43f083b7022e 0x35407680eb103e)) (q (w 0x2c09283df08ca 0xeec519837d146a 0x1bcc4f786df0962 0x179c2a8894712fa) (w 0x17140228849098a 0x211441d80b1108e 0x11ec23c88011072 0x1ef4000883d0b02)))) (q (q (q (w 0x2144237883f08fa 0x123c05f846b1082 0x79c29540019082 0x61c38000808b) (w 0x1cea04ac9c50961 0xe841a140b18dbe 0x2ac455b856c824b 0xcfc1a14333878a)) (q (w 0x20ec1fa809115ce 0x267c2b3433f908a 0x1f821b0c9470e4e 0x14cc1b0448f95d6) (w 0x2c24581884b148a 0x21242f28001094e 0x11bc41f846b15be 0x24ba1b0c841017e))) (q (q (w 0x13241b088471612 0x11e4235883b15be 0x2fc237883f08f6 0x10821b0c84d1082) (w 0xd141d4883d16aa 0x1c9c2b384f309d6 0x2c0c4be89470dbe 0x21242648a450a66)) (q (w 0x11ac41d884b104a 0x20fc00084a7094a 0x179442080bf08de 0xd864288361109a) (w 0x20941b0892f108d 0x11ec23c846b1612 0x2fc428846f107e 0x148a1b0c84d1082))))) (q (q (q (q (w 0x263a048c091154e 0x2b5a262c8370c6e 0xdcc1d48931167e 0x18dc2318763109e) (w 0x1dcc41b833f098a 0x291457587e10276 0x129409780cd0222 0xd84000809115de)) (q (w 0x20fc235847d0f7a 0x210405f885108de 0x2a2c42740cd9612 0x1d8c22282a91262) (w 0x28c2e280cb0192 0x740138343107a 0xdf42f38a3506a6 0x2b7c1da83b71092))) (q (q (w 0x129409788451076 0x1ef40488b730f2e 0x2144237883f08fa 0x210400080bf08d6) (w 0x334490884b108e 0x7bc34c823c8223 0x13dc28f84f90d82 0x1c9c54c85670ad6)) (q (w 0xdcc37189470cda 0x179c29983f508c6 0xf3c1ea88490686 0x211441d877307c2) (w 0x11e425388391086 0x20fc1b0800108f6 0x11ac420885108de 0x4ec24741ef817e)))) (q (q (q (w 0x7bc088433f825e 0xf8442485511096 0x4048833f0ee6 0x20fc1b0847d0f7a) (w 0x210405f885108de 0x2cca066c0cd108e 0xd0c04483f51646 0xdf451a8353003a)) (q (w 0x3341ed83b5076e 0x1dcc09788451076 0x11ac1b08091067e 0x11bc41f847d0f7a) (w 0x210400080bf10a2 0x2461f384248003 0x1082000c3870001 0x13d42b640bf87ce))) (q (q (w 0x65808000819b 0x1ef2088c3c51595 0x1c5425641ef82ba 0x2e04558433f88fa) (w 0x9d414f4361878a 0xf8623e8b36870f 0x111623e813f166d 0x9a2247c4f51269)) (q (w 0x12f42c3858907ca 0x192c32387070d36 0x12e4271426995e2 0x16844a489f487cb) (w 0x158c25544a58c42 0xdc40e484d4898b 0x11945a382da86e3 0x13e6310861d01da))))))) (q (q (q (q (q (q (w 0x140e075874d024d 0x14162d585a915e1 0x9a2029c39d00a5 0xba4173850109fe) (w 0x18142ea894305d6 0x18742d089f5164e 0x27b43798a590c42 0x9a637b89310dea)) (q (w 0x2bc434282790e45 0x11ec27f853313ee 0x17544a1860708f2 0x18742d086090bb2) (w 0x27b43798a590c42 0x148e37b89310dea 0x188428082ad0bb5 0xefc27f856c8d0b))) (q (q (w 0xac449f46998c4a 0x1abe26189668d37 0x5f236ac02502e5 0x130c29746e384fe) (w 0x1c8e173860a8e2b 0x1d3627f850115e1 0x166238cc54b0e31 0x179c555481f85ae)) (q (w 0x37407086489043 0x20c62fb8b0c904b 0x6ac2788527045d 0x24d607682dc925f) (w 0x16524a4c471129d 0x8b2203c411080e 0xf9c508441180c6 0x7ac1174595817e)))) (q (q (q (w 0x24c42ea41eb845a 0x267e1cb838492cf 0x1bda2d6c73d0b59 0xbc0a084b106c6) (w 0x1cf62f7873e86c7 0x1cfe2ed895509c9 0x1bdc2fd89311285 0x186c30c84ab0ae2)) (q (w 0x130c566461989ea 0x17443024955965a 0x188430e864e9343 0x26f60cf82288c9f) (w 0x462048c5c30121 0x236a4e2c0d9093a 0x17ac2f2885d04e6 0x279e09f87b693c3))) (q (q (w 0xb9c13586ad1041 0xf1450488208d5b 0x28261e983b093eb 0x26524b4c96909c5) (w 0x29bc2c34a11803e 0x1a5410d4a339286 0x7544bc4a6f839a 0x8344e649798e32)) (q (w 0xc741d649cd8cf6 0x3bc4c34a7f845a 0x2a2e42e867b0252 0x8b416d86571329) (w 0x261c077831d062a 0x19ec42e8a8b075a 0xe7a545c9cd1126 0xe7e23484670812))))) (q (q (q (q (w 0x944e58a8903d5 0x2074552c67b004e 0x2a2e54582c5139a 0x207453fc1a714fd) (w 0x273433d8a8b0256 0x267e4cf83b6939b 0x29605282b3019d 0xa92545c1a703d5)) (q (w 0x2e44d94aa78352 0x273455ac4971557 0x2b3633d8073025a 0x2b5e0ba8173045d) (w 0x272e195832d1395 0x2b5c5528a7f0255 0x1cc56680ef1396 0x125c24a88ab0cf6))) (q (q (w 0x1bc36649cd939a 0x29fe33d881d0d9b 0x11e29780470a51 0x2a9652d812b0cf5) (w 0xee41da8365073d 0x125c555867a86cb 0xa8253fcaa514fe 0x61c0e08aa584ea)) (q (w 0xeb2566cb51035e 0x54443b4ae182a2 0x273453f867b1226 0x6540c98a6695cf) (w 0x2bbe23e86ac94cf 0xd3619186fb0699 0xfa37dc6950431 0x1804165403f80fe)))) (q (q (q (w 0x2c0e10385109603 0x2c26566802116a1 0x2c2e010802309e1 0x1bfa4e6c9cd13a1) (w 0xe8453a852d14de 0x18dc48e83dd1176 0x202c45a8a89076a 0x1f1c3d082e708fa)) (q (w 0x189c1d68147029a 0x29fc097867b0c46 0x8ec03b84970aae 0xeb203bc3c5139a) (w 0x27fc03b88bd0c62 0x2e44ca4077892e 0x3bc555812c9017 0x125c4c3867b00ee))) (q (q (w 0x1dea03bc67b1392 0x29fc33d807715c2 0x2ad40964077892e 0x3bc4e8c07700ae) (w 0x19ea537c9870cf6 0x18c445e49d193a2 0xa9253ac49715de 0xee418d8ab58052)) (q (w 0x26cc53a88b51512 0x1f1c4e880d5023e 0x27fc03b8057028e 0x29fc4e6849714de) (w 0xa7a03bc3ad0cf6 0x237a405c2a51016 0x51c3e582e70c62 0x1dc53f867b075a)))))) (q (q (q (q (q (w 0x15162a28ad093a3 0xed448e8a4d0249 0x1dc44988d30aae 0x235c544852d14b6) (w 0x5444e681cd03aa 0x1dc53f867b075a 0x29be05c881c824b 0xb3c06a8a5b025a)) (q (w 0x189c10d868d0d52 0x2b9c4e6861b0c46 0x49403b867b13a2 0x47c55a881c94b7) (w 0x29fc1b283b90636 0x1dc44988d3130e 0x296c02b83ad0cf6 0xb2c0c88b7c94b7))) (q (q (w 0x29d634a86550432 0xc6c299851f0e42 0x188c313863111be 0x2b9c4e68a7f0c36) (w 0xdcc09283ad13a2 0x261c52d838311ae 0x195c40e412580ee 0x195e53186068c37)) (q (w 0x1dc449861b1015 0x4944ff867b01de 0x10241fc4077930e 0xa5c4e4812c8813) (w 0x186e4c3867b01de 0x186c16d830f0759 0x19ec0778a7f00ee 0x1de4c3812513fe)))) (q (q (q (w 0x1dc45b849711b1 0x1dc31d83ac80ef 0x4961a98a9c80ef 0x2952187c1910431) (w 0x1b3c1e3461b80de 0x14cc30343c78cee 0xeb631e83ac8cf7 0x14ba367c4bb0b11)) (q (w 0x1dda1cdc52b0736 0x261e43b87e50276 0x12b24e4c1290fd5 0x2c0c16e49cd88fa) (w 0x19e24e8c39b0a56 0x1435e49ff953e 0x8fc0024a5b91da 0x8fc3b84a63848a))) (q (q (w 0x144034a7f848a 0x5cc114486190c2 0x2a260c7800502ea 0x253a54ec9b90e75) (w 0x2b4c1144a9f8862 0x2b4e0ef8ab58456 0x2b863f487f31512 0x2b9e3f9800506f5)) (q (w 0x29b4538ca710bad 0x98c13987fb146e 0x2bbe3fe86210c3a 0x188430e86570bad) (w 0x29b42cb87fa8caf 0xb6417086570b3e 0x1fdc3ff853315de 0x270a577c7fd09ea))))) (q (q (q (q (w 0x21ec0ef8b03800a 0x8bc0388180961b 0x21c443d8771052a 0xacc15e8b0d05b2) (w 0xae44f288531456 0x2c0e43d8b02961f 0x195a58cc0711385 0x16da591c53309ea)) (q (w 0x2ad22dbc5971022 0x2c0c587820110e2 0xacc15e8853161a 0x2c3e15c89e51456) (w 0x29ca597c06d1385 0xa9a539c3e70b42 0x1b40ba4b31816a 0x2cce1218229045a))) (q (q (w 0x1f042c5847714ad 0x3bc074888310ea 0x189c310861d13aa 0x50c5544a5781aa) (w 0x2cbc440812b1646 0x21c418388371666 0x275436788829553 0x1d0452c8aa910a6)) (q (w 0x188430e89890bb2 0x4443bb4aa9816a 0x4bc0a1814b0f82 0x2cbc440812b0a66) (w 0x214c18388371666 0x2aa42d0888313aa 0x2d443886270c3a 0x2aa61f388728223)))) (q (q (q (w 0x3bc52b888310ea 0x2d415c8a5793aa 0x53c43b4b23961e 0x98c55781110256) (w 0x2d458188851662 0xaa415982c1057a 0x44615c887d161e 0x16da598cb2f0255)) (q (w 0x220c2e385f9052a 0x144c38082b90b42 0x24f42ec4b338222 0x11dc4398431127b) (w 0x50c0a787c110ee 0xaa43138621025e 0x6ba59bcb0f0572 0x2cdc0958a8100e6))) (q (q (w 0x4440e08b0f016a 0x69c41b4b339666 0x3bc42989c3060e 0x111259bc0b5025a) (w 0x2cbc0d74b3f9312 0x2ccc43a8b370042 0x4440e082b9161e 0x2cce16088848223)) (q (w 0x270a088c2b90222 0x44415c8b37835a 0xee41aa89c2968f 0x25b64b6885296ab) (w 0x270c5acc3550055 0xae406280c7155e 0x3165a38111161e 0x31e15c8aaf161d)))))))) (q (q (q (q (q (q (q (w 0x31406380b50255 0x98c59140c5961e 0x220c2d0812d054e 0x20dc183885313aa) (w 0xae458782c1110a 0x18e42558876818f 0x16a444084fb0722 0x182c27a85d10b56)) (q (w 0x1bcc3a884e30c12 0x116437489bb12be 0x292c29583730972 0x189c31286210c3a) (w 0x2214404887910de 0x21f410382e103da 0x3a443a87c108ee 0xb6406a8b3701de))) (q (q (w 0x31c0c8829505be 0x2c0c0f182c1161e 0xc1c42982bd0566 0xae4062887f106e) (w 0x44601089c2818f 0x13ee153826314ad 0x49c0a78b3f10ed 0x189c30e80610eee)) (q (w 0xb7417a87c105c2 0x275444185a109f6 0x31c08882c1110a 0x31443f81e3161e) (w 0x214c15e82b31606 0x270c15c8837060e 0x130c27840618572 0x13ee26184ec818f)))) (q (q (q (w 0x71c2e8c2b31605 0xae4117822d03c2 0x295e0d389c28dd3 0x21fc37480610572) (w 0x1cc03082b9018a 0x2c3c05a8b0f00c2 0x31614582d880c3 0x1ba615c8a570dd1)) (q (w 0x2c8e0e381c10451 0xae45878b2f0dd1 0x1cdc554858c8dd3 0xdcc23884590dce) (w 0x14ac29688770972 0x21d43e088830c5e 0x3bc074826304e6 0xbdc16e82d901aa))) (q (q (w 0x214c58181e30a86 0x20dc18382b3057a 0x189c310861d0dd2 0xae40308887161e) (w 0xe642da86148dd3 0x2b722dac3850682 0xe8c3324b3f8296 0x2cfc12e820b00a2)) (q (w 0x270c07780e90b6a 0x14631682f705ba 0x2d402882d71571 0xaf458182c1161e) (w 0x9cc03088870566 0x8ba028c2b90dd2 0xa540288b0d165e 0xaf41598b0f0572))))) (q (q (q (q (w 0x11c409784b280a3 0x1f0409589890eee 0x21f40108b3f10ea 0x2cdc4e180ef01d2) (w 0x220402882a705b6 0xaa4317862d10ee 0xb044428b0f016a 0x2c0c030888705ee)) (q (w 0x14615c82b3057a 0x4fc2b5847116bd 0x1ddc48b8877078a 0x21d43e08b3f0c5e) (w 0x270c07780e9156a 0x7fc101888105ba 0xbdc02885310a8e 0x221c43886270c4a))) (q (q (w 0x2c0c58780b500c2 0x14615c82b3057a 0x176a12ec92509c5 0x138c49287411312) (w 0x13d431286210976 0xf144c484b08747 0x52c3a587771372 0x167c59885d7025e)) (q (w 0x13d41d188830b2e 0x6440d4887d0e02 0xaa43138621054e 0x2c3c05a86e910fe) (w 0xc1c41b82c1110a 0x18b4440862f10ee 0x18615c8061110e 0x18414a8b2f03d5)))) (q (q (q (w 0xc1c41b8b0f0dd2 0x14615c805110a6 0x18630e83e7153d 0x7aa1d1c81107ed) (w 0x3121fbc22f03c2 0x11c43ed40c58506 0x53c095454788de 0x1ef409e87968b6b)) (q (w 0x252630e89488dd3 0xa9a392c3c50e49 0x25b416181a70506 0x504392498980a2) (w 0x211c420884b0e4b 0x2a7e42787970ee6 0x2c3632587070651 0x151c3e4847d119d))) (q (q (w 0x2c3e2d089008a8f 0x2cc63c685a10f11 0x24f631386211279 0x28460948a1105b5) (w 0x267236dc6db0121 0x151c524499d8b3e 0x4f4536893c8a8f 0x1ff43db87fb0882)) (q (w 0x11040a083609493 0x2d760d5822c968f 0x5d4573819d0821 0x5ca0cec7e903be) (w 0x674115822900c6 0x2a6456c419d8fd2 0x7c012822c8823 0x2dce2de894696bf)))))) (q (q (q (q (q (w 0x2dd6124824315cd 0x80c0c2818b15c1 0xb641008ab495c3 0x1de2100c7e904e6) (w 0x7cc0db827f071e 0x15a430386050ace 0x2df62a7856c8ef3 0x15a25c0c06506f5)) (q (w 0x17b44a34b8589ea 0xa7c0388994970f 0x11925c4c1a9045a 0x14cc57b4b8b81da) (w 0x2e360ea851c95ef 0x1f925c8c46f0fd9 0xd541bd4b938c62 0x2e5e2f58628972b))) (q (q (w 0xdea5ccc5e10549 0x130c2788b9b835a 0xe0c1da4b95972a 0x2e7e038837a973b) (w 0x17b425d84e70c51 0x291e523884089cf 0x13525d0c0b90f29 0x272c56b436f86de)) (q (w 0x10dc3f54ba38172 0x2e40d3802a974b 0x10dc3d2406d80da 0x10cc46e4ba78862) (w 0x1e825d4cba70f66 0x22ec5d5c8ad0882 0x10dc4424bad9752 0x295c1524baf90e6)))) (q (q (q (w 0x2ece4f283af1763 0x2ea399c7330c0d 0x2ed6150829f034e 0x1eb2385c70b09c5) (w 0x1fba5dbc8d70866 0x18dc31e87fd0882 0x2eb25dcc7e50f22 0x10cc4394bbb8c6e)) (q (w 0x2ef65dd879b10ee 0x18f431a8baf0f35 0x18dc5234baf977a 0xcdc01d4bbd92da) (w 0x344095806702e6 0x5344e14bbf80a2 0xa940cd81a7177e 0x2ef4028842b016a))) (q (q (w 0x2ef61628307175e 0x18f405a8b2f0b69 0x2efc31e896c977f 0x2ebe5d782c5177a) (w 0x2ef63fe84310fd5 0x1dbc3db83c51699 0x2d36097815f02b2 0x18f431b8bbd0fdd)) (q (w 0x2ebe1848baf0fca 0x2efe17e82fb15cd 0xf9c04880b10b19 0x7240e2822c8163) (w 0xcf41c2891c838b 0x1c040cf8a889783 0x272c0b9419f89a6 0x11ac23285469787))))) (q (q (q (q (w 0x49c00f89b2978b 0x2dcc3a04bc78252 0x34a5b9c9430a9a 0x17432440d38142) (w 0x154c4c94bc98d82 0x132619884c89327 0x2eaa5e5c32f0da9 0x1a45c04ba7974e)) (q (w 0x20c624e88309703 0x2cfa048c49b0121 0x153427b4b3f8166 0x2c5e24e8b1689ef) (w 0x26323a9c5e90ea5 0x127c5ab498d893a 0x2fe2e180be96af 0x27725c6c5f51719))) (q (q (w 0x28ec14449dd8c3a 0xfc619383f08513 0x2d6a51dc5ed164d 0x2a841cf4b278866) (w 0xcf619e87de873f 0x2bc23efc5eb1595 0x17bc2ca4acb899e 0x1d36266874c8b2b)) (q (w 0xd8a282c4cf0a09 0x5ac53343638782 0x299e03b8a9e82d7 0x139a54fc54b15ed) (w 0x127c41344e78aa2 0x209e2a98978893f 0x29d2311c62316ed 0x125400a4979860e)))) (q (q (q (w 0x1dc60c78770802b 0x263253ac5e9162d 0x170c5ab498d8612 0x2fe24d80be95e3) (w 0x2b3a57bc5531719 0x126c2ca4acf8bca 0xd8e21f83628b2b 0x139a21fc5e7153d)) (q (w 0x5345a644e78b82 0x1cf624d873c953f 0xe1258bc5c3170d 0x4d43ed445f88be) (w 0x16e42cb4b4d91be 0x13d427048119022 0x2d6e1f3894896af 0xd925bbc46b08c9))) (q (q (w 0x187419f4b878706 0x2ebc173833f8c4e 0xadc1588a88971b 0x2cbc52b822c9757) (w 0xb144f2896d92da 0x1a6e15b869a94af 0x295a5e6c2850541 0x18741f04bcf8c76)) (q (w 0x18dc4f243e18c4e 0x2f44162896c97a3 0x12e42cd496d8c6e 0x63c0b9459b87be) (w 0xce424989d697a3 0x13b41b484d48927 0x5d44e5837a86d3 0x8a4116830900e2))))))) (q (q (q (q (q (q (w 0x2f5600f837a97a7 0x2f5e32d86a1055d 0x8ac29981e10fed 0x1dbc5c9806b0ffe) (w 0x1fe45d7862712c2 0x1fba5ecc309179e 0x159c5ec8bdb8c7a 0x1d2c4dc87490ca2)) (q (w 0x2b9c02887910c4a 0x176c0cd8a570562 0x1fd45e787f909ea 0x1ff45d78bd30352) (w 0x2f66184862112da 0x1ac11581fd010d 0x18f43f789610ede 0x1e445738bd90776))) (q (q (w 0x295c31380510562 0x176c3a589b90336 0x1ff427a8621175e 0x1fd45e787f912da) (w 0x2f661848bd30352 0x16a40b8835b0d6d 0x193c25284ab1042 0x1edc23e860b0a6a)) (q (w 0xb845df87ef0ffe 0x2f6418f863d0c62 0x27b44dc84e309ca 0x1d043a1874b124a) (w 0x1894310861d0bb6 0x64452b8baf0c4e 0x13d43f887e70336 0x2f3c3fc896d0ffa)))) (q (q (q (w 0xc245e981a90fea 0x21c1ce8054894b 0x1dbc0358a95076a 0x18f43f783bb078a) (w 0x6dc1408b6a8c9f 0x138c2b6860902e2 0x14dc492865113da 0x1be437a82690a66)) (q (w 0x193c25585710de6 0x1fbc3ff87b708fa 0x18f431882e1177e 0x13d425282a9063e) (w 0x1fc43fc87fd0fea 0x188430e87e70fba 0x2ebc18486270c4a 0x64452b896d179e))) (q (q (w 0x5c65e981a90336 0x250c291828116d9 0x2442252c6f71262 0x1cfa291c8fd09ea) (w 0x2f0a327c6250c42 0x2f4c0b886b7834e 0x1ade35b8bd282e3 0x1cfe3128621145d)) (q (w 0x295a517c5a10889 0x1ac1db4a958c7a 0x2ac45b5c3bb0ede 0x1d2c1a289b90962) (w 0x189c31085db0c9e 0x13d40978baf0612 0x2ac41a28b6a8c9f 0x24944dc873f0962))))) (q (q (q (q (w 0xc2431387410e96 0x129412e4b6b975e 0x12b429985370de6 0x1884173847d171a) (w 0x13d45d786270c4a 0x57c4ae856c84bb 0x6dc37c87910ca2 0x11f412e84ad0d0a)) (q (w 0x2ebc313862516d6 0x1fc43ee87e7025e 0x257632784f50612 0x1cfc2b383470a09) (w 0x1bcc37c89250ca2 0xf144b082ad012a 0x5740ac876f0f22 0x18c43ff895d0f6e))) (q (q (w 0x188454a87ef0c9e 0x295c5d786270c4a 0x1f9c0b8812f0322 0x25b43fe84f50fba) (w 0x1fe45e981a90fea 0x1fac1848bcf0d6e 0x1d3a0b8c3090d6e 0x4bc1e2877300d2)) (q (w 0x2ebc31384ad0956 0x5c442582c51432 0x20fa327c307179e 0x11f423787bd0e26) (w 0x51c07589ae8d6f 0x1adc3de883f14ce 0x2104327847d08de 0x176c3a589b9152a)))) (q (q (q (w 0x2ebc31084db09ea 0x212c1628a1914ae 0x25b40b8884f179e 0x51c28146b7860e) (w 0x11f423787bd107e 0xa540a3831e8a07 0xb9c27685970f7a 0x213430584c305c2)) (q (w 0x13fc2cf85a10a0a 0x176c2ec84f30a02 0x1bd437b89ed1262 0x2ebc310861d0c9e) (w 0x213c41c88011096 0x140c35b884712da 0xb1450c8841179e 0x1c4e1838a5702e2))) (q (q (w 0x24c428e86851619 0x187437986f7149e 0x1a4043473f8c4a 0x12ac3b983bb009e) (w 0x1a6c3cb873f12c2 0xb1c172831f00a2 0x28ec41086e505c2 0x210c4008baf0c4e)) (q (w 0x212c299896d109e 0x28640a38307179e 0xb1e52b82c502e2 0x1cfe1dd861b1469) (w 0xb1c3ad89b90956 0x140c4238baf0c4e 0x295c0b882c51432 0x2cfc51a42c7860e)))))) (q (q (q (w 0x2e3409f86e90ee6 0x212429982c70f7a 0xb1450c88410e26 0xc1c35b8bcf1096) (w 0xb1e52b863d02e2 0x214435bc63114ad 0xb1e1838171058e 0x65e1a4867f032d)) (q (w 0x141412e865b06c6 0xab415583e10a6e 0x1e5c3b982e7171a 0x51c0a681510f7a) (w 0x20045d78627025e 0x210442888391086 0x286416386b70c7a 0x213c27a8a57058a))) (q (q (w 0x2f3c0b8884b12da 0x65c271425d860e 0x1414252865b0e5e 0x20045d786250c42) (w 0x213c27a88391086 0x1bcc492853712da 0x1bd44f686090502 0xb8442585330c9e)) (q (w 0x1874423825d063e 0xaa431e88410a06 0x286435b8851179e 0xc1c52b8171058a) (w 0x197858e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(10,156547503123621811077211596800598703620128),(30,515043509127709532471063355532),(31,7711639835105849180297),(34,8707921672960638042284),(35,1058470170803519662),(37,129660024460957366941220875),(40,12416393279),(41,111611974123661),(48,2454456317570733495200563322945562),(54,891808944158212231),(59,1835103),(72,12618090910408166268950),(74,2454463750953809599534918059819040),(82,7969952806079227412616),(88,20273120544809029145508866894342799382),(95,12618090910408166268998),(98,102816753819818),(99,1094503917571063974),(102,111225640025578959729721392),(105,65288783476248604570755208),(125,1013405584475693119),(136,12886270095),(146,132504641192071),(176,108205022599515166275854434),(180,1097763),(181,2089335797133173826439968242941962),(183,34458075442046894512341010),(184,96768767811643),(185,13020487814),(186,13020520582),(187,103915862737067),(188,1859718),(190,14905419600110310195234),(191,13020504198),(192,13020536966),(193,13020602502),(199,107214464712872),(203,8486294967368423006248),(204,1324114368224616454),(206,56523923687580201645121566),(207,70730536080009972552138919),(210,136902151028886),(215,1035923583082487942),(222,127243279689435022388150280),(226,128104850071694),(236,15571148935),(237,2028384577127457100133599765872650),(238,10994736881380184383498),(243,102266259734699),(244,128654538801323),(245,1053944579131490446),(247,7121226927307466588188),(256,73449143412097343691145246),(302,792722052015972411),(303,2454458798286921186300601679102022),(308,3936251688831021646868733900778557884997058589),(309,94905289007684416478355482),(314,133053390684339),(324,9298276039463033012434),(328,134702725243050),(355,96761251586104),(383,103914385932346),(390,1783460090947682334),(391,91280061088855168773382186),(402,134705946779861),(404,194621209362531),(409,2292184663456931943283922103959569),(410,14794739153262386675778),(414,1035948324778778818),(415,309517654397539365418002808861),(422,30226318708690562383929350),(423,1468229558448218118),(427,1035942277062131906),(432,2292184664665857762898551278665745),(433,31435650401709160040439825),(434,8412701696993644462222),(436,9150666051479267508390),(437,109412682498185),(439,1117024664621293736),(440,1117024664621359281),(444,1486237360156401674),(445,10604298270),(448,2941281),(450,128657491853515),(451,1089973376754548902),(461,129207784546474),(463,8412701700842472407194),(465,1094498968896430258),(466,9298240006267967611082),(470,1843295),(471,12886204567),(473,114362498211975),(483,277328795487568756363026300994),(486,1085492868750647490),(488,1026944424327389378),(491,132506252296327),(496,309520072249178594676352221213),(498,108207236208804011422048294),(500,129206374768782),(503,12470404365078758055954),(504,282280555275775397087943393298),(505,56831352566439494956843066013801676870),(507,837765749569536142),(508,16242082003),(515,133605831155925),(516,16242155731),(519,129207314882773),(520,15385147569556775780426),(522,16242229475),(543,309520677302469803284835729470),(546,2535603292888472296341775027773457),(547,9187505488733100589209),(553,3813816732415768103091356063246359810049040406),(559,1053963822531436699),(576,2028478672963555933725056765018140),(577,2535593387554769270362435278340127),(578,8412728729038447321282),(579,995401079087431770),(581,2474746158743703583135799550918682),(583,299616552525290464019779026992),(584,8412710713539151020189),(585,9298167939876896923804),(591,67962582269071984779177599206112215050),(601,2454451367624149555046293497446417),(606,194620672491619),(607,1876102),(608,10551947470165694996502),(610,871543943833138935718927335473),(611,133056142303399),(612,16242262243),(618,1117024664621220008),(620,136355885326525),(627,34760565381074805980643366),(635,13577312604388663763017),(636,7505036313164029066113550463688767),(637,1094503917638443174),(638,8043627195683594027164),(641,58337090979484575342501934),(642,2535600817311215543840439949131810),(644,136900338983062),(647,1080992019110232232),(648,1135039063399170220),(657,9298276032309361516649),(668,14610325769466728251436),(670,132506923581645),(672,13614246630430757077054),(674,623994324019996184868996726958),(675,1135030266030686301),(676,15100354663),(696,2292184664666116030829683582632016),(712,139104664576106),(714,292188609283274450977964998682),(717,1099011911687364691),(721,13872496542212319518776),(726,4192708897484716978948441061965146411800002626),(728,1135043461982863572),(729,127558852821161),(730,1013397337601654926),(731,9298276039463032791218),(732,1135043461982617780),(744,864792844824805529),(774,15436030071),(775,131956831281259),(777,1097795),(780,2535605770280298477968316596682832),(781,127007552954503),(785,20771662187727206311753767545383616574),(788,15643388478538807754814),(800,14351864145614343323654),(801,126457394348166),(802,14647012050793696149510),(803,14315123789751604543522),(804,15089733908562725388294),(805,15089887040847405711394),(806,123708346998926),(807,12987300514758430023739),(808,3481969),(809,2474746158743814272607990684565536),(810,3547451),(811,309521584107519482296520900664),(813,14499591230488700059682),(814,3350797),(815,3547417),(817,3514653),(818,13960298631),(822,15348240573359454928958),(823,2474746158743703447995371713904654),(824,14647165183078376472610),(825,14794739135668052885538),(826,1842006886103498782),(827,14499591248083033849922),(828,15938536383718160580670),(829,114852565098911132782780476),(830,3186983),(833,3350823),(834,113643491664796120766554137),(835,2474746160557867156877481502982206),(836,3350827),(837,8080624275417260540046),(840,3481903),(842,3547439),(844,111225640025571810890735664),(845,869296444586426414),(846,1801471740275482642),(851,3383611),(852,3416379),(854,309519165923766777377276010522),(855,614091710584585833374241325254),(856,3219811),(857,1097829),(858,14647165200672710262850),(859,139100032589883),(860,14942313105852063088706),(861,15436136550),(862,16241442930),(863,16107225200),(864,15052993570294320398402),(865,10470080540),(867,133055672705229),(868,16644096120),(869,3187019),(870,10738720903),(871,916112505662633731796509712434),(873,3187027),(874,13020487831),(875,3383639),(877,2332717293200714834256562932154390),(879,3514711),(881,122105197404643204859756578),(882,14020088512500382261301),(885,3514715),(887,127558852821167),(888,15704572010),(893,130870278536229392593797158),(894,13577348635934796931113),(896,15705358563),(897,292183168932524154519998906393),(900,11342651527),(901,115154538245347964873359398),(902,3449191),(903,2474746158743703448010766755971098),(906,1094503917571096746),(907,124826092376219787239112746),(908,13577366650333239574576),(910,3481963),(913,114852565098906733326589981),(914,299615645461932319828600889361),(918,1139514621251797055),(921,13688047119723903418428),(922,3416435),(923,3449203),(926,1022601340946293633720005623895),(927,1040427182105174062),(930,12765709902292852490266),(931,15503999111),(934,2535600816102142132265419658395682),(937,94905288935628472513347613),(938,309520677191744295698673778750),(942,2170465435547780508135207559380998),(943,292183168969494213759305252886),(944,309520677191744295699076333600),(945,15495814525949131341886),(946,95668250337326),(947,20771662180298054328394591107333488669),(948,97866602373255),(952,1026919683100868776),(956,2329668603827992449123508991316224334333540157312899424290),(970,10201645080),(989,1053945129088696474),(994,20771662180298961502433198090561765424),(1007,309517654397566396361548759069),(1025,292183169117072673797571133462),(1027,12483346490),(1029,106664977285279),(1031,133605831188693),(1032,9298276039463032750258),(1034,98967590600790),(1036,14630830170),(1038,15033483360),(1039,9003105598140983894171),(1040,14020088508102268911676),(1042,123615100291544634567647238),(1043,2535581007247054731934273276076046),(1045,896304297448423559),(1046,15503736999),(1048,12765561280205473407007),(1049,1135006073687965820),(1072,837768498281513018),(1095,707150362641645626),(1099,12349390871),(1101,133605830910069),(1102,7121226927308406112284),(1161,8264925050529462878257),(1162,9150449853405299318936),(1163,864786795631353905),(1164,13208400242012188368963),(1165,13208400242012188368931),(1166,13557637262),(1167,108203325463028289376108614),(1168,131956831797359),(1169,747749031476021552104815714321),(1170,3383655),(1171,3383583),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,9150666047626010296409),(1175,71032915212461105579409543),(1176,3449209),(1177,3088753),(1178,986391685037899933),(1179,1094503917638443206),(1180,3383599),(1181,130869429985993204787527705),(1182,299616551934913580619765579808),(1183,810743601982406702),(1184,2454463750953551331603788172034080),(1185,13872496542763753201752),(1186,106691171848117653227126806),(1187,15237560108917197619262),(1188,240187873930756292923244126234),(1189,240186966941153587736965496854),(1190,2474753588802602672452393478111288),(1191,302086689431369227345535959066),(1192,2474746158743814272607991221436448),(1193,2474746158743814272605791661309984),(1194,76171292834334579537576138),(1195,108203325476542386793103430),(1196,2892091),(1197,8855473062466563088465),(1199,3481959),(1200,106389641527148872540037137),(1201,13909394535610109902910),(1202,129207382008018),(1203,15532703510497325809752),(1204,111527760786504077349240870),(1205,97318121816214),(1206,136901009334331),(1207,1026937277300359313),(1208,3547423),(1209,1058448728514674830),(1210,133603213639830),(1211,101166815060103),(1212,8782738957191926365701145071312938),(1213,133603280773290),(1214,15790962431128484167742),(1215,2231297803637913398598737577820174),(1216,13557153863),(1217,846813855367675056892862971919),(1218,12348448791),(1219,1008911880251637793),(1220,614076294787912172270412423231),(1221,16644882551),(1222,10551947470165694996494),(1223,136351119761454),(1224,127006882021545),(1225,91277847263391892245962766),(1226,13020586118),(1227,123708346867854),(1228,1013397337400287374),(1229,5030631862443535406965795980623902),(1230,133602609111123),(1231,1053962173196845198),(1232,940872213290302515005761486937),(1233,2454463750047336645297924152426544),(1234,309521583996834513706558095408),(1235,869296443579613326),(1236,88521223381088),(1237,914316493377454108),(1238,3121505),(1240,96218006151322),(1241,1097814),(1242,16912531580),(1243,15200662117169748443192),(1244,3514721),(1245,3383643),(1246,1040428282691272873),(1247,1135026965348048954),(1248,115154685747236362636640282),(1249,1572998),(1250,86441553689108172293513230),(1251,2028448957264014187371642338213922),(1252,720660612304781342),(1253,13087662239),(1254,106390084249006641569333277),(1255,1035925782508257414),(1256,76171182131347188388020378),(1257,2028448957264014187361744988487686),(1258,133603213492374),(1259,14765744323),(1260,94907281323600021660590106),(1261,3449175),(1262,304559849242337851056201089046),(1263,1040432680939012248),(1264,1008904731211292768),(1265,138555109113975),(1266,105563719983163),(1267,5829873742162616893457),(1268,869282149525782664),(1269,2892119),(1270,3416445),(1271,3514655),(1272,136354475204704),(1273,9298028306845622304814),(1274,2535581007247682056356711945732113),(1275,14315123807345938333762),(1276,136351925067834),(1277,136350046019614),(1278,106691762143936809099640846),(1279,2474746158743703448010766755971114),(1280,842260551895662682),(1281,1058448728581857446),(1282,96217939001494),(1283,16241918071),(1284,132504708784326),(1285,1094504467595583658),(1286,12986944727638753280032),(1287,3416411),(1288,58639839069342331684733079),(1289,7674737343058112921744),(1290,126457260597382),(1291,131956831969391),(1292,102266259619903),(1293,16644874359),(1294,1080992564033478686),(1295,127558852591791),(1296,127005338452110),(1297,8929260079443331440723),(1298,1135005522992259102),(1299,6937128844259199331200007646961686),(1300,2474746158743703447995371713937430),(1301,105564794503231),(1302,15503745190),(1303,20771662187727205721381391043062374417),(1304,14020592917858611003484),(1305,20273181399470921277283024751456616530),(1307,8929278060856559296542),(1308,8265123215508995563547),(1309,114852565094406983399596124),(1310,131957099716711),(1311,16241320039),(1312,106115422920874),(1313,8855446081007416115342),(1314,131957100232815),(1315,1117015864567865390),(1316,343045836832909663850946092758835541557273),(1317,129206173802669),(1318,1080987070167130256),(1319,3383659),(1320,309521584070648513799190675530),(1321,2454463750047336627274729013051440),(1322,127007552815239),(1323,105564927942715),(1324,3383667),(1325,1089970077414260850),(1326,3039601),(1327,13288718417),(1328,102816753819802),(1329,8412584591307564245127),(1330,133603213525146),(1332,20272633710031183635254380965589630998),(1333,14020376745076497219692),(1334,9298275992726473170974),(1335,123155973857376),(1336,2474753588802602694975889844142130),(1337,309521584070562936609103634461),(1338,12765709898993713274909),(1339,114359343890567),(1340,96218677100679),(1341,9150422825756194070571),(1342,990912328639144095),(1343,68915929924028158407221423),(1344,87971601760391),(1345,114852565098911132447154205),(1346,129207783759915),(1347,129207314727054),(1348,8412526042313250930856),(1349,1053944579131293831),(1350,111225344864159682556985361),(1351,76472970792326687528386754),(1352,7121240445803803050014),(1353,12507342870528068485154),(1355,96218677321870),(1356,3416427),(1357,1094495670428672202),(1358,3039585),(1359,7139886074005461652203005257957406),(1360,14698438810),(1361,127008760471591),(1362,1089973376754548886),(1363,127005942472854),(1364,105560834531411),(1365,10671546454),(1366,13356236967),(1367,12886204559),(1368,106389641527148872540094481),(1369,114362766712991),(1370,106664440488106),(1371,3023201),(1372,105563787837590),(1373,38094512531769952951723853362240288182028896788562),(1374,113643491687329513676931097),(1375,124826092304153396034289690),(1376,1094498968963555482),(1377,129207314809030),(1378,10588867999156358807584),(1379,86441406115155582617075737),(1380,133605831098555),(1381,2535581007851665260734022372622370),(1382,8929260061855977750662),(1383,309521584070634995852476137528),(1384,9298240006267967594700),(1385,873801143859667117),(1386,127007620407462),(1387,106664373108870),(1388,13356005721448725102666),(1389,129207382007962),(1390,720663361621205127),(1391,8670960626971994079278),(1392,8744598960287524306974),(1393,86441664356061815668711446),(1394,20771662180299868307491891451347320892),(1395,810742502202261534),(1396,134156727894203),(1397,986376289995956366),(1398,86441406115155032525709329),(1399,2810231494007347251109430599662369687195811870),(1400,12618090908207934595091),(1401,132506655146153),(1402,1035925232752582790),(1403,13355929156955920621615),(1404,252561531298705554139634548742),(1405,14056968488199786315838),(1406,2535603293493636254492482014511166),(1407,106114818842790),(1408,6368986137433000385474047752159274),(1409,105565197271208),(1410,120960977616923),(1411,2474746158743703448010216396111898),(1412,8929260061855977750671),(1413,127008760782983),(1414,282281160255261575416230772770),(1415,8929278042715825545322),(1416,1035929081513132206),(1417,1035929081311772840),(1418,20273120532428419716024364739324100639),(1419,124825834121802204677070910),(1420,12886335631),(1421,127008760971399),(1422,129359527328805596001165374),(1423,1094504467595583531),(1424,871547570905799729630734385232),(1425,101716571013289),(1426,7627097171416302116710106792591401),(1427,35666890738839013051064345),(1428,133602609111139),(1429,114852565098913881226182741),(1430,1094504467595583690),(1431,105564861620367),(1432,9298248963432396005392),(1433,105565532659832),(1434,14056855885013754511392),(1435,15503720615),(1436,1139516821147566234),(1437,52177148344206597112451215731802472507),(1438,128654740144299),(1439,87421443252359),(1440,76171182131347189529133243),(1441,1058452027854921882),(1442,111225787599531549473243213),(1443,2454451369740175590262812298125329),(1444,7505368051775523558423482646446162),(1445,133603213639846),(1446,9298167905236373741599),(1447,1010196854678518976518088622146),(1448,133053390569622),(1449,1089998115900219527),(1450,127007150571662),(1451,886401642488316187993707397190),(1452,8523143442064859005063),(1453,2332717292293872877564855278870554),(1454,1040428282691043463),(1455,96768768532615),(1456,282281160255261593010564563010),(1457,2974049),(1458,133603280773274),(1459,282282369181081207639739269186),(1460,8966153550553823953064),(1462,282282369181081190045405478946),(1463,87421711761553),(1464,9298249016216605442267),(1465,302093943871829718097587798078),(1466,8892141388779454971934),(1467,120410617364573),(1468,106389641527148872808505361),(1469,14020088512500852293692),(1470,13577312602188096602159),(1471,69521204522110359302250644),(1472,9731956766),(1473,34458075464564892649193490),(1474,111225640025578960065454128),(1475,8670996655768073355406),(1476,1040438178899951791),(1477,990912328639144093),(1479,12987449133546267705432),(1480,8043492053604476100638),(1481,16979836958),(1482,1094503917570736158),(1483,128150749096654355384746043),(1484,136904835383446),(1485,127004801482782),(1486,129207314808974),(1487,96217871802398),(1488,87421376192536),(1489,96217938976910),(1490,711635267550953497),(1491,123155503849561),(1492,1117015863091470423),(1493,8412584594056276205740),(1494,136354475475033),(1495,5973205051),(1496,105565465731222),(1497,864792295269457979),(1498,828760199716389016),(1499,8634085116382599127127),(1500,86871619870750),(1501,123158255566937),(1502,1116979575516766238),(1503,7121294485151041167390),(1504,128657491828878),(1505,96218475913350),(1506,9298167934925336166493),(1507,87971601793110),(1508,136126905203972540194209550650157849239558),(1509,14161338519),(1510,103916198338710),(1511,132502962823227),(1512,810742502202335366),(1514,86871553204254),(1515,30225248653401504820248600),(1517,106113476067358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc271869916cd 0x18242d48197036a 0x249432889ed16f6 0x193c37986f90dea) (w 0x188430e85350a66 0x140c41c88430c4a 0x1adc428863d1082 0x213c27a82c51432)) (q (w 0xb845e7884b12da 0xc1c423825d063e 0x295c16382a902e2 0x4141028054832f) (w 0xed40948087073a 0xeec1e2877300d2 0x97418f81970ae2 0x189c312884709ea))) (q (q (w 0x25b4427884b175e 0xaa431e88410a06 0x1adc4288bcf058e 0x295c0b882c51432) (w 0xd141b14055860e 0x1a84357823d055e 0x196c42683590d2e 0x6dc14085a10a0a)) (q (w 0x14dc424856d0baa 0x189431085710a66 0x20e44218801108a 0x1be4328896d109e) (w 0x1cfc25586f71262 0x2144281884b00aa 0x1adc31e88410c4e 0x2f3c1628a19058e)))) (q (q (q (w 0x2ebc0b8830714ae 0xb9c44e831e820b 0x4142e9860905c2 0x1cfc25586f513da) (w 0x18f4420850300aa 0xb1c15486b710a2 0x295c0b88a19109e 0xb14313861d12da)) (q (w 0x79a02acbaf060e 0x2b0a082ca0b03f2 0xc743b2417186ce 0xc1c1628a19106e) (w 0x2f0c405419780aa 0x1cc4e5812b0172 0x92c18c831d0ede 0x9760d38172847b))) (q (q (w 0xb1e4e582819016 0x2622183cbb3032d 0xd264f282c50172 0x2c0c18382b51386) (w 0x8f43bb82470482 0x8f60cb80550612 0x8f2183c0b915ad 0xc5c140423d878a)) (q (w 0x1cc4e583070256 0x69c1c181ea862f 0x28140a489c301ea 0x272c55983070256) (w 0xb1418b887700e6 0x8f41dd819700aa 0xd8e0138994862f 0x27921cec07114ed))))) (q (q (q (q (w 0x265414f44a58c7a 0xc5c25287ee8ae3 0x65a11ec309047a 0x43218bc309173e) (w 0x1edc3c88bbf0142 0x4bc09f814108d6 0x14c3f5875f1006 0xc5c1db83b5068a)) (q (w 0x188405584a50fde 0x92c3b7823d175e 0x2794122823f15ce 0x14e0cb830900aa) (w 0xa940c881a91335 0x8f42ab82310c6e 0x91411f8ae70562 0x27941848055032e))) (q (q (w 0x2e7c02983b7068a 0x1ffa029c309032e 0x12ac23783178c62 0x27941848baf0c4e) (w 0x196e1738b7a8c9f 0x138a33fc26f053d 0x1b5c49284250b36 0x13d42b687eb0e4e)) (q (w 0x2ac0c881a90fea 0x188413782a1053e 0x8c45d786270c4a 0x8fc57382b1047a) (w 0x279402a8197048a 0xdea2cdc3090ffa 0x25843c88697816e 0x1fbc3b78baf0c4e)))) (q (q (q (w 0x1544f2824b0612 0x9c1bd4699832e 0x13d43fa8a1f0d43 0x1a6437c86510ada) (w 0x1ff411e82310c4a 0x2794252824506de 0x65c029855700aa 0x25943f646998612)) (q (w 0x12ac3278a3708d6 0x1cc449289b909c6 0xfe427a856d0e4e 0x2a9c15287f50322) (w 0x189c31286210d32 0xac411e8231175e 0x1ff4122823f15ce 0x129452683090fde))) (q (q (w 0x2794125855700a6 0x1fd2029c19700aa 0xa7c2cf81a9091e 0x1ff4029826f0b36) (w 0x8f41188baf0c4a 0x91411f8ae70562 0x27941848055032e 0x1caa029c9e50c6e)) (q (w 0xe6c28843f992ce 0x13d4486448f8a56 0x298c56b44a591f2 0x166e11f8245031e) (w 0x189431083f90ad9 0x8f402a8231175e 0x193e53186ba87f3 0x2ebc312862114a5)))))) (q (q (q (q (q (w 0x8f611e80550462 0x238c43e82b10c9d 0x1abe00286c88d33 0xac415d86b791e2) (w 0xfda374c1c7047e 0x2cbc16289c3034e 0xad45818053032e 0x21da389c055038e)) (q (w 0x1c4c442472f8c6a 0x1ba60cb80550dd2 0x1ba402982c7032d 0x1c4e29983608dd3) (w 0x236c45f80911159 0x13b426987708e9f 0x13d434c81a9054e 0x1ba4154823d09e6))) (q (q (w 0x1540cb8245047e 0x8fc029818f0502 0x1a6602a8197048a 0x1a643afc2b1058d) (w 0x65a34cc19700a6 0x21f23b2c6991762 0xa0c27a82a70352 0x1440e382c3047a)) (q (w 0x15434c87650552 0xa0e37485c7032e 0x2f0a34cc053075e 0xa0c0cb80530172) (w 0x22e42d088bc8ecb 0x1af42d089b49007 0xfe402982830172 0x1a6413786310dd2)))) (q (q (q (w 0x1ba411e82a9053e 0x63c14043f98eca 0x91411f805307f2 0xaa402a81970d32) (w 0x1aea11ec6e9047a 0x13d402982830172 0xda211ec6e9047a 0x9143b2823d02f2)) (q (w 0x171c14180b90d32 0x1542ab80530dd2 0xd240c14053832e 0x90c581880b056a) (w 0x65c02988810492 0x18b4443423d80aa 0x1c0d3823c8507 0x166a11ec1971386))) (q (q (w 0x93447580730ebe 0x8f402a819700a6 0x8f454889e4847b 0xc2402a819700a6) (w 0x156003837a80a7 0xdea0cbc4411279 0xbb4544423d96be 0x7a4520424d85de)) (q (w 0xab44e343098316 0xfe60798b428693 0x1c022cdc2730b6d 0x2d2c34cc8110346) (w 0xeec38c46e984e6 0x12ec38586068ebf 0x1894310861d0a66 0x1d9601380ba8e17))))) (q (q (q (q (w 0x2d2a1e1c3c31595 0x2eaa41bcb69037e 0x1684479489d89a6 0x296a4aec8f111da) (w 0x1436489b50b42 0x140bc496792ba 0x9b43b8496d89a6 0x242c2d089069313)) (q (w 0x162452e85689337 0x188430e84bb09ea 0x7c40ed49af8c4a 0x271e1b9845883b7) (w 0x175a4e5ca6d0ff5 0xce45a049e589ea 0xeda50cc331065a 0x3b42334a358052))) (q (q (w 0x8ec338830c94a7 0xf142b3856b0372 0x2b9a0dcc0530c4a 0x92c12a82510612) (w 0x1dbc0af831f061b 0xba417587e50372 0x19444f6882105c2 0x14c3f186f90dea)) (q (w 0x144c02887f10fba 0x189c5bc41b98a66 0x1f9431b8bbc85d7 0x297631384ab14af) (w 0xbb4044803715cd 0xc3418f8b8105de 0x2b9a044c12f0fca 0x9b40cd819d0482)))) (q (q (q (w 0x12b20cec2a1054a 0x29741dd808914ae 0x144c0dc82eb0ede 0x14402987e30c4e) (w 0x262454383f88113 0x1c2401480211456 0x1f8c3f9837b034e 0x1a5c15082a500a6)) (q (w 0x2243fb80f900a2 0xdea044c7ef0f22 0x18ec3f241b992ee 0x22604487f9061b) (w 0xb7c16e82f51311 0x18e031822e87f3 0x6e63c880510371 0x6c1288a4301a1))) (q (q (w 0xa944c480290042 0xdec05b87090542 0x18ec1788159063e 0x2243db81b91456) (w 0x14c3f1879100a2 0xdcc296401b8fe6 0x35407687ed0e8a 0x15ac3fb853105ba)) (q (w 0x1be44dd86510e32 0xf140a084af0de6 0x1f8431386250476 0x28ac178863b0ff2) (w 0x2622044c0530fc6 0xc7c0dcc25104aa 0xbc4044876f02ba 0x14c3f18a2b0fe6))))))) (q (q (q (q (q (q (w 0x290e13484ac8d2f 0x189c31b87fd1772 0x1fe43f887dd0fce 0x9cc3fd80bd0c76) (w 0x1edc09e80530fc6 0x1fbc34b801b0fde 0x82a34bca2b0036 0x6e402789ed1462)) (q (w 0x11042ec876f0e86 0x29b45df89890112 0xaec15b8a490ffa 0x9cc3fd86970552) (w 0x1f8c2fc86210c3a 0x6c3f787f300a6 0x68414f40899456 0xbb41778005056e))) (q (q (w 0x1fcc02987e305b2 0x226515808906f6 0x189c2208b351475 0x12e42cd87fa8d2f) (w 0x293c4f6851d1476 0x189430e86f30dea 0x1ff402987e30bf2 0xd401e4a318a66)) (q (w 0x28c425583bb0116 0x78c0fe837b0fee 0x1ff4573844103f2 0x189c15882bb056e) (w 0x73431d87f9017a 0x1f8c0a0876f025e 0x2e6c14f403580a6 0xc7c0dc82551626)))) (q (q (q (w 0x1dbc3db82f1006a 0x1f8c0978141027a 0xd651587f300a6 0x262458981ad053d) (w 0x12e427887f48117 0x9c53685891286 0xa7c15287fb04c6 0xdec04581a11696)) (q (w 0x17e4310861d03c6 0x1fe43f980530fc6 0x28ac31b87fd0c76 0x1fec25c889a9493) (w 0x14cc34b851d0c0a 0x27b44988a490fee 0x1bd437b8a4f14b2 0x18dc25687fd0de6))) (q (q (w 0x189c312861d1772 0x1fe405e80530fc6 0xd40e68a2b0c76 0x292601382a49137) (w 0x1fd427981ad09de 0x295e31089430baa 0x9cc5a580250541 0x6c44d808894bb)) (q (w 0x28c43fb489b8fde 0x2b9c22081e3095a 0xac415d82b70ffa 0x2240e680351136) (w 0x189c515863b0ff2 0x6c3f780530fc6 0x22651884ac806b 0x189c57382b5175a))))) (q (q (q (q (w 0x226e00d80bd0fde 0xafc3fe84410111 0x189c0e681df1136 0x6c3f780530fc6) (w 0x25ec3fd4089806a 0x1ff4161869705de 0x1f8c0628ae7017a 0x2adc38c42c380a6)) (q (w 0xb0c15d87e48d2f 0x1fbc3fb80891646 0x2882044c0350036 0x14ac1008415173e) (w 0x3145918ae715c2 0x14c3f1808903ca 0x2f545104089806a 0x80420a82c3954e))) (q (q (w 0x1f8c0f28ae10a56 0x26245da420180a6 0x80400d80bd0fe6 0x6e01a80530fc6) (w 0x6c0cd8b9f045d 0xd402987e303ca 0x2dd4515401b8112 0x1d9427840898c76)) (q (w 0x161c1fe87788ecb 0x1c9c3a885d50bae 0x1c6c52789310e6e 0x1f9c51b84f50a3a) (w 0x188430e87f10fba 0x1fec3fb85330c4a 0x8f611e82a49137 0x29c2518c2b70fc9)))) (q (q (q (w 0x2bba533c6210c3a 0x13241b487f50c62 0xaec31d87f90552 0xbbc16c829512f6) (w 0x14c3f182b115ce 0x1fb41f6864094e3 0x1edc02680ed0096 0x1b0432e864b05d2)) (q (w 0xe3c272835b13ee 0x8ec10a8211042e 0x1bf42b4856707fe 0x27b4328858b0c0a) (w 0x1d243a5892514b2 0x175c00587410e86 0x1ffc536837b0cae 0x14bc298854306e6))) (q (q (w 0x136c27a84150a56 0x18743f887dd0fce 0x14c3f186250c42 0x3543fd81ed0ffa) (w 0x1365d287908097 0x1fd4570804b0fc1 0x162425c83690a56 0x1342ec874114b2)) (q (w 0xa54538863114da 0x187416c82dd04c6 0x1fe402882a90c42 0x1fec15d87fd0c76) (w 0xac457382ef12f6 0x2d3a025c0530fc6 0x16a42d580350c96 0x18f431887ef0ffe)))))) (q (q (q (q (q (w 0x17642ed868509fe 0x18843f887dd0fce 0x18ec3fc87910552 0x1f8c0ef804d03da) (w 0x14415d87fd00a6 0x1fb452987b68423 0x11ac237847d06e6 0x1ffc29980350a3e)) (q (w 0x187431e86310fde 0x1fe402987e30c4a 0x8443a08a4f0c76 0x7340ef81e30fee) (w 0x1f8c1588ae70096 0x11f43f7404b80a6 0x3ee0ae80fb0f6e 0x1f92108c4370121))) (q (q (w 0xa92025ca310096 0x28aa10ac021003e 0xdec10a863714f2 0x2dd411442178096) (w 0xa84012837a85d3 0x1f9232bc04b053e 0xb5402987e31672 0x197602987e30cae)) (q (w 0x26ba518c21506f5 0x8c43fb8a718a66 0x288411389730fea 0x1ff417487f9173e) (w 0x29b43ff826d04c6 0x195c13987fb0cba 0x89e10b80530fc6 0x11f43fc86390fdd)))) (q (q (q (w 0x1d442718b7b09ea 0x162439c8a5912be 0x1fd410087b7146e 0x66c0d4898907f2) (w 0x1ffc53682270322 0x188430e87f30cba 0x85c3fe804b0c4a 0x1fec16a826305c2)) (q (w 0x14c3f1865704e6 0x19760d0837a844f 0x1d445bd847d17b5 0x274425c858914b2) (w 0x14c3f186210c3a 0x1ffc515863b0ffa 0x1edc10b87fb14da 0xa9435084f093a3))) (q (q (w 0x162451b87f50096 0x14cc303875114b2 0x19744e887f70992 0x1ffc53687f91312) (w 0x1cb431d82f105de 0xb543fd82271456 0x1fcc32b826304e6 0x14c3f186210c3a)) (q (w 0x1c2a113c2e1042e 0xa72350c5a109ea 0xba4117826d003e 0x12c02987e3034e) (w 0x1fe41bd863b1456 0x1c2e10b87fd09ea 0x14c3f1822705b1 0x28ec20087788e5b))))) (q (q (q (q (w 0xc5c312861d0a66 0x19443a087511286 0x1624533873914b2 0x1f743f387f7146e) (w 0x1ff4310861d0fe2 0x89c4bd87fb042e 0x1cb413180530fc6 0xc5e385830d0ff2)) (q (w 0x100624782030a55 0x18f45dc8a9f0fdd 0x24c44a18401063e 0x189c398872b1372) (w 0x105410b87fd0096 0x1f8c113897b09b6 0xc5c18687f900a6 0x1cb65c987ff0fca))) (q (q (w 0x3ec2b4823b0edd 0x2ad401a85310fc2 0x189418f863d0a56 0x100411380550096) (w 0xc5c5c987ff0e5a 0x25ec26d84150fca 0x1fe402987e3044e 0x8ba01ac70b061a)) (q (w 0x26240cd837b042a 0x1f8c02587f30402 0xb0a07dca2b00a6 0x12c51842018096) (w 0xa9401384f08587 0xd43fa804b035a 0x9b414f430d86f6 0x18ec51581a905d2)))) (q (q (q (w 0xba602580530fc6 0x12c05b804d14ad 0xdec0d682a5009b 0x12e42c48a590e82) (w 0x1fe416c8263061a 0x187401a87f505d2 0x85c3fe804b0c42 0x1f8c113897b0ff6)) (q (w 0x18c4536403580a6 0x85c4bd87fb006a 0xba602987e3044e 0x24943b787271519) (w 0x64414d84e3033a 0x18bc16187ef045e 0x3ec51b8ab50462 0x28ac10087f509ea))) (q (q (w 0x12c312862105d2 0x29b416c80550ffa 0x85c4bd87fb006a 0xd602987e3044e) (w 0x18ec0448ab51455 0xb6413680350ff2 0x14c3f18055044e 0x2260d4829e806b)) (q (w 0x3ee176865d15cd 0xda20cec3df16ed 0x226c3fa8201835a 0x18dc3ff8a6d0ffa) (w 0x26245a184c90c62 0x18ec3fc81cd0fe6 0x1fec01a82d70fca 0x1f8c32b837b04e6)))))))) (q (q (q (q (q (q (q (w 0x29fc11e421780a6 0x9b43f2804b0fe6 0xdec10b81a100aa 0x15602987e30cae) (w 0x1fb43a08a5909f1 0x11f4237804d0f6e 0x6c15287ef08d6 0x29b43fe863d025e)) (q (w 0x18c431b831f0ffe 0x1f9431d87f90096 0x68413987fb05a6 0x14c3f1865706f6) (w 0x61401a805503d2 0x1b5c108401b842e 0x2dc402687ed0e82 0x6140f487fb14da))) (q (q (w 0x171c13984150f22 0x1543f58709006a 0x13bc3f2863b0ff2 0x2ac00d81c9004e) (w 0x85c0d0804b054a 0x14c3f1865706f6 0x1ff200dc7e50c62 0x1f9400d80358c6e)) (q (w 0xa940d189888037 0x2bec5bd404b8542 0xbbc07d404d8bca 0x115c4ce860880ab) (w 0x12b44d68b7a81f7 0xadc02a829e842f 0x15617782ed15ce 0x1f82026c5bb0099)))) (q (q (q (w 0x15342a787f5137a 0x18ec3fe87f9009a 0x1fbc23e86370626 0xb4c3fd863d00ee) (w 0xb8400d805504e6 0xbcc3ff82f10f6e 0x15617782ed15ce 0x1fd2113c2451379)) (q (w 0xcac1ab423d8a9a 0x1fda161c3831586 0x17942f387fb172a 0x89e0f2822685d3) (w 0x2b2c3a684350ba9 0x1794399858885e7 0xad415f896c861b 0xc5e1b1829e857f))) (q (q (w 0x13c451681cb0096 0x1e521abc1a309da 0x1bc21b1c7a9000a 0x5d227cc8e7000a) (w 0x25b44084657800a 0x23d232ec2bb056e 0x20d2385c5550aa6 0xa7a396c00100a6)) (q (w 0x17b4432473182e6 0x1440e47338be2 0x1b0c09f8008906b 0x4fc09e876a9137) (w 0x1f8c0568858933b 0x4e43bf49ad8f32 0x234c41a49bd826e 0x238c00286ba906b))))) (q (q (q (q (w 0x28861b9851e93a3 0x2e5a37dc6fb0cf1 0x14c3874a3180a6 0x166c2ef8ae88e1f) (w 0x28de0f1897a8bbf 0x295e18882b10cba 0x299e094801f024d 0x79416c83131569)) (q (w 0x14ac2ba840094ef 0x4b418d82148aeb 0x269a533c0b914ce 0x2e415082a70042) (w 0xe9e1d38510934f 0x6a548c6df0e9d 0x245c4404a958616 0x2ade2998af6922f))) (q (q (w 0x2b8616c82950451 0xcc4197833b0511 0xcc613985988513 0xda248ac18b1229) (w 0x16c08c4aef8322 0x21ca591c0e515f7 0x1ba45b44b2f8c7a 0x216443985df0612)) (q (w 0x251a59ac20d00a6 0x136c3068b2f00ee 0x2cbe33289b28c1b 0x13d42b38b398776) (w 0x16dc58888109683 0x22dc31d88729623 0x18343938b41169f 0x179c28985c7166a)))) (q (q (q (w 0x146425c8373117a 0x146625d88b909b6 0x14c428b85291169 0x2b4228bc3730972) (w 0x183644583bb067a 0x26ca4b1c9630bad 0x9cc5884b41967e 0x17942f588b910b2)) (q (w 0x3ac5e34b11917a 0x16842d58b6c96d7 0x2dd60f28ab496db 0x182430581f516d9) (w 0x2dde01089b283eb 0x21640f282290456 0x1ae25bcc8bd0bd6 0xe0c4554b8d88f2))) (q (q (w 0x7942ba4b938a52 0x2de62f58b7910b2 0x4aa508ca11024d 0x2dde05a82a516ee) (w 0x78c4d987090115 0xfc2045c8b10a56 0xfc602686090b52 0x6d412582191079)) (q (w 0x10e40af8acb063e 0x2dcc154827f175a 0xfc417086010bae 0x1d543a281cd0132) (w 0x22ac3bd852b08de 0x18341e285310a2e 0x15b42b483bf077a 0x12e440988af1112)))))) (q (q (q (q (q (w 0x22ec27a8557116a 0x194431888bd115a 0x25f437586290d22 0x1d8c498866d13da) (w 0x18f403b84db1316 0x2665a7854d10e6 0x2d9a1f8c3bd1689 0x175c21c843d0b42)) (q (w 0xb2c42c46018bb6 0x2b2c18f827905e2 0x7345d6843d02b2 0x14c42ff852b16e6) (w 0x22ac3e3860d0ace 0x7d4237847d08f2 0x155c45a84b91026 0x19b44f686790caa))) (q (q (w 0x18040db82a90462 0x24c4314865107e2 0x22f42a680770ec6 0x21cc31e88ad0c62) (w 0x262c45d8b4f09ea 0x26444488af09b6 0x10e421e86b88c1b 0x7cc0be8b6d16e6)) (q (w 0x18040db860d04fe 0x1944498809907e2 0x22bc44486290ec6 0x153426d898b1026) (w 0x1dc45d8b4f09ea 0x18c445e863d115a 0x2de445e409990e6 0x18c404c8b110c1b)))) (q (q (q (w 0x22d426d84b910e6 0x7942ba8ab48133 0x544555812a968b 0x15b41e2877b00d2) (w 0x200a5b3c63d115a 0x2dda5b6c59f15d2 0xaa45d68b79829a 0x136c4c585d71286)) (q (w 0x2e5e31e88bb09ea 0x11f44558b6b0f8d 0x13143024b6b88de 0x5445a08ba716d6) (w 0x26e45b3823b0ef6 0x1d243a589ed0ca2 0x22b45b68b970e86 0x20f454a88730c7a))) (q (q (w 0x153444588bd168a 0x189c30e88bb09ea 0x21ca262c05310b2 0x2642628b418c62) (w 0x26625c88b5169e 0xc7a262c27310b1 0x20841708b9b8572 0x176c5d684a302be)) (q (w 0x10fc1e2877b1176 0x8c431e88ad00ee 0xed40e68a20973f 0x26ca510c06b0456) (w 0x13941a283b700ca 0x20f428c851f041e 0x1dec2b482311442 0xf14328895f0e3a))))) (q (q (q (q (w 0x22b421f86290776 0x14cc439863d00ee 0x136c4c588bd0bce 0x22ec27a80990aa2) (w 0x175a28ccb4f1682 0x136c4c5851f96da 0x1cac498805310b2 0x154445d84f50ad2)) (q (w 0x22dc31888bd0a66 0x2f2c4ba4ba58c76 0xaa45d7cac91696 0x22ea5d8c05310b2) (w 0x18c402988590a3e 0xf14510877a8a3f 0x293c32885670776 0x8c428f87410e92))) (q (q (w 0x20f427a8bb1174a 0x22f459a88b70a66 0x18f4318863b115a 0x22e428c861d10e6) (w 0x26428985510976 0x136c25c898b1176 0x10e02181dc8133 0x77623d84790d81)) (q (w 0x26428cc63710e5 0x7b40e6848e8133 0x864021821c966b 0x2e962cd8bae8087) (w 0x20525c6c47b1719 0x2dc1524baf84de 0x2e9445c4bb1835a 0x2ed645d85bb1767)))) (q (q (q (w 0x13c411680231365 0x26445984b90352 0x100c2d08b60977b 0x181c2b4835f071e) (w 0x152c29987191042 0x16ac586435f8bce 0x2b041a14bc38b42 0x6ae0d58b1a978f)) (q (w 0x6a41b4818506ad 0x86c00881989637 0xefc5b040118432 0x10f41ca86b88333) (w 0x156c25884af0872 0x440e7864a872b 0x2a8e55182188ab7 0x2d8630083bd0add))) (q (q (w 0x1cc3bd813b0fd5 0x7141b44bcf80d6 0x2f4e31b863b09da 0x26445981ab1365) (w 0x153c41e81ab8972 0x22f42f5894717ab 0x22dc31e80770c62 0x18025ecc8730c76)) (q (w 0x12aa5b0cb610a6a 0x2f6e5c689a19342 0x2d8427f855d0ab2 0x15662a584bd0e0a) (w 0x28822aec2e50c95 0x28861e2877b0496 0x14ac5e1853115f9 0x1a0c00881cd039e))))))) (q (q (q (q (q (q (w 0x1c1c27f8501171a 0x22d425e8b610e0a 0x28c434884b91026 0x1c9c3a087510ab2) (w 0x22ec2f58bd90de6 0x22bc04c88ad0c6e 0x1dc31d88b71112 0x21cc31888bd0c7a)) (q (w 0x15a25eec1ab107a 0x2f7429981d51546 0x28c434881ab107a 0x12e445788890ab2) (w 0x22b403b80991166 0x22ec31d88b70c7a 0x18c445e85eb0c6e 0x1d0439386f310e6))) (q (q (w 0x15ba2accbd90ea2 0x2f3c3bd8395078a 0x13b45e984f300d6 0x22cc25c88af1112) (w 0x18f445680770132 0x1c9c37986371176 0x18ec45b854f107a 0x174c1df856e872b)) (q (w 0x14dc3058607171a 0x20f22b7c5eb05ca 0x22cc2a783950352 0xe5631d88b70132) (w 0x6a4553831709e1 0x13c418b82a49547 0x1b9437e864a862f 0x8640e6852b0a62)))) (q (q (q (w 0x2a8c41e83170322 0x15bc1ca8a310d22 0x22d425e87050e0e 0x222c40988af1112) (w 0x1dc04c88b30972 0x18c445e863d115a 0x18dc45d863b116e 0x2f643a8872710e6)) (q (w 0x2bf21cac5590552 0x14042e9817d171a 0x1b942b483bf05ca 0x152c299871906be) (w 0x1c9c3a88559072a 0x22bc44485eb17b2 0x22b403b80991026 0x22dc31888bd0c7a))) (q (q (w 0x21cc31b88bb0c76 0xe562f28bb286bf 0x18f403b8637128e 0x2d1441e854f117a) (w 0xd7c42c8631116a 0x18ec45b888b0972 0x14d435c455990e6 0x17642f2843915fa)) (q (w 0x22ec5d28b6d1172 0x222445788bd171a 0x1c9c3a08b6109fe 0x1c1441e854f0ab2) (w 0x222445a84bd168a 0x26425c888b115e 0x22f431e88ad00ee 0x22ec31d88b70c62))))) (q (q (q (q (w 0xd7c42c88730c6e 0x13ac1aa89b28ab3 0x1c9c2b4856f89e6 0x179c2a58533128e) (w 0x1dc04c88b30972 0x22dc31888bd0c7a 0xc5a5b0c8730c76 0x26445984b91116)) (q (w 0x2cd40214bcf8552 0xe5431440438432 0x2f3c0c880430d22 0x1c1c41e86890a9e) (w 0x22d425e8559168a 0x222c1af885916c2 0x18f403b80990972 0x18ec45b8631117a))) (q (q (w 0x20f2021c8730c6e 0x123c5de81cd0022 0xda40c281b10392 0x18c445984b909da) (w 0x1c1c341861f0c76 0x22ec02185bb0652 0xd7e04c88730c6e 0xd7c1cac1ad1365)) (q (w 0xc5a1afc0991166 0xc5e27683690396 0x1ae421c85a90bb9 0x15665be83f1077e) (w 0x2e34255855f0c09 0x156427f85cd0b92 0x1c9c18b81a9107a 0x24e44f689311372)))) (q (q (q (w 0xd7c346868f0d26 0x12e444588af1112 0x18f445680771166 0x18ec45b8631117a) (w 0xca438286170c3e 0x18dc45d80430b76 0x422acc09910e6 0x2ef442c883d03aa)) (q (w 0x6c40e481cb0dd2 0x12e42768369030e 0x187c31d86311166 0xca438386831172) (w 0x18dc45d80430b76 0x173645a809910e6 0x2b24520840b0b71 0x7340ea885915d2))) (q (q (w 0x6440d4883d0432 0x26445984b90b9a 0x16ec45c861f0c62 0x21cc31b88bb0086) (w 0x2e34302440b916a 0x15a41df85c90b73 0x24e44f687270e32 0x22d4299840b0d1a)) (q (w 0x18f445688af1112 0x18ec45b8631117a 0xca438286170c3e 0x18dc45d80430b76) (w 0x2e4a205c09910e6 0x14c428b8b8d1062 0x2d9c2b483bf0fd6 0x173c50787270ada)))))) (q (q (q (q (q (w 0x156442c868d1272 0x1c142058bb506be 0x10c30f85bb0652 0x26425c88af1112) (w 0x18c445e863d115a 0x18dc45d863b116e 0x2f5445b404390e6 0x21621afc8730c76)) (q (w 0x251c5ec85e51766 0x22f431e80770972 0xd7c43986370c62 0x61410089b28817) (w 0x7340ea88b5091e 0x9cc42c82e30596 0x192c13b881104c6 0x1c1c41e8239046a))) (q (q (w 0x16ec45c8329177a 0x12e440988af0c2e 0x18c445e80991166 0x18dc45d863b116e) (w 0x1a9c021823110e6 0xfc430042018816 0x12e445788890ade 0x18f445680991166)) (q (w 0x18ec45b8631117a 0xd7c43986371176 0x102e10087410e4e 0x22dc3188b9f1179) (w 0x2e6a28bc6370c76 0x181c5d682e102be 0x8ec5e1877b129a 0x14040d5883d046a)))) (q (q (q (w 0x102c2f385330a2e 0x1dc04c8813115e 0x22dc31888bd0c7a 0x21cc31b88bb0c76) (w 0x1d041af80430462 0x2e320d5c2010ea2 0x158430485dd087a 0x9cc42c86e505c6)) (q (w 0x2f0c32582771022 0x1c1c41e8239046a 0x22e41948bbd0e0a 0x22240d586170b76) (w 0x26425c8813115e 0x18c445e863d115a 0x18dc45d863b116e 0x1d04021823110e6))) (q (q (w 0x2a8a0d5c2010ea2 0xaa445984b91116 0x1752205c0990356 0x158428bcb8d087a) (w 0x7d62f586e503ea 0x22e429885e50c0d 0x7d442c8ba50116 0x192c13f82ab0f42)) (q (w 0x102c41e82351786 0x22d425e87050e0e 0x12e440988af1112 0x22f431e88ad0132) (w 0x22ec31d88b70c62 0x1d443a088730c6e 0x6ac0db82a90402 0xeec510408b8086))))) (q (q (q (q (w 0x22dc29988ad087e 0x179c314871d0c76 0x18f403b8631117a 0x2e340f986e283eb) (w 0x13fc2e98afd0c0e 0x128c2ea440b836e 0x20f411a8bc315fa 0x14cc205843f03ea)) (q (w 0x22bc444808b0bce 0x22b403b80991026 0x22dc31888bd0c7a 0x21cc31b88bb0c76) (w 0x8043a8874106be 0x22e02181ab036e 0x22d418f81770a55 0x1e84298853302be))) (q (q (w 0x9fc15588110c0e 0x8ec325877b04ee 0x2ef4383883d046a 0x16ec2e588b90652) (w 0xaa40db808b0c2e 0x8c410087510356 0x22f445b88bb0086 0x21cc318863b0c6e)) (q (w 0x26425c8813115e 0x2054158804a8087 0x14ac0f183571556 0x26445984b91162) (w 0x21cc54a805310b2 0x2d9a045c043107a 0x188425c851f1266 0x21cc31b8a950c4a)))) (q (q (q (w 0x1ae20bbc043107a 0x15ac2ec83bd0872 0x1d643ab86511262 0x5dc27f8b8d0c0a) (w 0x22ec5b6808b0a62 0x21cc31e8637115a 0x22bc44485f9168a 0x188430e84b91116)) (q (w 0x10c02988590c4a 0x26425e8705116a 0x2eb40288b7682ef 0x18143ab89310bb2) (w 0x8ec3bd815116d6 0x22f4310861d02ee 0x22b40458531152a 0x18dc45d8b6d0c7a))) (q (q (w 0x22d45a2883d10e6 0x222c02988591682 0x18120bbc4b90086 0x1cac4f689310a2e) (w 0x22bc4448b670e52 0x22f431286210c3a 0x2a5404c84bd0e0a 0x18f4456808b0a62)) (q (w 0x21cc31b88bb16da 0x2d0445a8b45107a 0x10c445805310b2 0x264459856f0972) (w 0xbbc025408b8972 0x5443d0831f016a 0x8ec325877b0556 0x22c1188239046a))))))))) (q (q (q (q (q (q (q (q (w 0x18dc45d81770552 0x1c1c41e8a9510e6 0x22bc45a84bd168a 0x12e444588131162) (w 0x14c42c80991166 0x2de2045cb410086 0x3a45b7417780a2 0x26e4256813d0f8e)) (q (w 0x5445b586050eb6 0x1e845d38b470ef6 0x2db441e8a9502ee 0x22cc25c88b11636) (w 0x189c312861d0132 0x22ec021805310b2 0x22f404585330a32 0x21cc31e88ad1682))) (q (q (w 0x15942ea41ab8aae 0x1d5c4dc89310956 0x5445b586050eb6 0x8ec0bb877b174e) (w 0x2c6c5b6883d152a 0x21cc31e88ad0356 0x22c42ab808b0a66 0x187404c88b30972)) (q (w 0x14c42c86270c42 0x22ec5a088bd0086 0x2652045cb4f0a32 0x72c0e2829f0046) (w 0x1bbc0d484f106d2 0x137c27688b28357 0x2b6a0dbc19109e6 0xa44408420181da)))) (q (q (q (w 0x21640e68ae904e6 0x153c0458ab70a3a 0xa4629985e70bf2 0xd7e323867d0021) (w 0x1f1a205c07102f1 0x11bc23e88ab0402 0x1ac3bd420188d6 0xeec1e283b70947)) (q (w 0x1dec0358b9c89bf 0x1f1a035c3bb078a 0x1940bc451781da 0xeec1e2877b173a) (w 0x16ec26188b88a33 0xeda28fc8bb1316 0x644274821d00ae 0x15be0328a548ab3))) (q (q (w 0x20f45d881a90ae1 0x222c2a6854f1166 0x17362988b1e8b97 0xc7a2e7c7170e81) (w 0x18dc0d545d385c2 0x180638e851c8bbb 0x15b45ab834509bd 0x1534045865112be)) (q (w 0x183445a44df89ea 0x183631888bd0bce 0x1dc2a684df0c51 0x18dc45d863d115a) (w 0x11bc257468990e6 0x222c2ab85dc8d1f 0x21cc30686891166 0x18362a587c48bbb))))) (q (q (q (q (w 0x17740d4840b0459 0x258454e85888817 0xa7c3d08ba704c6 0x22b403b808b0b96) (w 0x22f445c85e51006 0x22ec318863d0352 0x92c3bd83190c6e 0x12aa2e5c4c310e6)) (q (w 0x15ac3a6843908f2 0x25f432889b90ada 0x22e42f285cb0c52 0x1dc40988890986) (w 0x18dc45d8631117a 0x92c3bd83c50bba 0x205413b863d115a 0x21cc2058245047e))) (q (q (w 0x22d42f3860c8b97 0x92c3bd83c50b96 0x18f445680770816 0x102e4398631117a) (w 0x8fc16c82711029 0x6441148313048a 0x15b4393892509c6 0x216445581e500d6)) (q (w 0x137c3448a310bd2 0x1c0420a854d09ea 0x22c2ee840b1166 0x22f431e88ad00ee) (w 0x21cc31b88bb0c62 0x1c641e284a280d7 0x73428e8a4f0e4e 0x14cc0458229045a)))) (q (q (q (w 0x8fc5d7829e84e3 0x22d41388319048a 0x6a40d588b90a3e 0x187c30b898b0b76) (w 0x22b42ab888b00d6 0x22ec31888bd0c7a 0x772035c8730c6e 0x1c44d942718c92)) (q (w 0x8c40d4840b845a 0x64420544a380d6 0x1dc314895f09c6 0x22c45d84f50c7a) (w 0x153443986371316 0x1ac11884a31166 0x17ac5ba88588817 0x18c445e888b0816))) (q (q (w 0x1ae035823110e6 0x13d403581f51169 0x128c459898b0a9a 0x1ae43986371176) (w 0x7d62ab888b062d 0x214043815f06d5 0xf14279877b09d6 0x8242b585690776)) (q (w 0x14ac2478531030a 0x86410e81cd00ae 0x18dc2ab81f50322 0x19e434a8631115a) (w 0x20f42a786290ca2 0x21cc31e807700d6 0xae45d385d8810b 0x82631e829f0552)))))) (q (q (q (q (q (w 0x13fc56584390955 0x153c5be856b164a 0x22ac237860904f6 0x22242ac8a870776) (w 0x194445e88ad1026 0x25f44dc89ed0c52 0x64410e805709d2 0x22e42c482630412)) (q (w 0x200c045866d0e6a 0x1d8c49886310986 0x19e434a86371176 0x153c439863d00ee) (w 0x2141b5c06b107a 0x22c41ab81e6810b 0xda40c2848f00d6 0x155c43986310c6e))) (q (q (w 0x4bc08989c886af 0x1d1402b865301aa 0x734455821f08de 0x14a429583730706) (w 0x1a5431888bd115a 0x1dc3368a0f0cf2 0x20f42a788730c7a 0x1b94325440b80d6)) (q (w 0x268410081dd10b2 0x102c298856709fe 0x22b440988af1112 0x18dc45d8631117a) (w 0x19b44f686290ca2 0x18f403b897d1372 0x1ac41e854f10e6 0xeec2b789b28403)))) (q (q (q (w 0x8d411c82010817 0x1ac41e823b0ef6 0x80604283570322 0x9e421c843d1595) (w 0xd5e2b085d70baa 0x11e413d8a9307dd 0xd5c57e860708de 0x200c34385890136)) (q (w 0x8d410084c31172 0x27b449880850472 0x222433687630e6a 0x1dc0458813115e) (w 0x18c445e863d115a 0x153c43986371176 0x2cba042c06b107a 0xe0c56885290742))) (q (q (w 0x8062618ba48137 0x17942f588b910b2 0x18c445e8637010a 0x10e45b9408590e6) (w 0x15a41df8505069a 0x153c27a83f116fa 0x10e421e834c86af 0x98c58084f687df)) (q (w 0x2db42cb834d10b2 0x2dcc2cf88030b52 0x22241ab820f07de 0xfc403b8813115e) (w 0x22f431b88bb09ea 0x21cc31e88ad0c62 0x20f40c981950a9e 0x257c5ab84e300d6))))) (q (q (q (q (w 0x19e431486550ca2 0x153c31e80770116 0x22ec27a806b107a 0x18c458888730c6e) (w 0x21cc31b88b300d6 0xefc59084f686af 0xfbc5b985a9069a 0xfc45ab84e3032a)) (q (w 0x25f4328895f1372 0x1dc04588af0c52 0x18c445e863d115a 0x13d4035883d0a9e) (w 0x65643986371176 0xfbc1a6c925123d 0x2df430c800b0e4e 0x22c45785191366))) (q (q (w 0x22ac45984f50a9e 0xfbe2fe85350bd2 0x6441398a571695 0xfbc2b444a38c62) (w 0xfbe45984f50a9e 0x1f1c09a8b970fd5 0x4bc154831f05e2 0x17f42fd84af0bae)) (q (w 0x18f445680770ac6 0x216431b88bb09ea 0x137e31888bd0bd6 0xfbc26f85190acd) (w 0x24944dc87270e82 0x216425184e30e22 0x6542f485eb1156 0x22cc27a8357082a)))) (q (q (q (w 0x18f4456808b010a 0x18dc45d8631117a 0x1ac41e854f10e6 0x208423e87c6810b) (w 0x22aa26fc2e105e2 0x145e237847d0a2e 0xb7459c843f1342 0x21641b981cd09be)) (q (w 0x26e455b8ad90a3a 0x19b44be871d13da 0x22c2f385330c52 0x22f431e88ad00ee) (w 0x21cc31b88bb0c62 0x10fe035883d0a9e 0x15d40fa81cd061d 0x21411886310c6e))) (q (q (w 0x19e434a843f116a 0x1dc035883d0a9e 0x8c41b588730c7a 0x7d621f88b5010a) (w 0x6560fa81951165 0x22d42ab84c30135 0x22ac2f288b9087e 0x18c445e81950bd2)) (q (w 0x25a41f7409b90e6 0x22cc1ab84f50946 0x17ac45c88590136 0x21411881950bca) (w 0x22b4045843f116a 0x22ec31888bd0c7a 0x20f42a788730c6e 0xe5418b408580d6))))))) (q (q (q (q (q (q (w 0x123a04dc5571116 0x26c4c5419583ce 0x21cc04286370a3e 0x7544bd88588137) (w 0x181c10c82e1039a 0x153c2b485c9036e 0x1c8434a85330c2e 0xa4452787510e4e)) (q (w 0x16ec45c809b116a 0x20f431b88bb010a 0x21cc31888bd00d6 0x1ae45c68b2a836f) (w 0x1c9c2b383f1077e 0x13fc5ed41f58ea2 0x7d63a881f50aca 0x9dc37284c51021))) (q (q (w 0x6dc11a81f502fa 0x26e439387510dfa 0x2224148871f149e 0x22b403b8813115e) (w 0x1ac41e854f0c7a 0x2142dd88b90c2e 0x22d429986371176 0x21cc31888bd0136)) (q (w 0x18145c68680836f 0x293c34a87510022 0x153c55b81d50e42 0x7f401e42198a66) (w 0xc6432e835112f6 0x2bfc18882b90636 0x9cc3188b4b09de 0x1a341b98410807b)))) (q (q (q (w 0xf427485590762 0x1dec10c88590612 0xefc1e284f30b92 0x1bf438c85690776) (w 0x22b404588af1112 0x1ac41e854f0c7a 0x22e42de898b0c2e 0x18dc45d80850b76)) (q (w 0x22f404d88b50a66 0xf60db88730c62 0x21640e684df12f5 0x293c4f68ab70a3a) (w 0x22b404587270e52 0x22f4299854f0c7a 0x1b940be41b78c62 0x293c4dc875103ea))) (q (q (w 0x14cc2a78ab70e3e 0x102c2b341f5846a 0x18c445e85330a9e 0x7f641e88b5036e) (w 0x275427780271365 0x21640fe84f3072a 0xf411d877b03ea 0x22d429981b70dfa)) (q (w 0x262c2dd88b90136 0x1ac41e80850c2e 0x1dc45688bd1176 0x21cc31e86310c6e) (w 0x22c40988af1112 0x1ae1dd8664807b 0x21610a81a70459 0x29da01ec03d169d))))) (q (q (q (q (w 0x8fc4b6409b84e6 0x26c20a8b75044e 0x26e0f28b451482 0x9cc52b8aab12e9) (w 0x7f609e83e0836f 0xbc407481471421 0x200c0fe82198f8e 0x5dc3d08ba7036e)) (q (w 0x222c04d883d152a 0x17e401e805310b2 0x18dc45d863d115a 0x67c11441b790e6) (w 0x25ec408831305de 0x67e13986371482 0x137c305851705b5 0x73428e8a4f0ea2))) (q (q (w 0x18740458273033e 0x17e402988590c4a 0x6dc45a8533115a 0x21cc31e863b116e) (w 0x644104419f807a 0x1d5c13186a11262 0x6ac303830d1166 0x67c45c84c91006)) (q (w 0x188430e808b1116 0x6dc45a85330bf2 0x18ec45b86371176 0xcfa0cfc03d10e6) (w 0x1e845d38219027a 0x67c41e8a9502ee 0x22ec0db88b50a66 0x18ec31b88ad116e)))) (q (q (q (w 0x216444588730c7a 0x2eaa0cfc03d00a6 0x69c4d941b78632 0xb640ef81b7053e) (w 0xf402988591162 0x2d0445e819f05c2 0x73430041b790e6 0x29fc2c48ab50e72)) (q (w 0x9cc13688b91006 0x22d429981b704c6 0x18dc04d88b71176 0x222c45888730c76) (w 0x1894310861d0116 0x22f401e805310b2 0x269c4d9409b9682 0x26c41e8873152a))) (q (q (w 0x54418f41b7807a 0x17643bd82a90372 0x29644dc874112c2 0x22e440185890e76) (w 0x22ec0db826304e6 0x1e845d688ad116e 0x5dc31e863b0c6e 0x26c41e8a9510e6)) (q (w 0x2d0445e819f05c2 0x1874310862710b2 0x22c4045803d00a6 0x26e07086408117) (w 0x14e20bbc38307ad 0x35c3e3419f8ce2 0x14cc3008a30836f 0x16720fec5eb0a96)))))) (q (q (q (q (q (w 0x283c07d42098746 0xf2c19e40fb93da 0x89e5c6817c8433 0x194a148c3c50d1d) (w 0x1dc45683c508fa 0xc3e32a8752861b 0x234007835d13a5 0x18241c98041080a)) (q (w 0x46408b84ad095e 0x26e43a880ff01fa 0x1aac353866313de 0xb9c06b847d059a) (w 0x3e24c85eb00a6 0x2532020c54d1165 0x15aa046c077175a 0x11c432940fd878a))) (q (q (w 0x181a07fc0530bee 0x45e2f58af71652 0x191c04dc0dd0135 0xcf61738444862f) (w 0x14c2a981d513fd 0x6600c8082867f 0xcfa041c23b0e31 0x16942c4435184c6)) (q (w 0xd5e382817d097a 0x17ac23780e501f5 0x17ac02980e513b2 0x7e4101852c86d7) (w 0xb2c04b8b828727 0x7f21cac053059e 0x12ec2c643a38976 0xfbe4c28a2887c3)))) (q (q (q (w 0x2542202c5bb1171 0x72c2d9440b88d6 0x19b454c85208397 0x225a208ca3f0976) (w 0x87c21fc11b0322 0x34e15980d28933 0x14c2378ac51645 0x1f5c2d087da8947)) (q (w 0x183c51e88f4897b 0x221c3b08874898b 0x13a62f288ca89bf 0x145e2df85c31219) (w 0x8ba28cc34509dd 0x1984073451f80e2 0x179c4a840e78c8a 0x17a407d45398aa6))) (q (q (w 0xc8c193842881f7 0x15660388b5c864f 0x12b425883c103b9 0x1fe45ca823c8783) (w 0x107c4a2423d943a 0x107e30b894f095a 0x107c20b841b14d1 0x106e22689dc882f)) (q (w 0x182220fc3c51215 0x13a2226c46f0bd2 0x179448044e98bd2 0xdc06745638bce) (w 0x18e0f28062806f 0x1fe411e86230ff5 0x1596176818e847b 0x13a446785ef121d))))) (q (q (q (q (w 0x159e144817289d3 0x16961e2854f0ca5 0x12b41e284311211 0x9a417545b3895e) (w 0x10cc3cd45c988fa 0x177623786da8b97 0x8ae0ef82410455 0x906123819b0459)) (q (w 0x115a123c18f0cad 0x2df22fdc6eb0832 0x16c10e45418a82 0xe2402f8bc88bfb) (w 0x11644e283ed07fa 0x283c1ae897108ae 0x19b4329867912a2 0xe262f780d908e2))) (q (q (w 0x95e12982570ee1 0x20bc3ec83891219 0x28a21f6c8a511de 0xff64a8897d0bf6) (w 0xff61fe8617082d 0x28a436f844f0849 0xe2220bc97d12a2 0x120c43a43898b76)) (q (w 0x11bc464444f8fca 0x11bc3be45fb9216 0x2e443ff46018f1a 0x3942fb83fc8c1b) (w 0x188e2f588ce87fb 0x1752313c1a3070d 0x2d2a266c4d1099a 0x114420d44d18346)))) (q (q (q (w 0x25c436b84528837 0x12b2228c6ff0de6 0x2d6220dc4510836 0xcc05b8065035a) (w 0x42e027810a88a3 0x114e49084c31489 0x1cc2085c3010215 0x70c1524301932a)) (q (w 0x188e2fb86228387 0x11b435a86d10791 0x109c25683ff06b6 0x1bcc2668327084a) (w 0x19a4493893113b6 0x39421884c11296 0x244423783fc86b7 0x29ec48143c9919a))) (q (q (w 0xffe17b8a3687fb 0x2df2236c1cd0df5 0x14fc10544c18e9a 0x22ea105c04f03c6) (w 0x5e2202c517080a 0x23fa28bc701035a 0x1b0a29fc90b0bce 0x170c47c4641800a)) (q (w 0x1afa322ca3f1166 0x11bc4634657800a 0x70c0684661920a 0xbfe17f87c08387) (w 0x2c5204dc09b0239 0x98c139885303aa 0x4d43e046638be6 0x19c623887c08cd3)))))))) (q (q (q (q (q (w 0x17cc071837708b5 0x1a260fc824681c7 0x1ccc43485f51201 0x1a3e2f689048d1b) (w 0x2532349c0d70231 0x4ec3b646a18862 0x17ac43246a7826a 0x17d42f3886c8d6b)) (q (w 0x1b8e5a687fe8da3 0x1c1643381d511fd 0x1c460c3818b04b5 0x1a9e35389e70edd) (w 0x91a311c623137d 0x2b8a38bc48f09ae 0x135c0224731826a 0x21842f588328e67))) (q (q (w 0x17c42f5890e8e73 0x1d662f288688e77 0x1f2a3adc73b10da 0x6dc42c47c58266) (w 0x1f6e196817e836f 0x1afa409c4bb15ed 0x1bac418483d8a9e 0x180409d8b229117)) (q (w 0x20c637589ef1062 0x1e6a251c13b0945 0x10cc20d48978272 0x105e21980ad082e) (w 0x254a20dc0051031 0x9441b148af878a 0x22c609d81390ed6 0x22e62df80ad0f65)))) (q (q (q (w 0x231e09c81350f1d 0x231c3c8813d0f6d 0x195e4758656923f 0x21aa20dc8c30835) (w 0x10fc10e48c38882 0x1e3c0a0876c887f 0x4f43204933933a 0x7fc596493986c6)) (q (w 0xf244fc41ff8e2a 0x1e6238ac61f0b7e 0x11f43ec48c39186 0x25a62df89e3128b) (w 0x25d6485847d0fa9 0x26763da84331179 0x96612882590cad 0x1faa4a2c9451221))) (q (q (w 0x1fb24dfc77b15f6 0x271606a80ed0232 0x262a4e4cacf1195 0xa82268c40509a2) (w 0x27661398a5d0176 0x277609d81410f21 0x1e2c48489f51205 0x27fe14a836893cf)) (q (w 0x1f3a50ecacf14b5 0x24e649c8363027a 0x205c46482691195 0x223446687c9119e) (w 0x277e4ef8b128f93 0x17402f80dd04e1 0x18dc35b40dd877e 0x2886128831e84e3))))) (q (q (w 0xf143c58a3d82ba 0x9c417e86371212 0x101251fc9df04de 0x83451f8a698c6e) (w 0x25a251fc5bf017a 0x28fe31d8a3f0c6e 0x1d8c51489db144d 0x1ad636886b494ef)) (q (w 0x153c53dc0ad14ed 0x7fa39cc6570e72 0x7fe4908a450706 0xe0c2338665111d) (w 0x2a4e22585eb0d6a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(7,20771215915279992755492794126762762269),(8,6126015642295127726076617956868136),(10,156547503123621811077211596800598703620128),(12,53198639701270538600153223),(13,10603716638),(26,106113476263966),(27,65288783422201560281809041),(30,704574),(31,7711639835105849180297),(32,126451421405270),(33,6644482110),(34,8707921672960638042284),(35,1058470170803519662),(37,8523422685585539956886),(38,309521584070634995852744572988),(40,12416393279),(41,516155),(42,869298644481982494),(48,2454456317570733495200563322945562),(49,8670811983992216232071),(53,13557096529),(54,891808944158212231),(59,1835103),(65,111225787599529898594918417),(66,101166882349191),(68,127005942497455),(69,86),(70,41210611505454258679090387184939155512),(72,12618090910408166268950),(74,2454463750953809599534918059819040),(76,6913024086),(77,529526884736539489460436963280445837000710),(82,7969952806079227412616),(88,20273120544809029145508866894342799382),(95,12618090910408166268998),(98,102816753819818),(99,1094503917571063974),(102,111225640025578959729721392),(105,7969808679346547925128),(110,11419241669880461572962721389409699518383646793743),(113,104576031423285595711201291),(115,1825580289944514897476308764278790),(125,8458366497383650343857979038072858),(126,111225344864161881580240913),(127,2393596709359459417098418856919069),(130,73450951463264431780536494),(133,76472675437228434505547921),(136,12886270095),(139,63145672633752686771464434882573721647),(146,132504641192071),(176,108205022599515166275854434),(180,1097763),(181,2089335797133173826439968242941962),(183,34458075442046894512341010),(184,1058466323519635657),(185,13020487814),(186,13020520582),(187,1085496717913841799),(188,1859718),(190,14905419600110310195234),(191,13020504198),(192,13020536966),(193,13020602502),(199,107214464712872),(202,76171182131347188320944300),(203,299616551934913566875400273945),(204,18943791104790258640237320400450191426),(206,120406858768467),(207,2271899778577775211286597128749090),(210,136902151028886),(213,9150666051479267721391),(215,1035923583082487942),(219,837755298369495067),(220,8412584595155989176465),(222,127243279689435022388150280),(225,7969822195093433688214),(226,128104850071694),(229,127008761127081),(236,15571148935),(237,2028392006581302911773276692037642),(238,123315045737123898500644930),(243,102266259734699),(244,128654538801323),(245,1053944579131490446),(247,7121226927307466588188),(250,766339072725084936775196867692712445623896107881068822562),(254,309520677302469799986300674090),(255,8966198604141612605551),(256,9298276039463637147835),(260,133605831164082),(261,596758130264273693579135918225),(264,103367622207080622914215958),(266,12349202567),(267,2535600816706162270679768838406176),(268,1035951624051859650),(275,20771215915288153484462606280588328994),(277,842269349196734606),(286,326697327032620971413475566531063168090142),(288,96218610016398),(291,1026919682631098536),(294,68915893012529460567990440),(299,8892357563211104788625),(300,7121253957702868148336),(302,13020553383),(303,2454458798286921186300601679102022),(308,3936251688831021646868733900778557884997058589),(309,94905289007684416478355482),(312,869293695673106552),(314,133053390684339),(320,106664977359007),(321,16174809212),(324,138555110088899),(328,871547570758171732196060299281),(351,136904432885932),(353,1058472370967806152),(355,12349464735),(372,1040418383730794526),(373,106389641527147771350720529),(377,34346682438567400797444304795534294061758384767010),(383,864795040625934364),(384,13020627078),(387,873794545648853134),(388,1053948428227616942),(390,304913772423341162224685986863767296909329),(391,130870832069163690460856349),(395,16616688732437931716369072554770653190),(402,134705946779861),(403,12618104422856248549398),(404,194621209362531),(408,134156727763131),(409,2292184663456931943283922103959569),(410,14794739153262386675778),(414,2535603292888472296341774960664593),(415,302093036845338021764165681199),(420,164713282643592123120496281013406914592793),(422,124826055482729440528318534),(423,1468229558448218118),(424,443219410655577922840371355695),(427,36907042146544928874387534636901618156846339915810),(429,11053922028744285802481875018176957053884977823760),(431,3367562266169254648034142568704376026559741986),(432,2292184664665857762898551278665745),(433,810742502202212376),(434,8412701696993644462222),(436,9150666051479267508390),(437,69292378558580928103273571913132630047),(439,1117024664621293736),(440,1117024664621359281),(444,1486237360156401674),(445,10604298270),(448,2941281),(450,128657491853515),(451,1089973376754548902),(452,90553455205619528438028140630909098305876776890654749),(457,129206173704365),(458,52174673570810147831698249649223974952),(461,129207784546474),(462,114360954577031),(463,8412701700842472407194),(465,2535593389066516912761321021726762),(466,9298240006267967611082),(467,1135039063398908045),(470,1843295),(471,12886204567),(473,114362498211975),(480,67797767502726431452010561008465870865),(481,20771479616320842147974504603294384145),(483,277328795487568756363026300994),(484,2810231491346741133456780469332930275704045599),(486,1085492868750647490),(488,1026944424327389378),(491,132506252296327),(496,916112505662629223798567223346),(498,108207236208804011422048294),(500,129206374768782),(502,22655973981154155209756325027712106488259194126367),(503,30574718649211808780235568203589476378),(504,111225787599531549473382477),(505,56831352566439494956843066013801676870),(507,837765749569536142),(508,8412557564211637756058),(510,9150639005139001606187),(511,1139544312159625389),(512,9298240006267967250602),(514,16644980855),(515,133605831155925),(516,16242155731),(517,4482714615443975195708041483239456),(519,129207314882773),(520,40211621611224809102875904884716585002),(522,16242229475),(523,19608344243072691544901774122540064793),(525,981883686357368922),(527,9298239945236414078993),(543,411108622873578716898807351954301440483342),(546,2535603292888472296341775027773457),(547,9187505488733100589209),(550,14020088509750865256508),(551,36225357499009694357320314980867227680),(552,127003861852295),(553,1094506666081501295),(559,1053963822531436699),(566,3468594135261391660982285166305318),(576,2028478672963555933725056765018140),(577,2535593387554769270362435278340127),(578,8412728729038447321282),(579,995401079087431770),(581,2474746158743703583135799550918682),(583,9298240006267967209642),(584,8412710713539151020189),(585,9298167939876896923804),(588,411108622873578716898807347447953034043406),(591,67962582269071984779177599206112215050),(593,2535541389237194631481143540834321),(594,9150675058121249792105),(601,2454451367624149555046293497446417),(606,9298248970029465772060),(607,1876102),(608,4103507277819960745702688024100127327478210594),(610,131957100691567),(611,133056142303399),(612,16242262243),(614,1693419988264460376),(616,1116995524274495607),(618,1117024664621220008),(620,136355885326525),(623,5111707020010142641187450413105184),(627,34760565381074805980643366),(628,138554707230843),(635,13577312604388663763017),(636,1053941280395296874),(637,1094503917638443174),(638,8043627195683594027164),(641,58337090979484575342501934),(642,2535600817311215543840439949131810),(644,136900338983062),(647,1080992019110232232),(648,1135039063399170220),(651,15705333927),(652,127558852329543),(655,96218677297287),(657,9298276032309361516649),(668,20771581023421029737831310084217888800),(670,132506923581645),(671,1135039063197180016),(672,20273120539860896134774577555619315759),(674,623994324019996184868996726958),(675,1135030266030686301),(676,15100354663),(684,127005405601927),(685,37363003416986526423695127376804733618001897914402),(686,1012672734756927588787456114722),(689,133056611459195),(690,7195099487391207227560),(691,1135043461848031366),(695,127007552839815),(696,106664977285254),(698,1135036313881682090),(712,139104664576106),(714,292188609283274450977964998682),(717,9298276039463032807609),(721,13872496542212319518776),(722,20273120539856966756916931440744333329),(726,4192708897484716978948441061965146411800002626),(728,1135043461982863572),(729,7140022271284001806462780900114449),(730,1013397337601654926),(731,9298276039463032791218),(732,67299874911782640039490716139254251586),(740,1393961290683698279873004532226591023360614417),(741,864774697849135191),(742,1094503917570334763),(743,113945759999688124666757162),(744,864792844824805529),(745,869295894964731965),(750,2535585955985413963873198532722710),(751,1135040711928275129),(765,9298239996914467348573),(766,747749031476021552104547278865),(768,9298140877039728304144),(774,9298140884736309698590),(775,131956831281259),(777,1097795),(780,2535605770280298477968316596682832),(781,127007552954503),(785,138553096355963),(787,8929264565456276455593),(788,15643388478538807754814),(800,8412526040113757782044),(801,126457394348166),(802,16242229367),(803,14315123789751604543522),(804,15089733908562725388294),(805,15089887040847405711394),(806,123708346998926),(807,69521647212432485109850214),(808,3481969),(809,2474746158743814272607990684565536),(810,3547451),(811,1080962878159519856),(813,114852565094406981989916701),(814,76171292622637905837703340),(815,3547417),(816,9298212975316300472413),(817,330786365749894530619678231447032664809503),(818,13960298631),(820,864776896871931935),(822,15348240573359454928958),(823,2474746158743703447995371713904654),(824,864776896872423515),(825,14794739135668052885538),(826,1842006886103498782),(827,14499591248083033849922),(828,15938536383718160580670),(829,114852565098911132782780476),(830,3186983),(831,133603012288678),(833,3350823),(834,113643491664796120766554137),(835,2474746160557867156877481502982206),(836,1026919682966642856),(837,8080624275417260540046),(838,133056611958907),(839,1135035757280321651),(840,3481903),(841,708130114515660456140170567694),(842,3547439),(843,13023964328121953026096),(844,623996742166819326661630435495),(845,869296444586426414),(846,1801471740275482642),(848,20273181399470921092743521471782436920),(851,711654512695975969),(852,3416379),(854,309519165923766777377276010522),(855,9150611980242568675448),(856,3219811),(857,1097829),(858,1135035761441087611),(859,1116991675178483832),(860,14942313105852063088706),(861,15436136550),(862,16241442930),(863,16107225200),(864,15052993570294320398402),(865,10470080540),(867,133055672705229),(868,16644096120),(869,3187019),(870,10738720903),(871,916112505662633731796509712434),(872,138550948356203),(873,3187027),(874,13020487831),(875,3383639),(877,2332717293200714834256562932154390),(879,3514711),(881,9298167906338033598497),(882,14020088512500382261301),(884,623996742166819330510323876009),(885,3514715),(887,127558852821167),(888,15704572010),(893,2474746158743703448004168880832550),(894,13577348635934796931113),(896,15705358563),(897,292183168932524154519998906393),(898,8855491099955487432747),(900,11342651527),(901,128658296397871),(902,3449191),(903,302093036956018486206422990874),(904,1080963428250927248),(905,20771479618803674140429980210865373201),(906,343045836346201146822942161464569792561183),(907,623994324093823697407295455400),(908,13577366650333239574576),(910,3481963),(913,114852565098906733326589981),(914,299615645461932319828600889361),(918,102266259095598),(919,16711680096),(920,86441775194167088290963478),(921,8671001163215454716076),(922,3416435),(923,3449203),(924,103678840495327891292366293236362170473439217989131384762707206169),(925,138554706452539),(926,1022601340946293633720005623895),(927,1040427182105174062),(930,12765709902292852490266),(931,15503999111),(934,2535600816102142132265419658395682),(935,103372086810108639601950742),(937,94905288935628472513347613),(938,309520677191744295698673778750),(940,1089973372794658874),(941,138554706968699),(942,2170465435547780508135207559380998),(943,13577744959299411337264),(944,309520677191744295699076333600),(945,15495814525949131341886),(946,8523413666839668129943),(947,20771662180298054328394591107333488669),(948,97866602373255),(952,1026919683100868776),(956,2329668603827992449123508991316224334333540157312899424290),(970,10201645080),(989,1053945129088696474),(994,8264843959342521901073),(996,3936424573377488097185812190973431916958253119),(1005,13624483974),(1007,309517654397566396361548759069),(1025,1135040155125456982),(1027,12483346490),(1029,106664977285279),(1031,133605831188693),(1032,9298276039463032750258),(1033,109412029912708484048576559),(1034,98967590600790),(1036,14630830170),(1038,15033483360),(1039,9003105598140983894171),(1040,14020088508102268911676),(1042,123615100291544634567647238),(1043,2535581007247054731934273276076046),(1045,896304297448423559),(1046,15503736999),(1048,4783852885935058762141246764022594554634297375),(1049,1135006073687965820),(1050,1008905284121591904),(1051,8966153550553823977646),(1054,131950388830255),(1072,837768498281513018),(1093,15827720796441258975263),(1095,707150362641645626),(1099,864774697848676383),(1101,702640715700379681),(1102,8375691105908857102508),(1111,20273120539860895876520164921731973137),(1112,477899263356943534823896784927),(1116,9150269673130078494743),(1121,9150422813660022513722),(1123,702645111263338527),(1161,8264925050529462878257),(1162,1116998273120706712),(1163,1080969475363307569),(1164,13208400242012188368963),(1165,13208400242012188368931),(1166,13557637262),(1167,711654513232846881),(1168,131956831797359),(1169,747749031476021552104815714321),(1170,3383655),(1171,3383583),(1172,9150621011627119288416),(1173,9150621011629736509529),(1174,9150666047626010296409),(1175,71032915212461105579409543),(1176,3449209),(1177,702645114417979425),(1178,986391685037899933),(1179,1094503917638443206),(1180,54408008319310178454085665),(1181,130869429985993204787527705),(1182,299616551934913580619765579808),(1183,810743601982406702),(1184,2454463750953551331603788172034080),(1185,13872496542763753201752),(1186,9298275991627162722397),(1187,15237560108917197619262),(1188,240187873930756292923244126234),(1189,240186966941153587736965496854),(1190,2474753588802602672452393478111288),(1191,302086689431369227345535959066),(1192,2474746158743814272607991221436448),(1193,2474746158743814272605791661309984),(1194,76171292834334579537576138),(1195,108203325476542386793103430),(1196,2892091),(1197,8855473062466563088465),(1198,1135043461781430389),(1199,3481959),(1200,106389641527148872540037137),(1201,2474753588802602672457891438903352),(1202,129207382008018),(1203,76171477310752275358351477),(1204,76171476923409167266062423),(1205,97318121816214),(1206,124806650757288),(1207,1026937277300359313),(1208,3547423),(1209,1058448728514674830),(1210,9298239962829606887517),(1211,101166815060103),(1212,8782738957191926365701145071312938),(1213,133603280773290),(1214,15790962431128484167742),(1215,2231297803637913398598737577820174),(1216,13557153863),(1217,846813855367675056892862971919),(1218,12348448791),(1219,1008911880251637793),(1220,1026923531391565992),(1221,16644882551),(1222,10551947470165694996494),(1223,136351119761454),(1224,127006882021545),(1225,91277847263391892245962766),(1226,13020586118),(1227,123708346867854),(1228,1013397337400287374),(1229,9298249016208954138736),(1230,1134990677303369817),(1231,1053962173196845198),(1232,517287686287244295162772619581169108484176),(1233,2454463750047336645297924152426544),(1234,309521583996834513706558095408),(1235,106114818760839),(1236,88521223381088),(1237,914316493377454108),(1238,837756402310529047),(1239,20106926480521241346459497879342301232),(1240,96218006151322),(1241,1097814),(1242,16912531580),(1243,15200662117169748443192),(1244,3514721),(1245,3383643),(1246,1008885483583037465),(1247,5801160379221589802771945644883994),(1248,115154685747236362636640282),(1249,1572998),(1250,47523694051143133790194472301361365006),(1251,104579573324250187450507290),(1252,40213568747308885105588079396580212792),(1253,9298276038908713017374),(1254,106390084249006641569333277),(1255,1035925782508257414),(1256,1035926881885814886),(1257,2028448957264014187361744988487686),(1258,133603213492374),(1259,14765744323),(1260,1094477526137553048),(1261,3449175),(1262,711652310518079505),(1263,6789203555527574143128),(1264,1008904731211292768),(1265,138555109113975),(1266,113643491687329515422146616),(1267,337599989571884915001019311941549522649120),(1268,869282149525782664),(1269,2892119),(1270,3416445),(1271,3514655),(1272,136354475204704),(1273,9298028306845622304814),(1274,2535581007247682056356711945732113),(1275,14315123807345938333762),(1276,136351925067834),(1277,136350046019614),(1278,106691762143936809099640846),(1279,74962256293718160569688232),(1280,842260551895662682),(1281,1058448728581857446),(1282,96217939001494),(1283,16241918071),(1284,132504708784326),(1285,1094504467595583658),(1286,12986944727638753280032),(1287,3416411),(1288,7158183480144327598234),(1289,7674737343058112921744),(1290,126457260597382),(1291,131956831969391),(1292,1135039063264878779),(1293,16644874359),(1294,329423242298364030704370626814742647783480),(1295,127558852591791),(1296,7121289990348513476753),(1297,8929260079443331440723),(1298,1135005522992259102),(1299,6937128844259199331200007646961686),(1300,2474746158743703447995371713937430),(1301,105564794503231),(1302,15503745190),(1303,20771662187727205721381391043062374417),(1304,15643401989337689866299),(1305,20273181399470921277283024751456616530),(1306,114360417632391),(1307,1094503914685292717),(1308,8265123215508995563547),(1309,114852565094406983399596124),(1310,7121289990348513452177),(1311,2810156623577773219418794321370351384737996825),(1312,106115422920874),(1313,93547158677756774881031413287717325903724250684194845),(1314,131957100232815),(1315,1117015864567865390),(1316,109413756354695),(1317,129206173802669),(1318,1080987070167130256),(1319,3383659),(1320,309521584070648513799190675530),(1321,990912328102273181),(1322,127007552815239),(1323,76171292811793488703594674),(1324,3383667),(1325,1089970077414260850),(1326,133603213639815),(1327,13288718417),(1328,102816753819802),(1329,8412584591307564245127),(1330,133603213525146),(1331,106113543651463),(1332,16241926263),(1333,14020376745076497219692),(1334,9298275992726473170974),(1335,123155973857376),(1336,20771641892938202267211529747220021296),(1337,309521584070562936609103634461),(1338,12765709898993713274909),(1339,2453380079464911820091342531603921930421526550),(1340,96218677100679),(1341,2453380079464911820091342531603921930421526553),(1342,990912328639144095),(1343,68915929924028158407221423),(1344,87971601760391),(1345,114852565098911132447154205),(1346,129207783759915),(1347,129207314727054),(1348,8412526042313250930856),(1349,1053944579131293831),(1350,111225344864159682556985361),(1351,76472970792326687528386754),(1352,129666223386726824151810070),(1353,623988278800521218426162618491),(1354,10603716655),(1355,96218677321870),(1356,3416427),(1357,1094495670428672202),(1359,7139886074005461652203005257957406),(1360,14698438810),(1362,1089973376754548886),(1363,127005942472854),(1364,105560834531411),(1365,10671546454),(1366,13356236967),(1367,12886204559),(1368,106389641527148872540094481),(1369,114362766712991),(1370,106664440488106),(1371,109412398870107956040917039),(1372,105563787837590),(1373,38094512531769952951723853362240288182028896788562),(1374,113643491687329513676931097),(1375,124826092304153396034289690),(1376,1094498968963555482),(1377,129207314809030),(1379,86441406115155582617075737),(1380,133605831098555),(1381,2535581007851665260734022372622370),(1382,8929260061855977750662),(1383,309521584070634995852476137528),(1384,9298240006267967594700),(1385,873801143859667117),(1386,127007620407462),(1387,106664373108870),(1388,13356005721448725102666),(1390,720663361621205127),(1391,8670960626971994079278),(1392,6936818046561747853482),(1393,86441664356061815668711446),(1394,20771662180299868307491891451347320892),(1395,810742502202261534),(1396,134156727894203),(1397,986376289995956366),(1398,86441406115155032525709329),(1399,9150666051479267508263),(1400,12618090908207934595091),(1401,132506655146153),(1402,1035925232752582790),(1403,13355929156955920621615),(1404,252561531298705554139634548742),(1406,2535603293493636254492482014511166),(1407,106114818842790),(1409,105565197271208),(1410,120960977616923),(1411,2474746158743703448010216396111898),(1412,8929260061855977750671),(1413,127008760782983),(1414,282281160255261575416230772770),(1415,8929278042715825545322),(1417,1035929081311772840),(1419,124825834121802204677070910),(1420,12886335631),(1422,129359527328805596001165374),(1425,5801001906877113450976767297970193),(1426,7627097171416302116710106792591401),(1427,35666890738839013051064345),(1430,1094504467595583690),(1432,9298248963432396005392),(1433,105565532659832),(1435,15503720615),(1437,52177148344206597112451215731802472507),(1438,128654740144299),(1439,87421443252359),(1441,1058452027854921882),(1443,2454451369740175590262812298125329),(1444,7505368051775523558423482646446162),(1445,133603213639846),(1448,133053390569622),(1449,1089998115900219527),(1450,127007150571662),(1451,886401642488316187993707397190),(1453,2332717292293872877564855278870554),(1455,96768768532615),(1457,2974049),(1458,133603280773274),(1460,8966153550553823953064),(1464,9298249016216605442267),(1465,302093943871829718097587798078),(1469,14020088512500852293692),(1470,13577312602188096602159),(1471,69521204522110359302250644),(1472,9731956766),(1474,111225640025578960065454128),(1475,8670996655768073355406),(1476,1040438178899951791),(1477,990912328639144093),(1478,122408351372412926619615298),(1479,12987449133546267705432),(1482,1094503917570736158),(1484,136904835383446),(1486,129207314808974),(1488,87421376192536),(1489,96217938976910),(1491,123155503849561),(1492,1117015863091470423),(1494,136354475475033),(1496,127005942292615),(1499,8634085116382599127127),(1500,86871619870750),(1501,123158255566937),(1503,7121294485151041167390),(1504,128657491828878),(1505,2535600817310809674953263623241762),(1506,9298167934925336166493),(1507,601707776203327569262653489306),(1508,136126905203972540194209550650157849239558),(1509,14161338519),(1510,103916198338710),(1512,810742502202335366),(1515,30225248653401504820248600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83439c81ff14f5 0xf1451e876e83ff 0x7fc5df8ae70ff2 0x8344ef826f1526) (w 0xeec23580bd152a 0x29da39cc63b147e 0x1f5405685eb0a9e 0x18ec39c87b70f7e)) (q (w 0x11f451f846b152a 0x19bc4ed89828e73 0xe0c02349838ec6 0x2a760568982808f) (w 0x5e239dc73b0eb1 0x29141c18b710cca 0x2a8e0e780108eb3 0x2dcc13b82ad0ab5))) (q (q (w 0x1ff45368ae7159e 0xc7c31b823104a2 0x7743b7868102ba 0x1fe41df83c5171a) (w 0x1f8c3db8bbf0ff6 0x1a543f387dd0fe2 0x1cec3ac8679153a 0xeec51f87390c76)) (q (w 0x77623e8a95041a 0x133c4728af710bd 0x1b1435886770652 0x6341a18359069e) (w 0x277c191826f04e2 0xdf41ef83f50846 0x275c23384650706 0x17142df85c3041a)))) (q (q (q (w 0x46c06a805f14d2 0x2f454a80ad158e 0xd3e31b89fa8647 0xf6c3c243238646) (w 0x2b45138ac686b3 0x1bcc36b86ff12e2 0x18ec3fc44238962 0x17ac4be855b8a9e)) (q (w 0x293c19184230fc6 0x1bcc4dc89710dae 0x2a540ee84b10dfe 0x77623d847908d6) (w 0xf143c5856f0d91 0x27406043238776 0x1bfc06a865f0212 0x242419184b11296))) (q (q (w 0x1abc17e863b0636 0x27ec45c89691436 0x11ac05e85bf1316 0x27615d82b10552) (w 0x7fc2f58a930f7d 0x1cec3ac8a9c83ff 0x108c1dd863b03fe 0xac423e846b041a)) (q (w 0x7fe54a81dd013a 0x17fc2d586fd044d 0x254c3508651077e 0x18ec3fc854f1462) (w 0x2b9c3fe85eb03da 0x1f9c3ee87f10fc6 0xac415d809d03fe 0x77654a81dd0552))))) (q (q (q (q (w 0x19442b6874d0ad5 0x1ff45738a3104ee 0x8c412887f913f6 0x1f9c18f863b0c6e) (w 0x2cea0ffcbbf0fba 0x167c30180a707ea 0x1a8408686550ff6 0x1ff40278679159e)) (q (w 0xac415d8ae713f6 0x11e423581ff0552 0x1f8c2ad85eb177e 0x277409c84a70ede) (w 0x2a540ee812f123e 0x2b6448140a7817a 0x1c1c1b983830652 0x20bc484882506ca))) (q (q (w 0x18dc4fc8a1b114a 0x171431d80d51542 0xeda0eec5c30b7e 0x25420ffca8706b2) (w 0x7fc54386b5148a 0x83429c8427068a 0x77425686f30dae 0x46c02b805b00be)) (q (w 0x25c454a80ad158e 0x12b43798a4f0dfe 0x156c4a841dd814e 0x7743f185eb069e) (w 0x17520eec0a7152a 0x1d8c4988afd0abe 0x208437e855c83ff 0xd1456187f70a66)))) (q (q (q (w 0x1b044fb86d307e6 0x7fc53685a90b56 0x12ac1dd83bd077e 0x19444f689db0de6) (w 0x28c43368763128e 0x1ff431d87f9047a 0x1f8c2f5863713f6 0x4e43f387dd0fe2)) (q (w 0x112c54a80a703ba 0x77631b89e2814f 0x89e4a983bb1305 0x24141c186651369) (w 0x108c1dd8a9d0da2 0x15c1b2423d8272 0x2b1c08d838301aa 0x1bfc3688971120a))) (q (q (w 0x8f423584ad12a2 0x77431d890b0a9e 0x22a43ff8139015a 0x29e54a80a711e6) (w 0x2a5411ec6370e29 0x254a191c139014e 0x153c514866f01ba 0x2234460863b1192)) (q (w 0xc8c237885b102e 0x4e40568a950c46 0x8ec389434f814e 0x252c2488b0486b3) (w 0xeec56a87d90b26 0x7c52a800f09e2 0xa7c05d8263004e 0x20bc47781a3054a)))))) (q (q (q (q (q (w 0x10144fc88a7114a 0x2f454a86371316 0x6242df80ad0272 0x10cc2fc8323056e) (w 0x19841ac88c88647 0xfce2fc846f0c02 0x2a542fc83230479 0x18c40ee423d8272)) (q (w 0x9cc4ef41dd847a 0x24ea191c2bb047b 0x12b416d86ff01aa 0x2f411e809d0622) (w 0x101413984330272 0x77454a820d0c6e 0x18dc268409d8c62 0x2760ee809d056e))) (q (q (w 0x105c4a8834f119d 0x25442358a7a83bb 0xd6e251835a869f 0x27409c8a9503b9) (w 0x77621980a70c46 0x2424464835b10cd 0x7742a7863b1216 0x10cc09c8a95014e)) (q (w 0x29e31b809d015a 0x7762198139069d 0x29a1a7c4030b59 0xbbc51b40a78c62) (w 0x9cc52b823c86b7 0x100e00f89d4847b 0x5e41dd81ad14aa 0xbbc16d80d51296)))) (q (q (q (w 0xc24408870112da 0x10cc09c8a95047a 0x29c1918273015a 0x243a11ec20d017a) (w 0x774191c5630d1e 0x134c4c489de8847 0x58c1dd856e89a3 0x3b418f81791296)) (q (w 0xbbc5a1839301aa 0x58e1c184a109a2 0xb644a5806b1329 0x25b45a181e301aa) (w 0x10540b182b10622 0x1ae1c18b711432 0x1ac0b1ca450845 0x2f454a820d0c76))) (q (q (w 0x27405684330272 0x52035c23d014e 0x208c44c88f908de 0x241a053c8c511fa) (w 0x108e48588c90bba 0x18ec211854f044d 0x8f403584d189d2 0x2b42198139152a)) (q (w 0x6e4589406b813a 0x1ae318806a847b 0x68c26187650549 0xa840d080ba8abb) (w 0xe922afc2b715fe 0xe9623384690b26 0x252c1a283bb1585 0x157c1d280d50e06))))) (q (q (q (q (w 0x10cc09c80bd0706 0x24122afc63b015a 0x7742b1c6d10d6a 0x83431d855f148a) (w 0x776035809d152a 0x157e2ae8921044d 0x223446080dd1191 0x254c467885b102e)) (q (w 0x105c51489510cde 0x2f4106855f148a 0xadc05684330272 0x2740ee862300d6) (w 0x10520eec63b152a 0x89a2afc1870c4e 0x18ec5b8868d148a 0x10cc09c8a95041a))) (q (q (w 0x7742af809d015a 0x29a2cfc06b056e 0x2bcc11385550aa6 0x223446080dc8b5b) (w 0x254c467885b102e 0x105c51489510cde 0x188c2d684230a9e 0x2a540ee855f0b3e)) (q (w 0x27405684330272 0x376318806b056e 0x1ac15b80bd13b1 0x85454341dd81ba) (w 0x105402580bb06aa 0x58c0c4818516e2 0x134415b80bd0c76 0x4e454a820d03ba)))) (q (q (q (w 0x1ac04e80ad0866 0x209a035c63101ba 0x27602d83c50476 0x37615887710cb9) (w 0x107a0b1c2fd1479 0x12c4256860107e6 0x256c2de89088313 0x2bfa0eec4b11562)) (q (w 0xf21f9c1870d32 0x1972035c06b152a 0x35c35644d18562 0x287435b459f88fa) (w 0x16f447c45ad9066 0x16f43c545dd8b76 0x25f425881dd12b6 0x77649389ef0de6))) (q (q (w 0xe8a2fcc5c11219 0x3c3ec43a38b82 0x229441788ef1222 0x25442ee860390d6) (w 0x197631184a10a8e 0x16c433898d1191 0x12b42588601078a 0x1cec4018b728cc3)) (q (w 0x22ec5d688b71166 0x2b3c483468d917a 0x274484468f9216 0x21ac488878b1206) (w 0x12f44a187d08d33 0x21b40ea89048d43 0x15161c185448d5b 0x240c1fe83a31211))))))) (q (q (q (q (q (q (w 0x21ac488890d11f6 0x2c2451a8acc8747 0x61c31346af96a2 0x1dd429988128c4f) (w 0x1e143c387890f1a 0x17742fc88fa8d63 0x259c4a188e28bbb 0x9b432b86b71312)) (q (w 0x1e1c59889428bf3 0x2dca35ac78b12b6 0x20cc4b388e30bca 0x195c35b898914b6) (w 0x16ec48446c584da 0x57418f46d1920e 0x12845dd46d385e2 0x1c4e4a389b68e07))) (q (q (w 0x1c943ba471589ea 0x1c96435886310ce 0x2c4a39cc23116f9 0x95411e473b84ea) (w 0x1d664ff85b6847b 0x208430282e51785 0x19444f68ab70dfa 0x1bcc37c86f5149e)) (q (w 0x1d9629985eb095a 0x27ec4a9819903f9 0x7543b2847b08f2 0x2a542c08b950fee) (w 0x17ac3f887dd0fce 0x1fe42a787fd0ffe 0xb940be419989b6 0x1d445c68acb0c0e)))) (q (q (q (w 0xab415583bf08f2 0x2b3c4a98951128e 0x1f743f38a6d0b76 0x11043ff85eb0fe2) (w 0x8d40be447b8ffa 0x1c9c1568b85171a 0x1c4c2d585ff077e 0x2dcc4a98951128e)) (q (w 0x6643fa85bd09ea 0x1f9c54a847b0ff6 0x1ffc2f587f10fba 0x1fe42a787fd0882) (w 0x192c11a80108333 0x1bf437287070d06 0x1a5439387510652 0x27ec33c894703fa))) (q (q (w 0x2e543fb853303aa 0x1fc43ee8a950b02 0x153c3fe87ff0bd6 0x12aa194c4db0ff2) (w 0x7fe4be89b903fe 0x11e42538acb0ad5 0x13fc18f823103fe 0x1d0431385d5177e)) (q (w 0xaa415682ab0e4e 0x29b42dd8acf128e 0x1f9c54a83290ff6 0x11043ff85eb0fba) (w 0x247c3fc854f0ffa 0x18dc31d8199025e 0x11ee05e806b0fc6 0x192e589826f15cd))))) (q (q (q (q (w 0x2a1c1db860d171d 0x11425c8b57068a 0x16f43fc83e90a22 0x1fdc1a883f28a23) (w 0x95418f82e10a22 0x1fec0b18b810c96 0x29b44dc870d0552 0x2dcc4be87630e26)) (q (w 0x11ec3fa85bd09ea 0x4bc48f89dd0ede 0x18ec3fc854f0332 0x17ac31b87fd0882) (w 0x2f454a820d0ffe 0xd3a0ccc06b0fc6 0x2dcc3a083bd077e 0x16f44a3895312a2))) (q (q (w 0x18c40cc434f89ea 0x1540ba82d88333 0xd463f4827314ba 0x1a0411a81f10021) (w 0x2e34565817d0c0e 0x1a543a883bf08f2 0x254c4a882ad0556 0x16ec5678679128e)) (q (w 0x1fe43fe8a6d0a9e 0x2a5431d8bb90c6e 0x1fc43ee87e7017a 0x6641a887fb0bca) (w 0x4626d806b0ffe 0xa7c16c81ad02e9 0xbc43b7831f0372 0x44097891f13ba)))) (q (q (q (w 0x1ac3f487f3017a 0x110401a40118332 0x1ff45368b72806b 0x179431d86370ff2) (w 0x443fa80350ffe 0x66454a83510ff6 0x27ec336401180d6 0x734299851d1532)) (q (w 0x8044bd84b90fee 0x153c56787fb0bbe 0xaa454a863b0ff2 0xadc1588ae705de) (w 0xaec3fe84410332 0x1ac3ff82e90022 0x28dc380859a806b 0x155456787fb03e3))) (q (q (w 0xbbc22080350fea 0xaec15b8ae70ffa 0x1ffc00882a90562 0x18c40cc806b152a) (w 0xd8c17d891e8023 0x2ac411d89fc806b 0x652035c54f00b6 0x98c00741998986)) (q (w 0x62c0b188110f1e 0x644035876b0332 0x2a5410684c306d2 0x1e643ce87930f4e) (w 0xba631d87af0f6a 0x58c1b1826f13bd 0x2742cf876b0f1e 0x2a5410682e90f5a)))))) (q (q (q (q (q (w 0x1ebc31b87b50f32 0x1e82174c0110c76 0x11ee19f83bf8b7e 0x9540ae831f05c2) (w 0x15743d6809d0ed6 0xa7c131800f0f1e 0x1e9c54a82e90346 0x18dc3d9879d0f26)) (q (w 0x1ed42f5863b0f5e 0x1bea174c0110f32 0xa7c0ea8191077e 0xc7c13787ad0462) (w 0x83401a83630332 0x1ed42f587b3152a 0x18ec3d7854f0f32 0x247c0b1812f0022))) (q (q (w 0x157423d87ac806b 0xa7c18f826305c2 0x1dac01a81a304aa 0x17ac174812f0276) (w 0x443cc87b50f66 0x2743c040358c6e 0x20cc40884f90ee2 0x6664b6865710c2)) (q (w 0x2ac33785bf0115 0x23a400787d485d3 0x242c433889f1052 0x98c0c8806b077f) (w 0x16c17482a1054a 0x240c2cf87d888f7 0x2a5411345119212 0x1bec25c8aee8c1b)))) (q (q (q (w 0x45a340c1d503fa 0xcfc3a88a9904c6 0xc7a08bc9470cda 0x2ec41804683860a) (w 0x18dc14480350ecb 0x2a540db89be806b 0x1f762dd81fe836f 0xd5a222c5830889)) (q (w 0x5ec37282650a66 0x14045c686a5055e 0x1d4439a85d509fe 0x251c33681ff0e82) (w 0x153c2dd85a1159e 0x1ed43d787b10f66 0x1e9c3c9879d0f32 0x1ac3c5417b8eb6))) (q (q (w 0x1ac3c445839212 0x1ae2c185bb0da2 0x27bc1dd8ac30cc1 0x251c4be89530de6) (w 0x15d40c884c700d6 0x96c38881f9070e 0x28a2263c75b041a 0x1ec06a80c90156)) (q (w 0xe1a084c10d0212 0x11ac08480a117a2 0x131c0b1840512a2 0x18ec313875b063e) (w 0x131e0ac8bb10c6e 0xbf44b687170089 0xe0c464458385f6 0x96c3c383930946))))) (q (q (q (q (w 0x1f45ce46d1841a 0x11bc08688c900f2 0x6ec5eb407988d6 0x2dec2ea85d905ca) (w 0x1bd437b89ed1262 0x9dc0508079095a 0x241c4cd86d104b2 0x219c41488e91212)) (q (w 0x131c30f854f1216 0x8343138583063e 0x18ec31b817b02b2 0x2a5400884db006a) (w 0x7fc1c1860080f3 0x1e341c985bb0b42 0x96c3c387890f16 0x1f63ad8a95041a))) (q (q (w 0xb965d886370d91 0x1a8c33e8aa30ce5 0x17540dd82af0d3e 0x219c414868f1336) (w 0x1d0426686790d2a 0x112263c75b128e 0x1af21d3c3a702f2 0x60a33ec1ff0b42)) (q (w 0x434235867d1152 0xb9420284c7074e 0x2ec43ad82770142 0x4ec03e81630462) (w 0x8342c1831f00f2 0x4426d817b02b2 0x189c31d8637152a 0x11b42ba44c7806a)))) (q (q (q (w 0x25b435b81910b76 0x58c263838714b6 0xc7c118875b00fa 0x56410686270b06) (w 0xd431d863702f6 0x4ec54a801109b6 0x5e42a2407d80f2 0x2841d3810701ee)) (q (w 0x153c3c3825902c6 0xc7c03c813b00fa 0x189c10681590b06 0x18ec31b817b1762) (w 0x2a5400884db006a 0x2cc423e87dc80f3 0x1db43c387890f1a 0x111203ec75b08f6))) (q (q (w 0x1f64301895105ce 0x21ac486878b128a 0x2a54353807d1222 0x275c180407d8eb6) (w 0x10144a8846b0a8e 0x1e45d8875b0942 0x2a5400884db02f6 0x3de01a863b0c6e)) (q (w 0x1c9c083c4c10ad5 0x9dc4a384a708f2 0x12f432085bb03fe 0x1f3c3eb87b90f86) (w 0x4d437187d50fb2 0xc7c118825101ee 0x57c313875b0942 0x18dc0bd807900fa)))))))) (q (q (q (q (q (q (q (w 0x4426d80350c76 0x101430640f7952a 0x18dc5e680ab0116 0x25441c1854683ff) (w 0x7fc1828a4b080a 0x18dc3ad8a950942 0x996132835684b3 0x13fc29b874d171a)) (q (w 0x1cd42ea8b250c0e 0x19b439387410ea2 0x16ec2538479128e 0x1f343e184bd009a) (w 0x1f643eb87bf0f72 0x96409a86e30faa 0x1d6c25080f705c2 0x136c01a863b0c6e))) (q (q (w 0x3de03c8513152a 0x4d423e82e7042d 0x219c48489070faa 0x1e407b854f1216) (w 0x1e631b863b006a 0xeec509832b0301 0x2a54035825b12a6 0x6441068a450eb6)) (q (w 0x13e40ea886080d7 0x1bec23581090142 0x1ac0b1840512a2 0x2ec43ad831f0462) (w 0xda40c8820d148a 0x56431380790992 0xd431d863702f6 0x1ae54a801109b6)))) (q (q (q (w 0x259c419840515c9 0xbec17e84f90cae 0x1d6c03580f785c2 0x83403c8a450c4e) (w 0x2a5401a863b0c6e 0x1bc429989b480d7 0x1c9c33e84a70ad6 0x1c141fe86ad128e)) (q (w 0xc7c11884050df6 0x6441068a450eb6 0x56431384c906d2 0x189c3ad806b01ee) (w 0xd431b817b1762 0x291454a801109b6 0x1ae106863b00f2 0x11f43e986810f7d))) (q (q (w 0x291437d87050d5a 0xba455240f7841a 0xc14102808700ae 0x3dc118831f03fe) (w 0x25444a989450776 0xda40c8875b080a 0x1f40af86270992 0x83403c8a4500d6)) (q (w 0xd431d863702f6 0x21e54a801109b6 0x8c43a88a6b063d 0x16ec2998681128e) (w 0x1f4c3eb87bf097a 0x4d437187d50fb2 0x1ac03e815f010e 0x18dc0bd8079148a))))) (q (q (q (q (w 0xd43ad86270c76 0x4454a84a1041a 0x16c24c403589b6 0x1aa4135406b8276) (w 0x1c0c01a40798cce 0x3de2a78106810f 0x2ec4083c2890601 0x229c18041ff8c6e)) (q (w 0x2ec40458431040b 0x16943c542178c6e 0xf212cc909128a 0x85c043426b8862) (w 0x35c1f74035806a 0x24243ec86030a9e 0x2743b5408790d6 0x1e643da87af0f5a))) (q (q (w 0x2444288886a842f 0xe9e118831e86af 0x13d41e2823b16f9 0x2eb424f83c087df) (w 0x27bc08c80e10f42 0x16f44a3897d0de6 0x17ac09d805b0aaa 0x1ed43d9876b0f56)) (q (w 0x1e9c3c9879d0f32 0x3860088a950942 0x251c37983830cc1 0x776106892103ba) (w 0x262c0ee83830c45 0x160c18f825b0726 0x5fa0eec159041a 0xa240ee817f8e12)))) (q (q (q (w 0xe0c418877c83bb 0xe4c3b843c186e6 0x2c4c2c1826f063e 0x17ac4be83c102fe) (w 0x1e2c3c687750b7a 0x77409d87830f02 0x83431d8921152a 0x18dc07081590512)) (q (w 0xe0c1e441dd806a 0x10c4435878b0276 0xc7c12d83930116 0x56410689210b06) (w 0x38454a81dd02fe 0x18dc14480350c76 0x1e3423e876c83bb 0xe921e0c47b12a2))) (q (q (w 0xf04311838301e2 0x262c58982630c06 0x24840ee8a950d4e 0xd431b863b041a) (w 0xa2401a80e102fe 0xa40d743c98c6e 0x98c135860287fb 0x17ac043426b9626)) (q (w 0x22c218891110d6 0x77435383c91316 0x18ec01a8637152a 0x96c0fc8574810f) (w 0x6520eec583063e 0x5641e4c1dd030a 0x21c20a80e100fa 0xd431d89210c6e)))))) (q (q (q (q (q (w 0x10c412c407d841a 0x111654a86a7036e 0x123c3c581cd00d5 0x77404581850862) (w 0x1a5403e844502b2 0x17744be867913de 0x2484043875b082a 0x38454a820d0c76)) (q (w 0x1a4a03ec0350c6e 0x21ac3c587d900b6 0x1a9c54a81b70862 0x2c4c1378362810f) (w 0xcd429b84f681c3 0x16ac15786a30ce6 0x1d044a187130b52 0x251c39384f507e2))) (q (q (w 0x6c45d681b78b7a 0x1e9c250816301c2 0x1ecc3d5879d0f26 0xcd631d87af0bd6) (w 0x1e3c00789850e61 0x1e743c987a7118e 0x1de42988044888b 0x16845b985d70872)) (q (w 0x1ebc20a87b109ea 0x111431d8163066a 0x1c9c3a0875113de 0x15542de894712fa) (w 0x1ed43d987ab0bd6 0x1e9c3c9879d0f32 0xd40088a95041a 0x1dc219ac07d0c6e)))) (q (q (q (w 0x2c4c137896d0e66 0x11e6384830088db 0x150223dc16308da 0x11ea24cc5bd09ea) (w 0x180a24fc289041a 0x2f12260c7d9026a 0x2a54250895101e2 0x1efc1b589aa898f)) (q (w 0x195426381350dc6 0x164c4c586790cda 0x7ec52582070a56 0x11b4128831f05c2) (w 0x248428984a11626 0x2a5431b849f0c76 0x83401a807d02be 0x954341436b866a))) (q (q (w 0x292a263c187030a 0x10c41b544f78706 0xc7c27b86230116 0x11b413182510982) (w 0x83424f84c71626 0xcd40af8637006a 0x58c0ca436b80fa 0x15d20cac4150c76)) (q (w 0x62c142831f03ce 0x6542638b130e76 0xcd40af836b082a 0x1f603e8035041a) (w 0x1f454a863b042d 0x174c08b41e78022 0x16f410bc53304aa 0x5743d987af01c2))))) (q (q (q (q (w 0x79c31b863b02c6 0x1c2c2b18a95041a 0x1f43d687b50f32 0x38601a80110f56) (w 0x1e3c22280d700f1 0x7f431d87ae80f3 0x3843d885c10976 0x1eb43d581d500f2)) (q (w 0x1f400887990f6a 0x2743c14079806a 0x23dc43188fd11ea 0x1e1c2998b84813b) (w 0x1aa070c78d0f0a 0x3840f3c3ef0e0a 0x19e439389ef0d2a 0x2742de894712fa))) (q (q (w 0x1a6417e831f0462 0x2c4c137863b0332 0x1c2c2b1820d0c6e 0xcfc3c2419982b2) (w 0x16c17441fd8eea 0x6fc07082a50276 0x16f44a387270462 0xb840f381fc85d3)) (q (w 0x27bc34a82e9063e 0x251c4be86790e4e 0xfcc34c82630b7a 0x66431d8637013a) (w 0x6660ac870b0ac6 0x1c9c17083a71709 0x14cc2de8947067e 0x13e4430883311c6)))) (q (q (q (w 0x9bc13887710cae 0x158c1068b1304c6 0xa240bf81e78e16 0x66431d81630c6e) (w 0x1f401a8a9502b2 0x3c3e8417f80f2 0x23f4411889911c2 0x27bc043400f90c6)) (q (w 0xd5c2de897d0782 0x1a9c31d8637013a 0x1f43858563152a 0x2760bf8087806a) (w 0x23f447a859f0fa1 0x1bf20ccc8f710c6 0x24641a781b70bfe 0x250c4a884cd1236))) (q (q (w 0x441df826b09ea 0x83458982630b02 0x1c344a387410e4e 0xd5c0cc85bd0ec6) (w 0x57c263863b0c6e 0x2a540bf8079013a 0xd403e870b0ac6 0x1f4c19f87be83fb)) (q (w 0x6642de81fd026a 0xd5c128831f05c2 0x98c31d863703ce 0x2740af84c71626) (w 0xd454a820d02fe 0x27603c807d0ac6 0x1c6423584a70211 0x23f447c88f51476))))))) (q (q (q (q (q (q (w 0x251c3a8872711ee 0x10c4045417f8462 0x426205810883cf 0x241c47f899b0d9d) (w 0x9c62998b0e83fb 0x1a544c98113160d 0x2414356886d0cf2 0x7f45c2894304e2)) (q (w 0x96c0bf81e70212 0x18ec18f83a30462 0x98c0c582fb0142 0x5641068b130e76) (w 0x1cd44a387410e4e 0x1c2c31b85dd0cda 0x168433d41098ac6 0x23dc47e88f911ea))) (q (q (w 0x6dc2c2890e8227 0x13d44a1891b09c6 0x1d0426687630e1a 0x1a94157417f928e) (w 0x7f45bd8b8d04f2 0x5fc48589070d1e 0xc9c2128427068e 0x1d4415080ab0116)) (q (w 0x19b439a897d0dbe 0x251c3a084cd0c76 0xe8c0f3811304ea 0x6fc18f863b05c2) (w 0x61c0d883870322 0x17744a387510212 0x2a5410681590c6e 0x1f438585630022)))) (q (q (q (w 0x42604e8079006a 0x29dc45e4087810e 0x1abc235847d0156 0x9ac32e89510d42) (w 0x1d0458982630982 0x1a82089c5dd128e 0xeec08981350952 0x1cd40fe84f516fa)) (q (w 0x251c33687270e82 0x177426081990462 0xa1431b863b063e 0x131c589873b04c6) (w 0x274084808702be 0x158c54a820d00f2 0xd601a807d0e16 0x1f8c31b863b0651))) (q (q (w 0xb243a24079806a 0xdcc1c186fb0fda 0xe1c1c985890322 0x774388825b0972) (w 0x25f43758a6d041a 0x1a043fb866d0e6a 0x1fec3fe85bb0a9e 0x1f8c3ff85eb0ff2)) (q (w 0x18ec0ac831f0462 0x1e4431b8627177e 0xd454a80790022 0x58c0c18ae680fb) (w 0x443c88bb100fa 0x1e431380350fd2 0x1ff42ad804c80fb 0x1edc23e82e70c6e))))) (q (q (q (q (w 0x2a5403c87fb00fa 0x1e601a87e30ffe 0x127c32582170fed 0x1fe41f7876f02c6) (w 0x16f44a387270c76 0x8340ac86370ffa 0x17ac0088791152a 0x1fd42aa87e30ffe)) (q (w 0x1fb203ec03500f2 0x98c18f875309ee 0x131c3258b1304a2 0xfbc410876f0fee) (w 0x1c9c3a88655153e 0x16f44a386790de6 0x18ec3fc86370ffa 0x1f43db847d05ce))) (q (q (w 0x443c88a95041a 0x15543f187ff0bd6 0x1f601a80790fea 0x18ec3fc81e716e5) (w 0x17ac31b87fd14da 0x2a5403e87fb0ffe 0xd43f180790fea 0x1b940fa835e806b)) (q (w 0x1a5439387510dfa 0x14cc55b8721149e 0x12e426187ad03aa 0x1e9c54a84db0eb2) (w 0xaec3d9879d0f26 0xadc158836303da 0x153c3cc87b50bd6 0xd415c863b0f5e)))) (q (q (q (w 0x3401840798022 0x64c11c81bd043a 0x1ae42d5865902fa 0xfbc1f885d70cee) (w 0x1d0434a8439087a 0x19e43b187130e4e 0x1eac2de84f5128e 0x18ec3d7854f00f2)) (q (w 0x1e4c3d382a9152a 0x7b415d87b30f3a 0x17ac15b82b106c6 0xd415c87990f6a) (w 0x994565400d8022 0x16840268607171a 0x19b439a89470ea2 0x16e2018c5eb0b76))) (q (q (w 0xc203cc17d1596 0x1e417186e50a66 0x1d442eb84f50a02 0x251c21c843d0e82) (w 0x18ec3d7854f159e 0x343d885bb0b42 0x1e4c3d382a9152a 0x7b415d87b30f3a)) (q (w 0x17ac15b82b106c6 0xd415c87990f6a 0x2eb44a8400d8022 0x36318800c8063) (w 0x101201ac23b0665 0x18dc3d940798b8e 0x2bf2043c01100fb 0xae4172409d8a66)))))) (q (q (q (q (q (w 0x5ca089c0870213 0x229c15c8b4b14ba 0x17f43c5417f8c6e 0x2c4c15281b90322) (w 0x1b241188709016e 0xae41788159063e 0x23c4106863b1242 0x75c1bc41998c6e)) (q (w 0x27dc56c851d0d96 0x240c21684bb0a66 0xd741de8b710116 0xfb44a88653119a) (w 0x1a5454c8199128a 0x24342f286790cda 0x23ec0bf84150bba 0x242448888a511de))) (q (q (w 0x44c31d86371242 0x3454a820d010e 0x44e11e86d2810f 0x18dc47887d90f16) (w 0x4ec03e82b90212 0x441068087026a 0x29743ca407d801a 0x27140e683f8810f)) (q (w 0x2a5402d829100d6 0x940c1406b8a9e 0x6e40258363053e 0x1ac3b586d302c6) (w 0x39a035c7a90f3e 0x10c1f380e787d6 0x16242c5800b00ba 0x98c4ca866f1452)))) (q (q (q (w 0x68c025829f0156 0x1e4c162806b030a 0x3e43ce87a90f3e 0x25f44f789470de6) (w 0x19b439a86790d2a 0x3404387b10bca 0x18ec3d7854f152a 0x1ec42d085bb0022)) (q (w 0x10e008800d010e 0x14e2035c5bf0079 0x8043d6803d1752 0x171c0068a950942) (w 0x3e600887b500fa 0x3e43d885e50061 0x10c3c7847d00d6 0x128431d87af0a9e))) (q (q (w 0x1ed403e85c7152a 0x44c3b540318022 0x17944a3872707de 0x2a5410680870f62) (w 0x16f42aa87a9001a 0x4431d87af0f56 0x138c1c084ac8087 0x204401e84b91752)) (q (w 0x2d2c5b48191030e 0x14a2035c4a104e6 0x1e8c29887ad0706 0x16841c48afd013a) (w 0x1ac3d884150bca 0x13d4021878f08fa 0x15542de863b0f5e 0x2a5410680310f56))))) (q (q (q (q (w 0x1e9c03e85c7001a 0x443da879d0f26 0x16842dd808c8063 0xf42df80f880d7) (w 0x1e3a01ec07d152a 0x11bc23e87a301da 0x1ed4139803d05b6 0xac415b836305de)) (q (w 0xf600680110062 0x1aa043c88f05b5 0x128401e87b10bca 0x1ed403e85c7152a) (w 0x1ebc2a780310552 0x258a01ec0110c76 0x7c43d885e50b42 0x1eac2de84f500d7))) (q (q (w 0x18ec3d7854f007a 0xac415b836305de 0x3454a80310552 0x443da807d0b8e) (w 0x275400f80188063 0xd8c3ca804f035a 0x80418483f31162 0x4ec3b5812f04e6)) (q (w 0x1b5414f4019918e 0xc7c0b181b90096 0xaa4046403d85e2 0x17942d085bb007a) (w 0x171c25080190f62 0x1dac3da87a90f3e 0x66463812f0276 0xac415b806b06c5)))) (q (q (q (w 0x16f427a80430552 0x1ebc2a780190f56 0xc446382f10c76 0x4454a820d0f6a) (w 0x6603e85c7001a 0xc02018c5671695 0x63c18040439432 0x68c0e484ec809f)) (q (w 0x87402d800880d7 0x19e434a804f02c6 0xc24178831f0462 0x6445228323041a) (w 0x10c264806b06d2 0xbc40ac831f00f2 0x1e615c85c7041a 0xae45d880310809))) (q (q (w 0x2ec4021409d8b8e 0x3400c863b0572 0x42623e87ce81f3 0x1b0c378847d1475) (w 0x44e4da86bf0d7a 0x3e419189470ea2 0x171c0188079013a 0x6431d82b91762)) (q (w 0x20f454a800d00fa 0x6415c8bb10c76 0x1dc40848a3a8063 0x296c419865709f2) (w 0x3e60708782813b 0x42606a811900b6 0x5fe52d85e51065 0x25d20ccc7cf0c81))))))))) (q (q (q (q (q (q (q (q (w 0x25444a986b5078a 0x68e2ee89470e82 0x22dc3e3830d1179 0x12840d184310ef6) (w 0x41a0dbc5c70bba 0xae42e381bd94ba 0x15d40f1825a83bb 0xbc40ac831e83eb)) (q (w 0xae40fa81b7042f 0x11e420a863b1242 0x99615c863b1432 0x6340fc810907f1) (w 0xae410b823104b6 0x1c9c0db820d1242 0x24844be89ef128e 0x9942e385dd0c76))) (q (q (w 0x1f400c803103ba 0x4261068a95001a 0xae410b82e90d75 0x774132863b1242) (w 0x2a54006807d0062 0x640848709041a 0x77431d8921036e 0x3403e80190062)) (q (w 0x262084c20d152a 0x17e447185890862 0x9440dc8a5b12ce 0x98c2e385dd0c76) (w 0xb4c247409984da 0xae404c831f05de 0x6360af84150c76 0x259c27c86cf11c5)))) (q (q (q (w 0x1b4c0b181b914b6 0x96e13682630bba 0x27404c82ef063d 0x2c4c136818d04b6) (w 0x57c15c863b0b8e 0x85c02181128133 0x42404c870904aa 0x19b43a087510e6a)) (q (w 0x18ec49082b9128e 0x3400c81dd0bba 0x171c018820d152a 0xe6c568409980fa) (w 0x2c4c136817f03c6 0x13a420a863b0572 0xc40ee80990646 0x834006807d0032))) (q (q (w 0x4263848042813b 0x2720c6c2ef1441 0x77404c83230212 0xae403e800d0c76) (w 0xae40de40998032 0x18ec5d88078813b 0x4240fa40798572 0x1e420a878301c2)) (q (w 0x1e1c2a789470e4e 0x16ec2f2863b0462 0x1a9c3c68789042e 0x27409d82b9152a) (w 0x1f42e380190132 0x1ce2070c20d001a 0x251c27a86d30e4e 0x195c47187cf0952))))) (q (q (q (q (w 0x9b44c486c502fe 0x4bc0c68a951626 0x24842e385dd001a 0x2b920bfc20d0c76) (w 0x1b8c25e87d505c2 0x85c18f83230fa6 0x24840bf82550212 0x38401885dd0c76)) (q (w 0x2640978135013a 0x1f42e380190572 0x3454a84a1041a 0x1e2c07e89088033) (w 0x6631880188063 0xfbc3fa8bb106f5 0x153c2dd89470e4e 0x18ec31b87f90ffa))) (q (q (w 0x1ffc2f28a950ede 0x1e4415c83510ff6 0x1f600c800d0022 0x2b9c5898bb10305) (w 0x15418f82550372 0x1fa43f9815f031a 0x18c403e40558572 0x3400c879100aa)) (q (w 0xc02006c20d0022 0x171445a40118172 0xcb4180401991ea 0xec4195830080ab) (w 0x2661dd807d80aa 0x27635780b900f9 0x22da070c533168d 0x1f5207ec7af0866)))) (q (q (q (w 0x5ba084c76d078a 0x171445b416f84f6 0x17143e3417f91ee 0x27d43bd41dd8fa2) (w 0x254400c817f0b8a 0x256c084847d05ce 0x77429987de83eb 0x7d44a9801902fe)) (q (w 0x242c2e288ae8033 0x5fe3c688bd11fa 0x1dd4432835910cd 0x834490817f0032) (w 0x24cc2508bad0ac6 0x21ac11d80e08033 0x1e643ba886510ce 0x1daa0eec86d01c3))) (q (q (w 0x17220fac44107de 0x217c402886b1186 0x242a12dc05310aa 0x422132c78d006a) (w 0xf22135c95308fa 0xc02142c1470c76 0x20a148c12b042a 0x1e2c48489030ca2)) (q (w 0x12c44f185bf0df2 0x44148408392a6 0xa2400681470023 0x17344bc42918c6e) (w 0x8ec17387df0dfe 0x1f6448484ad078a 0x27e42df89690f16 0x25442a28546855f)))))) (q (q (q (q (q (w 0xabc4f142c98942 0xabe261820d0592 0x83415785450c45 0x98c18742af8986) (w 0x16cc10488c90dfe 0x1f543c3854508fa 0x8342a7890b10ce 0xb245d682ae8593)) (q (w 0x18ec25084c30116 0xabe14889330c6e 0x1862135c26b12a1 0x21ac43183c508fa) (w 0x17ac3ba87bf10ce 0x148c13242c984d6 0x99610689211216 0xb26132898b0591))) (q (q (w 0x248414889330c6e 0x2eb4106863b055e 0x1f2157c6370942 0x22c04183bb0c36) (w 0x158c4998637001a 0xa44106863b148a 0x18dc2508bad055e 0x18ec14882af0032)) (q (w 0xa418040198c6e 0x218c261893709da 0x50401a84f309ea 0x219c43588c301c2) (w 0x18943cc886d0eea 0x18ec144801900a6 0x5e414240198c6e 0x22c04c808280fb)))) (q (q (q (w 0x18ec522875b0c6e 0x107c3c64099841a 0x5ec0a080988523 0x83403e8009175a) (w 0x136c31b863b0942 0x26600c800d16a6 0xa46135829112a5 0x1f544cd833d0f0d)) (q (w 0xa442a7890b10ce 0x18ec202875b04b2 0x18dc2508bad0c6e 0x26604c89330032) (w 0x3425883bb0139 0xfbc3d7409d841a 0x1e0a0bdc14102f6 0x2eb404e817b0d62))) (q (q (w 0x3425082850746 0x18a438e8651082a 0x18dc2ee89470de6 0x83431d80991242) (w 0x24b204ec0190eb6 0x68c12c892b03ea 0x18a4328809d1266 0x83404c89210bba)) (q (w 0x1d6c31b863b0942 0x2d4c03e40998032 0xd43df84f510c6 0x230c070814104b6) (w 0x1dd4434886710d6 0x14c312879910da 0x18ec31b80190132 0x4200cc00d041a))))) (q (q (q (q (w 0x460a886370512 0xd6261882d06d1 0x26618081ad1015 0x6204ec0b915b9) (w 0x13aa070c00d0022 0x2dcc2ea86bb09e6 0x24c431b86c90b42 0xcac2e184330ec6)) (q (w 0x5e435e83010116 0x201c029863b0d7e 0x2dca0bdc151013a 0x153c0bd41a38b42) (w 0x18ec35f89b50f2a 0x3400c8151013a 0xea00cc0e10eb6 0x1122070c0d10386))) (q (q (w 0xcdc19d80e10c6e 0x2d409582150602 0xec4f440e1829a 0x9d414383370c4e) (w 0xa8410a83011612 0xee0a680b50256 0x2d4095806901c1 0x342508019029a)) (q (w 0x5e414b85b68033 0x153c31d86be80d3 0x3ac2df88190ec2 0x14c03481271366) (w 0x201c4da84410282 0xae43ca86c90012 0x340a380190576 0x5ee261875880d3)))) (q (q (q (w 0x1a20e1c7250f31 0x1a600681470d9a 0x7761068a4503b9 0xb220fac31b0031) (w 0x248449984a1175a 0x18ec0e18053041a 0x25a417389e68387 0xa4408489e30b7e)) (q (w 0x158c0ee80530106 0x22c3ac817b08a6 0xaec250820d175a 0xae40348933056e) (w 0x1a40e1863b0032 0x6415d82b90552 0xa240c080dc80d3 0x20e25f82b70576))) (q (q (w 0x340348151013a 0x14c56740698032 0x1af43648807136a 0x18ec366883d0213) (w 0x3425081f5175a 0x6415d82b90552 0x1b6c40c401980d2 0x1a605586bd1556)) (q (w 0xd8c35b8967032d 0x70e1cc845e832f 0x2e820eec20d122d 0x14c16641f5816a) (w 0x96e02982ce84b3 0xb2a142c05305a1 0x14c33a428780a6 0xb260298752855f))))))) (q (q (q (q (q (q (w 0x193a165c0531325 0x127407142cd91c6 0xb3e2e1859481c7 0x862168c5bf1579) (w 0x94c10542198672 0x94e2f587228417 0x295a0b6c16d03b5 0xc2c59141db84e6)) (q (w 0xb962fa833e85a7 0x128a0cfc4cf033d 0x14c58342e9892a 0x2c62e180b085fb) (w 0x1cf2186c4970b65 0x61c374430f8b86 0x7f62de81fc8653 0x1f22195c5510821))) (q (q (w 0x16fc179432d9182 0xcce2a9866285e7 0x2e1219ac54d12ad 0xbd410543378a9a) (w 0x76e31881da8417 0x2c2169c49d05a5 0x14fc0fe40b18936 0xcae2f6832a83fb)) (q (w 0x28ba199c49d0665 0x2436489b50bca 0x1dc219cc6bd0d86 0x290429582d909ae) (w 0x47c18a82da867b 0xcfe18d82730542 0x259c0cc85331505 0xc8c27c86571066)))) (q (q (q (w 0x26d42e486c88333 0x240b486130d66 0xa4435e86bf0d86 0x299c0218a450646) (w 0x2eb40a88147025e 0xcfc31b8405029a 0x128400680190c76 0x2e40ba4043841a)) (q (w 0xd46037812c869f 0x182430582711335 0x23da138c32313ce 0x1ad21abc90903fa) (w 0xd64480435f878a 0xf9c4878789120e 0xa44256832d129e 0x18dc0458bad080a))) (q (q (w 0x5340a8812f148a 0x18ec19f84e901aa 0x10c0778547041a 0x128400681470032) (w 0x26ec4e3832c86b3 0x2484379826b0a5e 0x2642568265082a 0x28645d6840505ae)) (q (w 0x151c1ac86370542 0x35408f80ef09d2 0x5440a3812f0086 0x6431d833f029a) (w 0xc6c10684a1001a 0x2d45d680688087 0x4a4093801f023f 0x24321acc4a10a8e))))) (q (q (q (q (w 0xf9c3c4890707de 0xa44196808b1446 0x19442a38323080a 0x12845d681890df2) (w 0x229a1b5c20d148a 0x26400383798226 0xcb44f6894f06d6 0x2eb414881890dea)) (q (w 0x83431d8a45001a 0x12842a384050646 0xa9410a8af4865b 0x99413882e1063e) (w 0x34095863b041a 0x26410a837884cb 0x62437a89ed04ca 0x151c106863b148a))) (q (q (w 0x626006812b0942 0x5c36484311365 0x4ac0c4842b01a2 0xd6406a832d016a) (w 0xb720c4c043001a 0x3a4178831f167a 0x49c00f830084cb 0x9c60778aa10252)) (q (w 0x2d409582151135 0x9c40c4832d9266 0x64006820d04ca 0x49a0c4c6370086) (w 0x47e04e84a1023e 0x14cc2d0806115f9 0x1afc4d989b50d7a 0x35450086c90de2)))) (q (q (q (w 0x101404e8323023e 0x7d409e86c286d7 0x27021bcc09d024e 0x26cc35e811307ce) (w 0xde406a8a010d92 0x994138854706d6 0x2741918a450942 0x3410681890c6e)) (q (w 0x44e021863b0032 0x1af42a7806104d5 0x1b2435f89b3136a 0x62606a84051402) (w 0x62405c82150255 0x12842a384e9175a 0x3431d804306b2 0x10c40c4426b8032))) (q (q (w 0x8540c4c6c91366 0xd6413580b50256 0x6400684a10a8e 0x9ae27480430c76) (w 0x3a41788a191421 0xd3c4ca82de84e3 0x2a840948127003e 0x18dc135437b81de)) (q (w 0xdec31d8271065a 0x3400c80430226 0x10c4030895084d7 0x1afc4d986bd0a9e) (w 0x47c06a8a010d92 0x1aea08fc405013a 0x1b9c02589311286 0xf9c09e845703ea)))))) (q (q (q (q (q (w 0x1b0c25f84310b42 0x1afc4d989b50d7a 0xde406a8a010d92 0x12842a384e9023e) (w 0x9ac0c68637013a 0x34089827106f6 0x12e021863b0032 0x6402586370379)) (q (w 0xd6436681888097 0x128419181138a8e 0xa5c16d41899266 0x9ae07482f1024e) (w 0xae415d863b0312 0x64021837b0096 0x4f43ca4189801a 0x12842a3836b0d86))) (q (q (w 0x9ac196c09d06f6 0x341068a450312 0xaec021863b0032 0x44a0c4c04b0572) (w 0xae431d826b1266 0x13a402582bb0942 0x64006804306f6 0x24e450c81808227)) (q (w 0x18ec2508547023e 0xae415d82b1056e 0xdec27481890096 0x10c089809d0032) (w 0x64006826b001a 0x5d2021c04b0086 0xa24177897b134e 0xaec021827309a2)))) (q (q (q (w 0x18c400c800d0096 0x6629988d6801b 0x10e006815514dd 0x11fc2ea874d0c0d) (w 0x134155893113da 0xb9c56787630cda 0x12e2d085e500a6 0xeec46b8ac3117d)) (q (w 0x15b41a284bb07ce 0x194427284e30b16 0x1d043a4892514b2 0x237449488d50baa) (w 0xa9413181910132 0x224c021831b0542 0x179410681511226 0x237c2a788db0b42))) (q (q (w 0x5344f888ad1752 0x23640aa800d11ba 0xf0a021c155001a 0x15b42d585a9055a) (w 0x44e2ea85db0ad2 0x14c1738533022d 0x207208fc54f0bd6 0x130c49b84ed0052)) (q (w 0x13cc494811f11ae 0x1d8c32889310226 0x21740298a310bd6 0x153c4898043067e) (w 0x51c3e5820d11b2 0x237444881510efe 0x2ea44f8881b0f4a 0x55446f88ad029a))))) (q (q (q (q (w 0x1cd455d4043801a 0x161a08fc5e5141e 0x24c405f85d509ba 0x1d443ab86d714b2) (w 0x18ec021414d87ce 0x16c21f40438c62 0x153c106877f1226 0x4bc15c815f02ab)) (q (w 0x1741f58af88313 0x46c212842700be 0x2dcc2ea80ad09fe 0x23744488ba90f4a) (w 0x25c44a387411036 0x153c3b189db0cf2 0x1a444b8818900bf 0x4bc2a786290cf2))) (q (q (w 0x3446e85a10bca 0xcfe31d88d88313 0x1fbc46f88db0312 0x10c54a8405115a) (w 0xcfa0c4c63d001a 0x136416d433f8a9e 0x21741ef82730662 0x28e406b842514ee)) (q (w 0x25f451486df01aa 0x13444ec43598f96 0x278446b885d06b6 0xd6e46f85e70bd6) (w 0xd6402d815d0efd 0x1e94056835b0cde 0x22b454a812f175a 0xcfc02187ef13e2)))) (q (q (q (w 0x21721acc00d0312 0xa8408c827301ae 0x19bc4be80ab13de 0x2364489897e86b7) (w 0xa7c31d80ab0322 0x16c1ad89e10542 0x57c4d4877f0f96 0x237c19f83590572)) (q (w 0x3410689f10fde 0x6240218a95025e 0x552021c6310c7a 0x18a44be869113de) (w 0x6262a78a950fde 0x1fea1acc0ad15c5 0x10a1adc7eb0b86 0x2a0440e40438c6e))) (q (q (w 0x1d0436b874f0156 0x85440e436b9286 0x2eb405a82b90256 0x236446e837b06d6) (w 0x2eb415c80e086d7 0xdac42e805316e6 0x236c46f85a10bca 0xc3a1b5c8d911ba)) (q (w 0x47c3a887290ebe 0x237c2d085471476 0x22fc1f3820d1226 0xde4135826486f3) (w 0x3446c820d11ae 0x1d0406a8abe84cb 0xaa418882d11422 0x151a168c8930132)))))))) (q (q (q (w 0x1e9413282d104e2 0x16842f28043175a 0x22fc1f388dd11be 0x262132c00d115a) (w 0x10141bd82650572 0xdac46a88db1126 0x235a04cc00d0086 0x1f2c313807d0d02)) (q (w 0x1e94046804b0552 0x206c4488405175a 0x236c46f85a10bca 0x2364489854f11ba) (w 0x10c1b588d516a6 0x26442e8053041a 0xae401d407d801a 0xee106809900fa))) (q (w 0xea03ec09d1039 0x10c006807d0c76 0x1f61dd830e8077 0x205402984371299) (w 0x21841b189670d6e 0x4cc75b080a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,95663820357678),(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(6,106109382410287),(7,5111736728759098677412906586603551),(8,9298253493974286459025),(10,156547503123621811077211596800598703620128),(12,8634085101539662078048),(13,10603716638),(24,7464540824944162644292352944644144),(26,74962367014719950362788008),(27,65288783422201560281809041),(29,623996742129880809663487524911),(30,4685801177741473538133432034631825),(31,7711639835105849180297),(32,126451421405270),(33,106113677377583),(34,8707921672960638042284),(35,1058470171944370350),(37,11419330897364577282473374021222489988508181307417),(38,309521584070634995852744572988),(39,828761299026772102),(40,12416393279),(41,516155),(42,13624606854),(47,1520403207124370014818604611464584786214632836023791648799),(48,2454456317570733495200563322945562),(49,8670811983992216232071),(52,40213568831497875606098276344763449376),(53,127008761061545),(54,891808944158212231),(59,1835103),(60,2810223326731411330646114327863708985097314335),(62,124825834040728614888726609),(65,1135040709713666182),(66,101166882349191),(67,56826413405898192911548474),(68,127005942497455),(69,86),(70,41210611505454258679090387184939155512),(72,12618090910408166268950),(74,2454463750953809599534918059819040),(76,343045836832978995749468345675564945489976),(77,529526884736539489460436963280445837000710),(78,87971601719431),(82,7969952806079227412616),(83,41875590779867242140325605497897672736),(88,302092129818918422061672448022),(95,12618090910408166268998),(98,102816753819818),(99,1094503917571063974),(102,111225640025578959729721392),(105,7969808679346547925128),(110,76171292780268291177676968),(112,8265010640915702947984),(113,12765628834200420605963),(115,156544844363359427010355186348799643697158),(123,500916415749506919409726149589796422803490),(124,61149599567608199878102806019090808848),(125,8458366497383650343857979038072858),(126,1080947480969617497),(127,2393596709359459417098418856919069),(130,73450951463264431780536494),(131,1135043461848170630),(132,5111781311526581374474371828744248),(133,76472675437228434505547921),(136,12886270095),(137,281390219137466684538505262320293941646896495828606993),(139,2709710703078051713360973004263434945238097967),(143,69288544873678108697265579342330290258),(146,132504641192071),(166,63306958052845421049738786585470238807),(170,3367801845227997849879698919177275562678026271),(176,108205022599515166275854434),(177,869295894763380881),(180,1097763),(181,2089335797133173826439968242941962),(182,247606446115881703097323814922),(183,34458075482579291158675474),(184,1058466323519635657),(185,13020487814),(186,13020520582),(187,1085496717913841799),(188,1859718),(189,623996742166846378499521323176),(190,14905419600110310195234),(191,2810220604305328469603688567495480862201856032),(192,13020536966),(193,13020602502),(196,304923576210041197313129991131213458694176),(198,7121285486748886106257),(199,107214464712872),(202,41875590792250272520750071163101880465),(203,2810231495335642218913772632822467086489419808),(204,517271073432330506543137326257404762095713),(206,120406858768467),(207,277331515939561726010775109666),(209,2535603294400293739223356579446846),(210,136902151028886),(213,9150666051479267721391),(215,1035923583082487942),(219,23021349504840033880500364971054937015065025953824),(220,8412584595155989176465),(222,1135043461848195256),(225,128657693171867),(226,128104850071694),(229,127008761127081),(236,15571148935),(237,1094503915020837049),(238,1080969473349263407),(243,8120967257),(244,128654538801323),(245,1053944579131490446),(247,7121226927307466588188),(248,623996742166801316661771575469),(250,10671546392),(254,7505115548279785466268318564147250),(255,9298253514865611571353),(256,9298276039463637147835),(258,136351790973048),(260,133605831164082),(261,8892389092256384262289),(264,103367622207080622914215958),(266,12349202567),(267,7121285486749087408281),(268,126458938482893),(275,166077403401661042861561029736383169945622),(277,842269349196734606),(286,569521333964278447065710051473),(288,96218610016398),(291,1026919682631098536),(294,68915893012529460567990440),(297,14020088505352482938909),(299,8892357563211104788625),(300,11585104750433446281242),(301,11585104750433446215706),(302,13020553383),(303,2454458798286921186300601679102022),(308,3936251688831021646868733900778557884997058589),(309,7121285487297769496733),(314,133053390684339),(320,106664977359007),(321,16174809212),(322,11585104749883086422042),(323,11585104750433446281258),(324,138555110088899),(328,2810220592009969503640247660174129825837465632),(343,224854356115486),(351,136904432885932),(353,1058472370967806152),(355,12349464735),(356,11585118278274758623261),(357,11142315338119512449038),(358,8486371567602402451558),(359,34760011924706101771681818),(361,86441553675605619815735313),(370,35667259705234688779370543),(372,309514329630174494103362068497),(373,106389641527147771350720529),(377,4192710258614144095408718211193115768867061794),(382,302093036956018485656063131674),(383,864795040625934364),(384,13020627078),(387,873794545648853134),(388,1053948428227616942),(390,871584749912597875665628561425),(395,16616688732437931716369072554770653190),(401,138554707361915),(402,134705946779861),(403,12618104422856248549398),(404,76171477315285562806436009),(405,599197739579505127857425203242),(406,188591443229077926091705973515584826854259936407068766),(408,134156727763131),(409,4929100956766225840335986417328159),(410,13208413754460270772294),(411,13577348635934797389872),(412,41875712504016688045089913817180864572),(414,581900129894226947748673175720),(415,1008912426852941871),(420,164713282643592123120496281013406914592793),(422,124826055482729440528318534),(423,106664104812695),(424,87421510402183),(427,7505115550093248009750285254524978),(428,708130115437997659825648148505),(429,133051511136286),(431,511826555561595491127575596423879850655825),(432,2292184664665857762898551278665745),(433,810742502202212376),(434,8412701696993644462222),(436,9150666051479267508390),(439,1117024664621293736),(440,1117024664621359281),(445,120409073909919),(450,128657491853515),(451,1089973376754548902),(457,129206173704365),(458,52174673570810147831698249649223974952),(462,114360954577031),(463,8412701700842472407194),(466,623995230898868868974619549850),(467,869298094524858417),(470,1843295),(471,12886204567),(473,114362498211975),(479,5111761487559884430054400842792991),(483,277328795487568756363026300994),(486,1085492868750647490),(488,1026944424327389378),(491,132506252296327),(496,916112505662629223798567223346),(498,108207236208804011422048294),(500,129206374768782),(505,76171477315285563209040041),(507,837765749569536142),(510,1035937327380496551),(511,1139544312159625389),(512,9298240006267967250602),(513,1094477524929470599),(514,16644980855),(515,133605831155925),(516,16242155731),(519,129207314882773),(522,16242229475),(523,19608344243072691544901774122540064793),(525,981883686357368922),(529,343044839871496545463268312948658032345110),(547,9187505488733100589209),(550,14020088509750865256508),(551,36225357499009694357320314980867227680),(552,127003861852295),(566,601709891970937217668821123240),(573,330793511384962956302827406769880210546833),(576,2028478672963555933725056765018140),(577,2535593387554769270362435278340127),(578,8412728729038447321282),(579,995401079087431770),(581,2474746158743703583135799550918682),(583,9298240006267967209642),(584,8412710713539151020189),(585,9298167939876896923804),(588,20273181387089707052892361249954070575),(594,9150675058121249792105),(601,2454451367624149555046293497446417),(608,623996740063539188497021026335),(610,131957100691567),(612,16242262243),(616,9298253493974353723564),(618,1117024664621220008),(623,5111707020010142641187450413105184),(627,34760565381074805980643366),(628,138554707230843),(636,1053941280395296874),(637,1094503917638443174),(638,8043627195683594027164),(641,58337090979484575342501934),(642,2535600817311215543840439949131810),(644,136900338983062),(647,1080992019110232232),(651,15705333927),(652,127558852329543),(655,96218677297287),(657,9298276032309361516649),(670,132506923581645),(675,1135030266030686301),(676,15100354663),(684,127005405601927),(686,73450914551736046187692184),(687,1089995916877168809),(690,7195099487391207227560),(691,1135043461848031366),(695,127007552839815),(696,106664977285254),(698,1135036313881682090),(705,5111761502370591126221170637340829),(712,139104664576106),(717,9298276039463032807609),(721,13872496542212319518776),(726,343045836832964138050997446689752428822584),(728,1135043461982863572),(730,1013397337601654926),(740,1393961290683698279873004532226591023360614417),(741,864774697849135191),(743,113945759999688124666757162),(744,864792844824805529),(750,136355684073591),(751,1135040711928275129),(765,9298239996914467348573),(768,9298140877039728304144),(775,131956831281259),(777,1097795),(781,127007552954503),(785,138553096355963),(787,1089998115900424361),(788,15643388478538807754814),(801,126457394348166),(802,16242229367),(803,14315123789751604543522),(804,15089733908562725388294),(806,123708346998926),(808,3481969),(809,2474746158743814272607990684565536),(810,3547451),(811,1080962878159519856),(813,114852565094406981989916701),(815,3547417),(818,13960298631),(820,864776896871931935),(822,15348240573359454928958),(823,2474746158743703447995371713904654),(824,864776896872423515),(828,15938536383718160580670),(831,133603012288678),(832,1520415186962460290565113154644032287616241836832219070511),(834,113643491664796120766554137),(835,2474746160557867156877481502982206),(836,1026919682966642856),(837,8080624275417260540046),(838,343045836833112708387202454376576746963006),(840,3481903),(842,3547439),(843,13023964328121953026096),(845,869296444586426414),(846,1801471740275482642),(848,7626810005901326202649757012918300),(851,711654512695975969),(852,3416379),(857,1097829),(859,1116991675178483832),(860,14942313105852063088706),(861,15436136550),(862,16241442930),(863,16107225200),(864,15052993570294320398402),(865,10470080540),(866,2810231495336859307096779684257177034335911998),(867,133055672705229),(868,16644096120),(870,10738720903),(875,3383639),(879,3514711),(882,14020088512500382261301),(885,3514715),(887,127558852821167),(894,13577348635934796931113),(896,15705358563),(900,11342651527),(903,302093036956018486206422990874),(904,1080963428250927248),(905,2474753588802381284501911199268920),(906,20273181399470014398405832097732739128),(908,13577366650333239574576),(910,3481963),(918,102266259095598),(919,16711680096),(922,3416435),(923,3449203),(927,1040427182105174062),(930,12765709902292852490266),(931,15503999111),(934,2535600816102142132265419658395682),(935,103372086810108639601950742),(938,309520677191744295698673778750),(941,138554706968699),(942,2170465435547780508135207559380998),(944,309520677191744295699076333600),(945,15495814525949131341886),(946,127006613635225),(947,20771662180298054328394591107333488669),(948,97866602373255),(952,1026919683100868776),(956,2329668603827992449123508991316224334333540157312899424290),(970,10201645080),(989,1053945129088696474),(994,8264843959342521901073),(1005,13624483974),(1007,309517654397566396361548759069),(1025,1135040155125456982),(1031,133605831188693),(1032,9298276039463032750258),(1034,98967590600790),(1038,15033483360),(1039,9003105598140983894171),(1045,896304297448423559),(1049,1135006073687965820),(1050,1008905284121591904),(1051,8966153550553823977646),(1072,837768498281513018),(1093,15827720796441258975263),(1099,864774697848676383),(1102,8375691105908857102508),(1161,8264925050529462878257),(1162,1116998273120706712),(1166,13557637262),(1168,131956831797359),(1169,747749031476021552104815714321),(1170,3383655),(1171,3383583),(1172,9150621011627119288416),(1175,71032915212461105579409543),(1176,3449209),(1177,702645114417979425),(1178,986391685037899933),(1179,1094503917638443206),(1182,299616551934913580619765579808),(1183,810743601982406702),(1184,2454463750953551331603788172034080),(1185,13872496542763753201752),(1186,9298275991627162722397),(1187,15237560108917197619262),(1188,240187873930756292923244126234),(1189,240186966941153587736965496854),(1191,302086689431369227345535959066),(1192,2474746158743814272607991221436448),(1193,2474746158743814272605791661309984),(1194,76171292834334579537576138),(1196,2892091),(1197,8855473062466563088465),(1198,1135043461781430389),(1199,3481959),(1200,106389641527148872540037137),(1202,129207382008018),(1203,76171477310752275358351477),(1205,97318121816214),(1206,124806650757288),(1207,1026937277300359313),(1208,3547423),(1209,1058448728514674830),(1211,101166815060103),(1212,8782738957191926365701145071312938),(1213,133603280773290),(1214,15790962431128484167742),(1216,13557153863),(1219,1008911880251637793),(1220,1026923531391565992),(1221,16644882551),(1222,10551947470165694996494),(1223,136351119761454),(1224,127006882021545),(1226,13020586118),(1227,123708346867854),(1228,1013397337400287374),(1229,9298249016208954138736),(1230,1134990677303369817),(1231,1053962173196845198),(1232,517287686287244295162772619581169108484176),(1233,2454463750047336645297924152426544),(1234,309521583996834513706558095408),(1235,106114818760839),(1236,88521223381088),(1238,837756402310529047),(1239,20106926480521241346459497879342301232),(1240,96218006151322),(1242,16912531580),(1244,3514721),(1245,3383643),(1246,1008885483583037465),(1249,1572998),(1252,40213568747308885105588079396580212792),(1253,9298276038908713017374),(1254,106390084249006641569333277),(1255,1035925782508257414),(1256,1035926881885814886),(1257,2028448957264014187361744988487686),(1258,133603213492374),(1261,3449175),(1262,711652310518079505),(1264,1008904731211292768),(1266,113643491687329515422146616),(1269,2892119),(1270,3416445),(1271,3514655),(1272,136354475204704),(1273,9298028306845622304814),(1281,1058448728581857446),(1282,96217939001494),(1283,16241918071),(1284,132504708784326),(1285,1094504467595583658),(1286,12986944727638753280032),(1287,3416411),(1290,126457260597382),(1291,131956831969391),(1292,1135039063264878779),(1295,127558852591791),(1298,1135005522992259102),(1300,2474746158743703447995371713937430),(1301,105564794503231),(1302,15503745190),(1304,15643401989337689866299),(1305,20273181399470921277283024751456616530),(1309,114852565094406983399596124),(1313,93547158677756774881031413287717325903724250684194845),(1314,131957100232815),(1315,1117015864567865390),(1316,109413756354695),(1317,129206173802669),(1318,1080987070167130256),(1319,3383659),(1320,309521584070648513799190675530),(1321,990912328102273181),(1322,127007552815239),(1324,3383667),(1325,1089970077414260850),(1326,133603213639815),(1327,13288718417),(1328,102816753819802),(1329,8412584591307564245127),(1330,133603213525146),(1334,9298275992726473170974),(1336,20771641892938202267211529747220021296),(1337,309521584070562936609103634461),(1338,12765709898993713274909),(1340,96218677100679),(1342,990912328639144095),(1343,68915929924028158407221423),(1344,87971601760391),(1346,129207783759915),(1347,129207314727054),(1348,8412526042313250930856),(1349,1053944579131293831),(1350,111225344864159682556985361),(1351,76472970792326687528386754),(1352,129666223386726824151810070),(1354,10603716655),(1355,96218677321870),(1356,3416427),(1357,1094495670428672202),(1363,127005942472854),(1364,105560834531411),(1366,13356236967),(1367,12886204559),(1368,106389641527148872540094481),(1369,114362766712991),(1370,106664440488106),(1371,109412398870107956040917039),(1372,105563787837590),(1376,1094498968963555482),(1377,129207314809030),(1379,86441406115155582617075737),(1380,133605831098555),(1384,9298240006267967594700),(1385,873801143859667117),(1386,127007620407462),(1387,106664373108870),(1388,13356005721448725102666),(1391,8670960626971994079278),(1392,6936818046561747853482),(1396,134156727894203),(1397,986376289995956366),(1398,86441406115155032525709329),(1400,12618090908207934595091),(1406,2535603293493636254492482014511166),(1407,106114818842790),(1409,105565197271208),(1413,127008760782983),(1414,282281160255261575416230772770),(1417,1035929081311772840),(1419,124825834121802204677070910),(1420,12886335631),(1422,129359527328805596001165374),(1427,35666890738839013051064345),(1430,1094504467595583690),(1432,9298248963432396005392),(1433,105565532659832),(1435,15503720615),(1439,87421443252359),(1441,1058452027854921882),(1444,7505368051775523558423482646446162),(1445,133603213639846),(1448,133053390569622),(1450,127007150571662),(1453,2332717292293872877564855278870554),(1455,96768768532615),(1457,2974049),(1458,133603280773274),(1464,9298249016216605442267),(1465,302093943871829718097587798078),(1470,13577312602188096602159),(1471,69521204522110359302250644),(1475,8670996655768073355406),(1476,1040438178899951791),(1477,990912328639144093),(1478,122408351372412926619615298),(1484,136904835383446),(1486,129207314808974),(1489,96217938976910),(1491,123155503849561),(1494,136354475475033),(1496,127005942292615),(1499,8634085116382599127127),(1500,86871619870750),(1504,128657491828878),(1507,601707776203327569262653489306),(1508,136126905203972540194209550650157849239558),(1509,14161338519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7201dc63d0075 0x1e942a780ad1522 0x1fbc46c88bf175a 0x2a5446e88ad11b6) (w 0x99601d800d0c7a 0x1e414f81bf1625 0x29d42c587cb04c6 0x2c743b186eb0e6e)) (q (w 0x22fc1f385a10a9e 0x236c46f87ef11b2 0xc7c31e808b11ba 0x2a54202800d041a) (w 0x13203cc2b909d2 0x237446d88df0a8e 0xbc431e88d90a9e 0x34132807905c2))) (q (q (w 0x1e601d8a950086 0x26615482b70131 0x47421a80131791 0xa84055874f0852) (w 0x98c133838b08e6 0xf9c2c5845b08ae 0x22fc42e85a101ca 0x234446d88df0fde)) (q (w 0x22c44888dd1036 0x1cdc50789ef0c7a 0x1d8c336897d13b6 0xec54a8405001a) (w 0x99415c807909d2 0x153c31e88d88027 0x4e006801300f3 0x4c4494803d0f95)))) (q (q (q (w 0x17c2ea82a9137a 0x23745d687a5011a 0x34456889311a6 0x2052132c9470e82) (w 0x99e2d68363086e 0x1f2c0e682f11269 0x62402d81330436 0x1fbc106877f1226)) (q (w 0x2a543148691001a 0x2c4c0d681828313 0x9540dc8835053e 0x6e631e889311a6) (w 0xbb441a87091039 0x6240c681b9063e 0x16842f282650572 0x236c46f87ef11b2))) (q (q (w 0x34106863d11ba 0xec54a84050086 0x62600680790026 0x1204118838f01ed) (w 0xbcc17d8afd063e 0x58c31383e3106a 0x1f2c49484ff084a 0x26f415482ab055a)) (q (w 0x23402585d5015a 0x1c9c5d687a500be 0x1d8c4ed89470e82 0x234440d8891080a) (w 0x236c46e85a110ba 0xbec18f405f801a 0x1f2c0c883870e22 0x55402d8133043a))))) (q (q (q (q (w 0x2364106877f1226 0x98c3b28b12811b 0xb9c06bc0d70e1e 0x32207bc893041a) (w 0x43403d8301016e 0xdc414d84ee80f7 0x34c064819506ce 0x16c401c88d70526)) (q (w 0x11ac24684911476 0x3dc3e580a100f6 0xc7c1288255106a 0x224c469875b041a) (w 0x237446f885d11b2 0xae4006863d11b6 0x6142af80448073 0x160c06b87ca808b))) (q (q (w 0x14c429988d7008a 0x23401c82e10c0e 0x21742d0805f0572 0x236c46f87ef11b2) (w 0x18f404588dd1126 0x25f43a8869113de 0x3410689470c52 0xec54a84050086)) (q (w 0x6243ad80130896 0x1ada009c00d00f2 0xe615482b104ce 0x18c431b863b0025) (w 0x109c28c89288027 0x22445d687a50226 0xee4f8881b11ba 0x235c45f87db0749)))) (q (q (q (w 0x47416580d501ca 0x38438487ef00b6 0x1d044ed89ef0076 0x1d8c4be86510d22) (w 0x2ac0298a31128e 0x2bfc152885d13c2 0x236419f877f1696 0x7240df89f111be)) (q (w 0x18f4045823104aa 0x3415b831f0c76 0x2c3201dc0130086 0x2adc37e86e50996) (w 0x8040f440458a66 0x17e18c81f9106e 0xc2c00d89a71039 0x14cc28e8a990cda))) (q (q (w 0x76c25c88d70bce 0x73402f831f0bbe 0x237c106827312f6 0x17e006863d067e) (w 0x14cc340833711a9 0x19442f5805311ba 0x11b203cc8d91462 0x1ee18c8289006a)) (q (w 0xeec02a8215076d 0x12e419a856d068a 0x41420088d51252 0x1ec10181f90726) (w 0x8c418c807911ae 0x257c32888dd041a 0xcfc46f885d1462 0x18f44f888d90026)))))) (q (q (q (q (q (w 0x11446b4079801a 0x1c4c49484f502f6 0xae406e8bad03da 0x1d4403c831f0552) (w 0x28c44a386510e3a 0x17c42e80530bd6 0x27c446f88d9067e 0x18f446e88d31036)) (q (w 0x4c2c08043001a 0x222201dc63b0076 0x24a43894043864e 0x20d2022c98b174e) (w 0x18f417782ed0652 0x14c08b405f8622 0x179c299805f10ba 0x18f446f82e111ae))) (q (q (w 0x1c245d6405f801a 0x14b42828b7300aa 0xcdc19a8531068e 0x123c25c84c311aa) (w 0x23744488979039a 0x19442f580531036 0x237c46c8a3112be 0x1560d8818513e2)) (q (w 0xd2c109809b0c8d 0x11421383950556 0x1e942ae80ad11aa 0x23744488581174e) (w 0x1d8c4ed88d11036 0x25f44f7866d0d52 0x8d40d889f100a6 0x7fc23d40798fde)))) (q (q (q (w 0x154489801100f2 0x8340c38185060a 0x19e4144808b05c2 0x217402988df0bd6) (w 0x236419f805f037a 0x27c4009803b0622 0x123a008c00d0c7a 0x1562618a0b040e)) (q (w 0x292c1648383117d 0x1e6589846d04c6 0x8344bc81cd00aa 0x19b4354867905c2) (w 0x217402988df0bd6 0x83c1f2405593e2 0x7ec10383950a56 0x11b446a8929008a))) (q (q (w 0x23741708581041a 0x14c33686a911a2 0x8d411c89f110ba 0x257c2f58289006a) (w 0x27c446f885d1462 0x7fc03c403591b2 0x160c3e58055006a 0x17ac33686a90022)) (q (w 0x17c0de885d00a6 0x27c446f88d9067e 0x34106863d0622 0x18c431d803b0026) (w 0x1b5c108883e8023 0x1b2421883388027 0xee0cd8a02806b 0xaa441a81970071))))) (q (q (q (q (w 0x664218814c8073 0x20544b38a5b0836 0x8fc1918405059a 0x8fc4c4826d11a6) (w 0xc341e28696808b 0x244448489030f16 0x238a02ac8dd1176 0x23cc47688eb14e2)) (q (w 0x17e131898912ba 0x12cc47e85a111f1 0x1e649e8b311336 0x176c29185a10949) (w 0xf1437b89411262 0x1e430085fb1562 0xf9c25d8a3280f3 0x235c46a88bf0b42))) (q (q (w 0x237c45688db11b2 0x1d844e4407b8646 0x101403d807902fe 0x239a03cc4c50646) (w 0xda202fc98900be 0x79419e407b8352 0x26e2a680a6811b 0x242c3ea865b10cd)) (q (w 0x1bd44f6809b120e 0x1d6c2a381b7095a 0x11bc1af88c88143 0x25440bf89530e82) (w 0x108a053c405128e 0x26c3fc87af015a 0x4bc0508147014e 0x26e3468bad0eb6)))) (q (q (q (w 0x236c46c81a311a9 0x10c442e40d391be 0x2dcc45940d790b2 0x1d6c0508803116e) (w 0x10c402088b68143 0x1063ad81b70142 0x22fc42e8a730f95 0x10446f88ad11b6)) (q (w 0x79450c8ab48083 0x144c5b8809a8143 0x12ec2e7409b882a 0xc34e40dd8a66) (w 0x23411f80a08007 0x2445b8885a811b 0x16844a187410dae 0x219c43189ad086e))) (q (q (w 0x1e6442c886d10d2 0x1efa070c41510d6 0x201442e87750b92 0x21a4433885f10aa) (w 0x123a07bc05310da 0x1e92082c2ef03ca 0x224440d88db0096 0xd643da404b8ece)) (q (w 0x27bc350804b0ffe 0x12e4a3897d0e82 0x1cb417682ef127d 0x1dfc3e287ee821b) (w 0x238c54441138d4e 0xae404c86570a9a 0x153438a4099856e 0x256c0ae87d0822f))))))) (q (q (q (q (q (q (w 0x1efa0a6c9530ece 0x556436885d0ece 0x4bc47e814d11a9 0x24940b0829e829b) (w 0x5b20b0c72704c6 0x175c0da804904fe 0x138c28d851d0c0e 0x249452789ed1262)) (q (w 0x15a439387290e56 0x13d429984bb0b42 0x2144423884d1092 0x17744258843109e) (w 0xc2440841638646 0x27420bdc2730e02 0x195c4b385d709ea 0x58419b417f8bba))) (q (q (w 0x12ec27a8533135e 0x219c43288630b42 0x1314029886d10d2 0x4f4220876682c3) (w 0x6261e28094830b 0x1dd42d084f50882 0x21a4431879910ba 0xadc1228b88832b)) (q (w 0x214400688de832f 0x1fd400d8b72801b 0x1cb200dc7f90ffa 0x10c441a41998022) (w 0x2a1a0d8c8150d6e 0x25c4462811b00ae 0x2c9c37f80e5068a 0x256c05689611296)))) (q (q (q (w 0x1eac3fa88d50f06 0x21aa08dc54d1166 0x27340f740d781ae 0x1d2c1e289b90ee6) (w 0x13d42d085d5012a 0x211c425884d1082 0x18ec0088a47109e 0x4bc318863d001a)) (q (w 0x9a450641b58bba 0x51c281873f0f7a 0x20e44008843025e 0x18f4420863b1096) (w 0x1e5c1a28b268373 0x1ef4279815909d6 0x4bc1e285c9012a 0x20e440088430002))) (q (q (w 0x11f452141e98b42 0x98c0d6808683df 0x29642c484ef0422 0x12e427983450dae) (w 0x2b404a8b270de6 0x1e5c1e28ab103d2 0x1ef40ae81590ee6 0x16840dc87e103de)) (q (w 0x212c42688410c3a 0x442188011072 0x442028a47109e 0x18f4006863b0116) (w 0xc5409782c50c62 0x29740ba41b5836a 0xc6c0da828912f6 0x20fa0dac631062a))))) (q (q (q (q (w 0x140c1bd84ab00fa 0x4ec558407d909a 0x4d609a81ee8373 0x12413d81b302d9) (w 0x181c2c484e30a3a 0x212429984bb14a2 0x249427a884302c6 0x27b43a08a59149e)) (q (w 0x168442389430e86 0x126425884f109a 0x11ac2378adf107d 0x58e04a84ad0776) (w 0x1e5c15c823d042d 0x1ef402481630272 0x1f840dc8773026a 0x1d043a589b900fa))) (q (q (w 0xb1442384f51286 0x291c202808b036a 0x20e440088451086 0x1874420863b1096) (w 0x21342d080010c4a 0x18f40068011109e 0x47c5a440498c62 0x1bcc37a83e714b2)) (q (w 0xabc255883f0e0e 0x43c281873f06f6 0x21340458631001a 0x430e863d1082) (w 0xaa41d3407d89b6 0x4ec1e2894106c2 0x1b5c1088086823f 0x1d0405681ad052a)))) (q (q (q (w 0xadc2ec879706d2 0x1dcc01e82a90572 0x13244248533023e 0x1894422883b058a) (w 0x4d43de82f10b42 0x200441c884b109a 0x21e42780011086 0xaac21283e30e99)) (q (w 0x1d943cb4163815a 0x1bcc15486d702c6 0x6e408f8941012a 0x200441d813b078a) (w 0x210431d884b1072 0x168400086250c7a 0x2b40768012812b 0x17643cb8b430e82))) (q (q (w 0xf415482b90d36 0xbc404380950ee6 0x1f43f081350f7a 0x213442085a10092) (w 0x211440088391096 0x213c00088431076 0x22c0088405148e 0x18c431e800d0c76)) (q (w 0x76c0de4013836a 0x268201ec63102f6 0x5f45c686b9077a 0x176c2d485ab09fe) (w 0x1d443cb86850bb2 0xaa415c89311372 0xc7c38d871f149e 0x7b40e681f90a3a)))))) (q (q (q (q (q (w 0x24fc299897b0972 0xc24424810d1022 0x189401e820107e6 0x20e442588410c3a) (w 0x213c00088431002 0x18ec008898f148e 0x6d4318863d001a 0x360cc801304e6)) (q (w 0x1fec53684310035 0x21418040118ffa 0xf618e831b0027 0x10c40db81ef0d7d) (w 0x225445388a30d86 0x22c01e8321101a 0x2842628323025e 0x18ec18d831d010a))) (q (q (w 0x4d40c240498c62 0x1acc36486bf0d86 0x1e5435e81690c26 0x262c024815f175a) (w 0x2141638011098a 0x284191863d0636 0x18c431d808b063a 0x168427a81888093)) (q (w 0x228c35f86bb0012 0x5645d6803d114e 0x4bc4c5804902ba 0x18f418d831d010a) (w 0x22a401e40098c76 0x1a2004c6310012 0x1592024c0b906f6 0x63418f82810482)))) (q (q (q (w 0x122033c24b00ce 0x19c05a8bad1266 0x18f41bd8547001a 0xb5418f40498c62) (w 0xa94150812b044a 0x88c0944067824e 0xbc4074831f05ba 0x12600680670092)) (q (w 0x1e401c88a715a5 0xdec2a3832d1266 0x2eb418c82b10552 0x234262863d0572) (w 0x240248311056e 0x18ec3188415001a 0x34004804904d6 0x262402f88f08073))) (q (q (w 0x8fc122829f0093 0x2ec5af81a70462 0x262c19184c50522 0x794200831e80bf) (w 0x2eb402f4067820a 0x2dc180405f8226 0x1a419d849280d3 0x13f4022805480d3)) (q (w 0x8c412280690a8e 0xd2022c113063e 0x17c05b804505c2 0x19c01c808b0c7a) (w 0x18ec00684150012 0x4d402640358c62 0x1afc4da847d0862 0x1af40b486130d66))))) (q (q (q (q (w 0x21417086c30d92 0x131401a824b063e 0x2403383230022 0x22c01c800d082a) (w 0x13a01ac6310c76 0x13a01cc26d047e 0x9b401c831f05de 0xa94150819b034e)) (q (w 0xd60068009006a 0xe614f822105b1 0x9b402481b10d89 0x8c411f82450072) (w 0x19c01a82f1063e 0x105431e863b0c62 0x91a004c00d0012 0x3740bf403583be))) (q (q (w 0x195c27c89d11066 0x7340ef8a5b0d6e 0x28419184c515c2 0xac418c82b70622) (w 0x18c400480458552 0x6f2004c00d0c76 0x7c426840498c62 0x18c413980490622)) (q (w 0x112004c0090093 0x116024863b0c62 0x8fc12289890071 0xe401e831e8073) (w 0x2140cd85708073 0x224c01c8313049a 0x18f4022800911a6 0x9b453f4009801a)))) (q (q (q (w 0xe60d4829f1712 0xc4444e81df15c1 0x6ac26980390632 0x18ec00481a9145a) (w 0x5844354009801a 0x3e201cc5dd00a6 0xf626284310372 0x244448185330061)) (q (w 0xf414080108063 0x1cd432883570062 0x25f433686291372 0x8c431d84c50072) (w 0x18c43ad800d0496 0x11604585dd0012 0x12609c89dd0ed5 0x254c08d8b710845))) (q (q (w 0x2eb452f80530092 0x4405b802701c2 0x15d4111834f0306 0x2ac14d8387008a) (w 0x34125863d0c76 0x105400486310eb6 0x116131808b0bba 0x19441ab803d0061)) (q (w 0x19b431489b90e6a 0x44262803912fa 0x894110812b091e 0xc74118863b054a) (w 0x1d6c006824b047e 0x177420a80090c62 0x14c21881a28093 0x22a445186bb0d7e)))))))) (q (q (q (q (q (q (q (w 0x1140038857114e 0x1d6c31d82630092 0x1e04580090c62 0xd1409d8a5f12a5) (w 0x10c401e84270f0e 0x19444be89b90dbe 0x242201ec4c50c52 0x2e8c00840318062)) (q (w 0x18a43288031007a 0x88424784c50072 0xa8414f80ab044a 0x8c431d808b000e) (w 0x1d6c006824b047e 0x177420a80090c62 0x2ee44e5801a800f 0x1e043288a8c8023))) (q (q (w 0x1dc427a854d1462 0x27cc16686b70cae 0x8c4106826f10c2 0x6e122824b047e) (w 0x6c14f81a70acd 0x18c400480071316 0x3da003c00d0c76 0x219c06b819502b2)) (q (w 0x4bc029886b10da 0x2dc40fe401b8bba 0x254c053814d06be 0x1cd420a812f0862) (w 0x17743b189310cda 0x2eb40ac89448063 0x1e2c558830d0073 0x25f44dc80311212)))) (q (q (q (w 0x102018c5dd025e 0x6c097809b02b2 0x24242a688fa807b 0x13143078b71007a) (w 0x18ec045801b0062 0x1054318875b0c7a 0x24c41af89528063 0xc7a020c5dd0ec6)) (q (w 0x98c00480070062 0x21a409a87be8063 0x21b442f8855100a 0x12c0aa404580a6) (w 0x1d6c0458bad008a 0x3c1df854d0bba 0x5440af80110982 0x18ec131803102ba))) (q (q (w 0x1c18f812f0c7a 0x3e00486310eb6 0x1040a382270ff1 0x10c42ee812f036e) (w 0x183c5b8803c8023 0x10543ad8011098a 0xe432940118036 0x1e2c2a683c50082)) (q (w 0x6c008890911f6 0x4bc31e863b0116 0xc7c2ee86310eb6 0xa840558009000e) (w 0x57c05d4011801e 0x3c150801102a2 0x1c18f800d010a 0xa24009800c801f))))) (q (q (q (q (w 0x1e3188007001e 0x3400383130025 0x1afc02981a2801f 0x215c45488a30d76) (w 0x21431d8431001e 0x22c00680070626 0x81400486310eb6 0x340038313010a)) (q (w 0xc4c0428631020e 0x2072003c00d000e 0x14c0698bad12ee 0x18c446f885d0bd6) (w 0x3e31e88dd0c76 0x298a008c63d1039 0x4404281a70cfe 0x24469800d001e))) (q (q (w 0xc02003c63d000e 0x1c00681a9145a 0x24bc1b783b4801f 0x3c10a8027143e) (w 0x29fc13784c9032e 0xa7c5c48aa709a6 0x340d48a2d0356 0x602003c0070c76)) (q (w 0x18c404c8109142e 0xaa4004800d0c76 0x18f45d683190562 0x20a004c0070572) (w 0x2600380090c62 0x3e0d380710459 0x1c18c800d0012 0x18c403880828013)))) (q (q (q (w 0x22740f084c9045a 0x1ec18c81a90452 0x1c15b800d0012 0x264e180078c76) (w 0x21d2006c8970fc9 0xaf401b40118be6 0x6e33487e48027 0xc643f85ed1105)) (q (w 0xde42985f710e9 0x21fa01cc67110e9 0xf8201ec87d0aa2 0x139c43f404187ce) (w 0xc1a022c87d1106 0x16f443e40498246 0x221c23e87c08097 0x13e4ac825a809b))) (q (q (w 0x1563e0813f0eed 0x17e1c1839f1585 0x2972033c3ad00ed 0x18bc56840698b36) (w 0x8bc0e3803480ef 0x2cc5404035845a 0x34414680a880f3 0x12c442407b8196)) (q (w 0x6600c88d88097 0x8b203ec01b10ed 0xbd44b64083849e 0x6600c88de810f) (w 0x122a046c37513a5 0x19c210409580ce 0x26e03384b08133 0x462050c0670959)))))) (q (q (q (q (q (w 0x19c08a40a780ce 0x346033811c8167 0x115a069c06708b1 0x19c22a40d780ce) (w 0x38603384ae81bb 0x109a07bc0670955 0x19c21440f980ce 0x41e0338424820b)) (q (w 0x19ba084c06708b5 0x19c4a8410d80ce 0x4560338ab08227 0x97a08cc067128d) (w 0x19c33c411b80ce 0x47e0338762823b 0x25f2091c0670cd9 0x19c314412780ce))) (q (q (w 0x4ee03382fc826b 0x1f7a0a3c0671451 0x19c000414d80ce 0x54603389528003) (w 0x1a1a0aac06709cd 0x19c58b415980ce 0x57e033865282bb 0x2bf20b0c06716e5)) (q (w 0x19c172416380ce 0x3ee03380fa82d3 0xcaa07fc06701fd 0x19c20b416d80ce) (w 0x45e033811682f7 0x1c4a0bec06706b1 0x19c3b3417f80ce 0x10e03380428303)))) (q (q (q (w 0x22003c067000d 0x19c022400980ce 0x19e0338498808b 0x1f020c1c01f14f1) (w 0xec26441858292 0x24544c481c70396 0xee0d48aa7054e 0x62620286371105)) (q (w 0x63649386f30135 0x10c409389b901ed 0x6564b8811c81ef 0x5c209dc1d50275) (w 0x2a540bd417186da 0x8ec49141978a9e 0x6660878a950a9e 0x22020d1c1570195))) (q (q (w 0x26ec37982eb0c66 0x1ddc43983e701ae 0x4b409580d50296 0x2d43e0861d155e) (w 0x35e3b489ce816b 0x2d6c1ef83311105 0x10cc09e828f129e 0x1440e0879b1606)) (q (w 0xb5c43982a1054e 0x3541d7861d03c6 0x21d407487c108e2 0x3ec37a413d81de) (w 0x2d6c05088871106 0x1e6c581843305ee 0xb8402880c50382 0x11c416c82a1054e))))) (q (q (q (q (w 0x221405a879a81f7 0x220c5ad80610866 0x3541d780fb04e6 0x21d407487c108e2) (w 0x1dda030c13d01de 0x3ee097813f013a 0x1f0407d806110e5 0x25ca030c9c301d2)) (q (w 0x70c30a413d834e 0x221c4d183b90a62 0x189431089a509ea 0x1b5c083413f90fe) (w 0x176c198874107be 0x287c27884f30992 0xa9c013813f10fa 0x21cc21b89c3015a))) (q (q (w 0x29841458881110a 0x93c4c482b5051e 0x8b412080350462 0x1f94310887b0456) (w 0x1e6c1548a2b12e6 0x984029885300a2 0x52e515822d027f 0xbc016808f0119)) (q (w 0x30429080e30b46 0x1c7450787410186 0x1b7436c86d70cbe 0xf9c04880b10dc2) (w 0x4dc05686250c3a 0x27c1c689d2805b 0x14742d18059005e 0x2cc06180c10a42)))) (q (q (q (w 0x25c432f871d0e82 0x187437086dd0dae 0xeda017c1370c4a 0xbc07c83450afa) (w 0x3b43e089c30016 0xb443a8a6101aa 0x8b40e6824f0eee 0x220c25d814b045e)) (q (w 0xad4147888515d2 0x202443c81870316 0xaa443f862110de 0x28ac4b9870110fa) (w 0x1e6c056805310a6 0x21ec01a87e500a2 0xb6515805310a6 0x10dc44282b50069))) (q (q (w 0x14c429887b005a 0xb6028879b1456 0x1f02017c1370f35 0x60c05d405981b2) (w 0x23e4cf83b8811b 0x28ac0cd851f1385 0x2c658c8a2a813f 0x23c3778a491429)) (q (w 0x132405881c51782 0x2d2c225809f03ca 0x14c4298a2b0336 0x28ac0cd82a48167) (w 0x2ec01389c28177 0x221c31588848177 0x1c9c2b6871909ea 0x22041b98521149e))))))) (q (q (q (q (q (q (w 0x8c412483650776 0x26540428071073a 0x21ec14f82a505ae 0x734312861d10e2) (w 0x66c5a588830976 0x21f402988531456 0x2cc43a80bb09e2 0x66c5a584c910fe)) (q (w 0x27c515805310a6 0x2cc0f2809e8167 0x27e515805310a6 0x147c0ef8989053d) (w 0x28ac04f887b034e 0x27e4e1805310a6 0xa9a059c1831385 0x2ee515887104ba))) (q (q (w 0xd45cc8023143d 0x1c4016403b8076 0x9cc515887b0076 0x21c44ca829504da) (w 0x14402988530176 0x28aa01dc873013e 0x4fa028c03b0166 0x270c01384ef0af6)) (q (w 0x2c4116802d038e 0x214c02881df10e6 0xec14c8a2b00a6 0x11dc0c2402d813e) (w 0x221201dc46f10ee 0x14621b84330e5e 0x2ae204fc3af0059 0x214c04f802d01de)))) (q (q (q (w 0x2522058c87500a6 0x27c55c40b38862 0xd1408d40bb805a 0x29541db843710fa) (w 0x2a042da84b50f36 0xb404f89c3155e 0x221c2d086391102 0x30605883e70c5e)) (q (w 0x35407480b30f81 0x1bc540812d025e 0x2c404f805310a6 0x30443b8009005a) (w 0x1be05883e70b8e 0x11c45ad80b50b95 0x270c07487c101f6 0x14c42980bb01aa))) (q (q (w 0x221443b80b1005a 0x1bc442863500de 0x9cc59b80d680df 0x2ce029885313aa) (w 0x214c095811113a9 0x21da05ac02d00a6 0xa4380864d00c2 0x9cc4ea8209166e)) (q (w 0x2c422589c30242 0xb405a805310a6 0x14e04f806f1106 0x14c50280b30259) (w 0x27c016806f1106 0xf9c04a402d90e6 0x36417f40538bde 0x1456b406181ca))))) (q (q (q (q (w 0x1be02d80a6800b 0x256321882b0771 0x47a04fc43302a1 0x4d2058c5890e6e) (w 0xe0c23440b38ca2 0x2ee23780a0816b 0x462060c47101a5 0x57a061c5e70aa6)) (q (w 0x3bc5c340d788de 0x17ac2f4885310ea 0x2752088c87110f6 0x34c43a411b875e) (w 0x2752090c3730706 0x4ac07a864d0052 0xe0c4e180b9025a 0x12d44aa8094826f))) (q (q (w 0x4dc31c83b50796 0x4b61d7812c812b 0x96c29881cd0a59 0x275209bc2e704a6) (w 0x27b409b8853155a 0x38437f86f50caa 0xeec1d7812b025e 0x35408883b50772)) (q (w 0xedc1dd80e0826f 0x46c4e1802901f6 0x4dc09089bb0de6 0x13409680d50f82) (w 0x221c088809510ee 0x4b409b838301ea 0x1f0404a8877009a 0x147c0004095910e)))) (q (q (q (w 0xa140af81cd0aaa 0xa9c43e82630b8a 0xee41dd802906aa 0x19544dd8121076a) (w 0x10cc05086ff0de6 0x50c01d88770f36 0x4ac439812f0292 0x214c43a89c30172)) (q (w 0xb406a80e901d6 0x221c0888095025a 0x220c2f788748077 0x10b421786c0812b) (w 0x446219809a81f7 0x10cc04d89eb0121 0x48623e815e8237 0x58a060c0db0181))) (q (q (w 0x1afa06dc5e50b42 0x12ec0ac412d834e 0x4fe31b8006826f 0x220409681a5000d) (w 0x195c15b8880800f 0x52c15888808297 0x58e15d88808297 0xbbc48a80b70d7d)) (q (w 0x52c0ef82d902c6 0x1afa0a5c007052e 0x2202003c007003e 0x8b414f826d14fe) (w 0x1c0a588a111d6 0x225c43b4007825a 0x52e4dc80e0825b 0x25627486310129)))))) (q (q (q (q (q (w 0x270a0b1c2430ee1 0x12ec0584185827e 0x3409687ee8163 0x17407381068317) (w 0x47c086814713b6 0x22fc21985e50302 0x2a543d187ed1156 0x153c52f815081cf)) (q (w 0x1e441ad87f90866 0x41a0c0ca95144a 0x47c4ed8113033a 0x51c06a85cb020f) (w 0x66e54383228227 0x29120c4c5c30311 0x66c0c48113150e 0x18ac045800d0302))) (q (q (w 0x2ac13986370c66 0x9c05b8297042a 0x61405c8a95041a 0x2eda089c13f10ee) (w 0x34083899d0e32 0x19441dd856b0032 0x62416b8135073a 0x1c26282310646)) (q (w 0x18ac04584f10306 0x25cc2648633010a 0x44c09f802d0002 0x2e414d80ab04e6) (w 0x9c05b8297042a 0x25cc0474007830a 0x1e4c32480fa8033 0x65c06f80bb0f4e)))) (q (q (q (w 0x232c40b80e6810b 0x3f41de8084811f 0x51c04784830176 0x43402e81271372) (w 0x47c4ed8043001a 0x10e0c48095005a 0x243c467899d0121 0x25408f89db0086)) (q (w 0x46a021c189005a 0x241c3d788c90776 0x10c490854f14aa 0x443b800d0302) (w 0x18cc315808b0032 0x2c14d80ab058a 0x9c05b8297042a 0x2e40168273000e))) (q (q (w 0x1e31a813f030a 0x2df200cc02d024d 0x6544c6404383ba 0x21609f802c80bb) (w 0x22e1dc8397076d 0xeca047c9db023d 0x1d2048c1af07fa 0x1c15240759616)) (q (w 0x37e3198008800f 0x13bc00f857914a9 0x39e0d6835513aa 0x261c0a081f51501) (w 0x2c0a07dc12f0eee 0x6c38482b30416 0x4bc07d809d001a 0x9c4ea400d94ba))))) (q (q (q (q (w 0x1554227401b8052 0x401d8a870776 0x6840d380210122 0x207ec88710fa) (w 0x2a1c4b984df0aaa 0x275405b801f175a 0x1c0443e804b01fa 0x1c04006801b00d2)) (q (w 0x18b4319806901ce 0x21431c887701be 0x178426a400d827e 0x1a64c884ef15aa) (w 0x177c230861116c9 0xe143808ac90b2e 0x18fa06fca5d04e6 0x3cc17c82f5057e))) (q (q (w 0x824293897b05be 0xee403480df150e 0x2e400f83b70116 0x6c52e8273004a) (w 0xbd401d80f281cf 0xb7c062896d07fe 0x68452e852712f6 0x9cc1538021150e)) (q (w 0x16442ef40fd8036 0x37c28980fd0b2e 0x840d6808b0772 0x297413980e7054e) (w 0x21c07940e78036 0x9cc1538a810342 0x21d42f48066810f 0x21f444388851102)))) (q (q (q (w 0x234000892103ba 0x31404380b70172 0x130c293897b05be 0x297400d8273150e) (w 0x37c0d6806880cf 0x265c1dd84b500ce 0x9cc1db808b0772 0x18bc2ef86350036)) (q (w 0x100a00dca5d01ce 0x21400d80678042 0x177a00dc00d027e 0x1a613985970c22) (w 0x5e4564832f02e5 0x2b22043c273054e 0x25ec0ba8179065e 0x1a45e58b4a811b))) (q (q (w 0x21c04681791592 0x10443a401b8036 0x21fc43e88731106 0x1cdc020c0950c8a) (w 0xc40584069823e 0x21e43f887d1106 0x282018c13f0061 0x1c14f408d8862)) (q (w 0x68415e829c800f 0x17d443f40b1816e 0x4cc3bb40c590a6 0x4b206fc7c10fca) (w 0x4c40be40bd817a 0x3062fb80c081cf 0x45a079c58102d9 0xb402240fd8b7a))))))))) (q (q (q (q (q (q (q (q (w 0x14e2e18052808b 0x3da002c18f0009 0x16ec06d40f78b7e 0x41e09c817a81b7) (w 0xcca043c02d010d 0xf40434113805a 0x46008887e810f 0x1aaa088c1110f35)) (q (w 0x25aa08bc2850296 0x17dc02e411f837e 0x4b60c680a680bb 0x272098c24902c5) (w 0x1024234409d828a 0x26a43e0413388ce 0x21dc2358477096e 0x10ac21b879b0273))) (q (q (w 0x9fc1c8819e8283 0x113430281bb03ee 0x1d043a885d50bb2 0x11bc2dd85a10bca) (w 0xf442428a9a828b 0xd220a3cac30706 0x52e21d84430556 0x14a41b98aa901b9)) (q (w 0x28ec06d887f0a62 0x18d4443846b110a 0x136c20a862f096e 0x283c08c875110ea) (w 0x17042c080950246 0x1f920b1c02d0a9a 0x56c09c80d300b2 0x14a43cd8373029e)))) (q (q (q (w 0x14d429b887f0296 0x21e443785310a66 0x1de202cc4a11012 0x279402c80db08e6) (w 0x21e443785a102c2 0x21d426d84151012 0x4643a887410e4e 0x160404a8123141e)) (q (w 0x58c016854d0b82 0x221a02cc88509ea 0x16602c80db8c5e 0x1cc1da839d0d15) (w 0x281402489b08273 0x1cc545414b90e2 0x3820a7c14b01de 0x17ac17381cd009e))) (q (q (w 0x1214443822f10ee 0x2a3c1dd802908d6 0x2e745438965123a 0x21c4097814f0706) (w 0x214c06a807310f6 0x52c07587c101de 0x9c54381ea809f 0x13c5408025804a)) (q (w 0x270c039814b01de 0x21c40248a04809f 0xfd420a80768093 0x21c40bb83d10796) (w 0x17ac0a8407790f6 0x2dfc30a842b110e 0x14a405483030b1e 0x1b1c1d08187038e))))) (q (q (q (q (w 0xf7452682610a9a 0xeec429802d1102 0x21dc43e88730b8a 0x14a41fa84148153) (w 0x59c0548577079a 0x7ac1fb808100ee 0xee41aa8029045a 0x118422e8139123a)) (q (w 0x3bc07589c3009e 0x4bc039887b10e2 0x944e140498092 0x124094812b01de) (w 0x154c09d402580e6 0x21dc07d89c28093 0x220403bc3db009f 0x221421880150a9e))) (q (q (w 0x154c43a880910ee 0x21bc01680010aaa 0x22042a6887c802b 0x14b410182608153) (w 0x982075c073152e 0x3ac0f080fb823e 0x4fc039812b0102 0x214c2f8888280e7)) (q (w 0x15602a88768103 0x18ac2f5813f110d 0x3ac09f885281d7 0x21f4066888481d7) (w 0x3f443e40cd9102 0x2ec207ec0371102 0x5c41a1411f8582 0x1c40004129881e)))) (q (q (q (w 0x19e03380368257 0x34407289d510a5 0x1554016811d12e2 0x19431c81dc8273) (w 0x15540168057043a 0x2794599413b90fa 0x98c13e82790546 0x18e4171888104b2)) (q (w 0x8400f862f110e 0x74c0e7813b02d6 0x4643a0886f10f2 0x2bc08e86550d2a) (w 0x214c07280ad0f36 0x15c00f813913aa 0x21cc2e28aaf0fca 0x31c43e80010aaa))) (q (q (w 0x21dc01680210046 0x64c0f9816e8277 0x96c10f821b050a 0x1944c3414b8aaa) (w 0x52c09d84a1029f 0x275442980e500ba 0x1a5432a8139015e 0x42aa8067023a)) (q (w 0x21e4016858100ae 0x21d455787e5003e 0x31c43e88730b8a 0x17603880210046) (w 0x21f401685550255 0x4b406a805e80cf 0x2b0c1dd842b02e2 0x73453280ea8257)))))) (q (q (q (q (q (w 0x1a543288199019a 0x22040ee86ff0df2 0x11ac504815f01c2 0x1ddc1c1846700be) (w 0x21cc2e28ac30776 0x21ec438814710ee 0x1ea02fc87d005a 0x294c4b2816507ea)) (q (w 0x1e6c07080eb08d6 0x10cc3798019110a 0x4b449389ef0862 0x171402f80d5014e) (w 0x41dd812b10e6 0x1c40328ac310ee 0xb402b8383028e 0x5c00f887110f6))) (q (q (w 0x19c55787e510fa 0x1740108023018e 0x21c443d8146802f 0x2abc02e8017029e) (w 0x8e4e180178046 0x4bc02a8aeb130d 0x1765c3887480af 0x11940768a7d00f9)) (q (w 0x2d440f852c80bf 0x1ee1fa8383064a 0x2e2c02f804d01c1 0x1c0408c880f0de6) (w 0x21dc016807b007a 0x15c0a8404d87ea 0x203c23183ab03ce 0xeec016803d0e02)))) (q (q (q (w 0x45a02fc3f510ee 0x35423581cd04c6 0x259402b852d0b32 0x8c1c18325016a) (w 0xeec026885300be 0x21fa011c3f510ee 0x17ac2f3885300f6 0x13ac28b84ee809b)) (q (w 0xa1a02bc4630752 0x98c28a86ff0caa 0x534173812101c2 0x104c3e080550b32) (w 0x21ec02b846b0922 0x21dc1dd802d10e2 0x21fc42983f5110e 0x1542df887280ab))) (q (q (w 0x12c0114055910a 0x8e443804d110a 0x8c02a83831659 0x18cc31c804d001a) (w 0x18b444385790ae6 0xf6c438887b079a 0xea449b400d87a6 0x1ec4414023965a)) (q (w 0x17a42f2885310ea 0x11bc07b404b8bd6 0x21f443a8555009b 0xeec0168023001a) (w 0x221431c88770af2 0x21ec1e6804b0c66 0x15cc316888710e2 0x11bc00a80f6801b))))) (q (q (q (q (w 0x21dc1dd802d0896 0x16c0964015910a 0x21dc01687e5130e 0x2abc5aa40238eee) (w 0x8e06a83bb0046 0x8c00085591385 0x14a420a88730862 0x15f40168383073e)) (q (w 0x18cc442863910ee 0x15cc43d83d307b6 0x15f400780088047 0x17a402640098c66) (w 0x13631c8076801f 0x220c011801510e9 0x30c43f804b001a 0x16fc218809b0de6))) (q (q (w 0x18e443b85730776 0x18b44438633110a 0x13401680090002 0x21cc438887b079a) (w 0x47c01f802a8013 0x2abc05c86cd0c36 0x361aa81ad027e 0x560d68b9903b1)) (q (w 0x2954045863507b9 0x142c1aa8015003e 0x171443e81d90a0e 0x5609f85bf110a) (w 0x14842198b630135 0xdcc0ea88770316 0x7ac00083bb07b2 0x6c2b783b910a6)))) (q (q (q (w 0x19427884b9010a 0x31c43f84510f36 0x8e09f8355035a 0x142c286800d002a) (w 0x1714442887d03b2 0x187c30b85bf140e 0x3609f89c310e6 0x2e1c43f854b02b9)) (q (w 0x26c43a80d50de6 0x62c219811b1296 0x21405580b70f36 0x21dc087887110f6) (w 0x2f404f4015827e 0x158431580cc805b 0x2b6428d84e3110e 0x21f401584bb0322))) (q (q (w 0xb43cd84510066 0x4d4393895f0e3a 0xdcc04285ed02ba 0x4fc440801510ee) (w 0x262416d403f80ca 0x68442981570216 0x394030846b0072 0x42406e802b01aa)) (q (w 0x221c3cd86eb0066 0xf9c3aa8107024e 0x21fc1c18875012a 0xdcc43d8085007e) (w 0x220c440801510ee 0x2d4201fc065027e 0x443f81ad00c6 0xfc2a7854b0152))))))) (q (q (q (q (q (q (w 0xf6c1ec8881002a 0x2141dc83b70776 0x4fc44189c300ca 0x15540418000802b) (w 0x1e6a01fc87d0152 0x41421580ad014a 0xf9c09386df0132 0x2e741a18875012a)) (q (w 0x21c443d808507d2 0x1d72025c13f1106 0x49c0c986df15e2 0x21fc018804501e6) (w 0x21e404282770096 0x21f4441887310de 0x95c1534045827e 0x146c27985310afe))) (q (q (w 0x4d44af871d09c2 0x68a025c5ed0976 0x3643cd87c10146 0x414084842b015a) (w 0x49c36f86eb017e 0x13643a809507ce 0x21fc1f48b9d0686 0x20c00080450096)) (q (w 0x21ec1ed866506e6 0x220c005887310e2 0x4fc032803f10fa 0xdcc0264045810a) (w 0x1940428665173a 0x4c2e8404b9106 0x14a42068543019e 0xd0c5b88129151e)))) (q (q (q (w 0x4e09f887110f6 0x4fc21885091109 0x25404780be809b 0x1e6c0098875009a) (w 0xf641d48877164e 0xfa41a1804b0776 0x220c439887110f6 0x4fc032803f082a)) (q (w 0x740138045010a 0xd141aa83530052 0x2b402880f88027 0x221415282c10f36) (w 0x4d436f895f066a 0x21fc01884bb024e 0xfc02288810026 0xa400e802710fa))) (q (q (w 0x541a2835506a6 0x270c0068065010a 0x4e09f888310e6 0x754332837301e5) (w 0x11c0a8887f0776 0x3bc00088530102 0x564418085004a 0x5443a8039059d)) (q (w 0xa443e8415007e 0x194042834506aa 0x1e6c21980d51106 0x54200ec873167e) (w 0x21f420a8015012a 0xac00081ad0a9e 0xf6c03f888100da 0x10cc00e83b70776))))) (q (q (q (q (w 0x4bc0a9879b10ee 0x1b3404e8b3f06a2 0x21400987e50172 0x21cc4e1800d00ca) (w 0x1b340c54013827e 0x2f1a00ac13f025e 0x1f9408988750432 0x402480d506a2)) (q (w 0x144c2fa81eb0e02 0x214c438887b010a 0xa9c131813f0036 0x49c0a0888a803b) (w 0x221c442817f0fca 0x15244cc88750c46 0x21fc1c1862f0c6a 0x9c15282a9003a))) (q (q (w 0xedc01f837306a6 0x6c42980850cca 0x21dc1ec8a5510fa 0x7609f887300ca) (w 0x740d381a10121 0x19443b83d914aa 0x98c024401d827e 0x2e41a882a701aa)) (q (w 0x1f9404e87c08057 0x2cfc0978110808b 0x178a025c13f0d9a 0x10c444282c10b5e) (w 0x32a02ac13f0856 0x4bc03e80a3080e 0x1c2428780550136 0x1c043cd80b70066)))) (q (q (q (w 0x12c3f28023005a 0x17d42a581190de6 0x6c42980850a26 0x25bc1ea83bb0942) (w 0xf6c440887110f6 0x3f44424023827e 0x15409484470552 0x28c28780cb0192)) (q (w 0x114405b80330e12 0x214097818b00fa 0x128409f887110f6 0x1c242878054805b) (w 0x4fc028879b08a2 0x12c016809a8067 0xb2019c0330036 0x1284097801500f2))) (q (q (w 0xe0c1fa8a8e802b 0x27401d835101ea 0x194438887b0172 0xb600d813f1386) (w 0x21d422880a901fd 0x3c40738b870f36 0x194438887b0f82 0x12e09f87e510a6)) (q (w 0x2b1c05484510f35 0x21d401b80e50232 0x14609f8853010a 0x1441fa849112c9) (w 0x5401687e50096 0xcc37f86f312e2 0xf3c4b7802310fe 0x21ec1dd83db07aa)))))) (q (q (q (q (q (w 0x4fc4e1801b10e2 0x221414180fc802b 0x1bac02682c10e8a 0x39408381270f36) (w 0xb443a80370fca 0xdcc00d88530586 0x295401f83530cca 0xa415282a9010a)) (q (w 0x7400a83b7004e 0x270c0328873001a 0x122011c013027e 0x7ac560800101aa) (w 0x21fc0628701070a 0x214c04283410046 0x98c3328a550036 0xedc0138029054e))) (q (q (w 0x34009801d002a 0x4fc4e1806510e6 0x44c06080448047 0x21d409380010dd6) (w 0xdf443f80c503d6 0xa9c011834306fe 0xd4c0148027007e 0x295433283b706e6)) (q (w 0x6c429801d002a 0x21c443d80850026 0x270c032800d10e6 0x4fc0044013827e) (w 0x3343158886802b 0x2444081dd0e32 0x1c4545401d8776 0xac3f240238002)))) (q (q (q (w 0x21409a86910332 0x4fc43f855303aa 0x2dc017810c805b 0xc5a017c13f0156) (w 0x221c0b4804905c6 0x8cc153862d04c6 0x16c1658237005e 0xb4440802b0fca)) (q (w 0x2c404886f10f2 0x154c42981350d22 0x4fc43f8085018a 0x68400e80908057) (w 0x464393802b035a 0x1ddc042820d0aa6 0x8c09f80c510fe 0x7609f89c3010a))) (q (q (w 0x1f94011c0b906a1 0xae09f80d501ca 0x221c44185910c29 0xb6084874507ce) (w 0xbe443862d1101 0x26ec37980bb022a 0x1e6c43b8433005a 0x50c08081490206)) (q (w 0x1b34502812f01ea 0xdcc28987770172 0xdc0d3851f0a4a 0x214c1c188750056) (w 0x1a22016c13f1386 0x2dc058829d0566 0x2bb4142879b04c6 0x4fc43d89710caa))))) (q (q (q (q (w 0x1ac0544033839a 0x167413780050262 0x4241ef83e71106 0x1f9401986ed023a) (w 0x21d401b802b005a 0x2141b983830a4e 0x8b4429877710f6 0x69c28f81e100e2)) (q (w 0x1600e813f1386 0x92413a84fb0151 0xa92016c1870392 0x2dc01686890566) (w 0x1aac4f78aed0f36 0x21ec0428263050a 0x1c411688530eee 0x270c0d3851f039a))) (q (q (w 0x11bc141402d827e 0x2343198884807f 0xf5c43b804f007e 0x2a2022c13f04c2) (w 0x1140e382490112 0xcc37f811d005a 0x8b44298777010a 0x69c28f81e100e2)) (q (w 0x1400e813f1386 0x2acc0048072808b 0x1c40d3822d0172 0x1f92024c13f1386) (w 0x4fc43a8049008a 0xa9a002c005003a 0x9c019811d005a 0x140128a870fca)))) (q (q (q (w 0x147c4298777010a 0x270c03881a7045a 0x172002c01d027e 0x21c443d80d50056) (w 0x9c07d402d827e 0xdc4438a870c5a 0x78401680050bd6 0x1c40d3851f045a)) (q (w 0x7409f88531386 0x1c9c1a2834c800b 0x334543887d09ea 0x3ac00b84c3110a) (w 0xb644084b90102 0x18ac0cc803b0fc9 0x105406681cd002e 0x13cc29881d90a5a))) (q (q (w 0x1c9c3488b7d0ad6 0x153c0168119026a 0xeec004888103ba 0x1ddc02383830cca) (w 0xb60428001027e 0x13c01d82d30fc9 0x2df406685490c56 0x77443a88530eee)) (q (w 0x4fc43e88810a9e 0x5042ff81608067 0x34c44288870ad2 0xdcc31a862f0a92) (w 0xeec1e2866510ee 0x1ddc042887d0066 0x214c43a802b006e 0x4fc440854f03ba)))))))) (q (q (q (q (w 0x6b41aa80c68067 0x9c5a840338066 0x4241b983b90052 0x1bac019888307ce) (w 0x464093872713de 0xdc04288810a9e 0x4fc42988750056 0xdcc00486648053)) (q (w 0x155409386eb0212 0xac042800110fa 0x4fc44183e710a6 0xae00a8a548013) (w 0x21dc3f2843105d1 0xa0c31c803b110a 0xac004862d0c66 0x442987770052))) (q (q (w 0x4fc01b8875010a 0x8400b8b508013 0x140168009003e 0x1609f89c3003a) (w 0x7740cc8a85066d 0x512004c7771102 0x21dc443800f0862 0x242ab86390c5a)) (q (w 0x21400085131012 0x41c43b40098e4e 0x1c16086350f36 0x4d43488009110a) (w 0x21f403384150232 0x4fc042801b1106 0x168401740078042 0x1d0409185d70a9e)))) (q (q (w 0x22142c68a590e6a 0x12e45cc82a904c6 0x1d410a82a709e6 0x843f2800703b2) (w 0xf9c4e18aaf003e 0x214000801b1106 0x2df2003c13f000a 0x22040ee854f0166)) (w 0x295401584f30776 0x2609f808503b2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11677450286),(1,163425616528745694349412614150),(2,102264246026327),(3,581884412050588340624881836119),(4,69820779384623435499880495),(6,119),(8,128657491755131),(9,145),(10,1974481),(12,1927646201819086958),(13,1990843),(17,10671571079),(18,120409409577119),(24,16242262139),(26,68915671633582329186009230),(28,981890282352812125),(30,128658297061487),(31,1085473069822877787),(32,111834567592453645356498994),(33,911196411547415064856433917999),(39,123158188392481),(41,34760676011998004210286618),(44,5030594720617719785554038800392295),(52,40213893525859271258762519311475523634),(55,86440483710397902728937489),(66,63),(67,73148646198845036471156786),(74,16242131067),(80,1585320401323098144),(83,10551816850933027127310),(95,12618090910408166268998),(102,911198831170329078189966098480),(104,10551816850382935736334),(107,2535603293493414835007455555469344),(109,15101067388),(110,12765696388745191374922),(111,864778000343892001),(113,12765628834200420605963),(121,4243233078743140909098),(130,12618104419007622332438),(134,302093036955874355623305068558),(140,1860053724233056318),(145,1873564523115167806),(146,132504641192071),(147,1927607718643613758),(153,133055605457050),(155,2474746160557867156882429909286974),(158,1058448728514478215),(159,193),(170,4243233078742872473638),(172,302093037177474018173520592958),(174,15237528579321558130750),(175,302093036956032014598900531232),(181,2089335797133173826439968242941962),(236,15571148935),(238,1080969473349263407),(483,277328795487568756363026300994),(522,16242229475),(579,995401079087431770),(612,16242262243),(655,96218677297287),(670,132506923581645),(808,3481969),(818,13960298631),(840,3481903),(879,3514711),(885,3514715),(922,3416435),(931,15503999111),(938,309520677191744295698673778750),(989,1053945129088696474),(1216,13557153863),(1249,1572998),(1271,3514655),(1398,86441406115155032525709329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1428847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x18d402c842b017d 0xf141db8877068a 0x221a007c8750776 0x18ac43b804f01ae) (w 0x1ddc00780cd0c6a 0x464393887d10ea 0x220404281270dbe 0x220c43981dd027e)) (q (w 0x25409f887d0aaa 0xd741e3400f8036 0x37405f875508ea 0x18b41b98345110e) (w 0x21e41dd8665076e 0x1bac36f83e710de 0x5e2ab8085024e 0x7609f863910ed))) (q (q (w 0x1284027803f02bd 0xd0c1fd8017003a 0x155400781250a7a 0x1c004887d082a) (w 0x400d8883012a 0x270c438887b010a 0x21cc0068013000a 0x4f2003c13f10ea)) (q (w 0x14ec0ee400980e2 0x7342f2821b110e 0x1554294852f024e 0x3e441887d082a) (w 0x5427980431101 0x1944348800f03b2 0x16c053866b13de 0x3b407780df0fca)))) (q (q (q (w 0x199409983bb01aa 0x400383830036 0x1ddc4e180850012 0x21cc0068013000a) (w 0x1bc3f24007827e 0x35407680ef01be 0x169c24340098eee 0x10640aa80a102d6)) (q (w 0x21bc43c810d083a 0xfac2a9815d0de6 0x122406f400f88d6 0x2143f2800f009e) (w 0x1f9402d844b027e 0x7440eb84650046 0x163404380f307be 0x1eec099826306e6))) (q (q (w 0x644f787770012 0x154c01881230e6a 0x13243a3887d0976 0x400d88831386) (w 0x340098005010a 0x4fc003887f10e6 0x11dc06d88768013 0x3a402987c10072)) (q (w 0x1f94007c02301aa 0x21fc2a9808500b6 0x6c441887310ea 0x2140074015827e) (w 0x220c43a887f0aa6 0x342007c13f0036 0x38c0018097015e 0x9f400a800f0fca))))) (q (q (q (q (w 0x10443a83e702b2 0x1d1c43e84bb0012 0x48c4f786eb0e6a 0x220c26480310032) (w 0x21400085530036 0x270c005880910de 0x4c00282c50eee 0x1c43f8873001a)) (q (w 0x26040824001827e 0xddc36f80030126 0xf4079812706e6 0x220c264874710fa) (w 0x21cc404886f010a 0x21d443f82c50016 0x6c13e813f0022 0x69c28f81cd00e2))) (q (q (w 0x1d1c01e80688007 0x214001801b0992 0x4da001c13f0022 0x13243a3887d007a) (w 0x4fc43f80851106 0x6c44183e70006 0x4fc43988750022 0x1e6c15980348007)) (q (w 0xb5c0138aed053a 0x27bc09983b901aa 0xf4079812706e6 0x1324018874710fa) (w 0x9400d87e51106 0x69c28f81cd0006 0x1c43f800100e2 0x340098777000a)))) (w 0x21443d88731386 0x27e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h69 h73 h91 h95 h103 h107 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3981,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3195⟩,⟨⟨Z399,(R Z4075 u32 32),Z399,Z399⟩,(R u18 Z1303 18),Z2351,Z3505⟩,⟨⟨Z700,Z4159,Z700,Z700⟩,Z1546,Z2665,Z3765⟩,⟨(R u82 Z902 82),Z1886,Z2912,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1156,Z2191,(R u63 Z3243 63)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2435,Z3582⟩,⟨Z752,Z1659,Z2726,Z3809⟩,⟨(R u91 Z951 91),(R u98 Z1943 98),Z2966,(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4025,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1211,Z2242,Z3317⟩,⟨⟨Z588,Z4125,Z588,Z588⟩,(R u91 Z1430 91),Z2513,Z3641⟩,⟨Z795,(R u98 Z1739 98),Z2787,Z3858⟩,⟨(R u82 Z998 82),Z2029,(R u63 Z3029 63),(R Z3946 u32 32)⟩⟩,⟨⟨⟨Z331,Z4058,Z331,Z331⟩,Z1234,Z2320,Z3445⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,Z1500,Z2615,Z3724⟩,⟨Z823,(R u34 Z1813 34),Z2872,Z3882⟩,⟨Z1053,Z2065,(R u128 Z3115 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z3987 u32 32),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u82 Z1121 82),(R u98 Z2148 98),(R Z3200 u64 64)⟩,⟨⟨Z404,(R Z4081 u107 107),Z404,Z404⟩,(R u82 Z1323 82),Z2359,Z3525⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,(R u63 Z1569 63),Z2680,Z3784⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z2934,Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),Z2196,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4102,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1394,Z2453,Z3591⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3827⟩,⟨(R u91 Z961 91),(R u103 Z1985 103),Z2977,Z3933⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4029,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R Z2270 u107 107),Z3327⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1464,Z2539,Z3654⟩,⟨Z807,Z1756,Z2805,Z3862⟩,⟨(R u82 Z1009 82),(R Z2034 u39 39),Z3073,Z3951⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4062,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1256 u27 27),(R (R Z2328 u111 111) u125 125),Z3463⟩,⟨⟨Z647,Z4145,Z647,Z647⟩,Z1519,Z2636,Z3738⟩,⟨Z830,(R u98 Z1828 98),(R Z2881 u64 64),Z3886⟩,⟨(R Z1072 u69 69),Z2077,(R u63 Z3127 63),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3992,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1131,(R u98 Z2157 98),(R u128 Z3216 128)⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2364,Z3540⟩,⟨⟨Z725,Z4167,Z725,Z725⟩,(R u128 Z1645 128),Z2699,Z3791⟩,⟨Z917,(R u34 Z1917 34),Z2947,Z3919⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4014,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1182,Z2229,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z530,(R Z4117 u107 107),Z530,Z530⟩,(R u91 Z1421 91),(R Z2460 u64 64),Z3612⟩,⟨Z778,(R u98 (R u65 Z1695 65) 98),Z2753,Z3831⟩,⟨Z970,(R (R (R u103 Z2005 103) u111 111) u119 119),Z2997,Z3937⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4033,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1222,Z2286,Z3335⟩,⟨⟨Z616,Z4133,Z616,Z616⟩,Z1473,(R u34 (R u18 Z2561 18) 34),Z3691⟩,⟨Z811,(R u103 Z1778 103),(R u63 Z2817 63),Z3873⟩,⟨Z1027,(R u103 Z2042 103),Z3085,Z3955⟩⟩,⟨⟨⟨(R u103 Z345 103),(R Z4066 u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1268,Z2333,Z3488⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4150,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1529,(R (R Z2646 u119 119) u123 123),Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R u128 Z2896 128),Z3899⟩,⟨(R u18 Z1081 18),Z2088,(R u63 Z3137 63),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1151,Z2174,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z424 1),Z4091,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1375 91),(R u63 Z2392 63),Z3551⟩,⟨Z748,(R u128 Z1650 128),Z2712,Z3803⟩,⟨(R Z941 u27 27),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,Z1189,Z2235,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u91 Z555 91),(R Z4121 u107 107),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1426 91),Z2488,Z3633⟩,⟨Z784,(R u98 Z1731 98),Z2776,Z3839⟩,⟨(R u18 Z983 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3017,Z3941⟩⟩,⟨⟨⟨Z302,(R Z4054 u107 107),Z302,Z302⟩,Z1228,Z2300,Z3352⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3718⟩,⟨Z815,Z1799,Z2860,Z3877⟩,⟨Z1043,(R u103 Z2046 103),(R Z3094 u64 64),Z3959⟩⟩,⟨⟨⟨Z382,(R Z4071 u32 32),Z382,Z382⟩,(R u18 Z1290 18),Z2341,Z3495⟩,⟨⟨Z671,Z4155,Z671,Z671⟩,Z1536,Z2654,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1874 u39 39),(R u128 Z2902 128),Z3905⟩,⟨(R u82 Z1103 82),(R (R Z2114 u73 73) u107 107),Z3177,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3982,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3196⟩,⟨⟨Z400,(R Z4076 u32 32),Z400,Z400⟩,(R u82 Z1316 82),Z2356,Z3506⟩,⟨⟨Z701,Z4160,Z701,Z701⟩,Z1547,Z2670,Z3767⟩,⟨(R u82 Z903 82),(R u103 Z1892 103),Z2916,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1158,Z2192,(R u63 Z3244 63)⟩,⟨⟨Z498,Z4098,Z498,Z498⟩,(R (R u91 Z1391 91) u123 123),Z2446,Z3585⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),Z2732,Z3813⟩,⟨(R u91 Z952 91),(R u98 Z1944 98),Z2968,Z3930⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,Z2243,Z3318⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,Z1446,Z2525,Z3642⟩,⟨Z804,(R u98 (R Z1745 u66 66) 98),Z2788,Z3859⟩,⟨(R u82 Z999 82),Z2030,(R u63 Z3030 63),Z3947⟩⟩,⟨⟨⟨Z332,Z4059,Z332,Z332⟩,Z1235,(R (R Z2323 u111 111) u125 125),Z3456⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,Z1507,Z2616,Z3733⟩,⟨Z825,Z1824,Z2875,Z3883⟩,⟨Z1058,Z2067,(R Z3121 u123 123),Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3988 u32 32),Z88,Z88⟩,Z1126,(R u98 Z2151 98),(R Z3201 u64 64)⟩,⟨⟨Z405,(R Z4082 u107 107),Z405,Z405⟩,(R u82 Z1325 82),Z2361,Z3536⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,(R u63 Z1573 63),Z2681,Z3786⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2935,Z3916⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),Z2223,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z512,(R Z4114 u107 107),Z512,Z512⟩,Z1410,(R Z2456 u64 64),Z3595⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R (R Z2748 u119 119) u125 125),Z3828⟩,⟨Z962,(R u103 Z1988 103),Z2978,Z3934⟩⟩,⟨⟨⟨Z218,Z4030,Z218,Z218⟩,Z1216,Z2276,Z3328⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,Z1469,(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨Z808,Z1766,(R u63 Z2808 63),Z3863⟩,⟨(R u82 Z1011 82),(R u103 Z2039 103),Z3075,Z3952⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4063,(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1259 u27 27),Z2329,Z3464⟩,⟨⟨Z648,Z4146,Z648,Z648⟩,Z1520,(R (R Z2641 u119 119) u123 123),Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R Z2883 u64 64),Z3895⟩,⟨(R Z1074 u69 69),Z2080,(R u63 Z3128 63),(R Z3970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3995 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,(R u98 Z2160 98),Z3222⟩,⟨⟨(R u1 Z420 1),Z4086,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2381,Z3542⟩,⟨Z726,(R u128 Z1647 128),Z2700,Z3794⟩,⟨Z924,(R u34 Z1918 34),Z2958,Z3920⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,Z1185,Z2230,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z543,(R Z4118 u107 107),Z543,Z543⟩,(R u91 Z1423 91),(R Z2461 u64 64),Z3613⟩,⟨Z779,(R u34 Z1719 34),Z2755,Z3833⟩,⟨(R u18 Z971 18),(R (R u103 Z2006 103) u111 111),Z3001,Z3938⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4050 u32 32),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1224,Z2295,Z3337⟩,⟨⟨Z617,Z4134,Z617,Z617⟩,Z1478,(R u98 (R u82 Z2577 82) 98),Z3697⟩,⟨Z812,(R u103 Z1779 103),(R u63 Z2821 63),Z3874⟩,⟨Z1037,(R u103 Z2043 103),Z3086,Z3956⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R Z4068 u32 32) u107 107),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u91 Z1274 91),Z2335,Z3489⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4152,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1530,Z2647,Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R u128 Z2899 128),Z3900⟩,⟨(R u18 Z1087 18),Z2089,(R u63 Z3138 63),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1153,Z2180,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z426 1),Z4092,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1381 91),(R u63 Z2394 63),Z3553⟩,⟨Z749,(R u128 Z1651 128),Z2721,Z3805⟩,⟨(R u91 Z948 91),(R u98 Z1937 98),(R Z2962 u123 123),(R Z3925 u32 32)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,Z2239,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R Z4122 u107 107),(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,(R u91 Z1427 91),Z2499,Z3635⟩,⟨Z786,(R u98 Z1732 98),Z2781,Z3840⟩,⟨(R u18 Z985 18),Z2011,(R u63 Z3019 63),Z3942⟩⟩,⟨⟨⟨Z308,Z4055,Z308,Z308⟩,Z1231,Z2302,Z3368⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R (R Z1496 u95 95) u125 125),Z2594,Z3719⟩,⟨Z816,(R u34 Z1800 34),Z2862,Z3878⟩,⟨Z1044,(R u103 Z2047 103),(R Z3096 u64 64),Z3960⟩⟩,⟨⟨⟨Z391,(R Z4072 u32 32),Z391,Z391⟩,(R u18 Z1293 18),Z2343,Z3496⟩,⟨⟨Z674,Z4156,Z674,Z674⟩,Z1538,Z2655,Z3762⟩,⟨(R u18 Z894 18),(R Z1875 u39 39),(R u128 Z2903 128),(R Z3907 u107 107)⟩,⟨(R u82 Z1107 82),Z2117,Z3182,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1119 82),(R u34 Z2137 34),(R Z3198 u64 64)⟩,⟨⟨Z402,(R Z4077 u32 32),Z402,Z402⟩,(R u82 Z1319 82),Z2357,Z3510⟩,⟨⟨Z705,Z4161,Z705,Z705⟩,Z1551,Z2671,Z3773⟩,⟨(R u82 Z906 82),(R Z1903 u69 69),Z2920,Z3913⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1161,Z2193,(R u63 Z3245 63)⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2448,Z3586⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1666 1) 34),Z2736,Z3823⟩,⟨Z953,(R u98 Z1948 98),Z2969,Z3931⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1213,Z2265,Z3321⟩,⟨⟨Z597,Z4127,Z597,Z597⟩,Z1447,Z2537,Z3644⟩,⟨Z805,Z1746,Z2789,Z3860⟩,⟨(R u82 Z1000 82),Z2031,(R u63 Z3035 63),Z3948⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4060,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1242,(R (R Z2325 u111 111) u125 125),Z3460⟩,⟨⟨Z634,Z4143,Z634,Z634⟩,Z1509,Z2619,Z3735⟩,⟨Z827,(R u98 Z1826 98),Z2878,Z3884⟩,⟨Z1064,Z2074,(R u63 Z3125 63),(R Z3966 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1129,(R u98 Z2152 98),(R u128 Z3214 128)⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1328 82),Z2362,Z3538⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,(R (R Z1574 u27 27) u32 32),Z2682,Z3787⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z2938,Z3917⟩⟩,⟨⟨⟨Z146,Z4012,Z146,Z146⟩,(R (R Z1180 u95 95) u119 119),Z2224,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z519,(R Z4115 u107 107),Z519,Z519⟩,Z1414,(R Z2458 u64 64),Z3596⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R Z2750 u119 119) u125 125),Z3829⟩,⟨(R u91 Z963 91),(R u103 Z1991 103),Z2990,Z3935⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4031,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1217,Z2282,Z3331⟩,⟨⟨Z614,Z4131,Z614,Z614⟩,Z1470,(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨Z809,(R Z1768 u39 39),(R u63 Z2811 63),Z3866⟩,⟨Z1023,(R u103 Z2040 103),Z3079,Z3953⟩⟩,⟨⟨⟨Z343,Z4064,Z343,Z343⟩,(R u91 Z1262 91),Z2331,Z3465⟩,⟨⟨Z654,Z4148,Z654,Z654⟩,Z1527,(R (R Z2642 u119 119) u123 123),Z3741⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R Z2884 u64 64),Z3896⟩,⟨Z1076,Z2083,(R u63 Z3135 63),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3996 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1134,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4089,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1369 91),(R u63 Z2385 63),Z3543⟩,⟨Z746,(R u128 Z1648 128),Z2704,Z3799⟩,⟨Z936,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨Z174,Z4018,Z174,Z174⟩,Z1186,Z2231,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u91 Z544 91),(R Z4119 u107 107),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1424 91),(R u128 Z2481 128),Z3620⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2767,Z3835⟩,⟨(R u18 Z972 18),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3012,Z3939⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4051,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1225,Z2297,Z3339⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,Z1479,(R u98 (R u82 Z2583 82) 98),Z3703⟩,⟨Z813,(R u103 Z1791 103),(R u63 Z2824 63),Z3875⟩,⟨Z1038,(R u103 Z2044 103),(R Z3092 u64 64),Z3957⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4069 u32 32),(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1286 u73 73),Z2337,Z3491⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4153,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1534,Z2652,Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,(R u128 Z2900 128),Z3902⟩,⟨(R u18 Z1089 18),Z2096,(R u63 Z3139 63),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,Z2185,(R u63 Z3240 63)⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R (R u91 Z1388 91) u95 95),(R u63 Z2398 63),Z3559⟩,⟨Z750,(R u128 Z1652 128),Z2722,Z3806⟩,⟨Z949,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4023 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1203 u32 32),Z2240,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z565,(R Z4123 u107 107),Z565,Z565⟩,(R u91 Z1428 91),Z2511,Z3637⟩,⟨Z790,(R u98 Z1735 98),Z2782,Z3848⟩,⟨Z995,Z2025,(R u63 Z3023 63),Z3943⟩⟩,⟨⟨⟨Z314,Z4056,Z314,Z314⟩,Z1232,Z2309,Z3380⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,(R (R Z1497 u95 95) u125 125),Z2597,Z3721⟩,⟨Z817,(R u34 Z1810 34),Z2865,Z3880⟩,⟨Z1048,Z2063,(R Z3097 u64 64),Z3961⟩⟩,⟨⟨⟨Z395,(R Z4073 u32 32),Z395,Z395⟩,(R u18 Z1297 18),Z2345,Z3498⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,Z1540,Z2656,Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1880 103),(R u128 Z2905 128),Z3908⟩,⟨(R u82 Z1108 82),(R u34 Z2119 34),Z3185,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),(R u98 Z2145 98),(R Z3199 u64 64)⟩,⟨⟨Z403,(R Z4078 u32 32),Z403,Z403⟩,(R u82 Z1322 82),Z2358,Z3517⟩,⟨⟨Z718,Z4162,Z718,Z718⟩,(R u63 Z1568 63),Z2678,Z3774⟩,⟨(R u82 Z907 82),Z1905,Z2933,Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2195,(R u63 Z3246 63)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4100,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2450,Z3589⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2745,Z3826⟩,⟨(R u91 Z960 91),(R u98 Z1950 98),Z2972,Z3932⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,Z2269,Z3323⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,Z1449,Z2538,Z3651⟩,⟨Z806,Z1754,Z2794,Z3861⟩,⟨(R u82 Z1007 82),(R Z2032 u39 39),Z3071,(R Z3950 u107 107)⟩⟩,⟨⟨⟨Z334,Z4061,Z334,Z334⟩,Z1254,(R (R Z2326 u111 111) u125 125),Z3462⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,Z1510,Z2620,Z3737⟩,⟨Z829,(R u98 Z1827 98),(R Z2880 u64 64),Z3885⟩,⟨(R Z1070 u69 69),Z2076,(R u63 Z3126 63),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,(R u98 Z2154 98),(R u128 Z3215 128)⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1329 82),Z2363,Z3539⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,Z1644,Z2696,Z3789⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z2946,Z3918⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,(R (R Z1181 u95 95) u119 119),Z2228,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z525,(R Z4116 u107 107),Z525,Z525⟩,(R (R Z1415 u27 27) u32 32),(R Z2459 u64 64),Z3609⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),(R (R Z2752 u119 119) u125 125),Z3830⟩,⟨Z966,(R u103 Z1997 103),Z2994,Z3936⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,Z1218,Z2283,Z3333⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,Z1471,(R u34 (R u18 Z2560 18) 34),Z3690⟩,⟨Z810,(R Z1769 u39 39),(R u63 Z2815 63),Z3868⟩,⟨Z1025,(R u103 Z2041 103),Z3080,Z3954⟩⟩,⟨⟨⟨(R u103 Z344 103),(R Z4065 u32 32),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u91 Z1265 91),Z2332,Z3467⟩,⟨⟨Z660,Z4149,Z660,Z660⟩,Z1528,(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R Z2885 u64 64),Z3897⟩,⟨(R u18 Z1077 18),Z2086,(R u63 Z3136 63),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1137,Z2173,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z423 1),Z4090,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1370 91),(R u63 Z2388 63),Z3546⟩,⟨Z747,Z1649,Z2706,Z3801⟩,⟨(R Z938 u27 27),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3922⟩⟩,⟨⟨⟨Z184,(R Z4019 u32 32),Z184,Z184⟩,Z1188,Z2233,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u91 Z546 91),(R Z4120 u107 107),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1425 91),(R Z2483 u111 111),Z3632⟩,⟨Z782,(R u98 Z1730 98),Z2768,Z3837⟩,⟨(R u18 Z981 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3015,Z3940⟩⟩,⟨⟨⟨Z300,Z4052,Z300,Z300⟩,Z1227,Z2299,Z3341⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,Z1490,(R u98 (R u82 Z2586 82) 98),Z3716⟩,⟨Z814,(R Z1796 u107 107),Z2859,Z3876⟩,⟨Z1039,(R u103 Z2045 103),(R Z3093 u64 64),Z3958⟩⟩,⟨⟨⟨Z353,(R Z4070 u32 32),Z353,Z353⟩,Z1288,Z2339,Z3493⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4154,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1535,Z2653,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2901,(R Z3903 u32 32)⟩,⟨(R u18 Z1094 18),(R (R Z2112 u73 73) u107 107),(R u63 Z3140 63),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1155,Z2186,(R u63 Z3241 63)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u63 Z2401 63),Z3581⟩,⟨Z751,(R Z1653 u95 95),Z2724,Z3808⟩,⟨Z950,(R u98 Z1942 98),Z2965,Z3927⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4024,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1210,Z2241,(R u128 Z3316 128)⟩,⟨⟨Z571,Z4124,Z571,Z571⟩,(R u91 Z1429 91),Z2512,Z3639⟩,⟨Z792,(R u98 Z1736 98),Z2783,Z3854⟩,⟨(R u82 Z997 82),Z2028,(R u63 Z3024 63),Z3945⟩⟩,⟨⟨⟨Z317,Z4057,Z317,Z317⟩,Z1233,Z2311,Z3439⟩,⟨⟨Z631,Z4140,Z631,Z631⟩,(R (R Z1499 u95 95) u125 125),Z2603,Z3722⟩,⟨Z820,(R u34 Z1811 34),Z2871,Z3881⟩,⟨Z1051,Z2064,(R u128 Z3110 128),Z3962⟩⟩,⟨⟨⟨Z397,(R Z4074 u32 32),Z397,Z397⟩,(R u18 Z1299 18),Z2348,Z3500⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,Z1542,Z2664,Z3764⟩,⟨(R u82 Z901 82),(R u103 Z1881 103),(R Z2908 u119 119),Z3909⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3194,Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
