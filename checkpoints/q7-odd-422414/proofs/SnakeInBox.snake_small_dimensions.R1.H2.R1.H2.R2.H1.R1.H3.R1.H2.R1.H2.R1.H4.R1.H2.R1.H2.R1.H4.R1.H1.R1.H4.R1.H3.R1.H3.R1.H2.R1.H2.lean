import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2333052 : Store4 := (node (node (node (node (node (lf 155655) (lf 104576584825608357357961290) (lf 3162451) (lf 155655)) (node (lf 6509830161) (lf 13282196226605859799080) (lf 3473791) (lf 6509830161)) (node (lf 466969) (lf 68727597867093) (lf 138553498501216) (lf 466969)) (node (lf 100949364644900102929465414) (lf 1056881) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 1140973575) (lf 68725987057741) (lf 3490145) (lf 1140973575)) (node (lf 3825606697) (lf 68726792478765) (lf 126454038577176) (lf 3825606697)) (node (lf 499741) (lf 974951) (lf 499741) (lf 499741)) (node (lf 53331750363153) (lf 3359007) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 188435) (lf 778319) (lf 3309933) (lf 188435)) (node (lf 15906349229) (lf 1974385) (lf 1884262) (lf 15906349229)) (node (lf 47834058006599) (lf 8389615731) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852433491) (lf 3211569) (lf 7852433491) (lf 7852433491))) (node (node (lf 1786011) (lf 1892455) (lf 3252619) (lf 1786011)) (node (lf 417811) (lf 132506722107568) (lf 126458199326806) (lf 417811)) (node (lf 58829979607051) (lf 139104597278908) (lf 58829979607051) (lf 58829979607051)) (node (lf 14497276054) (lf 3506497) (lf 14497276054) (lf 14497276054)))) (node (node (node (lf 4764852231) (lf 1802459) (lf 3473751) (lf 4764852231)) (node (lf 123705863938201) (lf 136355549880488) (lf 1179664) (lf 123705863938201)) (node (lf 8120639529) (lf 13724936103172250435636) (lf 136354877866086) (lf 8120639529)) (node (lf 1704143) (lf 3227907) (lf 1704143) (lf 1704143))) (node (node (lf 9961593089371192508422) (lf 123709890977949) (lf 3228003) (lf 9961593089371192508422)) (node (lf 15637881001) (lf 13429788191944845393964) (lf 1277980) (lf 15637881001)) (node (lf 8389107741) (lf 66528440393785) (lf 8389107741) (lf 8389107741)) (node (lf 132506252353743) (lf 3490079) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 712727) (lf 106390194929471084095471648) (lf 3309935) (lf 712727)) (node (lf 1450033) (lf 62129856716849) (lf 2031736) (lf 1450033)) (node (lf 47834057990151) (lf 8255332459) (lf 47834057990151) (lf 47834057990151)) (node (lf 1761367) (lf 3506487) (lf 1761367) (lf 1761367))) (node (node (lf 2214813711) (lf 108203214782563847118798886) (lf 3187075) (lf 2214813711)) (node (lf 7852204085) (lf 111830139851395719213367378) (lf 123159932829786) (lf 7852204085)) (node (lf 7315497035) (lf 1007735) (lf 7315497035) (lf 7315497035)) (node (lf 66526426882133) (lf 3227973) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 2885804043) (lf 1794202) (lf 3440987) (lf 2885804043)) (node (lf 1417385) (lf 61030076604459) (lf 128652524994576) (lf 1417385)) (node (lf 1414163271698956314) (lf 8121147507) (lf 136355146301546) (lf 1414163271698956314)) (node (lf 1712209) (lf 3449251) (lf 1712209) (lf 1712209))) (node (node (lf 1812127763) (lf 6510338135) (lf 3424615) (lf 1812127763)) (node (lf 1342130966025822218) (lf 131957302050988) (lf 126454307012636) (lf 1342130966025822218)) (node (lf 4094107681) (lf 66527500640313) (lf 4094107681) (lf 4094107681)) (node (lf 50033618231379) (lf 3227941) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 6107144219) (lf 123709823844560) (lf 3506545) (lf 6107144219)) (node (lf 7583703081) (lf 111225898279995991999184976) (lf 126457662455886) (lf 7583703081)) (node (lf 7047028807) (lf 1007723) (lf 7047028807) (lf 7047028807)) (node (lf 65426915254295) (lf 3440955) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 1288081172622163982) (lf 1892518) (lf 3416479) (lf 1288081172622163982)) (node (lf 3825623063) (lf 1999091) (lf 133055537627226) (lf 3825623063)) (node (lf 6241755149) (lf 8658067577) (lf 6241755149) (lf 6241755149)) (node (lf 66526963769429) (lf 3342663) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 9887797121271134789642) (lf 68725987057755) (lf 3342685) (lf 9887797121271134789642)) (node (lf 6912532487) (lf 1933547) (lf 1245208) (lf 6912532487)) (node (lf 1414197356559417370) (lf 7986896999) (lf 136355683172466) (lf 1414197356559417370)) (node (lf 62128917192783) (lf 3383707) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 5570453523) (lf 6376087631) (lf 3342697) (lf 5570453523)) (node (lf 7315234859) (lf 7449960551) (lf 1687630) (lf 7315234859)) (node (lf 1441222253529661472) (lf 113643749955258445145505848) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 63227757748243) (lf 3162407) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 221195) (lf 123709555343520) (lf 3178869) (lf 221195)) (node (lf 16174686377) (lf 132507057856721) (lf 136353267253326) (lf 16174686377)) (node (lf 50033081294923) (lf 114852675792889672658419772) (lf 50033081294923) (lf 50033081294923)) (node (lf 103367511432038939215052822) (lf 3375425) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 2214830105) (lf 66527500755017) (lf 3359103) (lf 2214830105)) (node (lf 1396180759026647062) (lf 66528306159701) (lf 128657893703776) (lf 1396180759026647062)) (node (lf 61028331806735) (lf 8658034801) (lf 61028331806735) (lf 61028331806735)) (node (lf 136903762043033) (lf 3440975) (lf 136903762043033) (lf 136903762043033))))) (node (node (node (node (lf 141838208024582) (lf 104576584825608357357961242) (lf 3277139) (lf 141838208024582)) (node (lf 794657) (lf 136905372803303) (lf 3506559) (lf 794657)) (node (lf 991289) (lf 68727597867061) (lf 128658296356966) (lf 991289)) (node (lf 100949364644900102929465358) (lf 1056865) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 5301739535) (lf 105180088500219139439820828) (lf 3514795) (lf 5301739535)) (node (lf 7046832169) (lf 68727060930637) (lf 128653061865496) (lf 7046832169)) (node (lf 1024061) (lf 974935) (lf 1024061) (lf 1024061)) (node (lf 62128917192721) (lf 3408159) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 5838659603) (lf 1843297) (lf 3342701) (lf 5838659603)) (node (lf 1400999) (lf 62129856946281) (lf 1917034) (lf 1400999)) (node (lf 56630151028807) (lf 8389615723) (lf 56630151028807) (lf 56630151028807)) (node (lf 6241853525) (lf 3359031) (lf 6241853525) (lf 6241853525))) (node (node (lf 1286173) (lf 61029942616103) (lf 3375481) (lf 1286173)) (node (lf 942131) (lf 1990771) (lf 133055269191766) (lf 942131)) (node (lf 12175328513094859710474) (lf 1056891) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1761430) (lf 3522881) (lf 1761430) (lf 1761430)))) (node (node (node (lf 2617434119) (lf 14765744282) (lf 3490135) (lf 2617434119)) (node (lf 123705863938193) (lf 1925227) (lf 119856431841296) (lf 123705863938193)) (node (lf 4094058539) (lf 139104933028083) (lf 138553901154406) (lf 4094058539)) (node (lf 13960339598) (lf 3293443) (lf 13960339598) (lf 13960339598))) (node (node (lf 13892722831) (lf 139103053766813) (lf 3260771) (lf 13892722831)) (node (lf 1400875) (lf 13429788193594314162220) (lf 113260167282716) (lf 1400875)) (node (lf 8389107765) (lf 66528440164409) (lf 8389107765) (lf 8389107765)) (node (lf 123709085573265) (lf 3522847) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 1245335) (lf 106390194929471083827036192) (lf 3375473) (lf 1245335)) (node (lf 3288702993) (lf 62129722695729) (lf 2064508) (lf 3288702993)) (node (lf 12027736546106405347334) (lf 8255332443) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 48934106587207) (lf 3522871) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 2214780943) (lf 108203214782563847118569510) (lf 3219847) (lf 2214780943)) (node (lf 7852236853) (lf 111830139851395719213367346) (lf 126458467762266) (lf 7852236853)) (node (lf 6241787981) (lf 1007727) (lf 6241787981) (lf 6241787981)) (node (lf 53332287348809) (lf 3260741) (lf 53332287348809) (lf 53332287348809)))) (node (node (node (lf 5033287691) (lf 1810525) (lf 3490139) (lf 5033287691)) (node (lf 12081004712) (lf 109412288176133265261609034) (lf 131951059927056) (lf 12081004712)) (node (lf 1414197357230571562) (lf 8121147495) (lf 138554169589866) (lf 1414197357230571562)) (node (lf 53331750412365) (lf 3482023) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 3422740499) (lf 6510338127) (lf 3457383) (lf 3422740499)) (node (lf 3288703019) (lf 7584211051) (lf 128653330300956) (lf 3288703019)) (node (lf 3825606689) (lf 113643749955258445950943320) (lf 3825606689) (lf 3825606689)) (node (lf 63228026200147) (lf 3260709) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 6107144219) (lf 1013430876934635680) (lf 3359091) (lf 6107144219)) (node (lf 7583703057) (lf 111225898279995991999184944) (lf 128656685744206) (lf 7583703057)) (node (lf 5973352521) (lf 1007707) (lf 5973352521) (lf 5973352521)) (node (lf 65426781003799) (lf 3506491) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 1288081172622131214) (lf 1908841) (lf 3441021) (lf 1288081172622131214)) (node (lf 3825524759) (lf 1990834) (lf 136354072559706) (lf 3825524759)) (node (lf 1695823) (lf 8658067569) (lf 1695823) (lf 1695823)) (node (lf 66526963769417) (lf 3162443) (lf 66526963769417) (lf 66526963769417)))) (node (node (node (lf 11543904397) (lf 68725718605909) (lf 3318163) (lf 11543904397)) (node (lf 1324114368224616454) (lf 1925290) (lf 113259898847256) (lf 1324114368224616454)) (node (lf 1548349) (lf 7986896983) (lf 138554706460786) (lf 1548349)) (node (lf 53331750412305) (lf 3178765) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1237015) (lf 778331) (lf 3391851) (lf 1237015)) (node (lf 4094042157) (lf 7449960527) (lf 1753174) (lf 4094042157)) (node (lf 1441222253261226016) (lf 136905641238745) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 63228026183699) (lf 3309863) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 6107127819) (lf 63229100089443) (lf 3277173) (lf 6107127819)) (node (lf 16174686353) (lf 132506990739664) (lf 138552290541646) (lf 16174686353)) (node (lf 58829979639883) (lf 114852675792889672658288700) (lf 58829979639883) (lf 58829979639883)) (node (lf 103367511432038389123694614) (lf 3408193) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 270365) (lf 66527500754985) (lf 3383707) (lf 270365)) (node (lf 1515577) (lf 66528306159669) (lf 131956428636256) (lf 1515577)) (node (lf 61028197556295) (lf 8658034785) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904298930329) (lf 3457359) (lf 136904298930329) (lf 136904298930329))))) (node (node (node (node (lf 1543626759) (lf 104576584825608357357895706) (lf 3342675) (lf 1543626759)) (node (lf 2214830097) (lf 131957033582760) (lf 3539327) (lf 2214830097)) (node (lf 8120639513) (lf 13724918087124272185396) (lf 131956831289446) (lf 8120639513)) (node (lf 100949364644900102929432590) (lf 3162371) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 5301723147) (lf 105181121517887267174711324) (lf 3539297) (lf 5301723147)) (node (lf 7046897705) (lf 68727060930605) (lf 131951596797976) (lf 7046897705)) (node (lf 8389107765) (lf 2039929) (lf 8389107765) (lf 8389107765)) (node (lf 101553310987325458780586000) (lf 3440927) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 188423) (lf 53332555800657) (lf 3244399) (lf 188423)) (node (lf 1400975) (lf 62129856913489) (lf 1966192) (lf 1400975)) (node (lf 56630687899719) (lf 8389615707) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852466261) (lf 3408183) (lf 7852466261) (lf 7852466261))) (node (node (lf 8117414157133615939724) (lf 61029808365607) (lf 3424633) (lf 8117414157133615939724)) (node (lf 7717937171) (lf 64329148555315) (lf 136353804124246) (lf 7717937171)) (node (lf 5436448843) (lf 1056887) (lf 5436448843) (lf 5436448843)) (node (lf 1777753) (lf 3547567) (lf 1777753) (lf 1777753)))) (node (node (node (lf 4765048839) (lf 14765744282) (lf 3359067) (lf 4765048839)) (node (lf 123705863905425) (lf 61030211084387) (lf 123154966773776) (lf 123705863905425)) (node (lf 4094058523) (lf 139104933028021) (lf 131957099724906) (lf 4094058523)) (node (lf 13960339598) (lf 3326211) (lf 13960339598) (lf 13960339598))) (node (node (lf 1187857) (lf 139103322218653) (lf 3309923) (lf 1187857)) (node (lf 7181017131) (lf 139104396091627) (lf 119857237147676) (lf 7181017131)) (node (lf 8389107757) (lf 66528306077753) (lf 8389107757) (lf 8389107757)) (node (lf 132505178595473) (lf 3178789) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 1269787) (lf 123709890961617) (lf 3457393) (lf 1269787)) (node (lf 7583703085) (lf 62129722499121) (lf 119860592590926) (lf 7583703085)) (node (lf 5436416071) (lf 1007731) (lf 5436416071) (lf 5436416071)) (node (lf 65426915254355) (lf 3359035) (lf 65426915254355) (lf 65426915254355))) (node (node (lf 1812127759) (lf 108203214782563297027211302) (lf 3375485) (lf 1812127759)) (node (lf 16443154611) (lf 111830139851395719213236274) (lf 128657491050586) (lf 16443154611)) (node (lf 7315529805) (lf 974959) (lf 7315529805) (lf 7315529805)) (node (lf 66526963769431) (lf 3293509) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 2885902347) (lf 53332555817045) (lf 3539291) (lf 2885902347)) (node (lf 1368103) (lf 109412288176133265261609002) (lf 136349106503696) (lf 1368103)) (node (lf 1414197357230571546) (lf 8121147479) (lf 136355548954736) (lf 1414197357230571546)) (node (lf 62127843434573) (lf 3514795) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 5570224147) (lf 794719) (lf 3211625) (lf 5570224147)) (node (lf 4094009387) (lf 7584211047) (lf 136349911810076) (lf 4094009387)) (node (lf 1441222253529727024) (lf 113643749955258445950943288) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 63228026216531) (lf 3309861) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 221203) (lf 123709823844512) (lf 3391859) (lf 221203)) (node (lf 11216124826914660876304) (lf 111225898279995991998988336) (lf 131955220676686) (lf 11216124826914660876304)) (node (lf 7047094345) (lf 2072701) (lf 7047094345) (lf 7047094345)) (node (lf 103367511432038939215151174) (lf 3522875) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1288081172219478030) (lf 66528037642343) (lf 3506557) (lf 1288081172219478030)) (node (lf 1396180759429398566) (lf 2007157) (lf 138553095848026) (lf 1396180759429398566)) (node (lf 61028331806795) (lf 8658067553) (lf 61028331806795) (lf 61028331806795)) (node (lf 136904298930391) (lf 3342667) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 1171471) (lf 68725718605901) (lf 3375457) (lf 1171471)) (node (lf 3288670247) (lf 1941613) (lf 119856968712216) (lf 3288670247)) (node (lf 499765) (lf 974963) (lf 138555109113976) (lf 499765)) (node (lf 53331750395921) (lf 3244303) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 204823) (lf 6376054863) (lf 3457387) (lf 204823)) (node (lf 7315267629) (lf 7449927759) (lf 1785946) (lf 7315267629)) (node (lf 630857) (lf 136905574121688) (lf 630857) (lf 630857)) (node (lf 12470404365078758055954) (lf 3244331) (lf 12470404365078758055954) (lf 12470404365078758055954))) (node (node (lf 745499) (lf 194620672491619) (lf 3309941) (lf 745499)) (node (lf 434227) (lf 132506990739632) (lf 119861129461846) (lf 434227)) (node (lf 50033081278475) (lf 114852675792889672121417788) (lf 50033081278475) (lf 50033081278475)) (node (lf 1769687) (lf 3440961) (lf 1769687) (lf 1769687))) (node (node (lf 270361) (lf 13282160193960348811304) (lf 3408255) (lf 270361)) (node (lf 466997) (lf 68727329415253) (lf 133055940280416) (lf 466997)) (node (lf 43435743043599) (lf 1056889) (lf 43435743043599) (lf 43435743043599)) (node (lf 1794139) (lf 3490127) (lf 1794139) (lf 1794139))))) (node (node (node (node (lf 2617368583) (lf 104576584825607806998102042) (lf 3424599) (lf 2617368583)) (node (lf 6509830161) (lf 136355080093864) (lf 85771570872336) (lf 6509830161)) (node (lf 8120639541) (lf 13724936101522781667380) (lf 133056342933606) (lf 8120639541)) (node (lf 100949364644899552838074382) (lf 3187075) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 5301723143) (lf 139103322218715) (lf 3162467) (lf 5301723143)) (node (lf 15637749927) (lf 13429734148749316948012) (lf 138548666662936) (lf 15637749927)) (node (lf 8389107757) (lf 66528440393817) (lf 8389107757) (lf 8389107757)) (node (lf 101553901283135817486237712) (lf 3473695) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 5838659591) (lf 106390194929471084095537184) (lf 3285391) (lf 5838659591)) (node (lf 96768433111182) (lf 62129856913457) (lf 1982578) (lf 96768433111182)) (node (lf 56630687948871) (lf 1024123) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852499029) (lf 3424567) (lf 7852499029) (lf 7852499029))) (node (node (lf 2214813719) (lf 108203214782563847118798918) (lf 3449251) (lf 2214813719)) (node (lf 1474739) (lf 64329148424243) (lf 138552827412566) (lf 1474739)) (node (lf 6241755211) (lf 1056879) (lf 6241755211) (lf 6241755211)) (node (lf 53332287348821) (lf 3178821) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 1812062219) (lf 14765744282) (lf 3391835) (lf 1812062219)) (node (lf 160532187676712) (lf 61030076801067) (lf 126453501706256) (lf 160532187676712)) (node (lf 4093992987) (lf 138555110105268) (lf 133056611369066) (lf 4093992987)) (node (lf 1695886) (lf 3350935) (lf 1695886) (lf 1695886))) (node (node (lf 82209907429036952849072140) (lf 6510338139) (lf 3342691) (lf 82209907429036952849072140)) (node (lf 7181000715) (lf 139104396091565) (lf 123155772080156) (lf 7181000715)) (node (lf 4094107697) (lf 66528305946681) (lf 4094107697) (lf 4094107697)) (node (lf 132506252353681) (lf 3195173) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 237595) (lf 123709890896033) (lf 3482023) (lf 237595)) (node (lf 3288670225) (lf 62129454063665) (lf 123159127523406) (lf 3288670225)) (node (lf 5973286983) (lf 8255266907) (lf 5973286983) (lf 5973286983)) (node (lf 48934106587159) (lf 3391803) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 1288081172622163990) (lf 1900775) (lf 3391869) (lf 1288081172622163990)) (node (lf 3825623079) (lf 111830139851395168316571698) (lf 131956025983066) (lf 3825623079)) (node (lf 7315628109) (lf 14093889000144529899614) (lf 7315628109) (lf 7315628109)) (node (lf 66526426882121) (lf 3342661) (lf 66526426882121) (lf 66526426882121)))) (node (node (node (lf 5033517067) (lf 53332555817037) (lf 3244381) (lf 5033517067)) (node (lf 6912548903) (lf 109412288176132714901618730) (lf 138548129792016) (lf 6912548903)) (node (lf 1414197357230506010) (lf 991351) (lf 138554572243056) (lf 1414197357230506010)) (node (lf 53331750412361) (lf 3547567) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 5570256915) (lf 6376087639) (lf 3309929) (lf 5570256915)) (node (lf 3020251149) (lf 7584211023) (lf 138548935098396) (lf 3020251149)) (node (lf 1441222253529727008) (lf 113643749955258445950812216) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 50033618214931) (lf 3326245) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 6107127827) (lf 123709823778976) (lf 3424627) (lf 6107127827)) (node (lf 16174686381) (lf 111225898279995991730552880) (lf 133054732320846) (lf 16174686381)) (node (lf 7047159881) (lf 68727329366109) (lf 7047159881) (lf 7047159881)) (node (lf 103367511432038939215151126) (lf 3350935) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1318945) (lf 62129454243913) (lf 3539325) (lf 1318945)) (node (lf 1396180759429398550) (lf 68727597867123) (lf 126458870415456) (lf 1396180759429398550)) (node (lf 44535523139599) (lf 1056893) (lf 44535523139599) (lf 44535523139599)) (node (lf 123709622509721) (lf 3408207) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 1140973579) (lf 68725987057749) (lf 3440993) (lf 1140973579)) (node (lf 3825541159) (lf 68727060930667) (lf 123155503644696) (lf 3825541159)) (node (lf 499757) (lf 7986798679) (lf 499757) (lf 499757)) (node (lf 62128917192777) (lf 3457297) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 5838675991) (lf 778327) (lf 3244397) (lf 5838675991)) (node (lf 7315365933) (lf 13503521126143666995278) (lf 1835104) (lf 7315365933)) (node (lf 178126521466952) (lf 136905573990584) (lf 178126521466952) (lf 178126521466952)) (node (lf 6241820755) (lf 3309867) (lf 6241820755) (lf 6241820755))) (node (node (lf 1278107) (lf 194621209395299) (lf 3342709) (lf 1278107)) (node (lf 7717953587) (lf 132506990543024) (lf 123159664394326) (lf 7717953587)) (node (lf 58829174300683) (lf 139104597410012) (lf 58829174300683) (lf 58829174300683)) (node (lf 14497276054) (lf 3473729) (lf 14497276054) (lf 14497276054))) (node (node (lf 270353) (lf 13282196222757367775272) (lf 3441023) (lf 270353)) (node (lf 466985) (lf 68727329415221) (lf 136354475212896) (lf 466985)) (node (lf 61028197556239) (lf 8657969249) (lf 61028197556239) (lf 61028197556239)) (node (lf 51133398278219) (lf 3244369) (lf 51133398278219) (lf 51133398278219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8228fc31304cd 0x148e1ec852188f6 0x149627b827509fd 0x1ba293c47b07b1) (w 0x8bc041852980ba 0xe5c1f1452b89e6 0x4ec1ca83e087c7 0x119c232452d8752)) (q (w 0x107a298c3dd0a5f 0x92a232c46508ce 0xc4c1994533846a 0x174275453584ea) (w 0x14e6290841c8a6f 0xe661cc847906dd 0x11e229dc47b0839 0xdbc20e853d88f6))) (q (q (w 0xf322a0c24b0a7f 0xe4c21943cd88f6 0x118a2a1c26d0867 0xa2229ec36f0a7a) (w 0xe5c1d540a7814e 0xfa4230843e8513 0xdba154c13f0552 0xe5c24245458906)) (q (w 0x14a21d5c3ab06de 0x151e11880830092 0x1526189831509c1 0x152e15982b90a09) (w 0x1524284831f09c9 0x153602e80708a93 0xc5c272454f8106 0xc8428445518646)))) (q (q (q (w 0x1fc2464553862e 0xcc416b45558106 0x112c09d824b0aaf 0x3d22acc3d9083a) (w 0x48c09a455b8206 0x157e1e683d88abb 0x48c09b85618226 0xfa22b1c3750106)) (q (w 0x4fc20b856588c2 0xab414c45678446 0x15ae21184208ad3 0x113c1fd456d87c2) (w 0xff621183fc87f7 0xf6a1c8c391078d 0x10321e3c46f08e2 0x15be20e840d88f6))) (q (q (w 0xe8c1e7c471079d 0x4fc1c783ee8ae3 0x11fc1b74573876e 0xf0e23d83c288ff) (w 0xf622bac531066d 0x119c20345778786 0xe922bcc3a5080f 0xc5c26c457b8722)) (q (w 0x15fe238846e8afb 0xcfa1d4c3950751 0x40c27f458183f2 0xe5421082488b07) (w 0x16161a0835a872b 0xeda2c3c3e7027d 0x4e21c7c08f071e 0x8c412443b78ada))))) (q (q (q (q (w 0x1626238840e8463 0xe9a2c5c30b0679 0xdfc27f43a787f6 0xad426243fb86f2) (w 0x8fc25d458d8982 0x141c0da84ea8b1f 0x48c09084b68b23 0x4e42938478896f)) (q (w 0x9d4135447986de 0x149e296807284d7 0xb72296c25b09f1 0xad42864287850e) (w 0x108c24145938572 0xeae1d580728907 0xfec27d837b0a29 0xe4e1c9844c87f7))) (q (q (w 0x114a22bc46708ad 0xf1c09b445388f6 0x115423883c488f7 0x6360c8818c8b2b) (w 0xeb42cbc4690709 0x11522ccc08f0006 0xe14001445588e2 0xe5c1ea4385870e)) (q (w 0xe5e08184c8870f 0x4521eac44f0879 0x11c421d443d81c6 0x166e1c381128877) (w 0xf9c200c4690801 0xfce23483f28b3b 0xd722cfc2f709b5 0x119c21845a1853e)))) (q (q (q (w 0xcfc05482848863 0x6a40c440a9867a 0xc2cb83e6850b 0x3842cc433d827e) (w 0x15cc04740e181ba 0xede1db824687cf 0x1ba228c42308a1 0xe8a01fc23f007e)) (q (w 0x15c4038446788e2 0x15ce091807f022a 0x11f229fc53f048d 0x57419e45978b12) (w 0x15ec03945a382b2 0x15d409b45a581ee 0x119c207457586fa 0x4fc2b283fe881f))) (q (q (w 0x6c419e41a5834a 0x12041b74467836e 0xb822b2c44f0903 0x92a2d3c0c904e6) (w 0x66c03885a98a72 0x13c03745ab8046 0xd1410c82048b5b 0x15be2b782468b5f)) (q (w 0xf5c1fa45b18406 0xfd60018163071a 0xb42210c4510841 0x3da228c277033e) (w 0x16a403745b38af6 0x16d60cc82d08b53 0x102a2dbc1970495 0x764241c36f0906)))))) (q (q (q (q (q (w 0x16ee23e836e8b73 0x11f22dec2190a7d 0x11be1b7846f08e2 0xd621f7c3ef027d) (w 0xd142de447188da 0xf1e1e3835c88fb 0x16e2205c4230815 0xe1c24245b98092)) (q (w 0x16fe1b781190b7b 0xf2a2e0c53900dd 0x3dc24283cb87ca 0x14e403843e586de) (w 0x79412845398492 0x11362b2844c8b87 0x124037456585a2 0x171e13a851e8b8b))) (q (q (w 0x9c21f4c3e9027d 0x8c2053c26f014e 0xd6a118c3a10a76 0x17410243a185ea) (w 0xfb61f6813e8a77 0xbc417980ed061d 0x14f629e8338861f 0x4fa232c4650665)) (q (w 0x108c209459d8b3a 0x108e2de836e8827 0x4522dec04901ed 0x165c10144238846) (w 0x51c0c0459786de 0x172e01180708b93 0x14a229ac3790a69 0x8bc2d745298476)))) (q (q (q (w 0x153e11a854e8b5f 0x15ca1dbc383076d 0x9042d54573868e 0x11f6117847c8b57) (w 0x16c22d4c2350b51 0xc8c2dc45b1845e 0x15661be85588b73 0xa1c5c38b0005)) (q (w 0xe24001438d871a 0xe261d6808e8007 0x23a1d6c3af011d 0xecc04743af8762) (w 0x23e1da808e8763 0xafa09fc3eb027d 0x112415f43b3888a 0xdbe242836e857f))) (q (q (w 0x109a1cfc44f073d 0x11a41dc43b588d2 0xeb623583ac8773 0xa1f5c4610851) (w 0x11841d7400388c2 0xfa623083e8875f 0xec2213c4470855 0x111c09f43b1888e)) (q (w 0xe2e20d838a827f 0xe321f6c41b07d9 0xddc2ae438d87ae 0x106e18b855a87af) (w 0x158a214c23f0b89 0x2042d5442b868e 0x111e1ba847c888b 0xfb2224c23f0b71))))) (q (q (q (q (w 0x1722227c1ef03d2 0x4da230c2b902b6 0xe641ec44698242 0xb5622682d488d7) (w 0x452226c1230229 0x1216090847d809e 0xe9e0c383a700e1 0x3061b080c10561)) (q (w 0x1cc02380430719 0x4b6096838e8563 0x95a1b0c3c70271 0x11ac09d408b8116) (w 0x4ec2988338878f 0x157605683e68ab7 0xb5201fc051007d 0x1341064051853e))) (q (q (w 0x15141d4806e85ab 0x16ae0dd85a28ac7 0x4da2dcc46f06b5 0x11ac09b45c587c6) (w 0x1726207820288d7 0x7822e6c2e706b5 0x5042d141e18076 0xfb422041418292)) (q (w 0x10d413e4149854e 0xf542044435875a 0x51c12d81d50526 0x11060da834b02b6) (w 0xa9615282a307cd 0x52e1c683f10295 0xb6a060c0c106bd 0xd2c2a243f184e6)))) (q (q (q (w 0x10fc15345cf8622 0xce407483068ba3 0x59c0c043078666 0x105c11245d382d6) (w 0xe40de45d587d2 0xa4a01cc2eb05d2 0x10e22ebc16f02ce 0x15b412345d9871e)) (q (w 0xfc413345db826e 0x17761ec813a87e3 0x7522efc12308f1 0xcbc1ad45e1828e) (w 0x42406881348bc7 0xd6c1818301054a 0xa8c168430186ba 0xd341cc4195832a))) (q (q (w 0x17262e4806e8547 0xef61d783bd0161 0xcfa1cac3950a89 0x48c09b45e583ca) (w 0x17a609181388bcf 0xba623f845705d1 0x16aa2f5c27304dd 0x64417045ab8366)) (q (w 0xc640da85e085c3 0xd2c15e84830bc3 0x11ec1ad44838636 0x17b610982d488f7) (w 0x35606a83ad0781 0x58e2c383f302c5 0xb1e19c82c70275 0xe3a1d6c2f70b09))))))) (q (q (q (q (q (q (w 0x9a21e0c0cd01a2 0x1ca13dc27b012e 0x117418243f38092 0x17be0e2845d87da) (w 0xa5a2f8c0490a51 0x119412545f3815e 0xce4167813a88cb 0x15ac29783d90496)) (q (w 0xb3e2a2847f0732 0x7522fac1b503ad 0xc442ba45f7836a 0xe1c08b457585ee) (w 0x17ee2c183348bf3 0xe322d0c3430b41 0x4da2fec05500b2 0xd6a2ffc1070256))) (q (q (w 0x1806095813701d2 0xa8a29dc3530a75 0x48c2ba42a38632 0x177e1a385de8c07) (w 0x17d2302c1ab04ad 0x10cc1f845f58636 0x24406b828687e3 0xa1e11a84be8123)) (q (w 0xbcc17880ed01cd 0x3b6150835881cf 0x21609080850271 0x3d2176c0e305d9) (w 0x49408942f381c6 0x96c175412581ba 0xbc618582f08c0f 0xc2e024832303ad)))) (q (q (q (w 0x16d2304c0490b49 0x166c1b745b586fe 0x2422cdc3470246 0x56c0c04091855e) (w 0xabe2cf84d68303 0x167e0ae815908cd 0xb4a305c1990491 0xc341af460d84ea)) (q (w 0x183e0ad8204861b 0x15961b9829f0ac9 0x62a308c3470901 0x6ae0d5818b8056) (w 0xd2412d85430901 0x17a61bb85e88a87 0x16d229dc23b0a75 0xd1c09245b5856e))) (q (q (w 0xeb61b883ac824b 0xc2a2d0c3730b41 0x8dc2fa430b847e 0x114615a84508beb) (w 0x172a230c23908c1 0xadc0ca45cb8482 0x153611d854c832b 0x9ea2f0c2390bc1)) (q (w 0xc6c2fb427b862e 0xfe03c803e8bef 0xfca03cc3710bfd 0xdfc30543f3847e) (w 0x120e11c84828bff 0x180223dc37708f5 0xacc2b2460186ee 0x150e15c85428acb))))) (q (q (q (q (w 0xac2232c37b08c9 0xc6c22042b1847e 0x11461bf84508883 0x17da0cac3730329) (w 0x8cc2ff45f7846e 0x177e1bb85de8bff 0x15922cdc3770b35 0xc642a145658686)) (q (w 0x110611e84408a87 0xe001839d0051 0x9a2014c2130419 0x15ac123420d84b6) (w 0x136c0cd8496873b 0x184e217825e8c17 0x185626d81470a15 0x185e28582750a39))) (q (q (w 0x137a13fc5d904fd 0x137e27e84e90bea 0xeb219fc3a1067d 0xc441b8834108de) (w 0x11be1a285b88743 0x61a27ec0e301ed 0x12b22dcc5cf07fa 0x56c27444ad809e)) (q (w 0xd4408b45cf899e 0x12b602e84ac8bb3 0x602220c2b90881 0x9041d341818576) (w 0xe9e1b986108483 0x184604f80e9011d 0xbb226fc40b09bd 0xbd42f242ed836a)))) (q (q (q (w 0x40c18b83c68bcb 0x51c15e8184878f 0x186e10f83ec8c33 0xfba095c12b0259) (w 0x16da096c221043e 0x88430d45b783e6 0x1876005809a8c37 0xcb6169832d06b1)) (q (w 0xa52154c16f0551 0xacc028461f87aa 0x7cc15240518686 0xcac1ce462183e2) (w 0xda41ad847b08ea 0xca419385da8657 0x1641c243278656 0xcae1d785d08653))) (q (q (w 0x11aa1cec5f906dd 0xbba11ac2350106 0x1141c2446b837a 0x31e05580c688eb) (w 0x7406345d1812a 0xc260e08308818f 0x10f22edc3b90711 0xae4151443d869a)) (q (w 0xf641e6843c8547 0x9b40a882808bf3 0x154194426d84d2 0x11d2194c3890503) (w 0xc2417744758082 0x117c12e830985d6 0xed61c4838f076a 0x23c12e82fb05d5)))))) (q (q (q (q (q (w 0xab416f4623885a 0x189e0d782568c4b 0x138a045c1af0115 0x5a415544e38622) (w 0x152c2c9850282d3 0xc5418d85188557 0x147410c84f28c53 0x18b6067813a8c57)) (q (w 0x16cc214462f81fe 0x74c2e045b38092 0x74e1b485b1048e 0x74c0e681d10b91) (w 0x8641a2835a839b 0x74e07e838883a3 0x16c615d82b309a9 0x80a237c21908dd))) (q (q (w 0x12422e0c413039e 0x158a2e4c493055a 0x170629f85450b82 0x7362e083690399) (w 0xda6188834b06dd 0x16d2170c27305c1 0x732210c5ff0842 0x158a0e6c05d06a6)) (q (w 0xfba2e0c05d06a6 0x12426e45ff8562 0x16240b2820489bb 0x18c610b85bb072a) (w 0x1172319c31109ad 0x38c211445d82aa 0x138c2724635863a 0x16ac10144e38c52)))) (q (q (q (w 0x40c25a44e5840a 0x18a608184d88b57 0x1386191832109c1 0x18de07181b505dd) (w 0x6d42fa80670405 0x16c0b082068c73 0xd442874161869e 0xd44288450f869a)) (q (w 0x77e0f281de8c77 0x146a31ac34d0c69 0x13c231ec34d068e 0x183a31fc353069a) (w 0xd1c289460f869e 0x6642a0464186a2 0x191602e84f48c87 0x141e18883130a0d))) (q (q (w 0x141c28483190a31 0x18ce31984d88a0f 0x135e268831909ad 0x126a323c2750a79) (w 0x191c26246498332 0xbca325c4c10992 0x8f430c42f3863a 0x60611c8180847b)) (q (w 0x13f20b0c23b02c1 0x8cc2db423b863a 0x13f61bc860c8467 0xbb22dbc3230b79) (w 0x8fc30442ed8696 0x16f61a58636847f 0x11ba11ac3830469 0x8e42dc446f86ea))))) (q (q (q (q (w 0xc9e1b283268b73 0x139211bc2370c71 0xc4431144e58696 0xc061c083008c13) (w 0x8ca2e3c2b50b8d 0xad427e423386f6 0x7461ba81d089fb 0xbb2306c2390c1d)) (q (w 0xc8c11f42ed8646 0x183e19185b2847f 0xf1a2dec3230b79 0xdcc02843c786fa) (w 0x8be117846e80a3 0x139211bc34b046d 0xae428542398472 0xaf4267446f8a26))) (q (q (w 0xaf426d44e589ee 0x188e15a86468c33 0x139e28081ed09cd 0x18de27582b909d9) (w 0x11f231cc21909d5 0xaec26841298252 0x186630c850a88fb 0x191e27d82b509ed)) (q (w 0x193628a82b50a11 0x58a327c3530979 0x58e10282030382 0x107c1f1852f058d) (w 0x156a163c36d084a 0xb1c12582c9058a 0x130a125c2cf06da 0x18b2162c4c10572)))) (q (q (q (w 0x11f428142c78212 0xae415e84d28593 0xd4426142c98592 0xd460fa81dc859f) (w 0x11f60fb804b03c5 0xa1e2c781dd050e 0xbca2adc1f704a9 0x183427a458f812a)) (q (w 0x1432316c51309b6 0x1452328c5b1056e 0x121a1b8c37106e6 0x80a243c07f00f6) (w 0x125a101c28700ba 0x20c26746538046 0x195e04184f88cab 0x14fc11a857f0bc5))) (q (q (w 0xc9e14383270b76 0xcfa2f1c08309d1 0x1944269433f81f6 0xc8426845b18b62) (w 0x196619085028ca3 0x196e266819909dd 0xa1c041856f0a75 0x20c03d84ae8adf)) (q (w 0x133c15d84f8895f 0x197e1a982028cbb 0x13fa1f5c3eb087d 0xa1c2cb443f8106) (w 0x9640d784868b2f 0xabc26c448780ee 0xc5c18e8518855f 0x5fc0ba85388a33)))))))) (q (q (q (q (q (q (q (w 0x5e41244175850e 0x1034144841d00e2 0xa1c0ba8205082a 0x1be143806e82eb) (w 0x752039c28700e5 0xa1c12341d5850e 0x1c61438070848f 0x81203ac28700e9)) (q (w 0xa1c1004205850e 0x92614382488403 0x76a0ecc28703b1 0xa1c0eb41db850e) (w 0x81e143820683af 0x60a29cc2870ab1 0xa1c0c24183850e 0x61e1438186830b))) (q (q (w 0x149a1d5c2870755 0xa1c2d24527850e 0x14fe143853e8ab3 0x15ca1dbc287076d) (w 0xa1c2d64573850e 0xf9614383e48b4b 0xdba1ccc2870731 0xa1c23f436f850e)) (q (w 0x16b614385ba88ff 0x12022a2c2870a89 0xa1c2df4481850e 0x158e14385628b77) (w 0x177a2dfc2870ba5 0xa1c2a045d3850e 0x166e143859a8a83 0x150a2b2c2870ac9)))) (q (q (q (w 0xa1c1744543850e 0x1196143846485d3 0xe821cac2870729 0xa1c21143a1850e) (w 0xf1e14383c68847 0xa8a1d3c287074d 0xa1c02842a3850e 0x11e6143847880a3)) (q (w 0x7321b4c28706d1 0xa1c31841cd850e 0xe76143839c8bbf 0x188a318c2870c69) (w 0xa1c3254623850e 0x14f6143853c8c6b 0x92a321c2870c85 0xa1c0b1424b850e))) (q (q (w 0xa1e14385c082c7 0x7622e0c4130a89 0xddc265464b8816 0x198e26382f10cc3) (w 0x8422bcc57903b5 0x8c039466580be 0x21429180708ccf 0x85c1244085809e)) (q (w 0x13c03846698326 0x6fc01b833c8cd7 0x19b6144836e806f 0xe641f1846d0601) (w 0xc061bb812306de 0x165a337c57f0b59 0x1d2338c34b036a 0x6d410345798af2))))) (q (q (q (q (w 0x103e20782068ce7 0x131233ac383097d 0x6a433a43818702 0x82233bc1890702) (w 0xdf42644679844e 0x19f633c86748cf7 0x178414e83f10811 0xd9c1b281470882)) (q (w 0x19dc25c43f184b6 0xd7c19d867a8813 0xb7433a824d0cc2 0x19ec186809285bb) (w 0x198416e80d701b2 0x1302049c675049a 0x82425e844104de 0x79433181f50976))) (q (q (w 0x102416c829d049a 0x24c33082ad0986 0x9ba049c67b0cea 0x2e408b40d78506) (w 0xfc426040bf817e 0x130c25d80d7097a 0x131c04981e50812 0x19e433a867b03ea)) (q (w 0x19842b486750cc2 0xb8c331867a8127 0x12ea049c3810126 0xa6426140d983ba) (w 0x23401f849883eb 0x105414484890952 0xd8c0da815b0402 0x8b4109867b0cc6)))) (q (q (q (w 0xfe01184bd0cc2 0x101c103806d03b5 0x11841fb83f90b12 0x56c1b28363028e) (w 0x23406b848e811b 0x6bc011848b036a 0x24c01f82510322 0xfe1c0867b0cc6)) (q (w 0x23624885c90531 0xb0412881af0046 0x236160808c849b 0x23406d86250985) (w 0xfc126824f0046 0xfe1c080930cc2 0x9640d780230911 0x19d41c08093007e))) (q (q (w 0x198433e809301b2 0x19841138674807f 0x8b4243408d8412 0xe0404986610cea) (w 0x1dc049867504aa 0x7d415684c281b7 0x51c02e8240849b 0x56c06b80d90982)) (q (w 0x24c3308367049a 0xe0433d80db007e 0xfe204808d097a 0x76a046c3990bb9) (w 0x5841584093836a 0x7ac2c483a907de 0xeac10a8217039e 0xe542a085ad0a8a)))))) (q (q (q (q (q (w 0x8c403840db869e 0x844104804d0426 0xc7c00e80db097a 0x7d415c80d9031e) (w 0x36e0d484bf0322 0x63c0f5801d0bfd 0xa4c14a801701b2 0x70c21d83a90bae)) (q (w 0xe542a085ad0a8a 0x131c18c825b0692 0xb6426182c50b16 0x12fc06d829d055a) (w 0x15540c8803f0982 0x62406b81ad0352 0x36e15c84f8802f 0x155a0b0c5690591))) (q (q (w 0x7d6240808d0726 0x76a118c40b03b5 0x5f6103807502fa 0x91a0edc5c506dd) (w 0xf5424042418432 0xdcc1cc8470848f 0x10d2126c343053e 0x3bc136424f8146)) (q (w 0x9461fe854481df 0xbb2136c15b040d 0x124185823b065e 0x115c20384150796) (w 0xd72137c1b50822 0x2b42cc42838cde 0x1c42ec8011000a 0xf3c2a283a90ac6)))) (q (q (q (w 0x7ac1f742938b5a 0x192c2a241e783ce 0xb6615e8147055b 0x190a16ec34d0731) (w 0xd1c14142ed856e 0x6842c342838246 0x1ec234419d833a 0xc2e01f85ac8343)) (q (w 0x13ba123c247052d 0x5bc195429780ba 0xc7407185ba861b 0x8ec2bb85e68657) (w 0xd0e18c84c68677 0xa0c1ac81c70609 0xc161cc846d0246 0x1c20c5c1ad0315))) (q (q (w 0x3f407f811f0652 0x23423c8289008a 0x6b601f836f0756 0x11d408a811d0711) (w 0xa040e9434980da 0xd242b183e503a7 0xfc1b7838701c2 0xc3605e830c81c3)) (q (w 0xd26012802701c1 0x4ec0d6811f01fe 0xfc1cc83d90272 0x3d40858136835b) (w 0xd3e01f809d0142 0xa1a1afc3bf0161 0xd342634363807a 0x8b4044825686cb))))) (q (q (q (q (w 0xe0629684f686e7 0x24a1f8c31b098d 0x181c2764093828e 0x16440eb43f789e2) (w 0x19b42a643f985b2 0x73610c81cc8813 0xb42208c0d70989 0xab20a8c14d02a2)) (q (w 0xb9c0e842ad87e2 0x16242bf81150406 0x153402e83a3079e 0xd1c09442038432) (w 0xfc61bb85e68253 0x9aa120c3750481 0xdf4163426b856a 0xdd61898622858f))) (q (q (w 0x19c21bec3830add 0x1ec04244358636 0xb6618f82d8810b 0xfda19dc3770675) (w 0xd3410143f78c7e 0x92e1c1824a8407 0xc9a0bac36702e9 0x163431a43278706)) (q (w 0xc061a3830086cf 0xf6409cc03f0271 0x9aa1c1c0730a42 0xde41ba426b8626) (w 0xa0e1bb828286eb 0xbb2126c2b30499 0xd0c1fb42ed86fe 0x3b609380ec86ef)))) (q (q (q (w 0x1272093c2bb0985 0x19143164379807a 0xfde02e84cc86ff 0xe52136c05d04d9) (w 0x142a040c0810336 0x14942fd44418642 0x154c1fd84fb09fe 0x1186081851487f7)) (q (w 0xfc21a9c3530811 0x86426d44098206 0x11c6091832688d3 0x1422234c4690999) (w 0x752243c4d9057a 0x48c1b041d5828e 0x48c071851a86c3 0xd92245c1170232))) (q (q (w 0x12425d44f185e2 0x14961a384ca8a37 0x2cc1de44f189e2 0x14b608a8113002a) (w 0x5822a9c16f0acd 0x12a20b0c58d050a 0x18322abc07b045a 0x48425545678b82)) (q (w 0x15de03d84a88adf 0x150224ec1010939 0xe721a1c50f0686 0x9a2029c0530242) (w 0x1502052c0a5013e 0xff40c3426983da 0x162e03f8492830f 0x197a2c8c07f0911))))))) (q (q (q (q (q (q (w 0x137a2d6c1b504de 0x137e31f85450a82 0x174c1ca82cd0505 0x17161e681128b83) (w 0x172615a832103b5 0x76c29f832f045d 0xb2c1ac422f868a 0x84c104432f826a)) (q (w 0xc5c06b84c88bb3 0x130218bc3210982 0x19742b345dd8642 0xc122b3c4f9099e) (w 0xf04172830588be 0xa7c09282950b36 0xdbc1c383a707aa 0x1786091824d0566))) (q (q (w 0x3da182c3c10609 0x3741f8842300ce 0xdbc1e583e301fa 0x17411140dd8246) (w 0x38c21e819f0252 0xf04182841907de 0x5ac091836f070e 0xb4a0cfc0dd0506)) (q (w 0x166c2f082e508ba 0xf541c98125052a 0x71c1b78387074e 0xa0c0b58123049a) (w 0x1572092c2b3053e 0x3fc0b5812502aa 0xe4c1eb805105a6 0x71c1b783e3074e)))) (q (q (q (w 0xa7c1418123049a 0x29c28440518566 0x71c16083ef04ee 0xa7c1418123049a) (w 0x96c13f41258566 0xf54092813d0bae 0xc141e08283074e 0xacc1608371053e)) (q (w 0x1592092c0d1019a 0xdc40288125033e 0x9340e3863b0582 0xacc14f82830246) (w 0xb041b880dd0a22 0x37628882b30c76 0x1cc03780210501 0xb3431084648043))) (q (q (w 0xd410341258596 0x151420980570ac6 0x4a42b8866a806b 0x6dc021817c8253) (w 0x93407481da8087 0x14ca074c3c10256 0xedc2b5821f033a 0x4ae2f4812307c2)) (q (w 0x158c0ed810d07c9 0xc54134413d807e 0xc4417b824c82fb 0xaec1288180833b) (w 0x67e11682548303 0x71e19a813305ad 0x946091833f07e1 0x161a134c1e10ccd))))) (q (q (q (q (w 0xcaa10bc215042e 0x8c26c427f85aa 0xdec2994283892a 0xb3601e84988597) (w 0x1732169c2850971 0xe64211859708da 0x36216ac03f068e 0xcb206cc1c903ee)) (q (w 0x4d40838109054a 0x4d61f783c1007e 0xba20e4c07f091d 0xa9601f81b505ee) (w 0x10a172c05d0899 0x5040c1404380ae 0x38c07e852c8283 0xfc09d43058142))) (q (q (w 0xcb601f85328277 0xce219bc03f066d 0xfc1994339807e 0xcd601f83348667) (w 0xd72168c03f05a1 0xfc1ac433f807e 0x92601f8248868f 0x4da1acc03f06b5)) (q (w 0xfc16b4137807e 0xd6e01f858485af 0x149a1aec03f0755 0xfc29f4371807e) (w 0xeae01f844486f7 0x16a21e0c03f07c9 0xfc22443d7807e 0xe6601f839887cb)))) (q (q (q (w 0x11fa1b7c03f06dd 0xfc2a24445807e 0x113601f84808893 0x16ea183c03f060d) (w 0xfc2b1445d807e 0x11fe01f848288cb 0x1502073c0e7098d 0xfc2a14481807e)) (q (w 0xba601f82e88907 0x131a1cac03f0729 0xfc211430f861e 0x149e01f85b88847) (w 0x11e2151c03f0545 0xbc42634479807e 0xda601f836885e3 0xe72263c03f0bbd))) (q (q (w 0xfc317439d807e 0x138e17184e28a5b 0x141a299c03f0c61 0xb8c26b450785c6) (w 0x14fe171863289af 0x18f21b3c03f06cd 0xfc29e454185c6 0xa1e01f82868a7b)) (q (w 0x165a28cc2e30a31 0xb8c1574543807e 0x151601f8668855f 0x23221ac03f0869) (w 0xfc0d0408d807e 0x21601f80848343 0xa4a195c03f0655 0xfc1b14293807e)))))) (q (q (q (q (q (w 0x7d601f81f486c7 0x91a16cc03f05b1 0xfc16e4247807e 0xfc17183f885bb) (w 0xb8c01f82ac87f3 0x73601f81cc855b 0x18fa0a8c03f02a1 0xb8c287455d85c6)) (q (w 0xdde17183768a1f 0x14a076c03f01d9 0xfc0ed4053807e 0xd8601f836083b7) (w 0xd4a245c2e30915 0xfc1a14353807e 0xb8c1b2434385c6 0x158e01f856686cb))) (q (q (w 0x17022b2c03f0b91 0xfc0404567807e 0x14601f80508103 0xcba117c03f045d) (w 0xb8c26f432f807e 0xfc01a42e3807e 0x3a601f80e8806b 0x5f2095c03f0255)) (q (w 0xfc0c0417d807e 0x71e01f81c68303 0x9fa128c03f04a1 0x2cc09c403f807e) (w 0x3c41c4811f0222 0xe1c1f180ff01fa 0x113412d861e8223 0x137e091834684ff)))) (q (q (q (w 0x19213fc31904fd 0x9d4106406180c2 0x38c1e040658622 0xeb42a983468ae3) (w 0x11122a9c2f70682 0x161618d85f5080e 0xf6c2cbc57f068d 0x83e114820e8b53)) (q (w 0xe522adc0890ab5 0x8421a2c219068a 0x20c25f45b9809a 0x11f623e81dc8b77) (w 0x116c21c80ef0611 0x3f407f83b1071e 0xec608181da81df 0x10e619a8531026d))) (q (q (w 0x49a2e0c62909b2 0x40c21c41278ad2 0x3dc30e80f48873 0x155e2ab84ae8b93) (w 0x5560aa81450a3d 0x4da28fc62b09fd 0xfac15345cd8206 0x11b412842a784ba)) (q (w 0x15fc185425187c6 0x16121f5c2b30b42 0xa7c13f45858aba 0x177e1e182f284ff) (w 0x92a2b6c56d0275 0x8222f0c10303da 0x103a02fc05f0452 0x13da207c52900ba))))) (q (q (q (q (w 0x8c422440db81b6 0x139e273851c8463 0x179e27782b509d5 0x139a1b2c3650ae1) (w 0x139e19a833905ee 0x1c20a0c1410309 0x119202dc02500b6 0x2320c2c49f007a)) (q (w 0x4ea2b8c0d300fe 0x93a291c0710a46 0x93e19c833705f6 0x126201bc03703ad) (w 0x240a5407d80fa 0x8c40f5800f00ae 0x7f42c2835d08ca 0x15e0da831b0696))) (q (q (w 0x9e4133814f0665 0x3c2df833c8297 0x168c2938201040e 0x7ae0da81ef03d2) (w 0x85a100c1ed0595 0x65c02d827988ea 0x1124240837b0752 0x85c0a781808597)) (q (w 0x15ec037414f848a 0x7e4053418181ee 0x2641c5424583ba 0x1242db80f90c22) (w 0x11241fe8140867b 0x38c0c041418322 0x69a1a5c31d052e 0x11d41ff805b003e)))) (q (q (q (w 0x69e10a821707d2 0x752031c0630959 0x7f42c241d5863e 0x83618c820c842b) (w 0x19210bc2b504fd 0xc6404940658566 0x9fe18a82a48127 0x52a152c3150bc1)) (q (w 0x15f42e0414b8626 0xffe27184e6862b 0x1712074c2b301d1 0x126609b83d901c6) (w 0x1122273c31d01cd 0x10cc22645278632 0x3da106c20d0632 0xb9e081833705ce))) (q (q (w 0x182c043856d0659 0x15842f44087805a 0x57e0af85f28633 0x45219bc4750711) (w 0x119200ac113002a 0x4e2078c42301e2 0x115c07741158bf2 0x23412d811f0866)) (q (w 0x174c23c844d088a 0xc742c9850d078e 0x40401e834a8273 0xf3c1488118889b) (w 0xef208cc3a3081e 0xd4c08f82918022 0x38c18e84230656 0x382207c0fd01fe))))))))) (q (q (q (q (q (q (q (q (w 0xf641e580af069e 0xa8c1b7832b06a6 0xc7428282ab0272 0x916122834f8a1a) (w 0x91408f80ad0931 0x1294277834d0a1a 0x12ec1a58045089a 0x91607182970c1e)) (q (w 0x1312061c0c304e1 0x84c21a434b85a6 0xacc15d834a889b 0x11f623e84ba8933) (w 0x31625c80c5031d 0x11f6232804908f9 0x130406282bd00ba 0xd4426444a58186))) (q (q (w 0x130418f83130976 0x12f406184a50627 0x77c25d43518c9e 0xec2f882cb094b) (w 0xaf422483a9050e 0x12f406184c1018a 0xd4425f83210c9e 0x39a190c0c30982)) (q (w 0x193c19080690656 0x130406282bd0156 0x17c2dd40698186 0x13421443218422) (w 0xea403483210422 0x130406282bd0892 0xec0ef43518186 0x84c232837b0ac3)))) (q (q (q (w 0x12ec1088209009a 0xaf4034832106a2 0xd4606180c50982 0x12fc02fc05f0421) (w 0xd4603484e706a2 0x131413a85d90841 0x15a426484bf053a 0x1494278805f0532)) (q (w 0x3141908351059e 0x1a603480c30982 0xb3e104822b0cc9 0x844026832100e1) (w 0x31415e84490752 0x30c27380690982 0x84416785248423 0x51c0c384488423))) (q (q (w 0x153a0c3c2bd063e 0xaf42ee84490752 0x1a406184c1018a 0xc7e108864f097a) (w 0xc4c091805d0739 0xd9a190c4c1057a 0x4c40f281fb035e 0xe7412a82570912)) (q (w 0x17403b807d00fe 0x8b422483a90a9a 0x14c25483210996 0x12fc26082bd0626) (w 0x84425e864f063e 0x2ac06180c500d2 0x118c2f5833880a7 0xadc27740698786))))) (q (q (q (q (w 0xf40c040c3899a 0x186415e86388627 0x414189431f88d2 0xc4e0088002820b) (w 0x1732082c0e30209 0x9e2190c43d0abe 0xea42b5805b0466 0x4c0dd83f484f3)) (q (w 0x136c23485af0a86 0xe520ddc4490826 0xff40c9818302ce 0x9c11c41678892) (w 0x119403881a700e2 0xb2c0f885868307 0x11241d4805b08ea 0x65c0cc8182834f))) (q (q (w 0x112420983a90326 0x27406a4183863a 0xf1c20d811d023e 0xc741b242398b9a) (w 0xd4604184f68673 0x7721b3c0830a01 0x48c1d0439d83ca 0x37606e851c87eb)) (q (w 0x13ea06cc0d900f9 0x3642dd44218106 0x11a617b84de81b3 0x17ba197c32f0669) (w 0xb541178601032e 0x8641a2844703a2 0xc2c2bf84c70246 0x1192117c39907b2)))) (q (q (q (w 0xe2c1af42d583c2 0x7640a6832c868b 0xcb6110812d03ce 0x14f21afc0270bf9) (w 0x149a170c48105c2 0x2424144df8a1e 0x38c07c4483800e 0xe34309815489cf)) (q (w 0xb9c0eb41558b3e 0x75e2978391080e 0x24007816b006d 0xd741bd840b029a) (w 0x13a422482ad08ca 0x2610a855d05c6 0xeea01bc447094d 0x13a20a6c09b0716))) (q (q (w 0x4bc182416b80ba 0x139a156c23b042b 0xab40d642e38092 0xc2c1e784cf0092) (w 0xa6a173c36f0796 0xae4288405380a6 0x8541f843058a12 0xf3c1cc83d90ba6)) (q (w 0x17c427a44a78616 0x19c226825289cf 0x1dc2fb823103ca 0x6d418d84490816) (w 0x94e09183208463 0x124214805702d5 0x157418d84490752 0xacc28940578976)))))) (q (q (q (q (q (w 0x15cc24a444d8a2e 0x149e2ed85c88a4b 0x5de1ca81770409 0x14f61658475029d) (w 0x11241d4805b0a22 0x157c11981a68abf 0x1c42b5854502ee 0x69e23284490752)) (q (w 0x13fc2a2c0e30471 0x1742e58569034e 0xea418585890582 0xdbc1e583e30892) (w 0x147a2afc5190aba 0x1c4232817704f2 0x14022b6c4490752 0x1742b684ff0812))) (q (q (w 0xf8c18585890abe 0x157e28c855d06de 0x93c26e81e504d1 0x173405d83650472) (w 0x6b4081823301c6 0x9842af84e909e6 0x11242b583a90582 0x118c1b783cb07c6)) (q (w 0x93e2ae85190732 0x11a413f80bf054d 0x195c0ac856906ce 0x6d402e826d040e) (w 0x36425d85e3087e 0xf3c1608261049e 0x1464185857f0b12 0x12ea127c0e70aba)))) (q (q (q (w 0xec02e842903c6 0x146414384490752 0x48c21e42698aba 0x79411b427f8a3a) (w 0x9642c4840b0426 0x6bc185844904ae 0x36425d859109c6 0x93c2ae826900ee)) (q (w 0x5d211bc4bd01ce 0x93e1b584ff0a3e 0x8da134c03b0949 0x2742934127824e) (w 0xf2409d82f3054f 0x47c08e827907c2 0x38c08183210302 0x1741b6836b02ea))) (q (q (w 0x5d4129850082eb 0x174093824f00ba 0x15e20bac23704c2 0x9bc103817f02f6) (w 0x10fc0da805d0092 0xdac0ba80d90976 0x132a0bac23706da 0x132402e83210246)) (q (w 0x16b42644127824e 0x16440d782570426 0x49c03b80d90976 0x49e25e80e702ea) (w 0x3820bac01d031d 0x11408f809d015e 0xc841e3832b05e6 0x134c314828706a6))))) (q (q (q (q (w 0xdbc1e583f709b2 0x12fa0bdc55d0a32 0x7940c481910902 0x1574130805703ba) (w 0x15a40bd82850a32 0xe7425d417f824e 0x136420484da846f 0x14640ba8352849f)) (q (w 0x14641b783e3049e 0x5fe2ae812702fe 0xf5a137c1270971 0x6a40f184bf0076) (w 0x7740f281890322 0x38c024811884f3 0x17427f85110a8e 0x40c3074119836a))) (q (q (w 0x4640dac05d01c6 0x17413c84bb050a 0x5fc2ae826f0ad2 0x136412984da8233) (w 0x5d42a6426f87ee 0x17413f83d30752 0x6d60da84ba84f3 0x25408180690835)) (q (w 0x7740f280e304e2 0x9bc13c81b500d3 0x49c0bf836d0232 0x14c4199411981ce) (w 0xb6c06482730bd2 0x5fe17b831105be 0x14bc2f485a70665 0xd1c23b847307c6)))) (q (q (q (w 0xc44091817f053a 0x46425e417f85ee 0x6d61ce84dc8233 0x1644093818b0971) (w 0x34419b41198232 0xa1c08f811d0022 0x108c22e81ad06a6 0x146428a80e3056e)) (q (w 0x464262412780ba 0xa1c0be826884df 0x9bc15b819905da 0x4642ae81270a32) (w 0x344070417d8972 0x1141a983c7004a 0xc840c082b7023e 0x160c27f84fb01c6))) (q (q (w 0x46402e817d099e 0x5f625e85190aba 0xf2c1cb858f04e1 0x49c13782b706d2) (w 0x156a138c1190aba 0x126c26d84bb045a 0x414129860f0ade 0x136431480e30642)) (q (w 0x5f428c805d04e2 0x68c29c4105897a 0x33c1d7417d81a6 0x124c1a985230766) (w 0x474015801d0516 0xc840c78245023e 0x98414b851508c2 0x146408281730232))))))) (q (q (q (q (q (q (w 0x9c60ba85228347 0xa9411bc2370495 0x34c1384273891a 0x146402e810304e6) (w 0xae015818e81a7 0x15740d184c901a6 0x40c11b40d3820a 0x13cc27784e9054a)) (q (w 0x14642ae811901a6 0x38c166818081a7 0x16ca082c1dd03ee 0xe5c08284bb01c6) (w 0x12f4069805d0a32 0x14cc09883c081a7 0xadc25c410581c6 0x124271805d020a))) (q (q (w 0xce2098c0d90976 0x4c406184f30206 0x157408c826f0092 0x30e06980d90976) (w 0x30c069802b0aa9 0x4660d5858a8057 0x4c603f81ab0911 0x39c01580c301a6)) (q (w 0x30e1c781e68057 0x922069c2b30985 0x4b20c0c1930442 0x92403782330bfa) (w 0x5e401385210ad6 0x17a41c183d907c2 0x97401c418f8246 0x9f430d84368073)))) (q (q (q (w 0x68e022838a8327 0xc60188059057e 0x620f3c2cf0055 0xbc0c0839b016e) (w 0xe7c2b584750226 0xf7c1f08059079a 0x17a4292838307b2 0x38c0cd80850246)) (q (w 0xd3424a82830a3a 0xbc0b882488033 0x17f41cf856b07de 0xf7c1f081f303e2) (w 0xdc409d8087008a 0x125c30581030a46 0xac42168038805f 0x4fc1f783ed0806))) (q (q (w 0x6041198059043e 0x15fc2b58071075a 0xf6c1f0852108a6 0x48c17b85e907b2) (w 0x63a017c34d005e 0xbc329825300da 0xd3428c8019078e 0x5402a81a28033)) (q (w 0xcec09182bf079a 0xf1c1ec80e304a6 0x1364127862909b6 0xac0fe82610032) (w 0x11d40104019869a 0xf4c1c483a9005f 0x32c1a6821501fa 0x1141a24039819e))))) (q (q (q (q (w 0xe419d842b010b 0x32c292805900aa 0x1254141851d01c6 0x18242ca85c8810f) (w 0x77c1d540b78776 0x11405b838b00b2 0x156425d803b0082 0x40c06580cf047e)) (q (w 0xd34130849701c6 0x2cc30d80b6819f 0x15d423d80a302ae 0x38c08184390856) (w 0x984067812305ee 0x64043834d0a32 0x2de14581e70582 0x40c129806d0675))) (q (q (w 0x6404380b70ca6 0x2de14581e70582 0x129c12980310675 0x21c05b862909b6) (w 0xb0414582610032 0x660f3834d0a32 0x70c0ab857f0aa5 0x11ec21c803187b6)) (q (w 0x38c20481290aea 0x160c011812305ee 0x13fc267848d0a02 0x79c00c834d0a32) (w 0x64a00cc02b03fa 0x11ec21c81f30146 0x522043c2f70aea 0x9240e280b9032e)))) (q (q (q (w 0xa41db835b06c2 0x15fc2b581130302 0xf6c1f0804d079a 0xa2c2f4811507b2) (w 0x2de09180e3069a 0x11b405e8029067d 0x85407e83cd01aa 0x48c1a6828b0142)) (q (w 0x2cc0424029809a 0x154014842b0676 0x2dc071828b00b2 0x87c12e846a8053) (w 0xe34124842f080a 0x9401381790082 0x115c038806f0852 0xf4c1e883a90ad6))) (q (q (w 0x7f4253802904fe 0x14741a685190516 0x4b2014c4d901c6 0x1140f9806f871a) (w 0x15d423d805900aa 0x48c17b82530676 0xa41a681030996 0xb0400c802d059e)) (q (w 0xc200cc2610056 0x15d421c847b009e 0x48c17b82530812 0x6427f85010b06) (w 0x7f428c834d059e 0x4740ed40198056 0xe1c22a8215076a 0xdbc18580cd01a2)))))) (q (q (q (q (q (w 0x145407182b7035a 0xfa014c519069a 0x17540b38025077a 0xcc40ed81a1023a) (w 0x33406882a90b6a 0x7d410983d90896 0xe5416e81f303e2 0x13140cc82b705da)) (q (w 0x7f413085190052 0xd3400c802b0516 0x129a014c4b906aa 0xd3428a851d056e) (w 0x48c043402d8a32 0xd342308517016e 0xc6145802d0a32 0x76c071811d0a4d))) (q (q (w 0xf2c06680d10206 0xc415b836f078e 0xa2c1308519005a 0xa41a680190056) (w 0xf6c1618596805b 0x48c1278315094e 0x135429f82af09b6 0x641458029005a)) (q (w 0x3442934029869a 0x17340d6811f023a 0xf641e5858301c6 0xadc18882dd06de) (w 0xa427d84ff099e 0x661308019069a 0xac014c2cf061d 0x3441a440198032)))) (q (q (q (w 0xadc0d6835d019a 0x5cc062829a805b 0x12419d40198032 0x1240eb40318a02) (w 0xac02f8018807f 0x189c2c840198b76 0x17c00c408580ee 0x13c21e40198056)) (q (w 0xdbc0ed83870b56 0x199401540b98a32 0x132c15d8470818b 0x12e426484bf0986) (w 0x143c01580c50456 0x1402062c2130032 0x20c11582bb07ea 0x10fc25786570caa))) (q (q (w 0x640158213018a 0x12d40718484818b 0x314104802a819f 0x47c08e82a6818b) (w 0x1241b2412985e6 0x138c25d813f8b06 0x9423a417181b2 0x17542c3866b0b4a)) (q (w 0x606056811282f3 0xfa034c31100d1 0x143c188844503da 0x12ec09f80690976) (w 0x64264831100d2 0x63e07185b6827f 0xcfc0b682a10185 0x30e23b84250492))))) (q (q (q (q (w 0x107c00e818d0401 0x7b4071803f047e 0x12ec0f383970062 0x4fc1b684c900d2) (w 0x62c0624031818a 0x5c201fc0310aaa 0x20c01f84fb0566 0xc600c80310cae)) (q (w 0x13c09080f10341 0x1ca01fc39907b2 0xc40144069808a 0xd7c23240318056) (w 0x1041c6407386ba 0x15da039c073008a 0x2e2042c0850452 0x12dc25c84c30576))) (q (q (w 0xc40158229044e 0x94a05cc0190a1e 0x1324265820b009a 0xc401580b90cf2) (w 0xc205cc02b0052 0x2e605c817305a6 0x316230810301b9 0xd92053c0b9014d)) (q (w 0x3642a880c50b62 0x118c19740b98cf2 0xbdc091857f07b2 0x8ec22683c50786) (w 0x2e408c80dd06ca 0x12ec0248551018a 0x19e4042850f01b2 0xac00c8031014e)))) (q (q (q (w 0x13a200cc02b0052 0x173c33940298ac6 0x69a015c55d09d2 0xc6224841300ba) (w 0x8c040816702f1 0xddc11c823305f2 0xf6401884f309d6 0x11241d48399083a)) (q (w 0x143c22284570722 0x1332011c0e30a0e 0xc600c82c902f6 0x5ac27f85cb0471) (w 0xf6407180310046 0xe4422483a90732 0x141c28782c9088a 0x1042cc40238032))) (q (q (w 0x47c04b809902be 0x106c12d813d023a 0x12c425985ab0b9a 0xe441cc83d9019e) (w 0x38c1b78387088a 0x12ac283850f007e 0x8c01f82090456 0xb24287830b0876)) (q (w 0xd5400c85070ad2 0x31c19540238582 0x12425282e08063 0xf1c09e80c90076) (w 0x130201fc1030a1e 0xb1401f40818572 0x15a400c85070992 0x3841638002807f)))))))) (q (q (q (q (q (q (q (w 0x10405680af07b2 0xa1c19582a30906 0x13fc27b80db06a6 0xfc274816b09f2) (w 0x8c0b980190a0e 0x8e16785690a1e 0x1574279812709b1 0xca40188070807f)) (q (w 0x47c04a800b013a 0x106c064813d023a 0x2e1e381030b9a 0xf6401180e3007e) (w 0xe4422483a90732 0x64283855d088a 0x4408f83448063 0x1419585330082))) (q (q (w 0x14ac02e8353007f 0x157422483a909e6 0x38c00540858a0e 0xea41cc83d9010a) (w 0x157422283910892 0xa42005c0190a0e 0xcac17d80cd01a2 0x13ec1a983fb078e)) (q (w 0x2c274816b09fe 0x64283839908c6 0x16342ae828b0046 0x2e16780230032) (w 0x8c00582ab0061 0x14b407040318032 0xcac05680af0006 0x1741a980450082)))) (q (q (q (w 0xf6427985110a56 0x143c22483a90732 0x2562308244810b 0xcac03880af0005) (w 0x11402084c30652 0x3dc06680d1023a 0x38c1e381030b9a 0x5cc042809502fa)) (q (w 0xea41cc83d90062 0x143c22283910892 0x141c011800b0556 0x6cc2c340038032) (w 0x50c2eb8035070a 0xa42e7815f04da 0x143c2248413099e 0x340ba84f909d2))) (q (q (w 0x13ec2e3835300ca 0x5ac27c84ff09ee 0x10c4001838109d2 0x143c185843b088a) (w 0x141c011800b0556 0x1472001c2cf0032 0xa042e5400b894e 0x26404e80d50712)) (q (w 0x173420d811d023e 0xf1c204850b01c6 0xf64160824f0016 0xe4422483a90732) (w 0x141c0018541088a 0xc32011c0190516 0x1e41ac83470212 0xbdc09183f10ba6))))) (q (q (q (q (w 0xc6081847a8053 0x48c24382f70a82 0x40c04340358c32 0x19609182bd016e) (w 0x38c13183c30835 0x93c268831507b2 0x48c01a831f00ca 0x186424384e505ee)) (q (w 0x150400c85070046 0x2a011c2c10006 0xca2005c28b0a82 0xb1c065811d008a) (w 0x15142e682ad0916 0x2c14d83c70156 0xe441cc83d90516 0x141c1b78387088a))) (q (q (w 0xb0400185410032 0x54c0b281628017 0x90412481d10026 0x104c2b5846d0a76) (w 0x80c13f83d3079a 0x1504279862b00ba 0xd628e812302e6 0x15fc08b85ed067d)) (q (w 0x1961ec83db079a 0xf3423685d9067d 0x1941f885e9042a 0xa6414d829d0156) (w 0x150428e8123006a 0xc26540358516 0x21e02e8252810b 0x10e41ec82630bbd)))) (q (q (q (w 0xbdc27581030812 0x141c04280870246 0x8c00580350032 0x84414d400b8006) (w 0x5ac129400b8016 0x2c001850109fe 0x1942c183f08047 0xa6414d829d0156)) (q (w 0x2c28081230046 0x129a005c0030a82 0x129a011c5070c9a 0x141c1d840358bce) (w 0x8c2c6812300cb 0xc2a080190996 0xa52005c00b0516 0x352011c0ad0542))) (q (q (w 0x164043c389005e 0x284011827f01fa 0x76c1d483870876 0x96c1b7830b0ba6) (w 0x1424288830509be 0x48c16085410a0e 0x64001800b010a 0x55c022806e812b)) (q (w 0xcec23d805900aa 0x40c12984390c06 0x214091809505ee 0x6400185410a0e) (w 0x92c2b083fe80df 0x185c07181030782 0xe64231851d0a2e 0x4b2042c5070556)))))) (q (q (q (q (q (w 0x256074829f08a2 0x142428885150b42 0xaac1cc846d0896 0x29e092850c8133) (w 0x14141f3825b0295 0x87c05e80a7033a 0x1e419383470442 0xfc4050809905ee)) (q (w 0x10c404281230ba6 0x11141ec846308da 0x141c03782ab0732 0x2c00185410032) (w 0x175c0df83e680df 0x1e40a580ed0142 0x10c421d81db0742 0xba41ec846308da))) (q (q (w 0x111418581230ba6 0x36c28082f70546 0xe0427c84ff09ee 0xc2a0800b00de) (w 0x91a001c0190a0e 0xc24085829502d2 0x47c1c7844308be 0x2e2228457023a)) (q (w 0x2c051809d0419 0x1be12d81db011a 0x91c00280130715 0x434085846500e2) (w 0x23c22f830901ca 0xea408e811f071e 0x4e22284570892 0x132a03cc2cd0475)))) (q (q (q (w 0x6bc00d40858ad2 0x2241b9867900c2 0x1e200dc4a9045a 0x141c030c4450722) (w 0x48408180910036 0x6426480030236 0x141c1cc83d90b9a 0xb2200dc4c90032)) (q (w 0xc00c801b050a 0x18200dc4cb010a 0xdd426240618206 0x22412a84c103ca) (w 0x40c03084a9045a 0x132400185cd0242 0x141c1cc83d90036 0x6c2c684cb0032))) (q (q (w 0x132200dc34d0032 0xe641ec846d0052 0x6c1a080190a0e 0x4da014c28b0582) (w 0x170c0bf40618b52 0xaf416940798682 0xc00c80290982 0x48c1a080648053)) (q (w 0x19600d80190992 0x6a403c82130061 0xbdc09180650592 0xc00c80290992) (w 0x129a014c01b0682 0x99a018c3410516 0xbf41f7827702a2 0xfac12680e90bae))))) (q (q (q (q (w 0xc4288829f04b6 0xe4c21983d50142 0x48c1d385d303b6 0x141c28485150c9a) (w 0x1e608180318682 0x105c02e804f0445 0x55c0a483e9017e 0xf3429783350586)) (q (w 0x70c1ec83dd02de 0x180c1f8847b00c2 0x48c032854b00f2 0xd04014803105ee) (w 0x141c00182430036 0x37c14940038032 0x6e23284230066 0x9406880cd01c1))) (q (q (w 0x11d40884029835a 0x11941b78571003e 0xe00180e68063 0xb52019c3a900e1) (w 0x7aa030c44703ca 0x51c0218093008e 0x102c1fe83a908fe 0x5c2032c4490826)) (q (w 0x139203cc0030106 0x155403c86470316 0x1e600180830032 0x216284809309e5) (w 0x14dc04981230aa5 0x191404281ef03d2 0xfdc1fc81e5033e 0x12ec03b8067095a)))) (q (q (q (w 0xe64236808300f6 0x3642a484490816 0x70c035814080cf 0x24c021847f0462) (w 0x13cc26c8147086a 0x102c1d484bb0a12 0x3642a484490826 0x1ee00c84c08087)) (q (w 0x12ec03d80650979 0x19c02180d90a92 0x64001834d00f2 0x17425e40438972) (w 0x84c302848880cb 0x36425d8077086a 0x10c03284bd00fe 0x1302021c0790006))) (q (q (w 0x722032c4b9057a 0xd2a033c0650356 0x19403382b502e6 0x6403c804300cb) (w 0x7bc23340438006 0x1ac013802505b2 0x36425d8207030e 0x5642278306804b)) (q (w 0x118c2a182050362 0x10b422484130732 0x752033c42708b6 0x16fc012844f03fe) (w 0x102c1fe842d00ce 0x12ec0a384490826 0x16fc012406781b2 0x12ec0a3860d02b6))))))) (q (q (q (q (q (q (w 0x1c135402581b2 0x7bc0e5807508ce 0x16ec0014075839e 0xd5c09984fc80f3) (w 0xcba042c53506ea 0x8f2044c1070606 0x574035804702aa 0x104c1fe802505b2)) (q (w 0x6dc22284310892 0x12e2023c0d90976 0x150c10280470312 0x22c12c821303ca) (w 0x15dc03b8591035e 0x3642a484490826 0xdd409982d680d7 0x67c12b81e50322))) (q (q (w 0x22e13a8077045a 0xff4012806704bd 0x18542e384490826 0x131413a808b09b6) (w 0x112c2bb80d90976 0x9622284310732 0x132402e806b0989 0xc021807900f6)) (q (w 0x1d402340678032 0x36425d819502ba 0x9d41d483990896 0x8142a184450862) (w 0x9425c84490826 0x1ec264805d00d6 0x3642a4804300f2 0x11e03380190006)))) (q (q (q (w 0x7bc09180890269 0x11c10e821b010a 0x118c22583d90976 0x1ac012839908da) (w 0x19c021807900ba 0x3642a4807b0992 0x125a012c0190006 0x1fc262808b0356)) (q (w 0x15241cc844b0aee 0x132402e806b01b2 0xc021807900f6 0xf92023c0250032) (w 0x1524180814503de 0xb441ab81c680cf 0x86c04281ef034a 0x1fc25d8067043a))) (q (q (w 0xe64231844b0106 0x9d40b980d90a92 0x1ac01280470232 0x1e402184c900ba) (w 0x12f400c800300f6 0x6403c864f00ca 0xe03c805f0006 0x5ac0c2402581ae)) (q (w 0x7e418e84810087 0xa5c0c184d4808f 0x14014405f8cb6 0xc74016806586a6) (w 0x19e26784e909f6 0x196c02b819900bd 0xb9a035c4f104c2 0x104c035816b0056))))) (q (q (q (q (w 0x77425d831b0892 0xae012800309e2 0x196c02f83630c91 0x7e418e8043063a) (w 0xac012800309e2 0xc6c02480088087 0xac0f280430976 0x10640b382248013)) (q (w 0xb403981c300da 0x17418e8481072a 0x11a015c06300b2 0x2427881dd03ca) (w 0xac14b40438006 0xc6c22483a90852 0x15e02b84cc808f 0x12ec02b804700cd))) (q (q (w 0x13c41aa80090086 0x2601282610006 0x14ca021c0d10275 0x11e14b85170246) (w 0x191418e806508c9 0x174299405789ea 0x33402281d280bf 0x6b401681db01a2)) (q (w 0x15c091831d0a66 0x136c091805e80af 0x240238057099a 0x26012800309e2) (w 0x1a2021c0ff0085 0x240734027804e 0x294005801a8013 0x96c218843b00de)))) (q (q (q (w 0x135c26984450616 0xc278832509a2 0x17e12d801280af 0x122c07a80c90ba1) (w 0x136c071840f035a 0xd4c02e801d00c2 0xdbc1c384450722 0x18e25384f4803b)) (q (w 0x8bc273801d0975 0x17400284c70376 0x15a4031828706a6 0xc7422483a90516) (w 0x77c176401d89e2 0xc278801d098a 0xee18e82870076 0x47408f80110b31))) (q (q (w 0x10c21e832b0082 0x174002803b09aa 0xe641ec828706a6 0x13c418e836f070e) (w 0x1c2008c003003a 0x13bc01380290056 0xea401a865b099a 0x146a013c31d0892)) (q (w 0x7401382870022 0x2400184f1063a 0xb2008c0e70516 0x53c165401d836a) (w 0xe2c08f83bf0162 0xcac21e804108ea 0x18402b805b02ee 0xd4c21480050976)))))) (q (q (q (q (q (w 0x104c1d4805d050e 0xc741b783870892 0x12f4160800309e2 0x47c014834e804f) (w 0x1741b78387087a 0xc741a98287000a 0x10c02f843c800b 0x1426884d509a6)) (q (w 0x17421484bb00c2 0xea41cc83d9064a 0xc741b783870892 0x741a1400589e2) (w 0x13ac32d84cd09de 0x13c418e8027000a 0x1600880090006 0x105420681e504a1))) (q (q (w 0x56c10c85af06fa 0x13c432c86510882 0x16c29e401d80ba 0x104c28984db06fe) (w 0x112414380610752 0x17427882f1003a 0xea417884e6803b 0x12ec27081cd0892)) (q (w 0x1425e84f1003a 0x12fc00480030022 0x144a004c2cf000b 0x7e40254011894e) (w 0x160200ec1e303ba 0xbd4060402785ea 0x10c04a402985d6 0x532015c5670ba6)))) (q (q (q (w 0xdc24f402d813e 0xd60f281f906f2 0x8ec02a802d01f1 0x1c016c31d01c6) (w 0x8ac2ab400f801e 0xbac0e081bc806f 0x8842ce403b85de 0x70419e85a1037a)) (q (w 0xddc1778023021e 0x11b4071825b042e 0x10ec22284570722 0x17402a80590616) (w 0xe64225829f08a2 0x9ec28f837a8097 0x7841c481e5006a 0x2bc175847501d6))) (q (q (w 0x38c195825b016a 0x111422b84310a66 0x142a01ac465007a 0x12a201ec4eb00c2) (w 0x17402784bd041e 0x13e23e804d809a 0x12ea014c50f0051 0x67c2bb405581b2)) (q (w 0xfc038405780ee 0x10a40038328807f 0x1f202dc3f305c6 0x15e02b805f83f6) (w 0x1141c48281007d 0x23409e80bb023a 0xfe1b78289046a 0x136091804d0a65))))) (q (q (q (w 0xf2c0ed81290119 0x1861a680e306de 0x1304262802b0985 0x112c1ec84cb097e) (w 0xfca015c2ab0732 0x12ec1b7828902ea 0xc740154063863a 0x96c01183088057)) (q (w 0xb407e845901c2 0x10a42db828100b2 0xf2c144804907e6 0x38c185843b06de) (w 0xb618e844508ae 0x14c1a682cf0055 0x13b402e840e8057 0x1272032c31d007e))) (q (q (w 0x1594054805d03f2 0xbac00982f50036 0x115c071832504b6 0xf640218355088a) (w 0xc4a00dc31d0732 0xcac0188041008a 0x13ac29b85290a9e 0x1941b782890036)) (w 0xc741cc83d90086 0xc6029834d0556 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,248),(2,1008926177123745824),(4,1139533864852373536),(5,4036603681261196691156858124618363694410604584),(7,93695994230659318517252111),(8,623992506461816156326340673568),(9,168800327153902538893043468518217822306336),(10,1414197357230571531),(11,1139547611097399503),(12,2031847),(13,23112771409781411427754273559874401845886113865760),(14,2040023),(16,1752057487357558801),(17,109412398910642002558992429),(18,1974503),(19,1121514517064523893),(20,7505118023555179703240625411080242),(21,8855473106454880084000),(22,2474751112015608362537336889933830),(23,1752057487357517834),(24,344407132413706353720341197314565754961952),(25,235847391854606),(26,23021148768185905823691108125326162696353733672986),(27,139103053766689),(28,34760528280396334140366858),(29,61483650561591430526908328545414955026),(30,343042845583282432191975879982538717134874),(31,2474746160255451216518136298012704),(33,175929444081696),(35,9298239996914668798062),(37,2609483935223700146199385176594526592738009115),(38,123703447674990),(39,1013376994287403040),(40,309521886486593379490519744560),(41,235),(42,704545),(43,139104932864033),(45,6288255114502043890551161885098016),(47,136904298930209),(48,4353949575832586879008),(49,7896138775748481499168),(55,4036603681261196691156858124618363694746107936),(64,15435948139),(67,708135554312868811098665779210),(97,4817131124338972461539180823841383072728940576),(105,15704399983),(107,16712081639),(109,1053968771675185248),(110,9298276034508116377713),(115,114),(119,33801217365467994118905085543252117894315815411756),(130,36876591447822017784659990),(138,517946945717927962),(149,117270416625535002922450961),(152,15101190177),(156,594281945518953517280141901856),(176,139103657795695),(192,11585104776272036642861),(197,16174932113),(199,170432020537400),(206,4612231017211802509372),(236,12618104419557713690646),(257,37783175050993310567235598),(266,11585104780673170219057),(294,4612217506962676211772),(308,5973393431),(320,26105569286),(324,3547423),(331,131956025983003),(341,131957100691567),(354,15705358447),(356,128658297176175),(369,1396180763389124646),(370,1414199010659098674),(376,16980582514),(377,170432020283430),(389,228706606825582),(395,1974391),(396,37783433138754615494656032),(406,67797768039999965063014956391899332630),(414,6287839166346169826016269944635402),(419,14020088513050675347516),(424,126458870415393),(435,138553498501153),(439,237502699847790),(451,3547451),(452,213308745809960),(455,224853617901608),(456,3449143),(460,227057339383918),(468,3514655),(476,3186983),(481,3383607),(485,3547447),(486,3383611),(504,175930249510944),(505,157236001505294),(512,3187027),(515,3449175),(520,16711999600),(528,131956428636193),(532,157236001505306),(536,3449191),(541,3416427),(542,172631043571738),(546,230905630081134),(553,3383667),(554,3416435),(555,3449203),(567,1135035764393869423),(570,26105536522),(572,4501537039218326765600),(588,15100403819),(632,2039931),(656,3383583),(665,63229301063706),(667,126458467762203),(697,562977442956976142),(701,2547999),(717,563014831989735466),(720,14020088508102268911676),(728,131957100494959),(731,170430141235250),(732,1794075),(733,1835041),(734,1666395090623094871),(745,563014831989719072),(750,1884279),(753,123159932780577),(754,136901546647641),(756,175930249445408),(760,157236270391328),(795,1053968771272532058),(800,16913350779),(802,138553095847963),(811,128657893703713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2333052,get4 s2333052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2333052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xa5c037812f0a65 0x10ec282850d0272 0x14c1a682ab0616 0x6c27c4041863a) (w 0x5cc1a6803109ee 0xd5402982ab0082 0xb4276401b864a 0xfcc17185f1000e)) (q (w 0x104021801b0976 0xf2c144839907b2 0xd3418e82ab06de 0xc1aa832500a6) (w 0x12c322401b8056 0xc74029834d006a 0xb429b803c805b 0x13a2016c34d063a))) (q (q (w 0x18a018c50105ca 0x440238031005a 0xc74155836f070e 0x38c0158053069a) (w 0xaac01580050036 0x164082400580a6 0xdbc1e58049067a 0x6e18e80e300aa)) (q (w 0xbac185843b0046 0x115c12d82ef0372 0x154071831d088a 0xd9c01b80288057) (w 0x38c2de85e30056 0x15432b835104b6 0xaac2228457000a 0x1618e8053069a)))) (q (q (q (w 0xa61a6831d009d 0x12016c05b0975 0xc602982ab0052 0x1401ac0570005) (w 0xac26540058062 0x1415584c30982 0x16029834d0062 0x1241f9800f0851)) (q (w 0x62007c31d05c6 0x12ea00ec005003a 0xf2c144801d001e 0xc74130834d06de) (w 0x64002401d800a 0x7402980d28057 0x76002802b0822 0x15c00c40318b76))) (q (q (w 0x1600e80050062 0xc74262819d01b9 0xd9c09180530cae 0x16da00cc005003a) (w 0x93417f80510266 0x48c1b783cb00aa 0x10840718367063a 0xd3432b8019064a)) (q (w 0x6600e800500a6 0x1684109805f04a9 0x130c26284cb0246 0x1dc00280190056) (w 0xc741cc846d003a 0x1082002c053069a 0x16c200cc6570566 0x7400280190262))))) (q (q (q (q (w 0x130a002c0e700a6 0xfc27c40198932 0xbcc030809700de 0xc2c21d836f0796) (w 0x47c0fc802c803b 0x128c0048479002e 0xe1c1e58289042a 0x3fc08080fd06de)) (q (w 0xc942788317003a 0x1416083550006 0x604077402b80a6 0xe1c12d8013005b) (w 0x115c071843106de 0x5a009c0ff088a 0x3c25d800903f2 0xdbc1e582890942))) (q (q (w 0x13c418b801d0202 0xb041aa8003064a 0xac0098053000a 0xd541608053003a) (w 0x13c40028317064a 0x2c01640098006 0x10c41b7838704b6 0x115c071830b0876)) (q (w 0x39a005c0ff088a 0xc00280d70012 0x2402982c48013 0x2401280048013) (w 0x240b080290013 0xb04208800305e2 0x63a004c003000a 0x154191836f0796)))) (q (q (q (w 0x4e00184f10012 0xb04009800b06a1 0x13c41928355000a 0x195c02a83230006) (w 0x195c040800900a6 0x2401a800900a6 0xc208800305e2 0x72004c0050582)) (q (w 0x4e1cc83d907e2 0x21a005c00b0a15 0x174c2cd80150166 0x3f407f800b0246) (w 0xa2416080110026 0x38c192836f070e 0x14c0048641000a 0x18da005c0030bba))) (q (q (w 0xf34172843d0b72 0x48c32083f107b2 0x14c071800908de 0x3e4134812a8023) (w 0x14841e1802f05c6 0x17a408a83d900b2 0xca009c0e30246 0xe41e98059003e)) (q (w 0x17940954015842a 0x1484229802f05d6 0x4c1ec805904ca 0x124400a85e9022a) (w 0x3ec07181230a06 0xd1c01384ba8027 0xea41c8846d001e 0x44c1e983d1079a)))))) (q (q (q (w 0xae4071828d051e 0xcb406181d8801f 0x101c20e82030076 0x4003800d08aa) (w 0xe8c1d285210512 0xee420080210136 0xc62000c389071e 0x1e09180ad0196)) (q (w 0x607180f30001 0x11d4140801f0ae5 0x15ec010400d808a 0xe24000800d01f2) (w 0x1284247800f000e 0x38c09180130572 0x3fc08080fd01f6 0xc002818b0022))) (q (q (w 0x2432085dd08de 0x2c06d80530592 0x6e400d400180a6 0x96c01182eb05de) (w 0x195c02a836706a2 0x10ec22284570002 0x2432085dd0616 0x36a001c0e300a6)) (q (w 0x14c00080030106 0x402684ca8003 0x402980190012 0x2802501ce) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h95 h97
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u27 := (R u97 (R Z4037 u91 91) 97)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have u32 := (R u97 (R Z4066 u96 96) 97)
  have good : Claims4 f s2333052 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2297,Z3697,(R u1 Z9 1)⟩,⟨(R u15 Z786 15),(R Z2673 u50 50),Z3884,(R u15 Z786 15)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2977,Z4140,(R u32 (R u27 Z1400 27) 32)⟩,⟨Z1979,(R u63 (R u32 Z3273 32) 63),Z1979,Z1979⟩⟩,⟨⟨(R u15 Z305 15),Z2343,Z3762,(R u15 Z305 15)⟩,⟨(R u18 Z981 18),Z2762,Z3934,(R u18 Z981 18)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R u63 (R u27 Z3036 27) 63),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨Z2029,Z3460,Z2029,Z2029⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R u63 (R u15 Z2402 15) 63),Z3816,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1120 82),Z2859,(R u97 Z4092 97),(R u82 Z1120 82)⟩,⟨Z1751,(R u63 Z3125 63),Z1751,Z1751⟩,⟨(R u34 Z2125 34),Z3546,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),Z2594,Z3854,(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R Z2910 u119 119) u128 128),Z4118,(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1872,(R (R Z3226 u125 125) u128 128),Z1872,Z1872⟩,⟨(R (R (R Z2221 u99 99) u111 111) u123 123),Z3618,(R (R (R Z2221 u99 99) u111 111) u123 123),(R (R (R Z2221 u99 99) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3721,(R u1 Z101 1)⟩,⟨Z816,(R (R Z2699 u100 100) u114 114),(R u97 Z3905 97),Z816⟩,⟨(R u32 Z1412 32),(R Z2991 u50 50),Z4156,(R u32 Z1412 32)⟩,⟨(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),Z3321,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨(R Z323 u23 23),Z2359,Z3769,(R Z323 u23 23)⟩,⟨(R u82 Z1011 82),(R Z2778 u50 50),(R u97 Z3948 97),(R u82 Z1011 82)⟩,⟨(R u29 Z1510 29),Z3075,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2045,Z3465,Z2045,Z2045⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z2459,Z3824,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1182,Z2869,(R u97 Z4100 97),Z1182⟩,⟨Z1764,(R u63 Z3135 63),Z1764,Z1764⟩,⟨Z2170,Z3578,Z2170,Z2170⟩⟩,⟨⟨(R u15 Z726 15),Z2616,Z3866,(R u15 Z726 15)⟩,⟨(R u18 Z1303 18),Z2933,Z4124,(R u18 Z1303 18)⟩,⟨(R u34 Z1911 34),(R u63 Z3237 63),(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2226,Z3635,Z2226,Z2226⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3737,(R u1 Z206 1)⟩,⟨(R u82 Z906 82),Z2716,Z3913,(R u82 Z906 82)⟩,⟨(R (R u29 Z1468 29) u31 31),(R u63 Z3019 63),Z4160,(R (R u29 Z1468 29) u31 31)⟩,⟨Z2011,Z3333,Z2011,Z2011⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z2388 63),Z3787,(R u1 Z417 1)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z2802 u102 102) u114 114),Z3955,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 Z1618 32),Z3091,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2065,Z3491,Z2065,Z2065⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2482 u111 111) u128 128),Z3831,(R u15 Z622 15)⟩,⟨(R u32 Z1200 32),Z2880,Z4108,(R u32 Z1200 32)⟩,⟨(R u34 Z1802 34),(R u63 (R u29 Z3139 29) 63),(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2180,Z3593,Z2180,Z2180⟩⟩,⟨⟨(R (R u15 Z748 15) u31 31),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3875,(R (R u15 Z748 15) u31 31)⟩,⟨(R u27 Z1344 27),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z4130,(R u27 Z1344 27)⟩,⟨(R u34 Z1923 34),(R u63 Z3265 63),(R u34 Z1923 34),(R u34 Z1923 34)⟩,⟨Z2235,Z3651,Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z2332,Z3749,(R Z272 u2 2)⟩,⟨(R u27 Z937 27),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),(R u97 Z3927 97),(R u27 Z937 27)⟩,⟨(R (R u29 Z1473 29) u31 31),(R u63 Z3029 63),Z4165,(R (R u29 Z1473 29) u31 31)⟩,⟨Z2019,Z3341,Z2019,Z2019⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z2396 63),Z3800,(R u1 Z426 1)⟩,⟨(R u18 Z1083 18),(R u63 Z2817 63),(R u97 Z4080 97),(R u18 Z1083 18)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z3096,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2080,Z3498,Z2080,Z2080⟩⟩,⟨⟨(R u29 (R u15 Z632 15) 29),(R (R Z2486 u111 111) u128 128),Z3842,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u87 Z1215 87),Z2897,Z4112,(R u87 Z1215 87)⟩,⟨Z1854,Z3199,Z1854,Z1854⟩,⟨Z2195,Z3614,Z2195,Z2195⟩⟩,⟨⟨(R u15 Z778 15),Z2655,Z3880,(R u15 Z778 15)⟩,⟨(R (R u27 Z1367 27) u31 31),Z2968,Z4136,(R (R u27 Z1367 27) u31 31)⟩,⟨Z1968,(R u63 Z3269 63),Z1968,Z1968⟩,⟨Z2259,Z3683,Z2259,Z2259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2299,Z3703,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2678,Z3885,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2978,Z4153,(R u32 (R u27 Z1401 27) 32)⟩,⟨Z1982,(R u63 (R u32 Z3274 32) 63),Z1982,Z1982⟩⟩,⟨⟨(R u15 Z309 15),Z2351,Z3763,(R u15 Z309 15)⟩,⟨(R u18 Z983 18),Z2767,Z3935,(R u18 Z983 18)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R u63 (R u27 Z3037 27) 63),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨Z2031,Z3462,Z2031,Z2031⟩⟩,⟨⟨(R u15 Z525 15),Z2435,Z3817,(R u15 Z525 15)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2860,(R u97 Z4094 97),(R u95 (R u87 Z1166 87) 95)⟩,⟨Z1752,(R u63 Z3126 63),Z1752,Z1752⟩,⟨(R u34 Z2128 34),Z3572,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨Z671,Z2601,Z3858,Z671⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2912,Z4121,(R u29 (R u27 Z1248 27) 29)⟩,⟨(R Z1875 u33 33),(R u63 Z3232 63),(R Z1875 u33 33),(R Z1875 u33 33)⟩,⟨(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3619,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2324 u101 101) u105 105) u111 111),Z3722,(R u1 Z102 1)⟩,⟨Z818,Z2700,Z3908,Z818⟩,⟨(R u29 Z1452 29),Z2992,Z4157,(R u29 Z1452 29)⟩,⟨(R (R (R Z2008 u101 101) u111 111) u119 119),Z3325,(R (R (R Z2008 u101 101) u111 111) u119 119),(R (R (R Z2008 u101 101) u111 111) u119 119)⟩⟩,⟨⟨(R u87 Z336 87),Z2365,Z3771,(R u87 Z336 87)⟩,⟨Z1023,(R Z2779 u50 50),Z3949,Z1023⟩,⟨(R u32 Z1513 32),Z3081,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2046,Z3467,Z2046,Z2046⟩⟩,⟨⟨(R (R (R (R Z559 u67 67) u73 73) u79 79) u91 91),Z2460,Z3826,(R (R (R (R Z559 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R u32 Z1196 32),Z2872,(R u97 Z4102 97),(R u32 Z1196 32)⟩,⟨(R Z1769 u33 33),(R u63 Z3136 63),(R Z1769 u33 33),(R Z1769 u33 33)⟩,⟨Z2172,Z3579,Z2172,Z2172⟩⟩,⟨⟨(R u15 Z729 15),Z2619,Z3868,(R u15 Z729 15)⟩,⟨(R u18 Z1306 18),Z2934,Z4127,(R u18 Z1306 18)⟩,⟨(R u34 Z1916 34),(R u63 Z3238 63),(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨Z2228,Z3637,Z2228,Z2228⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2329,Z3739,(R u1 Z207 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2721,Z3914,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R u29 Z1469 29) u31 31),(R u63 Z3023 63),Z4161,(R (R u29 Z1469 29) u31 31)⟩,⟨Z2013,Z3335,Z2013,Z2013⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z2390 63),Z3789,(R u1 Z420 1)⟩,⟨(R u18 Z1077 18),(R u63 Z2808 63),Z3956,(R u18 Z1077 18)⟩,⟨(R u32 Z1623 32),Z3092,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2070,Z3493,Z2070,Z2070⟩⟩,⟨⟨(R u29 Z628 29),(R Z2483 u111 111),Z3833,(R u29 Z628 29)⟩,⟨(R u32 Z1202 32),Z2881,Z4109,(R u32 Z1202 32)⟩,⟨(R u34 Z1810 34),(R u63 (R u29 Z3140 29) 63),(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2186,Z3595,Z2186,Z2186⟩⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z2647,Z3876,(R (R u15 Z749 15) u31 31)⟩,⟨(R u27 Z1349 27),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z4131,(R u27 Z1349 27)⟩,⟨Z1958,(R u63 Z3266 63),Z1958,Z1958⟩,⟨Z2240,Z3661,Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z2335,Z3756,(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R (R Z940 u17 17) u23 23),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3928,(R (R Z940 u17 17) u23 23)⟩,⟨Z1500,(R u63 Z3030 63),Z4166,Z1500⟩,⟨Z2020,Z3372,Z2020,Z2020⟩⟩,⟨⟨Z512,(R u63 (R u15 Z2398 15) 63),Z3803,Z512⟩,⟨(R u18 Z1087 18),(R u63 Z2820 63),(R u97 Z4082 97),(R u18 Z1087 18)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z3111,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2083,Z3505,Z2083,Z2083⟩⟩,⟨⟨(R u15 Z633 15),Z2499,Z3847,(R u15 Z633 15)⟩,⟨(R u87 Z1218 87),(R (R Z2906 u119 119) u128 128),Z4113,(R u87 Z1218 87)⟩,⟨Z1866,Z3200,Z1866,Z1866⟩,⟨Z2196,Z3615,Z2196,Z2196⟩⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z2656,Z3881,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1394,Z2969,Z4137,Z1394⟩,⟨Z1970,(R u63 Z3270 63),Z1970,Z1970⟩,⟨Z2268,Z3684,Z2268,Z2268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z2300,Z3706,(R u1 Z99 1)⟩,⟨(R u32 Z791 32),(R (R Z2696 u100 100) u114 114),Z3886,(R u32 Z791 32)⟩,⟨(R u27 Z1404 27),(R Z2989 u50 50),Z4154,(R u27 Z1404 27)⟩,⟨Z1983,Z3317,Z1983,Z1983⟩⟩,⟨⟨(R u15 Z315 15),Z2354,Z3764,(R u15 Z315 15)⟩,⟨(R u18 Z985 18),Z2768,Z3936,(R u18 Z985 18)⟩,⟨(R u29 Z1507 29),Z3071,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2033,Z3463,Z2033,Z2033⟩⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z2446,Z3821,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z2865,(R u97 Z4096 97),(R u95 (R u87 Z1169 87) 95)⟩,⟨Z1754,(R u63 Z3127 63),Z1754,Z1754⟩,⟨(R u34 Z2131 34),Z3574,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z721,Z2607,Z3860,Z721⟩,⟨(R u29 Z1254 29),Z2921,Z4122,(R u29 Z1254 29)⟩,⟨(R u34 Z1906 34),(R u63 Z3233 63),(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2223,Z3620,Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3733,(R u1 Z104 1)⟩,⟨Z821,Z2701,Z3909,Z821⟩,⟨(R u29 Z1453 29),Z3004,Z4158,(R u29 Z1453 29)⟩,⟨(R (R (R Z2009 u99 99) u111 111) u119 119),Z3327,(R (R (R Z2009 u99 99) u111 111) u119 119),(R (R (R Z2009 u99 99) u111 111) u119 119)⟩⟩,⟨⟨Z353,Z2371,Z3773,Z353⟩,⟨(R u29 Z1032 29),Z2781,Z3951,(R u29 Z1032 29)⟩,⟨(R u32 Z1515 32),Z3086,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2047,Z3488,Z2047,Z2047⟩⟩,⟨⟨Z618,Z2472,Z3829,Z618⟩,⟨(R u32 Z1197 32),Z2875,Z4104,(R u32 Z1197 32)⟩,⟨(R u34 Z1800 34),(R u63 (R u29 Z3137 29) 63),(R u34 Z1800 34),(R u34 Z1800 34)⟩,⟨Z2173,Z3589,Z2173,Z2173⟩⟩,⟨⟨(R u15 Z735 15),Z2620,Z3873,(R u15 Z735 15)⟩,⟨(R u82 Z1323 82),Z2935,Z4128,(R u82 Z1323 82)⟩,⟨(R u34 Z1917 34),(R u63 Z3241 63),(R u34 Z1917 34),(R u34 Z1917 34)⟩,⟨Z2229,Z3639,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2330,Z3741,(R u1 Z211 1)⟩,⟨Z917,Z2722,Z3916,Z917⟩,⟨(R (R u29 Z1470 29) u31 31),(R u63 Z3024 63),Z4163,(R (R u29 Z1470 29) u31 31)⟩,⟨Z2014,Z3337,Z2014,Z2014⟩⟩,⟨⟨(R u1 Z421 1),(R u63 (R u15 Z2392 15) 63),Z3794,(R u1 Z421 1)⟩,⟨(R u18 Z1081 18),(R u63 Z2811 63),Z3959,(R u18 Z1081 18)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3093,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2076,Z3495,Z2076,Z2076⟩⟩,⟨⟨(R u29 (R u15 Z630 15) 29),(R (R Z2484 u111 111) u128 128),Z3835,(R u29 (R u15 Z630 15) 29)⟩,⟨(R Z1205 u23 23),Z2883,Z4110,(R Z1205 u23 23)⟩,⟨(R u34 Z1811 34),Z3177,(R u34 Z1811 34),(R u34 Z1811 34)⟩,⟨Z2191,Z3596,Z2191,Z2191⟩⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z2652,Z3878,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R u27 Z1363 27) u31 31),Z2965,Z4132,(R (R u27 Z1363 27) u31 31)⟩,⟨Z1961,(R u63 Z3267 63),Z1961,Z1961⟩,⟨Z2255,Z3670,Z2255,Z2255⟩⟩⟩,⟨⟨⟨Z300,Z2337,Z3758,Z300⟩,⟨(R u18 Z971 18),Z2753,Z3930,(R u18 Z971 18)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R u63 (R u27 Z3031 27) 63),Z4167,(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2026,Z3385,Z2026,Z2026⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R u63 Z2399 63),Z3806,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u18 Z1089 18),(R u63 Z2823 63),(R u97 Z4084 97),(R u18 Z1089 18)⟩,⟨(R u34 Z1719 34),(R (R Z3118 u123 123) u128 128),(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨(R Z2086 u33 33),Z3521,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩,⟨⟨(R u29 (R u15 Z634 15) 29),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R Z2907 u119 119) u128 128),Z4114,(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1867,Z3201,Z1867,Z1867⟩,⟨(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3616,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123)⟩⟩,⟨⟨(R u32 (R u15 Z783 15) 32),(R Z2670 u50 50),Z3882,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2971,Z4138,(R u32 (R u27 Z1395 27) 32)⟩,⟨Z1971,(R u63 (R u32 Z3271 32) 63),Z1971,Z1971⟩,⟨Z2276,Z3686,Z2276,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2302,Z3719,(R u1 Z100 1)⟩,⟨(R u32 Z797 32),(R (R Z2697 u100 100) u114 114),Z3896,(R u32 Z797 32)⟩,⟨(R u32 Z1407 32),(R Z2990 u50 50),Z4155,(R u32 Z1407 32)⟩,⟨Z1984,Z3318,Z1984,Z1984⟩⟩,⟨⟨(R u15 Z318 15),Z2358,Z3765,(R u15 Z318 15)⟩,⟨(R u82 Z1000 82),(R Z2776 u50 50),Z3939,(R u82 Z1000 82)⟩,⟨(R u29 Z1509 29),Z3074,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2034,Z3464,Z2034,Z2034⟩⟩,⟨⟨(R u15 Z530 15),Z2458,Z3823,(R u15 Z530 15)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2866,(R u97 Z4098 97),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1763,(R u63 (R u29 Z3128 29) 63),Z1763,Z1763⟩,⟨(R u34 Z2134 34),Z3575,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R u15 Z725 15),Z2615,Z3861,(R u15 Z725 15)⟩,⟨(R (R (R (R Z1282 u73 73) u81 81) u91 91) u93 93),Z2922,Z4123,(R (R (R (R Z1282 u73 73) u81 81) u91 91) u93 93)⟩,⟨(R u34 Z1910 34),(R u63 Z3234 63),(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2224,Z3632,Z2224,Z2224⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z2326 u101 101) u111 111) u125 125),Z3735,(R u1 Z205 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2713,Z3912,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 Z1455 29),(R (R Z3017 u106 106) u114 114),Z4159,(R u29 Z1455 29)⟩,⟨(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),Z3328,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119)⟩⟩,⟨⟨Z377,(R u63 Z2385 63),Z3774,Z377⟩,⟨(R u29 Z1043 29),Z2794,Z3952,(R u29 Z1043 29)⟩,⟨(R u32 Z1617 32),Z3087,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2057,Z3489,Z2057,Z2057⟩⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z2476,Z3830,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u32 Z1199 32),Z2878,Z4105,(R u32 Z1199 32)⟩,⟨(R u34 Z1801 34),(R u63 Z3138 63),(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2174,Z3591,Z2174,Z2174⟩⟩,⟨⟨(R (R u15 Z747 15) u31 31),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3874,(R (R u15 Z747 15) u31 31)⟩,⟨(R u27 Z1343 27),Z2938,Z4129,(R u27 Z1343 27)⟩,⟨(R u34 Z1922 34),(R u63 (R Z3247 u31 31) 63),(R u34 Z1922 34),(R u34 Z1922 34)⟩,⟨Z2231,Z3641,Z2231,Z2231⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2331,Z3745,(R u1 Z213 1)⟩,⟨(R u27 Z926 27),Z2726,Z3917,(R u27 Z926 27)⟩,⟨(R (R u29 Z1471 29) u31 31),(R u63 (R u27 Z3025 27) 63),Z4164,(R (R u29 Z1471 29) u31 31)⟩,⟨Z2016,Z3339,Z2016,Z2016⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z2394 63),Z3799,(R u1 Z424 1)⟩,⟨(R u18 Z1082 18),(R u63 Z2814 63),Z3960,(R u18 Z1082 18)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3094,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2077,Z3496,Z2077,Z2077⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z2485 u111 111) u128 128),Z3837,(R u15 Z631 15)⟩,⟨(R u87 Z1212 87),Z2884,Z4111,(R u87 Z1212 87)⟩,⟨(R u34 Z1813 34),Z3194,(R u34 Z1813 34),(R u34 Z1813 34)⟩,⟨Z2193,Z3613,Z2193,Z2193⟩⟩,⟨⟨Z777,Z2653,Z3879,Z777⟩,⟨(R (R u27 Z1364 27) u31 31),Z2966,Z4135,(R (R u27 Z1364 27) u31 31)⟩,⟨Z1962,(R u63 (R u32 Z3268 32) 63),Z1962,Z1962⟩,⟨Z2256,Z3682,Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R u15 Z302 15),Z2341,Z3760,(R u15 Z302 15)⟩,⟨(R u18 Z972 18),Z2755,Z3931,(R u18 Z972 18)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R u63 Z3035 63),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨Z2028,Z3395,Z2028,Z2028⟩⟩,⟨⟨(R u15 Z519 15),(R u63 (R u15 Z2401 15) 63),Z3813,(R u15 Z519 15)⟩,⟨(R u18 Z1094 18),(R Z2829 u23 23),(R u97 Z4086 97),(R u18 Z1094 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3120 u123 123) u128 128),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u34 Z2122 34),Z3524,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849,(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u29 Z1242 29),(R (R Z2909 u119 119) u128 128),Z4115,(R u29 Z1242 29)⟩,⟨Z1868,(R (R Z3224 u125 125) u128 128),Z1868,Z1868⟩,⟨(R (R (R Z2220 u99 99) u105 105) u123 123),Z3617,(R (R (R Z2220 u99 99) u105 105) u123 123),(R (R (R Z2220 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u32 (R u15 Z785 15) 32),(R Z2671 u50 50),Z3883,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2972,Z4139,(R u32 (R u27 Z1399 27) 32)⟩,⟨Z1974,(R u63 Z3272 63),Z1974,Z1974⟩,⟨Z2281,Z3691,Z2281,Z2281⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
