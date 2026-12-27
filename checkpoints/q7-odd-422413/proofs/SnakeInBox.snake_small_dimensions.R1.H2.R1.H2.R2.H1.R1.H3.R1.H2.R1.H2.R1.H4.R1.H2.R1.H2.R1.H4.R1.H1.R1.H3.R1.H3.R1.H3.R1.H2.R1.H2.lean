import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 118211393167559) (lf 62129454063665) (lf 83572547584016)) (node (lf 811043) (lf 123709085573325) (lf 136905573990584) (lf 13825064995)) (node (lf 26941189349415) (lf 123709622509721) (lf 3178789) (lf 1597504)) (node (lf 66524816023593) (lf 62129454243881) (lf 3490135) (lf 16108003440))) (node (node (lf 5033287691) (lf 7047094345) (lf 111830139851395719213367346) (lf 136349106503696)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 14020102025499227553852) (lf 16912449571)) (node (lf 62125695688721) (lf 2072801) (lf 3506479) (lf 15033172035)) (node (lf 35738222026797) (lf 136904835670185) (lf 3506535) (lf 133057014022256))) (node (node (lf 114358941221000) (lf 7315497035) (lf 139104933028083) (lf 128653061865496)) (node (lf 12416524455) (lf 52232775721043) (lf 8658067577) (lf 16643981358)) (node (lf 12081062050) (lf 15101264080) (lf 3350935) (lf 117661569302606)) (node (lf 35737953509409) (lf 62129722712109) (lf 3457393) (lf 35737953509409))) (node (node (lf 1279055281669775372) (lf 1704143) (lf 7986896951) (lf 1875996)) (node (lf 7315234859) (lf 1777753) (lf 3326211) (lf 16912449590)) (node (lf 31339772698647) (lf 1941733) (lf 3162443) (lf 133055269191766)) (node (lf 1646787) (lf 8855504637150434525356) (lf 3506553) (lf 1646787)))) (node (node (node (lf 1105927) (lf 118210990497927) (lf 111225898279995991730552880) (lf 9664118800)) (node (lf 1859747) (lf 132505178595529) (lf 8389615731) (lf 15033172003)) (node (lf 61026049810471) (lf 136904298930389) (lf 3309861) (lf 827456)) (node (lf 101716906541208) (lf 66528037642313) (lf 3440993) (lf 16644874360))) (node (node (lf 42333143965709) (lf 15638012103) (lf 16376553698) (lf 10200924184)) (node (lf 88858040197222780681601030) (lf 47834460741651) (lf 139104597409980) (lf 524334)) (node (lf 91882494582086001678942224) (lf 16980385997) (lf 3359031) (lf 15435874371)) (node (lf 68723570860077) (lf 1925227) (lf 3309929) (lf 138554706460786))) (node (node (lf 936845489248239752) (lf 1941709) (lf 139104664576181) (lf 138548666662936)) (node (lf 15637881001) (lf 48934106488855) (lf 8658034801) (lf 548918)) (node (lf 4094107701) (lf 106994141352965631956762658) (lf 3473729) (lf 126457662455886)) (node (lf 11806492703664302850080) (lf 68727060930605) (lf 3391859) (lf 11806492703664302850080))) (node (node (lf 35736342732817) (lf 53331750412365) (lf 2039929) (lf 16241279004)) (node (lf 90673421238059478307651596) (lf 66526963769431) (lf 3482023) (lf 13825065018)) (node (lf 11437512781245968695318) (lf 108203214782563847118798918) (lf 3440975) (lf 15369764960)) (node (lf 1745097) (lf 7584211047) (lf 3375485) (lf 1745097)))) (node (node (node (lf 2617434119) (lf 127007486173319) (lf 132506990543024) (lf 113259361976336)) (node (lf 1417385) (lf 132505178595473) (lf 8255332411) (lf 15436374118)) (node (lf 11142328842320922066958) (lf 123709622395033) (lf 3309863) (lf 16107044928)) (node (lf 67624059232299) (lf 108807751488355205353373736) (lf 3539297) (lf 131956831289446))) (node (node (lf 43433863553039) (lf 15638143177) (lf 2007157) (lf 10201096216)) (node (lf 126455112851618) (lf 12470512450370236071954) (lf 1056863) (lf 14362001454)) (node (lf 1466419) (lf 6376054863) (lf 3506487) (lf 16107044931)) (node (lf 35738221912093) (lf 109412288176133265261609002) (lf 3457387) (lf 35738221912093))) (node (node (lf 14228553877) (lf 61028331806791) (lf 9298262528114529304756) (lf 442396)) (node (lf 58827831877675) (lf 103367511432038939215151126) (lf 8657969217) (lf 15033172022)) (node (lf 12685058227) (lf 8929260084949279064226) (lf 3178821) (lf 136353267253326)) (node (lf 680003) (lf 139104396091627) (lf 3277173) (lf 680003))) (node (node (lf 53328528744465) (lf 62128917192783) (lf 113643749955258445950943320) (lf 1335342)) (node (lf 15906218155) (lf 66526963769429) (lf 3211535) (lf 1876026)) (node (lf 35737953558581) (lf 128108608643271) (lf 3162451) (lf 133055940280416)) (node (lf 1026937276964864194) (lf 7449960527) (lf 3539325) (lf 1026937276964864194)))) (node (node (node (lf 108862792335495) (lf 8486466154191170060422) (lf 64329148424243) (lf 126453501706256)) (node (lf 1876141) (lf 132506252353737) (lf 68727329366077) (lf 16107462768)) (node (lf 35737416622121) (lf 8265118743802991411352) (lf 3359023) (lf 13825065027)) (node (lf 1414197357230645290) (lf 136904835915977) (lf 3342691) (lf 131957099724906))) (node (node (lf 44531361898509) (lf 12175202411205714526218) (lf 68727597867061) (lf 123155503644696)) (node (lf 3825606697) (lf 7852466261) (lf 974959) (lf 15435874350)) (node (lf 32439284424723) (lf 12987084341976450662432) (lf 3473723) (lf 16643981379)) (node (lf 12685050028) (lf 15839617194) (lf 3342701) (lf 12685050028))) (node (node (lf 47832446984199) (lf 100949364644900102929465358) (lf 8121147479) (lf 13825064988)) (node (lf 90068884532266470469812234) (lf 14497276102) (lf 3195139) (lf 15704342582)) (node (lf 16443154581) (lf 893029) (lf 3293509) (lf 15369683030)) (node (lf 630857) (lf 139104127639725) (lf 3375481) (lf 630857))) (node (node (lf 10625756950164750401552) (lf 53331750395921) (lf 136905641238745) (lf 1335354)) (node (lf 12684992653) (lf 136903762043093) (lf 3391773) (lf 16241279034)) (node (lf 66524816023607) (lf 127008761233574) (lf 3359063) (lf 15436914790)) (node (lf 56630687948871) (lf 7449731119) (lf 3441023) (lf 56630687948871))))) (node (node (node (node (lf 1335431) (lf 127007486189767) (lf 111225898279995991999184976) (lf 9663905808)) (node (lf 1368227) (lf 132505178595533) (lf 1121530463204868280) (lf 13825761358)) (node (lf 61026184060971) (lf 136903762043081) (lf 3195173) (lf 13825065024)) (node (lf 66524816023577) (lf 66527500755017) (lf 3318163) (lf 16241279077))) (node (node (lf 5033517067) (lf 7047159881) (lf 111830139851395719213236274) (lf 138548129792016)) (node (lf 56628540153895) (lf 8855378520966094717072) (lf 16980549869) (lf 16912769148)) (node (lf 62126769446957) (lf 2072789) (lf 3522863) (lf 15033983072)) (node (lf 35738222026781) (lf 8855486620552901755048) (lf 3539303) (lf 136355548954736))) (node (node (lf 936845489248239752) (lf 7315529805) (lf 136905641320661) (lf 131951596797976)) (node (lf 15637749927) (lf 48934106587207) (lf 8658067569) (lf 16912449582)) (node (lf 1482805) (lf 1859683) (lf 3375425) (lf 123159127523406)) (node (lf 11806492703664571351088) (lf 68726792478797) (lf 3482023) (lf 11806492703664571351088))) (node (node (lf 18143888220177) (lf 13960339654) (lf 7986798679) (lf 15435874332)) (node (lf 4094042157) (lf 53332287348821) (lf 3350935) (lf 524346)) (node (lf 65424767508519) (lf 2007269) (lf 3244363) (lf 136353804124246)) (node (lf 1679555) (lf 9298226494919463764140) (lf 3539321) (lf 1679555)))) (node (node (node (lf 1543626759) (lf 127007083520135) (lf 132507057856721) (lf 9664151568)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 8389615723) (lf 15033720928)) (node (lf 11142328842871013457958) (lf 123709622493337) (lf 3326245) (lf 1876032)) (node (lf 136351858458792) (lf 66528037642281) (lf 3473761) (lf 16912449637))) (node (node (lf 13691617421) (lf 14564335817) (lf 134156727894194) (lf 10200989720)) (node (lf 88859811084653856798556166) (lf 63227623530515) (lf 1056891) (lf 548910)) (node (lf 132503030833297) (lf 138553499222220) (lf 3408183) (lf 15436636262)) (node (lf 68723570860061) (lf 59930565173323) (lf 3342697) (lf 138555109113976))) (node (node (lf 3422740499) (lf 1679501) (lf 139104933028053) (lf 286748)) (node (lf 1400875) (lf 52232641470487) (lf 8658034785) (lf 1597494)) (node (lf 7852204085) (lf 106994141370980030466244642) (lf 3506497) (lf 128656685744206)) (node (lf 1597507) (lf 110016382146554406048989228) (lf 3424627) (lf 1597507))) (node (node (lf 53328528777233) (lf 62127843434573) (lf 66528306077785) (lf 16643981340)) (node (lf 11879686315) (lf 53332287348761) (lf 3514795) (lf 14362001466)) (node (lf 11437512781245968597014) (lf 108203214782563847118798886) (lf 3457359) (lf 126458870415456)) (node (lf 1876169) (lf 7584211023) (lf 3391869) (lf 1876169)))) (node (node (node (lf 4764917767) (lf 127008023044231) (lf 132506722107568) (lf 117657408552976)) (node (lf 1482921) (lf 132506252353741) (lf 8255266875) (lf 15704342563)) (node (lf 1450033) (lf 136904298930329) (lf 3162411) (lf 16241279040)) (node (lf 67623924949035) (lf 136905372803303) (lf 3162467) (lf 133056342933606))) (node (node (lf 43433863536651) (lf 14564270217) (lf 68727597867123) (lf 13087473688)) (node (lf 3288670247) (lf 1744981) (lf 1007735) (lf 15033172014)) (node (lf 32439284441139) (lf 1843297) (lf 3522871) (lf 16107724912)) (node (lf 68723839311917) (lf 109412288176132714901618730) (lf 3178861) (lf 68723839311917))) (node (node (lf 47830433718291) (lf 43435743043599) (lf 9298276040562678857908) (lf 475164)) (node (lf 32438747488267) (lf 103367511432038939215052822) (lf 8657838145) (lf 827446)) (node (lf 16443154611) (lf 8929278099347788546210) (lf 3195205) (lf 138552290541646)) (node (lf 811075) (lf 132507057873101) (lf 3309941) (lf 811075))) (node (node (lf 53330676293657) (lf 53331750412305) (lf 113643749955258445950943288) (lf 442403)) (node (lf 12685025453) (lf 66526963769417) (lf 3522833) (lf 15435874362)) (node (lf 66524279136309) (lf 127558852821190) (lf 3277139) (lf 136354475212896)) (node (lf 1630279) (lf 7449960495) (lf 3359103) (lf 1630279)))) (node (node (node (lf 84122371432583) (lf 1646665) (lf 67627683307571) (lf 128652524994576)) (node (lf 1876149) (lf 123709085524113) (lf 14020102025499227619436) (lf 16241680498)) (node (lf 62125695688745) (lf 9150562459341049888920) (lf 3408175) (lf 13826023502)) (node (lf 1414197357163462698) (lf 136904835915945) (lf 3359079) (lf 133056611369066))) (node (node (lf 44532435656719) (lf 12175328511995280900106) (lf 112434528969722038816768052) (lf 10201374744)) (node (lf 7046832169) (lf 1777877) (lf 974943) (lf 15704342574)) (node (lf 63225878470707) (lf 12987084341976450596896) (lf 3506491) (lf 16644595832)) (node (lf 35738222010417) (lf 15772434602) (lf 3285391) (lf 35738222010417))) (node (node (lf 10256777027746147745798) (lf 100949364644900102929432590) (lf 8121147447) (lf 14362001436)) (node (lf 11544125602) (lf 1769687) (lf 3227907) (lf 16107044918)) (node (lf 31339772796967) (lf 958565) (lf 3342661) (lf 126458199326806)) (node (lf 696393) (lf 139104396091597) (lf 3408249) (lf 696393))) (node (node (lf 319523) (lf 62127843418129) (lf 136905641107641) (lf 524323)) (node (lf 15906349229) (lf 119311441764505) (lf 3178785) (lf 16643981370)) (node (lf 66524279136297) (lf 1908841) (lf 3408215) (lf 15704342629)) (node (lf 56630687883271) (lf 1974385) (lf 3473791) (lf 56630687883271))))) (node (node (node (node (lf 1597575) (lf 113812943986823) (lf 111225898279995991999184944) (lf 10939924496)) (node (lf 1400995) (lf 114912858316945) (lf 136904768684216) (lf 14362001443)) (node (lf 61026184060967) (lf 119311441666201) (lf 3227941) (lf 14362001472)) (node (lf 136901614280857) (lf 66527500754985) (lf 3375457) (lf 16242221170))) (node (node (lf 15944059559947) (lf 14027399367) (lf 111830139851395168316571698) (lf 10200776728)) (node (lf 30239724199943) (lf 8855446076609772716176) (lf 16980549821) (lf 442414)) (node (lf 62126769446953) (lf 2072781) (lf 3211569) (lf 1597541)) (node (lf 68723839311931) (lf 9150634525732254580904) (lf 3211625) (lf 138554572243056))) (node (node (lf 114361021636748) (lf 1712333) (lf 136905641320629) (lf 133051108442136)) (node (lf 12416589993) (lf 48934106587159) (lf 8658067553) (lf 475190)) (node (lf 4094074931) (lf 63229100089443) (lf 3408193) (lf 13825253454)) (node (lf 11806492703664571351072) (lf 68726792478765) (lf 3506545) (lf 11806492703664571351072))) (node (node (lf 35736342732825) (lf 1695942) (lf 7986798647) (lf 15704342556)) (node (lf 7315267629) (lf 66526426882133) (lf 3416479) (lf 548922)) (node (lf 65424633258023) (lf 1892455) (lf 3342667) (lf 138552827412566)) (node (lf 1745091) (lf 9298240007367613317292) (lf 3187075) (lf 1745091)))) (node (node (node (lf 2617368583) (lf 127008023109831) (lf 132506990739664) (lf 9664200720)) (node (lf 1384611) (lf 132506252353743) (lf 8389615675) (lf 1876131)) (node (lf 11142328842871013457934) (lf 136903762026649) (lf 3162407) (lf 15435874368)) (node (lf 33539064487979) (lf 108807456308923179341512744) (lf 3490145) (lf 16913309820))) (node (node (lf 43431850270731) (lf 15638077641) (lf 16376553650) (lf 10201022488)) (node (lf 88859811120682653817520134) (lf 63227757748243) (lf 1056887) (lf 1597486)) (node (lf 132503030800529) (lf 6510338135) (lf 3424567) (lf 15704342595)) (node (lf 35738221977629) (lf 59930564976683) (lf 3391851) (lf 35738221977629))) (node (node (lf 5570224147) (lf 1695823) (lf 139104933028021) (lf 1335324)) (node (lf 32438747504683) (lf 47834326425623) (lf 8658034753) (lf 13825065014)) (node (lf 7852236853) (lf 133606435250403) (lf 3522881) (lf 131955220676686)) (node (lf 581699) (lf 110016824868412175078228012) (lf 3506547) (lf 581699))) (node (node (lf 53330676293661) (lf 53331750412361) (lf 66528306077753) (lf 16912449564)) (node (lf 12684992683) (lf 66526426882121) (lf 3547567) (lf 15033172026)) (node (lf 11437512780695877238806) (lf 108203214782563847118569510) (lf 3490127) (lf 128657893703776)) (node (lf 1745101) (lf 7584210991) (lf 3416479) (lf 1745101)))) (node (node (node (lf 13355786375) (lf 7896134315035445444742) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 1876137) (lf 123709085556881) (lf 2072701) (lf 15704809578)) (node (lf 35737416622125) (lf 136903761928345) (lf 3309867) (lf 16643981376)) (node (lf 11585104750433446281258) (lf 132506789404873) (lf 3228003) (lf 136354877866086))) (node (node (lf 43433863536647) (lf 15638012041) (lf 66528306159669) (lf 113259898847256)) (node (lf 3825541159) (lf 5973385299) (lf 1007727) (lf 827438)) (node (lf 63225610018867) (lf 53332287299617) (lf 3359035) (lf 16241279043)) (node (lf 68723839311901) (lf 15839617250) (lf 3244397) (lf 68723839311901))) (node (node (lf 47832447000599) (lf 52232104501263) (lf 8121147507) (lf 524316)) (node (lf 58827831894059) (lf 103367511432038389123694614) (lf 3162371) (lf 1876022)) (node (lf 12685090997) (lf 827491) (lf 3227973) (lf 123159664394326)) (node (lf 1630403) (lf 132507057873069) (lf 3342709) (lf 1630403))) (node (node (lf 53330676293649) (lf 62127843434513) (lf 113643749955258445950812216) (lf 1335350)) (node (lf 11879686285) (lf 66526963769369) (lf 3162391) (lf 15704342586)) (node (lf 35737953558569) (lf 127558852821158) (lf 3293523) (lf 138553498501216)) (node (lf 47834058006599) (lf 7449927759) (lf 3383707) (lf 47834058006599)))) (node (node (node (lf 110511187435657) (lf 7047028807) (lf 63228563054643) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 132505178546321) (lf 114852675792889672658419772) (lf 16643981347)) (node (lf 35737416622097) (lf 1843413) (lf 3440943) (lf 14362001475)) (node (lf 1548349) (lf 136905372803273) (lf 3424615) (lf 136355146301546))) (node (node (lf 44533509529617) (lf 1679437) (lf 112434676543674628493180980) (lf 15369175064)) (node (lf 7046897705) (lf 16443449557) (lf 909407) (lf 16107044910)) (node (lf 63225610002451) (lf 106390194929471083827036192) (lf 3522875) (lf 16912449603)) (node (lf 35738222010401) (lf 1941613) (lf 3375473) (lf 35738222010401))) (node (node (lf 101165338624136) (lf 13960339654) (lf 7986896999) (lf 15033171996)) (node (lf 1417261) (lf 14497276102) (lf 3285391) (lf 16241279030)) (node (lf 31339772796951) (lf 1876195) (lf 3211591) (lf 128657222615126)) (node (lf 696397) (lf 139104396091565) (lf 3424633) (lf 696397))) (node (node (lf 352291) (lf 62128917192777) (lf 136905574121688) (lf 1335360)) (node (lf 15906218125) (lf 123709622509769) (lf 3211553) (lf 16912449594)) (node (lf 66524279136281) (lf 66528037642343) (lf 3424599) (lf 15705350250)) (node (lf 98530627489893313900199942) (lf 62129722695729) (lf 3506559) (lf 98530627489893313900199942))))) (node (node (node (node (lf 13020446854) (lf 127008023060679) (lf 111225898279995991998988336) (lf 9664053264)) (node (lf 1466531) (lf 123709085573321) (lf 1121530463204868280) (lf 14362632278)) (node (lf 25841409253391) (lf 136903762043033) (lf 3260709) (lf 15033172032)) (node (lf 136901614182553) (lf 57731273269289) (lf 3408225) (lf 16643981413))) (node (node (lf 24740957921293) (lf 14564270279) (lf 134706483716275) (lf 10939990040)) (node (lf 56628540203047) (lf 63227757764691) (lf 16980484285) (lf 475182)) (node (lf 62126769446929) (lf 16980386005) (lf 3277107) (lf 1876163)) (node (lf 68723570860085) (lf 9150666052578913616040) (lf 3228009) (lf 136355683172466))) (node (node (lf 114361021636744) (lf 15906513101) (lf 139104664576213) (lf 136349643374616)) (node (lf 15637815465) (lf 52232775720983) (lf 8658067521) (lf 524342)) (node (lf 7852171315) (lf 106993846205060452603936802) (lf 3440961) (lf 15369617486)) (node (lf 11806492703664571285536) (lf 68727060930637) (lf 3359091) (lf 11806492703664571285536))) (node (node (lf 53328528777241) (lf 1712209) (lf 7986667575) (lf 16107044892)) (node (lf 7315365933) (lf 53332287348809) (lf 3449251) (lf 1597498)) (node (lf 11437512781245968695334) (lf 57731273482279) (lf 3359055) (lf 15033213024)) (node (lf 1679561) (lf 7584211051) (lf 3219847) (lf 1679561)))) (node (node (node (lf 4764852231) (lf 118211393151111) (lf 132506990739632) (lf 13087408144)) (node (lf 1417379) (lf 123709085573265) (lf 8255332459) (lf 15435874339)) (node (lf 11142328842871013425166) (lf 136904298930377) (lf 3227943) (lf 15704342592)) (node (lf 67624059232307) (lf 108807751456828358694338600) (lf 3514795) (lf 128658296356966))) (node (node (lf 43431850270727) (lf 14027399305) (lf 16309305522) (lf 10201071640)) (node (lf 92370185240710) (lf 12470386349580669698066) (lf 1056879) (lf 13825065006)) (node (lf 97318323159184) (lf 6510338127) (lf 3473719) (lf 15705071722)) (node (lf 68723839311925) (lf 109412288176133265261609034) (lf 3441003) (lf 68723839311925))) (node (node (lf 5570453523) (lf 44535523139655) (lf 9150688575524852891828) (lf 376860)) (node (lf 58827026571307) (lf 103367511432038939215151174) (lf 8657969249) (lf 14362001462)) (node (lf 12416622771) (lf 8634112179769926238370) (lf 3547567) (lf 133054732320846)) (node (lf 614467) (lf 110016824881924623227781164) (lf 3539315) (lf 614467))) (node (node (lf 35736342700049) (lf 62127843434569) (lf 66527500640313) (lf 376867)) (node (lf 11611234445) (lf 66526426882073) (lf 3383707) (lf 827450)) (node (lf 1515577) (lf 108203214782563297027211302) (lf 3539279) (lf 131956428636256)) (node (lf 1876173) (lf 7449960551) (lf 3441021) (lf 1876173)))) (node (node (node (lf 13356032135) (lf 8486430125394151096454) (lf 1990771) (lf 15369109520)) (node (lf 1482925) (lf 132505178579089) (lf 68727732084797) (lf 16107044899)) (node (lf 62125695688749) (lf 9150593986187843240136) (lf 3457325) (lf 16912449600)) (node (lf 1414197357230645298) (lf 132506789404841) (lf 3309923) (lf 138553901154406))) (node (node (lf 9961593089371192508422) (lf 8560262142083443769480) (lf 68727597867093) (lf 117657945423896)) (node (lf 7046766631) (lf 7852433491) (lf 1007711) (lf 1876014)) (node (lf 63225475784723) (lf 12987084341976450662480) (lf 3391803) (lf 16241942642)) (node (lf 95509714816837451367415836) (lf 129758144512170) (lf 3309933) (lf 95509714816837451367415836))) (node (node (lf 47832446984211) (lf 100949364644900102929465414) (lf 8121147495) (lf 1597468)) (node (lf 58827026554891) (lf 14497276102) (lf 3187075) (lf 15435874358)) (node (lf 16443187381) (lf 860261) (lf 3260741) (lf 14362124374)) (node (lf 1859779) (lf 139104127639757) (lf 3252619) (lf 1859779))) (node (node (lf 10625612834976674545680) (lf 62128917192781) (lf 113643749955258445145505848) (lf 475171)) (node (lf 15906250925) (lf 123709622509781) (lf 3293463) (lf 16107044922)) (node (lf 35737953558553) (lf 127558852591782) (lf 3342675) (lf 15435874405)) (node (lf 56630151028807) (lf 7449927727) (lf 3408255) (lf 56630151028807)))) (node (node (node (lf 2885804043) (lf 5973352521) (lf 111830139851395719213367378) (lf 133050571571216)) (node (lf 1368103) (lf 132506252353681) (lf 14020102025499227619388) (lf 16644333688)) (node (lf 62126769446959) (lf 1843405) (lf 3457327) (lf 14362894422)) (node (lf 35738222026805) (lf 136905372803241) (lf 3457383) (lf 138554169589866))) (node (node (lf 82209907429036952849072140) (lf 5436448843) (lf 112434676557187076642734132) (lf 126454038577176)) (node (lf 11879653543) (lf 2007253) (lf 14093889000144529899614) (lf 16241279022)) (node (lf 92487031319405306755432466) (lf 15101272273) (lf 3277117) (lf 16913031292)) (node (lf 35738221944865) (lf 68727060930667) (lf 3408241) (lf 35738221944865))) (node (node (lf 118759605084296) (lf 13960339654) (lf 7986896983) (lf 827420)) (node (lf 4094009387) (lf 1761478) (lf 3293443) (lf 16643981366)) (node (lf 65424767508531) (lf 1908965) (lf 3342663) (lf 131955757547606)) (node (lf 11953940565911115726914) (lf 132507057627309) (lf 3449251) (lf 11953940565911115726914))) (node (node (lf 417827) (lf 62128917192721) (lf 136905574121656) (lf 1597603)) (node (lf 8707709976289488486540) (lf 136904298930391) (lf 3244321) (lf 548928)) (node (lf 66524816023605) (lf 62129454243913) (lf 3473751) (lf 16107044965)) (node (lf 98531217785703672605851654) (lf 62129722499121) (lf 3539327) (lf 98531217785703672605851654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa23d6c3590799 0x18323d7c121024e 0x1ebe3d78607023e 0x9c41f5832f04ad) (w 0xfa41f587488f63 0x1ed611581f08f67 0x1ede132822504c1 0x1ae23dcc45706d1)) (q (w 0x1af23ddc79107da 0x1eee3dd83e907ee 0x14723dec5f50b35 0x1dca28ec59d0bbe) (w 0x150a3dfc76b06fa 0xa1413047c18bea 0x1536276854c8f87 0x151c3e2c5df0bb9))) (q (q (w 0x1f260e484730f8f 0xdca3e5c1270391 0xc140f847cd869a 0x1f462fa85188f9f) (w 0x1f4e2ee85df0b11 0x1f561be845708e1 0x1f5e27785f3097d 0x11d23ecc5f50bb1)) (q (w 0x16122eec4e70bba 0x17d42f947db8bea 0x1f7e25f85850fbb 0x1ef42ec47e1867a) (w 0x14d62fa85348fc7 0xdbc3f2c4e90b3d 0x1f763ee85d88fcf 0x1f0428c47e9897e)))) (q (q (q (w 0x1f663ec85288a33 0xe9a3f5c1d70769 0x17d42de47ed8186 0x7c23f8c5f30fdf) (w 0x16d23f9c2850516 0xf361e685050bae 0x7223fac0a70215 0x17f425f47f7823e)) (q (w 0x1fe60f982648bfb 0x1e423fdc1a30ccd 0x1ac23fec3e707de 0x1b7a3ffc6c108b2) (w 0x1b3a400c45908ce 0x2006400876308b6 0x200e22b845b0dad 0x200c36f84650f29))) (q (q (w 0x201606a810c9007 0x10a2403c17902cd 0x6940e14809857a 0x47c08585191017) (w 0x10e40d3849c901b 0xe2c202480f8982 0x8ac16e411b8236 0x1fbc2cd4811844a)) (q (w 0x85c14181f08fdf 0x53c0a04217844a 0x205629a85429027 0xc8438b4817832a) (w 0xf4420648198e0e 0x207618384849037 0xed240fc4410859 0xc441a0482187a2))))) (q (q (q (q (w 0x17ac2f685869047 0x209e1468340904b 0x1a414c39d08f9 0x1632415c71f0d0e) (w 0x20be2a5882d8b1e 0x170c2b548318676 0x20ce14c83408ad7 0x14842b6c58f0ad9)) (q (w 0x14b6273852c8a43 0x20d62f585ed0a89 0x1bb241bc5ed0a6d 0x1dd241cc6e309a6) (w 0x20c40e3483b898e 0x1c0433e8006907b 0x1a2c3918006907f 0x1b9c33c80068d17))) (q (q (w 0x77c271855a8cf3 0xa1c0f848418a16 0xd0419483271087 0x211e106825c908b) (w 0x12fa421c31f1085 0xca40f845f98bf2 0x211642283110616 0x2126194832703e1)) (q (w 0x147a3e7c2fb0f9d 0x1524087884b89d2 0xd8c0dc84a8909b 0x213e04c809b06c2) (w 0x214619783310ea9 0x214e383832d0e09 0x1c2c381828103e1 0x7c4346800690ab)))) (q (q (q (w 0x14a62fa85288d1b 0x150a42bc7c708e9 0x216e0b588598a52 0x15f2298c4eb0a61) (w 0x17d42bc457d8bbe 0x1b1a42ec5d90af3 0x1a42fc70508ce 0x17ea33ac6cb0cea)) (q (w 0x147e25f851f0b86 0x13b42914861821e 0x1b3c0bc87628a47 0x119c37048638e0a) (w 0x219e19281f090cb 0x1b4436782e90dbd 0x21ae2bc858490d3 0x1dca436c5ed0bd5))) (q (q (w 0x21be368870702f2 0x13ae275858d0675 0x127a438c31d03e1 0x137429348738912) (w 0x27209fc507027e 0x77a26ec7590d0e 0xd8c25445278aa2 0x1a8c04e468786c2)) (q (w 0xfac38146a38f1a 0x138c28548758e22 0x110424044e38116 0xd741b1842a8a17) (w 0x21e641781c690ef 0x21ee376832d0dd5 0x22a43ec1d505bd 0x20dc29543cd879a)))))) (q (q (q (q (q (w 0x2206220842a90ff 0x71a441c34d076d 0xcb419d4885909a 0x159e2fa8566910f) (w 0x222626384c10e29 0x11f2445c59d06d9 0x134438a488d8882 0x212438b488f8992)) (q (w 0x222a448c7010e16 0xe4c3ad44e789ce 0x133c3b9488b8ebe 0x132c38a48938992) (w 0x13343b948958e0e 0x1af244ac89509a6 0x86244bc6b90726 0xfa4399421983aa))) (q (q (w 0x68c33648998e56 0x1f042f9489b834a 0x198a3e0c4bf038e 0x1be244ec6f30346) (w 0x1b0a44fc6690346 0x1c0a450c64f036a 0x229635488a387f2 0x1022453c37d06d9)) (q (w 0x1ab400347ef8fde 0x1a0c00348a98ce2 0xd8c21446838e36 0x85c20948ab86ba) (w 0xbee17d82da842f 0x22b605f80c30825 0x22be1f783e90f31 0x224c3b784cb0f45)))) (q (q (q (w 0xd7c1b1847e9127 0x8ac11884129163 0x22d627485c09167 0x22de3cc83f30d79) (w 0x22dc1f683e70d75 0x1ac417486c0916f 0x22ee1f9876c9173 0xe5411b48bd8d66)) (q (w 0x84413142378512 0x6ac06a8198917f 0x230e08e81c89183 0x171a462c5df0b95) (w 0x31409748c78bea 0x232e06080b09193 0x712466c1d505b1 0x176423b48cf906a))) (q (q (w 0x234e1b083e291a3 0x23560e28815032d 0x428085e509a9 0x33c06b88d78116) (w 0x236617a847481af 0x5a246dc5ed0b91 0x17642958475058e 0x171c2e484ef09ca)) (q (w 0x1f6423a42c78962 0x108c16582c102d2 0xb0625b84b1058e 0x1c3a163c0d50221) (w 0x972165c79d02f2 0x14640e344e584ce 0x135400045c7821a 0x17742f744d589ae))))) (q (q (q (q (w 0x16fe43685be89af 0x12722eec26704c1 0x10cc21145ef8862 0x5ac3ec847691bb) (w 0x146e2f6851a8fb3 0x5e432345378a6e 0x20540cc48df82ee 0x2c604180b0902b)) (q (w 0x238635281790d51 0x238e3b8832f0e9d 0x2396368832f0d99 0x239e3b9832f0ea1) (w 0x14f2474c28903e1 0x5dc31b44ed89da 0x5f446c453d90a6 0x23ae053836e91b3))) (q (q (w 0xd46044835d06a1 0xb02476c4e90a5d 0xcb43a042c18866 0x5e40e448ef8e86) (w 0x23ce1be847691e3 0x152247ac3d1076d 0x68c46a44e989d2 0x170246ac4b70962)) (q (w 0x21fc0b344e989d2 0x23de09d88d48b83 0x23e638081790e75 0x219a47dc13b0849) (w 0x214447748678646 0x23be42c816890a3 0x146c2e448fd838a 0x172610088668a37)))) (q (q (q (w 0x16c243fc87f0329 0x23b42cf45b18b86 0x12f41b781670b3f 0x23fe09d819691db) (w 0x14ac2d6c5ed0b59 0x1a2c19786829203 0x241614482629207 0x16be2e585df0b5d)) (q (w 0x10322e5c4ed0329 0xef42064907872a 0x1dac19787489213 0x15c62f285709217) (w 0x17942b045518aa2 0x243639d80068ac3 0x1f2a487c31d1085 0x47430e47cb8962))) (q (q (w 0x244e08f89118d7a 0x23ca488c7af1221 0x1282479c4bb0962 0x5f438a4915877e) (w 0x24661018262922f 0x101a48dc20105b9 0x177c2ce491d877e 0x177e10682648b3b)) (q (w 0x1c0c380828710a9 0x247e18f81f090ab 0x7c2490c1ab0ca9 0x80412e49238576) (w 0x104406383a4924b 0xbf40f840c7881a 0x249e16d83a585ee 0x7c2494c20f05bd))))))) (q (q (q (q (q (q (w 0x89c0f8492b861e 0x24be1d282d8925b 0x1c0c18e885504bd 0xb7c38288530662) (w 0x12140ab845090ab 0xc7448f445188fa 0x1c1400382091263 0x1c0413087030662)) (q (w 0x24ce42a867d0e16 0x21c249ac2ef08e9 0x1c044998225048a 0x1a499c8550e16) (w 0x1c1c1978703041e 0x1c0442a893310a6 0xd14387467d8cfa 0x167c0b548538e1a))) (q (q (w 0x3241d1459f86da 0xeea42ac47d0902 0xa3412e49338196 0x18cc3138006926f) (w 0x13bc2f484a08c4f 0x4cc09c88d689df 0x29c3f7836a9273 0x12f425d84b106fa)) (q (w 0x23604680068fdf 0x10aa49dc29903e1 0x9141a0493d8686 0x1d641988746927f) (w 0x2106420808a9283 0x250e38f83310e35 0x251618e831f03e2 0x251e3a583310eb9)))) (q (q (q (w 0x252630983310c21 0x252e35783310d61 0x25363af83310e99 0x1aca1a7c35d069d) (w 0x1c5a4a7c6af065e 0xce24a8c4c509a6 0x9fc19e495390f2 0x255e2c785c492ab)) (q (w 0x10a24acc7cf05b9 0xbac19c495b857e 0x12024aec4b70956 0x722064c47d0192) (w 0x4fc045495f90b2 0x236622d88d8827f 0x11d24b0c1ab0331 0x10cc3eec4bf0fba))) (q (q (w 0x1f7c19c496388aa 0x8b411283768fbf 0x259e17f82da92cb 0x25a626381b50389) (w 0x215e26688570389 0xeba1f1c24907c5 0x25ae24583e7077e 0xcf24b6c3930825)) (q (w 0x7c24b7c2d310d6 0x24aa185c3110616 0xa4c49d492b8612 0x103407b83e28527) (w 0xf7c0f8493b8826 0xed24b8c8b3081e 0x255c2c6497387ae 0xdfc13e840292af))))) (q (q (q (q (w 0x25d6098842c86ff 0x1b0a298c5310b01 0xf5404e497787a2 0x12040648855029e) (w 0x13044bb86bc92f3 0x9c420149778992 0x25f6136833c92f7 0x17da4bfc5f7097d)) (q (w 0x12fc2f5c5eb0bda 0x156e2ad81de8bef 0x12824c0c01706e9 0x102c23e4835906a) (w 0x1aa40d286a68817 0x17cc3ed83369307 0x25e61848978930b 0x13ba2c0c58f0b01))) (q (q (w 0x1aa435385f3034a 0x17ac25044ef897e 0x13b42ff45eb897e 0x66e25f819b130f) (w 0x26262c8854d12d1 0x17fc299c54f0a65 0x5f44c5c4bf02d2 0x1cc3ef498d80aa)) (q (w 0x1a9c24684ee931f 0x264623186c3077a 0x65a4c9c6b3065a 0x163c353853b0356) (w 0x98413383370b1a 0x264c25a83f50d5e 0x4c4361864f0d72 0x1ae24c9c6b3065a)))) (q (q (q (w 0x1aba4c8c32d1322 0xfd4205899584c2 0x264c45c89910f76 0x1acc16d842d0d62) (w 0xc7419182bb057e 0x255c19b440b8d72 0x123435349918806 0x102c1a6895a9327)) (q (w 0x133c49586b28817 0x1ab435b86bd10aa 0x13144bc86b2932f 0xd344cb83d10d86) (w 0x1b042218429085a 0x19c40f6840b12ee 0x9c4203440b8d6e 0x1fa63f487d492ef))) (q (q (w 0x102c4bcc24903e1 0x12fa205c6b70d5a 0xdf43dc47f18fe2 0xdd40608484932f) (w 0x119c35249998736 0x15562aa81de9337 0xdcc1ba80170429 0xdcc3f68378933b)) (q (w 0x267e1c9847c8fdb 0x1a4d0c0750d51 0x268e35686711252 0x25824d2c993097d) (w 0xee406586a7091a 0xcdc2c6858f0a76 0x253c16d827105c2 0x193c36189a30d5e)))))) (q (q (q (q (q (w 0x1ab4205833310ce 0x1aca29dc6bd0d6e 0x1aca29dc53b12ce 0x130c26786c31092) (w 0x1024b0c6ad0d6e 0x18a430380070036 0xcdc44382eb00d6 0x19c42f985f50b0a)) (q (w 0x9c44d2832d0d5a 0x91432782610d5e 0x1ab40f8832d0496 0x118c3dd86bd0d6e) (w 0x1aca2f9c6b90d62 0x1ab40f885f3063e 0x1af44b0853b0d6e 0x17ce43386c28a77))) (q (q (w 0x14ee35b86ad0a76 0x17d6169886b066d 0x7dc2acc55903bd 0xd0c28487b90b06) (w 0x10e405c84290116 0x11dc2048431086e 0x17842d085c50faa 0xcdc1e4858d0b1e)) (q (w 0xdf422b84c91322 0xb6c17081f784e2 0x1acc4d186af129e 0x1ae435a866f0d56) (w 0x1adc35681f1047a 0x14ec36087bb0d7a 0x10bc0a984528b1b 0xc7c2c644538852)))) (q (q (q (w 0x163635b86ad03e2 0x1abc4a588b903ed 0x91418f82610d66 0x1ad433786ab0b1a) (w 0x1ab40f8823d0d72 0x1b043dd86bd0d6e 0x1adc35685f30a76 0x14ee3e9847083ef)) (q (w 0x16362548431066e 0xe422c7c8e10389 0x2de1b4836f016e 0x10422e2c985097d) (w 0x19c412280db01d6 0x15440ef45e18772 0x7c42f081f68aa3 0x7de20586b70d5a))) (q (q (w 0x12022f0c1c70d51 0x261c25f45f3861a 0x1af43dd87e88f73 0x7da3f4c6b908ae) (w 0x1cc35441f7857e 0x36c04b814090d7 0x10b420586710772 0x262419c41f783ee)) (q (w 0x1ee63dc81968ce3 0x1ae435e87bb132d 0x166e3ed859a910f 0x1ec23edc2bb0681) (w 0xdec238494f83f2 0x1ab43ff899d1172 0x83416b49618d82 0x26161c9840c92cf))))) (q (q (q (q (w 0x7dc4c3c34d0769 0x5dc0e441f78816 0xd460eb83509313 0x2ba1a7c089069d) (w 0xd8c22740af8106 0xd4e0448352889f 0x36a10ac1d50429 0x21c0a040db810a)) (q (w 0xf861b083e08283 0xe9a1d1c35f0745 0xd841f243a786be 0x204e043881287cb) (w 0x1f52465c0831195 0xd5c1c647d58992 0x10f61ad843c871b 0x8ea407c48d101d))) (q (q (w 0x73c11c423b839e 0x36603e80d88473 0xe421c7c357071d 0xd6c21f439186ae) (w 0x10ee1ad843a887f 0xf3a054c07b0151 0xd641e543cf86b2 0xac60e882b08797)) (q (w 0x2b2157c1d1055d 0x1ec05540ad80f6 0x7fe0e681fe8157 0xd220fec1cd03f9) (w 0x2041a343498102 0xd2e040834a868f 0x236211bc203046d 0x132408d48d98996)))) (q (q (q (w 0x1a7e34f890c8237 0xb02486c4cf12a9 0x119447642c188b2 0x230624688c091db) (w 0x35a406c4d11019 0xcb44b740d780fa 0x254e269895292ab 0x26422fac32d0be9)) (q (w 0x75410b496f899e 0x2636233898c842f 0x22c6c4cb0b19 0x138400044df89be) (w 0x136626c800089c3 0x22a000c4db0001 0x140c04544db8a02 0x140e282808a8a03))) (q (q (w 0x22a282c5070115 0x145c074408b8a12 0x141e2a981de81d3 0x12fa0efc55703bd) (w 0x17ec25f45098bfe 0x13e62f684f8897f 0x13ca074c5c301d1 0x17942c944f38a9e)) (q (w 0x13d62f284f48a2f 0x144a286c5e50a19 0x179c26c45138bca 0x14062f3850089b3) (w 0x1652283c5e70a0d 0x175c287454f8bae 0x154e2eb85a68a1f 0x140a000c5d70001)))))))) (q (q (q (q (q (q (q (w 0x175c2aa45038bae 0x14162dd85048aab 0x13da0efc5bb03bd 0x160c2ba44f78b06) (w 0x137e2c184de8aaf 0x13822acc5830ab1 0x20c00344e18a82 0x22604480068107)) (q (w 0x1a042c085000d 0x23c0034087810e 0x15063488006811f 0x1a2bac69b000d) (w 0x193400345838d32 0x165634a80068b27 0x272003c605000d 0x19fc04e40038006))) (q (q (w 0xd260e98348813b 0xd2a1a3c1d3068d 0xd541a4434b83a6 0xd1e1aa83468693) (w 0xd3a1a5c3550695 0xd741a945a783ae 0x2260eb808886a7 0x150204ec7270139)) (q (w 0x1cdc2ba45418e56 0x160e39985828aeb 0x16522c9c6570b25 0x183c00345958e5e) (w 0x46e1f6811a800f 0x201a2ddc4c71015 0xfb440645c388b6 0x17960f9825c8baf)))) (q (q (q (w 0x179e35686b710e1 0x7122f6c003010d 0x92420845fb8346 0xe0c1c288408bff) (w 0x18163eb85428707 0x101a307c7f1080d 0xc7c2f3464d89d2 0x104c07b88d28cff)) (q (w 0x16c425f4691881a 0x1aec35e88b712d6 0x1a660d984e28d2b 0x71a34dc443133d) (w 0x13842cc4727906a 0x193632681c6900f 0x11da405c6050391 0x44c1bd81c90f8e))) (q (q (w 0x22a2406c411081a 0x27c1bb48718006 0x24f24c8c1f306f6 0xefc2f5493d8262) (w 0x17ae35d86bd116e 0x1c9a4cbc3931275 0x103420983bd0226 0xefc30747278726)) (q (w 0xec401182388c1f 0x268e21884288047 0x1a6a4d2c21305bd 0x15340e249a78612) (w 0x26ae07883e49353 0x26be1da89ad8776 0x16a24d8c05505a1 0x16941c645a98ab2))))) (q (q (q (q (w 0xf1c42049b38a02 0xefc20149b58792 0x7242748408936f 0x26ee0fc83689373) (w 0x21c24dec37b0819 0x1b44a948718d6e 0x193c08986a9137f 0x12a4122819d0822)) (q (w 0xd3c21449c187b6 0xfac13885c49387 0x271605e838c8b8b 0x271e353813b0d49) (w 0x220a4e4c4e30b71 0x1cc0e249cb8196 0x273e1df849a939b 0xf2a4e8c1f305ad))) (q (q (w 0xf2e24d887301ce 0x81c4e9c39506e5 0xe340ec83ca93ab 0x52427185ab0b72) (w 0x11c423a80e7017a 0x21b43e2849b10e6 0x76619b85870b12 0x10324eac34d13a9)) (q (w 0x103a4ebc229044a 0x1b0a4ecc411045a 0xadc0f8849b07b6 0xef435b86ad0566) (w 0x27761a6845293b7 0x277e23b814b0879 0x11c24f0c4470851 0x81c1bb49df93be)))) (q (q (q (w 0x8400584e093c7 0xac24f2c25b04ae 0x279e16782d3009a 0x15da4f4c06d0d51) (w 0xb4c02682b113ca 0xe543e6404d859e 0xebc35d42b18816 0x279c0f9824f0562)) (q (w 0x149c2cb85710692 0x1aac35a826d0ab2 0x15c635f83bd0d72 0x279a2bbc3d1130d) (w 0x1546128826d0aa2 0x271623889c508e9 0x1f324f5c5070b4a 0x57435249ed83e6))) (q (q (w 0x13c15744238846 0x7da027c421083e 0xf4c1da42af93aa 0x95c010823a93ab) (w 0x21b41e549ef84b6 0x15544f585b50bb6 0x154c2da49f18866 0x21b42ec83cb138a)) (q (w 0xa9c167857b0af2 0x944136826913e2 0x76421983f107ea 0x7661f883f50866) (w 0x44c0ce89530d51 0xa9e21182d084a3 0xfc017802d09c1 0x138c1538027055a)))))) (q (q (q (q (q (w 0x27140a180bd0b56 0x12a4218844f08ea 0x231c3e282510b1a 0x162403584f30af2) (w 0xcdc30385910b0a 0x206c0898267053a 0x86c1ca89d90c9e 0x1b0c1e8832310ce)) (q (w 0xfc40ec86b90d76 0x1ad435b86ad07ea 0x1ac4360866f0d56 0x105c3ff85c50d7a) (w 0xb64f4864e804f 0x1ffc013802f8fbe 0x27ac42e8550804f 0x50e134826d07ea))) (q (q (w 0x27720ecc4e30b55 0x1adc4d181430566 0x1ac436086ab0d6a 0xfc435d8577069a) (w 0x1afc3ff85c50d7a 0x50e1fa86b9004e 0x52405e821b1365 0x11c423a896101ce)) (q (w 0x19bc35a849b093e 0x94635c87ff0d82 0x942136c2b1130d 0x162443687c51346) (w 0x50c36183370b0e 0x1aec1a6824d0aee 0x1afc1fa86b907e2 0x1ffc2e286bd004e)))) (q (q (q (w 0x11d2013c7ff005e 0x260c439414391c2 0x10cc0a185db10da 0xfc435d82af0d7e) (w 0x50e35e83f50d72 0x219c1ca88111035 0x1ae435d81430d86 0x1adc35683f507e2)) (q (w 0xb5a0a1c6bd0d82 0x50c0174251840e 0xce2013c0270b8a 0xce2017c49f104a) (w 0x7da0a1c1c5105e 0xa9e35b89dd03d2 0x9c156c45b0d49 0xb8416d40278d82))) (q (q (w 0x9e01388b9055f 0x273a158c20710cd 0x124435343cb8866 0x154601384238d7e) (w 0x102c07881e707c9 0x102e1a689870776 0x15ee1bc822906e9 0xd3421484a3130d)) (q (w 0xa9e2a882a70b1b 0x1aec2edc4930d4d 0x1f52153c027054e 0x1f1402682cf056e) (w 0x16142c485670af2 0x20960fc8271066e 0x9c42ec9930d85 0x26fe0d189be92c3))))) (q (q (q (q (w 0xf444ec81130d52 0x1a9c4e7c4930d76 0x1ab44b088670c9e 0x1ae441286bd0d6e) (w 0x22e42a88417054e 0x9c25a84b30d62 0xa9e355866f0d82 0xb5a2a8c21305b9)) (q (w 0xf44170882593ae 0x1aec24686c3139e 0x7744ef49618926 0x138c2dc85d50f5a) (w 0x11dc07280b90296 0x22d43e284090faa 0xcdc4b7858b0b12 0x9c415780b986fa))) (q (q (w 0x1ae432789610d7a 0x1b0c35d858d10ce 0x124424684930d7e 0x19bc35a86b70d5a) (w 0x206a2c6c4b3096a 0x20944b0c22b0462 0x1634353482587a2 0x9e15380270d82)) (q (w 0x1a92153c5430391 0x21cc2f884ed11fe 0x1b04219864f0356 0x163635386c30d7e) (w 0x17c609281810b75 0x15ec10588ad015d 0xd02105c34d04da 0xef4206826d8462)))) (q (q (q (w 0xfd44bf886d0942 0xa4c0d5820b0d72 0x19fc0f486b70d5a 0x79c13686908417) (w 0x7a435b86ad0526 0x193c33f87ff0416 0x1b0c01386b30b1a 0x17c4354420b8d4e)) (q (w 0x127c21c8437136a 0x25fc2a6886d0942 0x82c35e83eb0a12 0x1aac35a864f0356) (w 0x1ffc36186c10cde 0x1acc33f821b0d4e 0x6943e0420b804e 0x16363e686b884db))) (q (q (w 0x82e36189930415 0x9ac2f8c3c70805 0x273e11282d6915b 0xbf41a0867f05fa) (w 0x9c359820b0cfe 0x79c1ca86908417 0x277e24887d693bb 0x9c35983210415)) (q (w 0x82e0b781c4804f 0x27ae24086a91306 0x4ec1db80cb0329 0x13bc35386a5077a) (w 0xfd44bf88371306 0x26aa1dbc6b906a2 0x26ae1da83bb0492 0x127c0b7843108fd))))))) (q (q (q (q (q (q (w 0x161c2a6886d038a 0x1c9c133833b0b22 0x11841db87278726 0x9c4c186a90d4a) (w 0x118435243b78d7e 0xcec2c287d713e3 0xedc35e83eb04e2 0xb435986c30d7e)) (q (w 0x68c0cb43b78d66 0x1aa435386a50276 0x99c089883c93e7 0x27d61e8881b13b2) (w 0x9c4275c4eb0bf9 0x11844fa86bd07d6 0x1b435386a50346 0x27d601383990d52))) (q (q (w 0x9c435e839d1035 0x27a419d49f784ce 0xfd42fe882d13ee 0x193c4fa86b908ba) (w 0x1adc35683b710ce 0xede35986bf004e 0x2ba4f4c5a9071d 0x5e1ba8373002e)) (q (w 0x103c00b812d0c0d 0xef41c9872700ea 0x260c27785eb0d52 0x27c401386bb07e2) (w 0x65c35344ef8d86 0x25fc41b8983138e 0x1aec1f886b908ba 0x2662277c6c309de)))) (q (q (q (w 0xe641b98017044e 0xb8424049f1804e 0x7143ef816f13eb 0x68c036843113f3) (w 0x271c35486a70842 0x14242a685f9118a 0x27c435c845d068a 0xfc427788670c9e)) (q (w 0x1ab41db86bb06a6 0x1acc35f80270d6e 0x266400b43b78846 0x1a9e1ce81f089df) (w 0xbe618182f903e1 0xcda4e3c39906e5 0x89c4ce49f185c6 0xc340f8499d86e6))) (q (q (w 0x27f631489fb862a 0x267c4ffc2bf08a1 0x9143da4a018726 0xf4c20647b58576) (w 0x281606288709407 0x71a503c1a50389 0x8b42284a09834a 0x1adc1a0845183d2)) (q (w 0x9c1db831f0bce 0x107a505c3b70642 0x1b0a20fc5f9118a 0xc7c4954a0d8642) (w 0x1ab41db8a0b141f 0xdb21dbc0270d6e 0x3142424a0b86f6 0xf441cf840f1423))))) (q (q (q (q (w 0x7a40f685e69427 0xfd41f58896942b 0x285e149881a912f 0x280a50cc2670825) (w 0x8c40fb4a038526 0x1f3411381f69437 0x287e18181f6943b 0x287435c84630d62)) (q (w 0x286e01383b71436 0x7dc510c22905ad 0x104409586069447 0x127a512c26704e6) (w 0xe4c20548cf919e 0x288c35884630d72 0x28a61a684ee944f 0xb6c35884630d72))) (q (q (w 0xedc0138a1b144e 0x1adc35688669437 0x1ac423186b8944f 0x8c418187cd1457) (w 0xe645154a2d844e 0x289c516847d1446 0x9c1db8a1b0882 0x9c41df896e9437)) (q (w 0x288e0d2872692df 0xcea515c22b13b9 0xe4c1a74a2d92ae 0x25bc517c4290d7a) (w 0x1aec356837b08f2 0x76c1c7496f85c2 0x204c2164a318876 0x127a51ac47f1467)))) (q (q (q (w 0xce42c3886d1306 0x11943524a3790d6 0x10c451b4a398d72 0x12cc25c896f146a) (w 0x9c183862905c2 0xc94361496f876e 0x1adc35682f912de 0x266c358496f804e)) (q (w 0x286c359896f146b 0x25bc16d8a3492df 0xfc44c786a892df 0x7dc31486bb0916) (w 0x1acc0138303060e 0x263e1db82e112de 0x28bc4dbc271136d 0x1aec24587d70b7a))) (q (q (w 0x8c423c889703ee 0x1acc01386ad06f6 0x1a9223cc3b712de 0x7dc18a862900aa) (w 0x17e250dc2e105a6 0x7e450d857d1326 0x9c50e86b907ea 0x263c35883b712de)) (q (w 0x122c2e24a1b88f2 0x28de1708336945f 0xebc12789db059d 0x9a420683bd0ae2) (w 0x26741a18a3704ce 0x93435686b91456 0x122c35882e1082e 0x93e35d83f10d86)))))) (q (q (q (q (q (w 0x126a2b8c9f10099 0x25bc3eb85e91212 0x10a4218857104ce 0x93c1b281f9069e) (w 0x16042d68a2f0d7a 0x25fc2c285e90ada 0x122c1f887d70bfa 0x1ac423c8a1b0d76)) (q (w 0x1aac35686c3131e 0x1acc1db84170cde 0x289a127c2e112de 0x11e612780270606) (w 0xfd444b8a1d0d71 0x15940ee89ee8ae3 0x159c2bc89e5009a 0xcdc2fa858500a6))) (q (q (w 0x18a450e86b903f2 0x289c18a823113ee 0xea423c86b10ae2 0x1acc20b866f0d56) (w 0x93c01382e112de 0x270435e4053876e 0xb844b786b30b8a 0xedc12780270882)) (q (w 0x11e619282f8849f 0x93c3ef886b13f9 0x25bc35986b70d5a 0x1aec1f8802705c2) (w 0x14c35d85db00a6 0x7da127c2db00a7 0x102c35c4571873a 0x158c4f781f90beb)))) (q (q (q (w 0x22b44f882e70aaa 0x15c435e82710b8a 0x9c35586b50752 0x16141db86c30d66) (w 0x17f42b687d70b7a 0xdec12786b112de 0x263e21483b69213 0xef41d58a2504ad)) (q (w 0x10c4222849b10e2 0xd3c0fc8369131e 0x1af41c9839f0d72 0xdec48486bb136e) (w 0x1acc1db80270d5a 0x1f5c2f485bd0d86 0x17e42ce85fd0ada 0x93e12786b112de))) (q (q (w 0xeae0f981f90b19 0x10c424f88a10d51 0x1f5c2f4824f08fa 0x1b0c029896f004e) (w 0x1ae451486ba849f 0x93c1fa83f1112e 0x93e02983b7004e 0x103420983d51409)) (q (w 0x93e42e824e8b1b 0x161442ec02d0675 0xb441881c49143 0x28b2418c16f033a) (w 0xef4327840300da 0x9c435488310952 0x225c1bd84810d66 0xedc029844108fa))))) (q (q (q (q (w 0x12a2418c027049e 0xe74513489787ba 0xedc029844108fa 0x20c435e8027049e) (w 0xc3c116834080a7 0x93e01380530cfe 0x20c616b82250681 0x9c51a867f061e)) (q (w 0x15c4c5490980a6 0x140c05484e1028a 0xda41b78381001a 0x153c28786b90696) (w 0x842b185650816 0xeac12b825b13de 0xefc35d82db0d62 0x126c24f83c70792))) (q (q (w 0x17e42f4856d0b3a 0x1ad448487d70bfa 0x1b0c20b866f0d56 0x11f421883eb07f6) (w 0xc3c127848502de 0x9c1db80530cfe 0x93e13383408153 0x14c33f830f0152)) (q (w 0x2a63618993004e 0x1214222858d0d21 0x1af4149839d08fa 0x285435b86ad0152) (w 0xedc33f830f03ce 0x136a013c02700a6 0x9a054c34b0a2e 0xcda013c0530642)))) (q (q (q (w 0x1f5c2c280538bba 0xede3da82608757 0x9c35786b70d5a 0x153e1e981f08a1f) (w 0xdca33fc0271329 0xf6c4fd4909841a 0x263e18a886692df 0x36a4cac3ef0d71)) (q (w 0x140429240f181e2 0x27fc23e41298252 0x193e4f9864e8a4b 0x193a4d8c2eb1361) (w 0x1afc211859109da 0x1abc130826710ba 0x7c2211c6b3004e 0x8b423e464f857e))) (q (q (w 0x17262e482d690bb 0xffc0ce802d0bc1 0xef42a188a10952 0x4c0ff402d8fae) (w 0x1aba0ffc2d1059e 0x21ca1ffc02712ce 0x1f4c19c45e18866 0x48c09284e28fa7)) (q (w 0xe14051836a8247 0x108c50f82da8147 0x17d623185f4936f 0x17d43eb840b0f75) (w 0x161421189b70d62 0x7da2fac6c31326 0x17d402949938402 0x17d601386af0d66))))))))) (q (q (q (q (q (q (q (q (w 0x138c2d585d51461 0x100c20380bb01c6 0x99c42349b7829a 0x1ad41b289b71383) (w 0x162c45a84170cde 0x161c436849b0942 0x1ab44e1848b077e 0x161c436849b0862)) (q (w 0x28d435d848b077e 0x16143eb80270d5e 0x162e36186bb0916 0x21ac4b383070c51) (w 0x15642e9843a93b7 0x17a44d1849a8ba7 0xd3c35284650fae 0x1abc35689db0d72))) (q (q (w 0xefc24588b7004e 0xb3a4d1c6bd0d76 0x5342e982b70bca 0x17f42f485810936) (w 0x1a9423385eb0fae 0x9c35786ab0d6a 0x1aec1df848b116e 0x9f44d186b10d7a)) (q (w 0xce419b826704ee 0x1b0c2fa88b70b16 0x1af421184170d66 0x1ed442e458b8d82) (w 0x289c35b86ad04c2 0x17d601386af0882 0x162a42ec5df1385 0x162e21186c10bea)))) (q (q (q (w 0x1aba2fac5db0fad 0x1a524d1c0270bbe 0x145c2b083490046 0x9dc13e84370a4e) (w 0x17a42d683370936 0xefc3eb897f0b0a 0x102c35d88b70916 0x1ad41b289a30ffe)) (q (w 0x1af420b80270d56 0x108c2c586c308d2 0x7a419540238d66 0x1a560fb856183ce) (w 0x122c21484310fd1 0x1ab434a86bb069e 0x8c211858b0d86 0x1fa6116825c8047))) (q (q (w 0x276e0fb82030f9a 0x276c35d85f50b09 0x22dc02980270d5e 0x1abc4d187ff13b6) (w 0x162c23486b3004e 0x139405c45f58846 0xd3c44383a903e6 0x1f5421884290686)) (q (w 0x16142c487bd0f8a 0x105c33786b50d5a 0x1ae422b87bb0d7a 0x1abc02980270d5e) (w 0x8c2fa8495004e 0x8e21186b30b16 0x26dc0a682770ba5 0x102c35d40538936))))) (q (q (q (q (w 0x22da05cc6c30916 0x259c51a45898816 0x162e01386af05c2 0x1f5c2de85e900a5) (w 0x1aec1df858b0bd6 0x19bc35586b50816 0x2e41b286bd082e 0x259c35882e305ce)) (q (w 0x9c35782e10d86 0xae42e940538b12 0x2e6250849b029a 0x1ac416b820f1151) (w 0x102e35c82e108c6 0x108a2c4c99305ad 0x38c282458b8d2a 0x100c20385d10702))) (q (q (w 0xae40a682770876 0x17a41bf849b0172 0xefc3eb85eb0b7a 0x102c2c586bb0916) (w 0x1b0c02986b90f76 0x1abc33786ab0d6a 0x108c20b86b3004e 0x1fa2029c0230d7a)) (q (w 0x1adc4ed88550452 0x110423e80270d5e 0x8c170842300a6 0xb841ff42b98d82) (w 0x1ac451c837f8046 0x16405543ff9336 0x14440a2816902ce 0x7142ac855b09c6)))) (q (q (q (w 0x101419a8277024a 0x150c2de88a10a5a 0x1ad43eb85f9005a 0xdec0b7866f0d56) (w 0x1aa417182e708fa 0x61443880dd0d4a 0x32424082eb0c52 0xdfc35885db05c2)) (q (w 0x8c35e86b306ca 0x1b0421180530882 0xffc15c88b70d76 0x14c22082b91386) (w 0xb621186ad0d82 0xb8423489671171 0x22e2029c0270d5e 0x1abc17084690b12))) (q (q (w 0x108c011802d004e 0x27441b640dd8d66 0x10e42ac808b0166 0x101424d827701c6) (w 0x16f42f4859d0806 0xefc3eb85f90bd6 0x1b0c06e86bb0916 0xbcc33786ab0d6a)) (q (w 0x11a445c82ad05e2 0x1ae41be87bb05c2 0x1af4359802300a6 0x1ab42e44053805a) (w 0x11a445c80530d6e 0x1abc01182e1005a 0x211a011c6b3004e 0xa44130402d8506)))))) (q (q (q (q (q (w 0x37614188e880a7 0x1adc35682bb04c2 0xab601386af0046 0x7c4144839d0d21) (w 0xab44b38a388573 0xeaa175c0270d5e 0x1a5435d848b07de 0x1acc4b386b905d6)) (q (w 0x1b0c01386af0846 0xe4c51442eb855a 0x1214222858c866b 0x7da1bfc57108fa) (w 0x9c357837f0512 0x1a6c4ca87d686ff 0xa0c19b82b90b0a 0x1aec245867f04ce))) (q (q (w 0xbac358899b06fe 0x1abc35b86ad055a 0x8c21186b3004e 0x15344f542ad8d86) (w 0x2684221833b0b22 0xa0c144860703e2 0xb8433f82670522 0x1adc35686c3055a)) (q (w 0x9c35784230d66 0x248a156c0230d82 0x31420942b992c2 0x7dc1a7895a85d7) (w 0x1adc356828303e2 0x110423e839d133e 0x9c357850f04c2 0x8c21186c1055a)))) (q (q (q (w 0x211c1a78452855b 0x1ab40f381ed03ee 0x9c35784230d6e 0x1f7a0f6c2ad08d2) (w 0x1a5435d848b07de 0x21ac42386b908ae 0x1ab40f687cf0c52 0x1abc21186b30d6e)) (q (w 0xb8436182ad004e 0x7dc15e885c83db 0x7b4141828903e2 0x8c21186b70d5a) (w 0x9720f6c0270d5e 0xaec18b81f7844e 0x11a40f680270d5e 0x1adc35687b5055a))) (q (q (w 0x5460a8814083db 0x153435489830b1d 0x268413383370b22 0x1abc33f82910c0e) (w 0x11a445c86c3004e 0x8c35981ed05b6 0xa4413141ed855a 0x289c1448924862f)) (q (w 0x1aba1bfc0270d5e 0xeae5138027120a 0x85c08988e10391 0xeac1018229040a) (w 0xce42c8854d0d52 0x11a435b837f1172 0x9c3578a2703d2 0x21c4224842886ff))))) (q (q (q (q (w 0x85c1ee834f025a 0x8a410289d71036 0x181c00e8237120a 0x21ac0fb89a10c52) (w 0x289c0f4828906fe 0x1ab401182ad03da 0x1acc01386af0d6e 0x844132401d8846)) (q (w 0x7b61c980168047 0x8c43f642179332 0x14ec19e423786e6 0xe6c0c38484855b) (w 0xdfe1708966869f 0x10221d5c203138d 0xffe13f890d12ae 0x102e219845510ad))) (q (q (w 0xd02211c31f0749 0x7450a88430a1e 0x1ab435b80270d5e 0x9e2268480803b) (w 0x212221dc7b508f9 0x662287c341061e 0x924206451189da 0x1aa22b8c1f10a77)) (q (w 0x1aa22c4c01d09a6 0x1acc00e8a0d098e 0x135c439401d8b12 0x10e421b89b489af) (w 0x162e43784728b13 0x144e26d851301b1 0x1b7a2c6c30105b9 0xd341dd458f8306)))) (q (q (q (w 0x174e30285ba8b93 0x12822edc1b50dc1 0xf9c48e45eb8356 0x181e24686c48beb) (w 0x17d2314c48b1229 0x60c0a144e989d2 0x46426d414385ea 0x90c1e7466f822a)) (q (w 0x45408c808a8cff 0x1a5622e89de8d23 0x176e19485db0ca1 0x7da354c3f90d49) (w 0x1aa436681f78456 0x1ad600186748d5b 0x974354c6a90d99 0x1b2c36a87b48d73))) (q (q (w 0xd3440446b98d72 0x1b641f986a48d77 0x1b5c1fb86a48d7b 0xf4c1b8840c8d83) (w 0x1a92361c9d50506 0x1b0436186db07da 0x1b5436589230d72 0x247a352c6bd0d5a)) (q (w 0x280c49546ad8576 0x1a9435443098612 0x9b6246826c8d4b 0xdb235ac6d50d69) (w 0x26b235cc4770fc6 0x7c235ec987069a 0xd3435d899d0462 0x1b0e235849a8d83))))))) (q (q (q (q (q (q (w 0x100a3f1c20303e1 0x15b413582570482 0x100e3de85bd0b42 0x5dc43783070c71) (w 0x1fb610782628fd3 0x71a3ffc13b0841 0x5dc47e4809902a 0x211e0d184bb0962)) (q (w 0x10bc21481530281 0x21761e2849c82a7 0x68c0bb885b0389 0x1dc242dc4bb0962) (w 0x21ae098813b085e 0x2822438c0df11ad 0x2ba274c12709d2 0x30e1b983790186))) (q (q (w 0x12c09d88070695 0xdbc06a80d30016 0x42c087816b02ce 0x150c3e885290f7a) (w 0x12ec25e84b10392 0x14dc0cc4379814e 0x19442d48078216 0x1fa63f486d090b7)) (q (w 0x18523e5c06f0f95 0x47c08e876f0522 0x8e011868a90e7 0x1b4435980a70ed6) (w 0x7cc1bc876a910f 0x22c132834d02ea 0x1db426f87710776 0x34c09c81330276)))) (q (q (q (w 0x65c06580d5019a 0x150c3e885350216 0x12dc25e84b1038e 0x1acc34487670e42) (w 0x21543f7877286f3 0xaec15f83430ed6 0x3543b683bb0046 0x99c35987690196)) (q (w 0xa2c0f888070ede 0x1a430a8291050a 0x68c130887306f2 0x1a2c376865d0012) (w 0x1c8c3b484b7097a 0x8e44386d10d66 0x66434880d309bd 0x4cc2a684ed0386))) (q (q (w 0xdbc47685a30272 0x12dc25d84bd0962 0x17040cb4285814e 0x29c142834310d6) (w 0x7cc10987e91216 0x12dc25d82df05b6 0x1acc34487670e42 0x68c00488e510a2)) (q (w 0x8c37689030cba 0xde629b81948047 0x3c61dd80f10769 0xdda011c0230e0d) (w 0xc1c16d45378462 0x5e4313869f0b83 0x1b447b462782ee 0x2240a985750c4e))))) (q (q (q (q (w 0x189e33a86790b26 0x7cc10982851215 0x238c0a982df0686 0x68c472800911ee) (w 0xb7400a805e850b 0x5e431a88e7060e 0x1b4142816f02ee 0x1abc47286e90cb2)) (q (w 0x24a43a287190d02 0x19f4011832f0c4e 0xa0c1d1847e850b 0x144130809302b2) (w 0x17c02e830d13f6 0x9941088015040a 0x21440b788630a7a 0x1b3c415871f0eb2))) (q (q (w 0xdba028c023065a 0x1d6c050805d83e6 0xd3404582650686 0x34c3ae84df0776) (w 0x66406580d5019a 0x4e42a185350f7a 0x23540e287610266 0x1b40d1805111ee)) (q (w 0x1b3c43d865b0012 0x1c743ab882b0d62 0x19f414288510d0a 0x12dc25d84bd0962) (w 0x7c2004c023065a 0x4843054023840e 0x56612282a480a3 0x42a103c1210fdd)))) (q (q (q (w 0x4ec0b342858a46 0xd7c4848778854b 0x47c4c442dd86ba 0x146628c810a897b) (w 0x14f60e9835511ad 0x2882313c291025d 0x14a40b346b38462 0x47450447ef8a86)) (q (w 0x20ae2208428900f 0x1daa160c13b0581 0x8144824851814e 0x21ae1c98374840b) (w 0x69e09981a70329 0x10442a7c8b30a9d 0x211e09d884690e7 0x23ca10cc2290431))) (q (q (w 0x60c17781c90f8e 0xe7420644b18962 0x21ee13a84088f8f 0x1e92428c8510da1) (w 0x133c4bd488789a2 0x15a627385689143 0x22a623181f9129e 0x6942e5c5cb0a11)) (q (w 0xc2ba48b9891a 0xc33c48d58f0a 0x145c1a548e18de2 0x1c2c001883e91c7) (w 0x234e12388d291cb 0x1c12473c40f0826 0x1f4c23a48e985b2 0x1c340fc87048fa7)))))) (q (q (q (q (q (w 0x23ce07b83b891db 0x113a47bc7bd06d5 0x9fc3a6444f857e 0xa4c209427f84e6) (w 0x240e1e8840e91fb 0x242e27185990691 0x243631184330c3d 0xf8248ac4410951)) (q (w 0x70a1f0c4a90492 0xa6c0f8491d8fde 0x115c3eb491f852a 0x253e1f68408924b) (w 0x10124bdc2710675 0xfdc08f898386fa 0x78414989dc930f 0xe4c207498983d2))) (q (q (w 0x2de16180b69327 0x7c2161c3d10951 0x14d40cc4995853a 0x124c40a81c29337) (w 0x124c4cd481581aa 0x3541d8499b81aa 0x8c411387cc9343 0x1486290810e9347)) (q (w 0x10f24d6c48d097d 0x20ec38349b78baa 0x5dc405483b92a2 0x12fa4a8c07309a6) (w 0x1f9e24783450fce 0x270e37d82ef0c59 0xd0449f822d0c9d 0x79c18588328c9f)))) (q (q (q (w 0x11fc15e854e938f 0x239a2a7c48511ce 0x7d44f449d1873e 0x17620fac357039a) (w 0x1f563ea83e9124a 0x249636d82710d99 0xd024edc0cb0771 0xfcc40249dd874a)) (q (w 0x68c036883c900b 0xcc421186ce907b 0x277e00486d50d96 0xf8a1a9c1d706a5) (w 0x131c50443e386c2 0x17d626185f493d3 0x69a450c3eb1141 0xa243e341a7891a))) (q (q (w 0x178626085e093d7 0x27c2314c4c30c51 0xfac45649f1865a 0x26c623389b0915b) (w 0x14f2051c45b0145 0x133c4bd453d8102 0x21ee1f5887a92f7 0x261a4d0c4931341)) (q (w 0x134c4e649878992 0x27ce0028958939b 0xf2a229c8ab08a5 0xfa445443cb891e) (w 0x13a626884e89153 0x193a423c065108d 0x2444e8464f86be 0x7d60fc81f493a3))))) (q (q (q (q (w 0x258a3eac4c90fa9 0x2644b849638982 0x171626785c492e3 0x26d2467c4c7119d) (w 0x132c0a149b586b2 0x16261ac85888287 0x1f9a1c1c3570705 0x132c15647e787de)) (q (w 0x2036266880c855b 0x27c22f6c09d0bd9 0x130c45649f1898a 0x26c619689b0915b) (w 0x26824bdc32f12f5 0x13241e549a187e6 0x201e26388068797 0x258a25ec4d10979))) (q (q (w 0xcbc2e249638912 0x50e03981428b8b 0x22e2136c4c704d9 0x11743f348b9898e) (w 0x27de2698a228fcf 0x1f02393c4d30e4d 0x27fe24989fd8346 0x7e4139803104b5)) (q (w 0x6d4467432d865a 0x852502c6fd1407 0x26063e6834d1302 0x188a504c34506d5) (w 0xdb2506c75304e6 0xd842074a1583f2 0x21b43144a1b86be 0x287e0338654943b)))) (q (q (q (w 0xe9e1ba857b074d 0x28863cb837d0f55 0x1d0a0ecc1d9071d 0x1e9a511c61504ea) (w 0x1a7a512c79306fa 0x1d92513c7890006 0x225a516c7610866 0x10cc3c6444f889e)) (q (w 0x222517c7890f0a 0x1e82518c35d0006 0x14fa51ac7a50866 0x75412e453f8a0a) (w 0x28e61be8472946f 0x17d2012c02500c1 0x17d2030c6290b7e 0x48c2ad45bf916a))) (q (q (w 0x21f411389229477 0x121251ec2db05be 0x178251fc22d0456 0x17de26084890bee) (w 0x17da520c37d06d5 0x7e402645f788aa 0xbbc02a87d8809b 0x4ec0b447d982fa)) (q (w 0x18f448782609487 0x24ba522c0090c66 0x89431b86330c7a 0x18f418f831d03e2) (w 0x18d419886330012 0xc7c4ee492f948a 0xcc431b86330c7a 0x24bc0048a450c6a)))))))) (q (q (q (q (q (q (q (w 0x213642681c2925f 0x1a0a522c0030109 0x1b32523c7470006 0x43a524c749014e) (w 0xfcc3c7451d8a3a 0x16bc2104a4b87ee 0x16be24883451342 0x146e210851b0215)) (q (w 0xe42526c44108fd 0x124c0cc4a4f8b52 0x2684480816694a3 0x4ec2308345014e) (w 0x90415b85a89203 0x108410e80bb0722 0xdac1b783b3084a 0xd1406a89010216))) (q (q (w 0x1f9442583f7091e 0x14ac46d852f0b62 0x1194053813b02ce 0x124424786f48a57) (w 0x16a623287928a5f 0x1b622cfc0a70b3d 0x13aa480c6c501aa 0xc3454a538996)) (q (w 0x295e26587e094ab 0x142252ac76914a9 0x29c3ca4285850a 0xa442094a598dbe) (w 0x26b626189ac94b7 0x43c085801f10e1 0xdac218893c90e3 0x14b42ce84730b86)))) (q (q (q (w 0x47c0e3493d8f8a 0x297e09c816c94bb 0x298641d844d1129 0x298e23084670ec1) (w 0xc4c240864f0909 0x27d621889f494cb 0x299e1b1835f08f9 0x1ebe48987af0e21)) (q (w 0x29a63cf85bb0e1d 0x20d62dd84c71069 0x29ae1fc83f30e95 0x1e8a2e9c4c70ba5) (w 0x2682536c4d1099a 0x116c4054a6f877e 0x794229480b82f2 0x23bc25e41e583ae))) (q (q (w 0xfd412d445382ee 0x4c421748ef83f2 0x10cc21c80a894e3 0x21b424f84a101ca) (w 0x60c4e640a992fe 0x1a660d7869894e7 0x25f22f8c2770be1 0xde4085497d85e6)) (q (w 0x43400680ac86f3 0x4405540ad8216 0x2ae36183368023 0x1b0e0bd817309c5) (w 0x71c50eca1d0a89 0x1014236849c94eb 0x4ec49988b894ef 0x136c28680ac94f3))))) (q (q (q (q (w 0x1d8451687fe815b 0x1d6a3ffc765091a 0x29ee2328a63069a 0x272a53ec9db0215) (w 0x16c41d849cb877a 0x122c1f3860e94ff 0x2a0624488ce8c1f 0x1202541c39308fd)) (q (w 0x29fc4d64a858626 0x2a1e24683e7077e 0xee2288c5110a11 0xf5426e4a8987a6) (w 0x2a2e14f841289bb 0x21ea546c28f0681 0xa04130487b824e 0x2a4648f8340951f))) (q (q (w 0x2a4e4fd869b03e1 0x219a51dc2771475 0xadc21f4a9593b2 0x143628684da887f) (w 0x23f254bc09f02cd 0x124447f4a99873a 0x2a76249875c9537 0x98254fc4a308f9)) (q (w 0x28e20acc7b702b2 0x12443b04aa18992 0x42c0b281949547 0x121415e897082cb) (w 0x222c4c98a830a9e 0x1d6c38f87590ebe 0x10a41de85ee8a9f 0x28b454045ef9106)))) (q (q (q (w 0x3c24b8c7650ec2 0x1d744b88a81869a 0x1ac41f983f70eb6 0x25c63758765034a) (w 0x2a9603a80530c25 0xfe43af874112e2 0x25c63aa86b107da 0x4441b780d50695)) (q (w 0x13d402d800b0026 0x4cc09c866f0a2e 0x29c0b3816b054a 0x2a0405487fe954f) (w 0x1d6c08c88c50752 0x1d542a689cd154e 0x14cc2fc859d034a 0x174c26385090a46))) (q (q (w 0x1a140048765091a 0x200443189710eae 0x1b3c35887050ec6 0x35452840a98dd6) (w 0x13b405487ff8eba 0x200443189710a12 0x131c24686b10ec6 0x1d943758705034a)) (q (w 0x2a9439340a98012 0xfe43af875b0e82 0x123435883ed07ee 0x7045534971834a) (w 0x14242a689f894a3 0x10340f98a0a93f3 0x29f2505c29104c6 0x184c505875f023e)))))) (q (q (q (q (q (w 0xef421889f900ea 0x148c0d284a1093e 0x16743eb85e90a12 0x27e6263848d0bf2) (w 0xdac1b7821d0721 0xd0c53c834a8723 0x138c28b85ab0722 0x46408a81710cde)) (q (w 0x69413681c5023e 0x1674284854d014e 0x131c24684650bf2 0x4e43dc4a0b8752) (w 0x33401a88d694f3 0x43c0ba817101a6 0x142429185d30216 0x69423280a714f2))) (q (q (w 0x1cc528848d098e 0x1c744fc87411416 0x29c23486850eae 0x167428485330a46) (w 0x12343ad84650bf2 0x142427687ff098e 0x131c246875b08ca 0x5bc2a747ff834a)) (q (w 0x9b40e28113023e 0x1234284854d034a 0x16ea46bc765098e 0x1d7c0b789f9823e) (w 0x1f0c4fd899f0902 0x1c7c3ac849f0862 0x18dc0d284c7091a 0x1f0e03a861300e6)))) (q (q (q (w 0x27ec1e982971309 0x1d643af888b090a 0x27ba505c3650e3e 0x138c0ec8565043a) (w 0x102420383c9078e 0x5d40b88a0b04e2 0x1a143ab85d302de 0x17f42b6836508d2)) (q (w 0x131c24687d70b7a 0x61426e43c98752 0x1d7c2a78993030e 0x1d041e48113023e) (w 0x17a4284854d0f86 0x18dc263848d0fae 0x235c03a861300e6 0xf263b287ff06ca))) (q (q (w 0x148c2e9815b0215 0x22e4263848d0a12 0xd241de89a089bb 0x19bc3af85171326) (w 0x4ec26e8113023e 0x1d7406a88b9034e 0x25fc27685ad0792 0x123434287570a12)) (q (w 0x1d943ff8365098e 0x5944e5849c8793 0x15143e8853510da 0x694263848d0a86) (w 0x1f0e036865a89bb 0x298c3ff84dd13d2 0x222c23d84ee89bb 0x1374089811f0a9e))))) (q (q (q (q (w 0xd9453d84290862 0x25c41e48a630ffe 0x11ee36786b10eca 0x5963e8853502c9) (w 0x16ec0af816306f1 0x69424681650a86 0xa74549818882bf 0x239c2098247012e)) (q (w 0x222c309899313a2 0x47c08e854f0ebe 0x1d7406a815f0226 0xd941e48a6308f6) (w 0x1d5405489710ffe 0x1bac38f87590012 0x1c143b286b10d9e 0x30c4ad87e28153))) (q (q (w 0x135a1bcc34d13aa 0x218c516834105c2 0x1d9438284c70ec6 0x28021e4c761051a) (w 0xde41e4888b0612 0x1d6c3a0828d117e 0xfdc1fc875f0eba 0x1d6425c83ed07e6)) (q (w 0x28a1bcc6b10e3e 0x137c26d85970696 0x34c066800b09aa 0x14a43de810b02d6) (w 0x4ec09981390fa2 0x16ec48e884d0a86 0x28e05381a5098e 0xa7c3ed88730681)))) (q (q (q (w 0x47c08e875f0c26 0xf2638f87590226 0x65223dca9b0ec1 0x11ec1a6893314e2) (w 0x28c2a1875b0a6a 0x1c741d483c90b76 0x1ac436786850eae 0x1c140d280a906f2)) (q (w 0x1d8c3758765091a 0x16ea051c8631002 0x22cc4bc44d78a32 0x3f41f144dd8822) (w 0x8c411984150092 0x184c14f83410d5a 0x1d7c26b8113023a 0x1c7c3ac80a70bae))) (q (q (w 0x3f63ae80d50eca 0x6942dd899b0a85 0x10443ed89788467 0x1d7c3098989053e) (w 0x8cc089811f023a 0x28c3ae80fd0eb6 0x1b3c38f875910c6 0x69405483790d62)) (q (w 0x28e37587650e0a 0xdbc1c3825503f9 0x165c2af834b06d6 0x135426f84e109b6) (w 0x14a43de816b0016 0x33409d81330272 0x2474426854301a6 0x12342e985bb09ae))))))) (q (q (q (q (q (q (w 0x29c23281a5098e 0x7f618e829281fb 0xd0418e8a3f03e1 0x5dc31b8313127e) (w 0x1d5c38e80fd02de 0x1d9438f86850eb2 0x66207ec3c90752 0x150c29a81a5091a)) (q (w 0xd342f742558b76 0x21b412a80cb08f6 0x16ec2a185450a6a 0x694263848d0d9e) (w 0x299431b42558eb6 0x9541c3c16f02ee 0x1b3c38f83c901fa 0x92c02240fd8eca))) (q (q (w 0x184c14f83411256 0x44c08f811d0ebe 0x8ca022c71f0eb2 0x3f43ae8045070e) (w 0x69405483790146 0x1ac4367871f0e0a 0x59a022c6eb0eca 0x2840b340a390fe)) (q (w 0x222c52d40a982f6 0x3542e540fd8ebe 0x24ac1a0423387e6 0x136c28b834684ab) (w 0xe1e14f834086f3 0x16745398aa70385 0x17e42a685230a66 0xfdc23284d30a12)))) (q (q (q (w 0x42c0a18aa68793 0x150c3e885290f7a 0x1d5405383f708ca 0x50e3ab86850012) (w 0xf8e26987c30389 0x50c29481930b85 0x218c1e483e30a86 0x2434287570ec6)) (q (w 0x1b3c05387050eaa 0x70c4e68aa68287 0xf261fb846509a6 0xdec1b583431055) (w 0x1674053844108fe 0x1b3c23283f70bf2 0xdec481875e88f7 0x43c1b68113023e))) (q (q (w 0x22c26f800b0026 0x5b43ae80d3019a 0x1d8409d8233032a 0x5bc0ba817108f6) (w 0x148c299859d0792 0x17e453c88370a9a 0x1d5c38e897f0a12 0x1d5426980090d0a)) (q (w 0x1b3c05383f708ca 0x11ee22089748793 0x50c1e484910ec2 0x1bac35880450e0a) (w 0x13be1ce886689af 0x44c08f875f1206 0x18da28cc71f0eb2 0x5bc0bb850b131e))))) (q (q (q (q (w 0x1d8426b8519123a 0xf2424984910eba 0x1d6423280a70286 0x1ac436786eb0e3e) (w 0x1d5438284d3008a 0x1d7c2bb875c8287 0x11435883ed07e6 0x1d741e888828793)) (q (w 0x2c08880cb01aa 0x1d7c04584f700b6 0x47c08c81150266 0x29cc0e185c302d6) (w 0x29e42a685230a66 0x1a143ab83c90a12 0x11435886cf0dd6 0x135e3aa84d30012))) (q (q (w 0x28c29981030a11 0x1d8409d82a5123a 0x1ac436786eb09ae 0x28e3aa84d30012) (w 0x15340e181010331 0xf244bf8509106e 0x1d5426980090dd6 0x70a081c6b10eb6)) (q (w 0x135e0828109102e 0x65427bc1010385 0x25fc28488370a9a 0x40c3b0813b09ae) (w 0x1ac436786eb0146 0x1d6c3aa84d30012 0x2c27a805a8147 0x4440b588d90cde)))) (q (q (q (w 0x1f4429487c50216 0x10c41f185430a8e 0x4cc09c81930856 0x1b3c34287570262) (w 0xd3425a87550d62 0x1d843ad84930eba 0x200443180a30922 0x1bac38281430ec6)) (q (w 0x150c29486cf0b86 0x1c14431876307c6 0x27840f8405b8eaa 0x25cc02d809f0af6) (w 0x12443ae8761069a 0x200443180a30926 0x1bac38f87590ec6 0x50c3ad8705008a))) (q (q (w 0x47c4c9875e80b7 0xec408583bd0226 0xd0c1a6875d01aa 0x16b4291882b0147) (w 0x70a1f1c97f0a12 0x20aa0b2c1650a86 0x267226bc6cf14f6 0x222c309899f01fa)) (q (w 0x44c08f811d0ebe 0x212c2d8810b0146 0x1d7406a81950a72 0x1c7c1f1847b09ae) (w 0x220a051c4410eb6 0x32c4fd875d07ae 0x65428586370466 0x20dc0b7817702b6)))))) (q (q (q (q (w 0x1c7c3ac897f0206 0x1d6c1e480a30d9e 0x114004875509a6 0x18da07ec6eb0d62) (w 0x27344cf899312de 0x44c08f85430ebe 0x3540ca81650a6a 0x11ec26b81630eba)) (q (w 0x11041e480a301fa 0x1b3c375871f0eb2 0x134c00480450d62 0x372051c75b0eaa) (w 0xf444c2843b0896 0xfe43af888b0e82 0x1d6c38f875907da 0x108421f842481fb))) (q (q (w 0x145c2ea83470207 0x5c40b1c4db09c6 0x13dc0b3416582ea 0x14cc0ca80cd02ca) (w 0x142441b88db0a9a 0x8cc3ae80fd12fe 0x28c3b08a630276 0x1b3c37586850eae)) (q (w 0x2402284950d62 0x28e234875509a6 0x1d8407ec34d1055 0x28c24984910eba) (w 0x1bac0a1875b00b6 0x196a02dc705008a 0x1c14375805b0346 0x28e1e089a080b7)))) (q (q (w 0x13720a1c0cd0215 0xa3420941658576 0x114190805a8783 0x16e07588f2808b) (w 0x134c0d2811f14e9 0x104c1ef86a68793 0xa5c4ca43df8822 0x6521efc3df07c7)) (q (w 0x554254443f81aa 0xa74483447b82ae 0x13764e483ce89af 0xe561ca829d0825) (w 0x13d627185ab0721 0x13de1f6811f04d9 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(1,1026919682631073927),(3,9664774160),(4,1835103),(8,10847144907794660253719),(11,127558852821160),(14,770094),(17,69823878766432928203858114),(18,10478020867438799888395),(19,1139547609419415733),(22,1085494518219399373),(23,2596457951153752739106110197694496),(34,1753174),(38,255945292865768860939152507149877989464952293298815010),(39,7505328437694266426254685337469012),(40,648580472641036335),(41,16174932113),(45,15772033197),(46,108206203191135883620007974),(48,4612194984014522056752),(65,13020487814),(66,13020520582),(67,13020586118),(68,1859718),(69,14905419600110310195234),(70,13020504198),(71,13020536966),(78,107214464712872),(81,109411956121223638827786285),(84,93696215663654594706530345),(85,517287686348098951916674426899431129071696),(86,3367562266169254628227101940138291628173754402),(87,11275657350),(88,15436415143),(91,32887778836690997148015787152391831156066628558920),(92,4237315833064344102636103536813312357635260482),(97,127008761233542),(99,74962293209726508034818248),(100,136905573990569),(107,2170465435547780508135207559380998),(108,10994736881380184383498),(109,1409195),(110,8892357580805304344770),(116,128452353101016640017219596),(120,1925346),(126,1139547611231772903),(129,61816606602597945616106508825640992818),(141,13577348635934796931113),(145,123616834470152191827386402),(148,2271877479334687806636249575604240),(159,2312442300355490579888528234397714),(160,1474739),(161,91277957930339488240082982),(168,1548467),(169,1990882),(172,131956429414544),(175,2535595863433667105373334754680874),(177,276878198174164375577057872769416134793868303904604194),(178,8892357583554016198832),(205,316949526648482645599475613738),(211,11585118260682304167978),(236,2434149150677748454006948261855266),(239,14794739153262386675778),(242,138555110088899),(246,1121528813870399656),(250,297137346941367964621597106216),(251,14564319433),(254,1085492869623062722),(255,56831109177520624359330127009915977800),(258,132505044328583),(259,2454451367624186462040841685164049),(261,11806749443478283321376),(266,963883583378350214),(267,1121528813870399704),(268,1049465171377447046),(281,2596450522304259152287012330291247),(283,74962256293719262833090758),(284,1486230763086635018),(285,1486246156249423882),(295,15101263953),(296,127008090284233),(298,9187505493131415617730),(310,309520677191730770604596789280),(319,1080977166776803345),(322,2596450522304369832744856712462374),(329,8892357587952331268290),(338,93696104969681552993083430),(339,15200693613226860347424),(342,2454463750953809599534918059819040),(343,1761369),(344,9335092958169711304898),(348,76473450479740094625972418),(352,309521584070567438007828676663),(353,1139544862318485692),(355,91277958146518317667762190),(357,1117021357562339383),(366,125908511481958),(373,1085495067505270953),(380,9187505488733838868674),(381,14430150809),(388,616566986015765833424005963970),(389,8412728726838417309849),(395,132505044304017),(406,826977195503139602116999766033),(410,9187573055923731357912),(419,194620672491619),(420,194621209362531),(421,194621209395299),(423,1121523315305160857),(424,16242229475),(425,16242262243),(444,262474119626695491017844785186),(447,127008023109721),(449,2454431560583041301546289728946210),(451,132506252411025),(454,13282160193960348811304),(455,13282196222757367775272),(456,59822521210100598451419113466395688998),(458,1085494517279621265),(465,1080992019110232232),(466,8412728726839155589314),(467,9150666051479267508390),(469,1121523315976560841),(475,125358889885890),(480,1085495068646301872),(484,309519165923789298674753200160),(485,14020088512500852465771),(486,2515288693821595256373964144181282),(487,13429788193594314162220),(495,616566985757421325704538464401),(496,9335151511563211866284),(497,8892357580805304238225),(498,1135039063399170220),(511,21269940117222110898404196886589472785),(513,7281701994517219895782971269554246),(517,309521584070535900715876286496),(527,2596450522304591288283421685301330),(529,1026944424662982850),(541,9187577554575086461122),(542,13724936101522781667380),(543,94905178327220524782338095),(551,76473708765689468830515373),(552,76171514204266814009647305),(553,2393604127326849541759557032943638),(572,9335174022963138322626),(573,139104060121269),(600,2454451367624075745539355601797145),(606,96718234826095207838384153),(607,15643415502336132235358),(618,14351864145614343323654),(619,1085497268072161425),(620,14499438098204019736582),(621,14315123789751604543522),(622,2515296122368525333366585419956258),(623,14942159955973048975366),(624,15089733908562725388294),(625,15089887040847405711394),(626,13893156945),(627,127243796441494256620191782),(628,309519165923712737481087778833),(629,316949526648482647251092111392),(630,3547451),(631,9335174030111037751490),(633,3547409),(634,32702437340622753242139986128594480859506234671138),(635,309520677302411235046854090784),(636,3416349),(640,14499591230488700059682),(641,14647165183078376472610),(642,14794739135668052885538),(643,14499591248083033849922),(644,15938563407515485061214),(645,1139547611231617208),(646,10884029392041627942946),(647,9335174022963675136194),(648,316949526648482645599542796330),(649,2150183023526277184971203076702218),(651,3187043),(653,166077403523400071160957372669072148611110),(654,13245257667273902309390),(655,11179303436498420744286),(656,12359813951735843831822),(657,3547439),(658,9298280542513307353304),(659,14315123807345938333762),(660,3383607),(661,163354646046384696539016463816118745096239),(662,3449143),(663,15704481907),(664,2810167),(665,3547447),(666,3383611),(667,1040450824424702118),(669,132506722107597),(670,29922832695026112912244742),(671,11695686131284848214050),(672,15436136550),(678,3547457),(680,127008090284167),(681,3252585),(682,14647165200672710262850),(683,3318099),(684,14942313105852063088706),(685,15052993570294320398402),(688,16913268937),(691,3383631),(692,101251891319779729364008998),(693,3481935),(694,3514703),(696,72846340947968886241296578),(698,16241442930),(700,3383639),(702,3449175),(704,3514711),(705,16107225200),(708,2535600817311215543840439949131810),(709,7626800096937082437923053761265760),(710,123709488152729),(711,1116928445541433369),(713,1097756),(714,15704572010),(717,2941281),(718,3449191),(719,2393596711475411548228560101957654),(723,15705358563),(724,1089997561647743031),(726,3416427),(727,2393611570080613610831851221827631),(728,3481963),(733,11806479192865622130736),(735,15680295474736128458800),(736,16711868569),(737,11437526296992653131814),(738,4501537040870077562959),(739,2596420795723314992150918662979598),(740,133606435250346),(749,1013422620462784566),(750,1695825),(751,15503909071),(752,1711436585998639164),(754,13960339527),(755,123708749971502),(757,114852675792889672121147421),(758,1026919683100868776),(760,911162559152462536124746440781),(761,1121530461929537689),(762,13577366650333239574576),(763,4612231017211601076284),(764,15495841549746455822430),(765,96718788228419618752167965),(766,15790989454925808648286),(767,132505111470256),(770,11843386223151964602462),(771,8389615670),(775,316950433342860874519413391408),(787,8892272009661457465512),(788,1711436585461702716),(806,2596428236965737206653307278721056),(807,1103510016911671490),(823,117269494144196338226946082),(824,2596457943597154669227092922859549),(826,1097782),(828,1097786),(830,778304),(831,13429788193594314203180),(833,13825523790),(835,16980418748),(837,15033483360),(838,954875284611940486),(840,122105197422654854925770786),(842,124826313759667769133744187),(844,123617277192009961460531234),(845,9187573055923462799573),(847,16644096120),(849,1135006073687965820),(850,14563532854),(852,13825335350),(854,1026944424662859970),(857,15638126793),(858,98967590600758),(860,21270102396307794387358044236804456486),(861,1094503917571219669),(862,9298253519816232853708),(864,4929207435329698817189611755372738),(865,123617129618052973334986786),(915,41377110001486068179854265034285219872),(982,13429788191944845393964),(983,131951059410991),(984,12322934001327489499206),(985,126457662546031),(986,125358889902274),(987,1695945),(988,316949526648482645599542796338),(989,16108011631),(990,3383655),(991,9150621011627119288416),(992,2596450522304369832754203433762848),(994,3449209),(995,1121528814205796553),(996,2596448046424512667958534155403296),(997,96718234961208694821560337),(998,1094503917638443206),(999,8412692696941886718105),(1000,3383599),(1001,2596448046424512636449281829961760),(1002,36876702132791713634959448),(1003,15237587132714522099806),(1004,316949224417000716495858483225),(1005,15101239504),(1006,2596450523211359444474287763423288),(1007,316949526648482647251092176928),(1008,2596450522304369846280947113787424),(1010,3481959),(1011,38689869460746878073749542),(1012,8265118744344961491001),(1013,15839617219),(1014,118211460325511),(1015,11843341150867578830886),(1016,13614273654228081557598),(1017,8412670175645416308881),(1018,91277958128501720202207274),(1019,96718788444595699400957984),(1020,1695815),(1021,1080925487582650427),(1022,131956831281259),(1024,16644751479),(1025,16644882551),(1026,11142315338119512449038),(1027,96718677547955175890878481),(1028,316949524692902574562702868512),(1029,2596450523211064197465174979248160),(1030,4888645085047202535160733646651424),(1031,14020088512500382261301),(1032,14430118089),(1033,1515699),(1034,316944991221079019703834640431),(1036,8322285632),(1037,1139543212648366288),(1038,1121523864993988761),(1039,139104933011634),(1040,139104396075234),(1041,123709018415257),(1042,1139543212648227017),(1043,132506252411087),(1044,1121530463808848073),(1045,139104933011682),(1046,3514721),(1047,2892097),(1048,123709555400905),(1049,132506252411081),(1050,309521886043632801800960540720),(1051,3416379),(1052,15033442362),(1053,16913268865),(1054,316941969976531214697335488541),(1055,1097792),(1056,2028448957264014187371642338213922),(1057,8412728724089973891266),(1058,9335079445721024839833),(1059,284754923422195782868470538262),(1060,1139536065151434946),(1061,3481903),(1063,2072805),(1064,1035951066040360999),(1065,1053968764360220736),(1066,75264635363109006095352008),(1067,299617157098781635692221366304),(1068,2629943),(1069,235228254685754509524822335510),(1070,940873120095352198417707663405),(1071,14362271808),(1072,2596450522304369832744856712429582),(1074,138546787573847),(1075,139103523373250),(1076,1117015867252219958),(1077,1121528813870399654),(1078,3416445),(1079,136354475016249),(1080,27587070081730625902063692719007721929571882385414),(1082,131955220668480),(1083,16309330098),(1084,13023977812529401692192),(1085,111225898279992691517825041),(1086,1761475),(1088,1139547611231699122),(1090,2596420795723314992150918394544142),(1091,1135039056150757441),(1092,16644055165),(1094,1139547611231748312),(1095,16644055153),(1096,123708480913472),(1097,136355549806721),(1098,16644833409),(1099,1139544862318100653),(1100,131956831969391),(1101,138542827675707),(1102,126450682830909),(1103,133048557903933),(1104,13577312604388730871887),(1105,113257147269167),(1106,13825335360),(1107,886401642488316187993707167782),(1108,279805884750272098667825020966),(1109,1990885),(1110,13577366650333038239821),(1111,131957099716711),(1112,16711983288),(1113,132505715417264),(1114,3481969),(1115,16108044399),(1116,309520677191730770604596805674),(1117,1053965465556877359),(1118,128657893744736),(1119,127007553347719),(1120,11585118287070851620893),(1121,96718788228417968880746513),(1122,3449203),(1123,3383667),(1124,101716705247376),(1125,15436554407),(1126,14497276099),(1127,37783433390964441770033184),(1128,124524082331790107717861432),(1129,1135037413930442924),(1130,1089970077414260850),(1133,3416435),(1134,916113412504594915006008148018),(1135,1116976274834137143),(1136,98967590600762),(1137,213862662881379),(1138,98967590600768),(1140,118760544059456),(1141,886400735498758529246915125295),(1142,1035945567341568064),(1143,100949106390486919353589774),(1144,96718788480624496352821280),(1146,1139543212648317098),(1147,124825944802264998271008806),(1148,136352528539703),(1149,916112505662629218849355423799),(1150,72846340947976033335263408),(1151,11585104780670083227703),(1152,128646484713515),(1153,1139543212648366256),(1154,132505044328646),(1155,1085497268072218825),(1156,1044962122311327951),(1157,282281160255261575416230772770),(1158,9298248963432396005392),(1159,1026944424126046402),(1160,131951059542065),(1161,1080943079768596527),(1162,1139547611231781052),(1163,1116927895785627673),(1164,127007553347785),(1165,118761685901513),(1167,8412728724089973784721),(1168,68723772203067),(1169,1026940025743933634),(1170,1080977166776803382),(1171,1026944424528675010),(1172,14430101639),(1173,9187505493132019597506),(1174,8412692695292619317442),(1175,10201325592),(1176,125359426699458),(1177,15772434475),(1178,930969599633477189228986564633),(1179,132506252337350),(1180,16616688732438838669006218255830958086),(1181,9298244509318241878224),(1182,4694637640021445719787549483868935367191617574),(1184,125908444364895),(1185,117661570195551),(1186,8412728725189284135007),(1187,1053959974374162527),(1188,963883579619401744),(1189,117661569376302),(1190,1080981572138434655),(1191,111225898279992691584794671),(1192,2474746158743814272593145599754265),(1193,29319919509893120245760032),(1194,2596440612436383308479007469862934),(1195,3023201),(1196,8412683683694915371161),(1198,12987061823977843589145),(1199,11474451310337530920992),(1200,1139543212648243401),(1201,37783396492997436017147960),(1202,127007620407462),(1203,127008090284239),(1204,11806479192865420607517),(1205,13356005721448725102666),(1206,1121528813870252208),(1209,139103993348301),(1211,911162558709727166456853553200),(1213,1585329197751590944),(1214,871548477747684348346489184288),(1215,15348267597156779409502),(1216,73450914556265487358607560),(1217,911162559004888583535338512432),(1218,1121528814205984976),(1219,111225640025577860217970735),(1220,76171219020334487710736585),(1221,2596450522304369832749255295909910),(1222,2596450523211064197477269607170073),(1224,127000640020519),(1225,1121528814205984944),(1227,76171514199766513923948752),(1228,1121523315976634537),(1230,70126220951343373106135234),(1231,1121530463808970968),(1232,13355929156955920621615),(1233,1094503917571219657),(1234,15503908999),(1235,9187573055923462873301),(1236,15975456864322930016288),(1237,138554573152482),(1238,128150749096656005726191675),(1239,1135039063265132748),(1240,12618009843415447429145),(1241,2271889873848535090615370251567138),(1242,2535581007851665260734022372622370),(1243,15053101674829869383732),(1244,2596428236965589632700717333872672),(1245,886400735498763035597200875599),(1246,132506990542953),(1247,29319919509893120178651165),(1248,127008023109713),(1249,1116976276444995642),(1250,62481017786297585044886326282075963464),(1251,8892357587951592947865),(1255,118761685917897),(1256,9298280541963685331113),(1257,1085494518957547718),(1258,132506923581645),(1259,132506990485703),(1260,132506990485680),(1261,15839617067),(1262,8412728725739174199490),(1263,119303387602998),(1265,1044962121573015718),(1266,556757449782777159774275282973507859963922),(1267,6937420967582946161722907503001670),(1268,11806479192865622065184),(1269,1121528814205788361),(1270,1094503917638443079),(1271,6775141881294957445108094821040198),(1272,12987070831177098764368),(1273,8412683683694915035271),(1274,136901546647641),(1275,41377110001486068179854265034285211680),(1276,96718677764131257345048623),(1277,9187505488733100589209),(1278,21270122678717397669922433979629436957),(1279,21270041529271035740309942820357275677),(1280,76171514204273961842016472),(1281,37783433390964441501401117),(1282,623958656317267295704977768477),(1283,96718788498638895130804256),(1284,886400735683257500131486654502),(1286,9298086833846011830353),(1287,1121521666642092226),(1288,1121523865061040297),(1289,9335174030111171870889),(1290,886400735498763035596462612518),(1291,626470506330048875623198916802),(1292,132506721845329),(1293,16175112368),(1294,1445724207446843452),(1295,53330609184793),(1296,9298276032309361516649),(1297,8265069165717538734161),(1298,9150675058121249792105),(1299,1116991675178483832),(1300,9187573052624995147992),(1301,9298244509318174679241),(1303,1135043461781430389),(1304,124806650757288),(1305,16376553657),(1306,9298249016208954138736),(1307,13960339651),(1308,930969599633477189230731780152),(1309,153824247165813226898073070772647151149090),(1310,15302582476),(1311,136903225057464),(1312,886401642488316187993707397158),(1313,93696104969681552993083414),(1314,8412589094906856038568),(1315,927840490828922958),(1316,1035941169227751463),(1317,128658296397871),(1318,1139547611231748280),(1319,2434166482744992868098160277864488),(1321,302093943945603180295008944160),(1322,1008905284121591904),(1323,2474753588802381252976713807822880),(1324,1117019159478525991),(1325,1085495067438088337),(1326,96718788444595699669393440),(1327,93696104717477773628850195),(1328,134705208270977),(1329,133055269232695),(1330,1121520015294005401),(1331,16711983320),(1332,96723363782084074471358512),(1333,128656685785135),(1334,136355549028417),(1335,109412398870107956040917039),(1339,4237642504635109554163058745624980222785298480),(1343,128452869835063674763231274),(1345,1121530463808970936),(1346,1121530462734844057),(1347,309520677302469799986300674090),(1348,132506923409578),(1349,1085495068646047889),(1350,123709555335313),(1351,15101190349),(1352,8412728726289198366865),(1354,9335137998564903895216),(1355,11437733491712637460530),(1356,616566985757479882396976824496),(1357,1414193508939948087),(1358,1053959968803962939),(1359,1139547610829095128),(1360,113643491687329515422146616),(1361,1089988765822926907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a28cc5bf0a91 0x22bc3c745398536 0x474478454f8ffa 0xfcc24587de8abf) (w 0x7340e882d48aef 0x6de29f81b68af7 0x264a29fc1f911d5 0x187207dc0fb01e6)) (q (w 0x9fe13f861104e2 0x16fe1fc83f70e91 0x172e23384630dad 0x11fc15d82310631) (w 0x4b420945d38902 0x237c2c7862a8baf 0x237c48b862e8b1f 0x184e08f87c08bdf))) (q (q (w 0x120231bc09d1489 0x253a342c44d030a 0x29c43046a78fe2 0x2fc00b46b187ee) (w 0x1ac623286b08e3f 0x1e123a0c8f70b09 0xc42e347559156 0xfb43a645c7823a)) (q (w 0x5e4304475787f2 0x71408e87598c42 0xdec50c47c3838e 0x1fc608f89768fc7) (w 0x1ff63f8895712f5 0x1ffe4bd89571141 0x205e4bd882f0fed 0x23ba28ec51d06d9)))) (q (q (q (w 0x11c2290c0a70a42 0x1212426c35b06ae 0x7541b948618726 0x67407f486383ae) (w 0x1e9424686f681ff 0x21fe248874e90e7 0x75c00281d50185 0xfb408f880a8187)) (q (w 0x13443094883899a 0x118409d87b88c27 0x1b403a86029117 0x159c2bc804c915f) (w 0x235e0538a14809b 0x134c0bc82e908ed 0x239e0fc836e91b3 0x1d42479c4670a7d))) (q (q (w 0x289a48bc6cd02f2 0x1d9235ac6b502f2 0x1194367486590ca 0x19622e5c5cb0eb6) (w 0x1b44fe491d80da 0x1244371493f89a6 0x18de075863692af 0x256e230845d0dad)) (q (w 0x16a64ad85a90db9 0x1e6a4b7c0a71411 0x25c629786f90926 0x25d637484930e95) (w 0x1bcc37b8a390df5 0x1bec06a879c92ef 0x1bec249879c92f3 0x265624686f4931f))))) (q (q (q (q (w 0x122e249848b0df9 0x266e36284930db1 0x272637b80d50f31 0x222a028c0510ded) (w 0x1234351488b8922 0x12343d449cb91c2 0x122437c49cd8922 0x18fa4e6c9cd0dfa)) (q (w 0x1e424f0c62b08ca 0x122c4ca49fd83f2 0x17b62f68880932b 0x22063cc84930ded) (w 0x122e24589950f3d 0x1bea4cac2710fc1 0x1e82505c6f308ae 0x1e7a50ac7a512c6))) (q (q (w 0x259a50cc6fd01aa 0xd9410682dd046e 0xb7650a87a2846f 0x20a50aca9d0dd5) (w 0x234204ec09d0006 0x289e1be88d18fae 0x1a9e22b837d0d4d 0x1baa1ffc12107fd)) (q (w 0xc43a84a2d9546 0x7ac4c44a398c42 0xa9623082a49313 0x21ea477c33111dd) (w 0xfe4196487b89a2 0x271e0f089c6865b 0x290a49ac4591269 0x13443fb4a4388c2)))) (q (q (q (w 0x17c626185f08fef 0x2a2197c32f12f9 0x13244c140a988b6 0x236622d88d892fb) (w 0x10fa479c3f511e5 0x12342f5443f8926 0x11460f584508bd7 0x762201c3eb0805)) (q (w 0x25c22741d986ae 0x1f6622d87d8889f 0x20d22d7c45d0b5d 0x124c1194835891a) (w 0x260e0f48a988467 0x1fc20afc4b902bd 0xfe42e347f187f2 0x235e1fa88d68b8f))) (q (q (w 0x20f226ec35909b9 0x1fc49c483d89a6 0xf7e04c83de80ff 0x205a3fec3eb0ff9) (w 0x1314338481789a6 0x1ae622b86b88ce3 0x14822bbc4c50aed 0x12344fb452187ea)) (q (w 0x2ae26580aa9273 0x10a2026c3310099 0x7ac4e349f7869a 0xcbe265832e938f) (w 0x11424bec3e912f9 0x69441a422b8456 0x20d60f0898288a3 0x157a3f8c4d10fe1)))))) (q (q (q (q (q (w 0x118c46b455f899a 0x167e232859e91af 0x183a405c4cd1015 0x286c0b2460f8986) (w 0xf7e09583de82cb 0x19c23fec4d10ff9 0x27544d5467180da 0x136231804c9307)) (q (w 0x187c522c4910c15 0x1914248862c94a3 0x1904249862c94e3 0xd043ed831a94e7) (w 0x1f6e4e186ea8637 0x288646889631441 0x46c40783551215 0x1c72407c3bf14de))) (q (q (w 0xbbc320490b8af6 0xba43764a6f8eba 0xfd43a646eb8dd6 0x28923d9c7b30f22) (w 0xb7616e88d11442 0x1d92510c3e9144d 0x1bca512c77505d2 0x8e2513c6f507de)) (q (w 0x20c211cc5030ac6 0xc7c493483185fa 0xa5443e892694eb 0x249e1f88748852b) (w 0x29e6470849111a9 0x29ee3c984910de5 0x29f637684910ee1 0x2a063d084910ded)))) (q (q (q (w 0x1e8c3af82e90edd 0x2a4e24886fa8ebf 0x1db254cc6eb0df5 0x2a8e3768a9d8926) (w 0x2a963d183e90f29 0x18b2038c0710c19 0x1ba2553c6e300e6 0x1c4317487f90fe)) (q (w 0x1c3c247871280e3 0x2aae24886e89553 0x1c3a302c6051185 0x1d82556c70d07de) (w 0xfbc2ca4aaf85d2 0x10cc01745958a82 0x2a562538a949563 0x1e3a476c8ed0e05))) (q (q (w 0x37412e4927924e 0xfbc1fa874a9567 0x12343a94927924e 0x1d40398600956b) (w 0x2ade03685928c03 0x22bc32a806b0c19 0x3c410883509573 0x79c424421184ca)) (q (w 0x2af644d843e9577 0x281625b8a050ca5 0x233e502889b119d 0x233a223c4470859) (w 0x18d20c1c4b70306 0xcc43a844b18962 0x12c43a847638ec6 0xa8a258c3310e92))))) (q (q (q (q (w 0xd8420642a38456 0x1cec0f848cf86be 0x281617f82fd0f12 0x1bf255fc0a70b85) (w 0x277c3664ac1836a 0x6d4032885693bf 0x1e34517866110af 0x10cc42b4ac38976)) (q (w 0x1439b873f0b26 0xb8425d8ac30d5a 0x1ab225dc0090642 0x215e19081e51156) (w 0x5f442b84bb0cf9 0xc7c5028301125e 0xbde4ef800905ee 0x49c3e582750a31))) (q (q (w 0x196430186250cca 0xb6a25dc6670cda 0x49c25842f785ee 0x215e19887528963) (w 0x244a2c9411289 0x1bc30142f785ee 0x2afc3c84a0580ca 0x280c3014abf8db6)) (q (w 0x180e25b890d0c46 0xe9a17bc26105ed 0x22445f8083011a 0x49c0304083917e) (w 0x236301862080c3 0xbdc00482fd0681 0x180e42b8764874f 0x196e32d83310cb1)))) (q (q (q (w 0x2532360c6c11491 0x19449d8969143a 0xd042c7892f0462 0x180c17b81eb1046) (w 0xe9c004865b128e 0xae07a802a8ecb 0x215e3b083310e9d 0x216c3b286c10e9d)) (q (w 0x196c37481b50582 0x24bc4ef833100aa 0x19f4022894b0b1e 0x2430188230682) (w 0xbdc0f581e703c2 0x2419083a70ec6 0x233401142f784c2 0xcc4366402385ae))) (q (q (w 0x62445843a78d9e 0x1b6a360c09b012a 0x1b3e366860910f6 0xcc402a88470dd1) (w 0x27423b2c3a7008a 0x7b41c98375017e 0xc3c17f89449047 0x211e00482f70682)) (q (w 0xc4c18786c11261 0xbdc00483410d83 0x280a17bc847146e 0x14643e544b7896e) (w 0x146617b8267024e 0x81e17b8267040d 0x2440881e51261 0x7f400441e585ee))))))) (q (q (q (q (q (q (w 0x1a425b47cb85ee 0x247c333861d108f 0x28d417b8009063a 0x1f2c36d87a302f2) (w 0x198230ec1e510fa 0xa7c5178617108e 0x2643c086b50852 0x26c1ae809506c6)) (q (w 0x187617b80090c3a 0x1cfc3c687cb0f49 0x273c498461d8c3a 0xbdc00486b5867e) (w 0x187630e867c908f 0x187c3cd85190c89 0x1464219879c90b7 0x12ec42d808d096e))) (q (q (w 0x2564497858f140a 0xc74498891f044a 0xfec17b8009048a 0x2332046c1e50c3a) (w 0xbdc004808d067e 0x1cfc423408d8cfa 0x5c3bc408d811a 0x1bc42f3813b0b5e)) (q (w 0x10a446a8433077e 0x1e2436a877d0f1a 0xd8c04c81ef06be 0x26c1ae81eb012a) (w 0xc84004861d011a 0x2334498408d8012 0x24143833f03cb 0x1ada25dc08d05ee)))) (q (q (q (w 0x24243bc8345040e 0x1e0430b842911aa 0xd7c3c486d50efa 0xd7404a83630132) (w 0xa3414784bb0136 0x23617b8009011a 0x233453386b505ed 0x234103c00905fe)) (q (w 0x1860da8060811b 0x25344a484bb8cfa 0x25043018293123e 0x99c4a1865b128e) (w 0xc7419082f7011a 0x1ccc0f8408d8012 0x12ec2c945198f02 0x1439f872f000e))) (q (q (w 0x1464147832104ce 0xc74046828d050e 0x1e17b82450012 0x185c3c684bb0cc1) (w 0x99c003890f0efa 0xa1c28c828f0642 0x2418e808d051a 0x1b12003c2f7048a)) (q (w 0x54a046c60909d2 0x1f3425844bb83ae 0x25344a48a05008a 0x247c408822d044a) (w 0x1c17b89310526 0x22ac004831d125e 0x1d9442b44b18976 0x1940c144e98cb6))))) (q (q (q (q (w 0x1e243c68a2f0cc2 0x10cc03284b68307 0x1cec39f87370b26 0x13a40c18847000a) (w 0x19f4497858f0962 0x5bc21884b68307 0x8b451f847d0cfa 0x247c4a4806305ee)) (q (w 0x2504301865b1262 0x60c18e82071286 0xbdc004833f125e 0x75c1ae893080c7) (w 0xa341408007135e 0xbdc0048063050e 0x60e18082da80c7 0x17a103c0630012))) (q (q (w 0x8bc35e80191196 0xcfc1228931044a 0x1f2c004800705ee 0x18c10389431282) (w 0x81c02283310d06 0x1d8c48b82c080c7 0x18c42b89310456 0x11419886e90cfa)) (q (w 0xe9c4a1800905ee 0x18e10386031282 0x26bc0eb835d121d 0x240318281051a) (w 0x24190800705ee 0x18b40328652800f 0x18e2f786c68013 0x81e26484c10f49)))) (q (q (q (w 0x1d0c38180750c21 0xbde222899e8583 0x180431c806f0c29 0x119428f81108663) (w 0x17fa19fc007014e 0xfd438643a7848a 0x92406344b18e06 0x16c1d344b7848a)) (q (w 0x1d2423286cc874f 0x1466533885489d3 0x130e26184c70e21 0x147e23e83710851) (w 0x16be3c884650db5 0x1c4214dc29b0681 0x27ca2f3c88f14da 0x91420642098412))) (q (q (w 0x18061e889d88bff 0x1c42301c11f0385 0x1c1a30ec4cf09a6 0x1c0a038c33100e2) (w 0x1b4333465b923a 0x1f7c32d85c50e22 0x1fec388467d800e 0x1ade2c781c88d6b)) (q (w 0x22243d584cd0e2d 0x18613a80608ec7 0x1d96095812d11c1 0x130e26188870e2d) (w 0x1b6a3e5c1791279 0x205a3fdc791014e 0x1462423c07302ee 0x196c3a14855857e)))))) (q (q (q (q (q (w 0x199c036876e8cb7 0x1d061a1874090af 0x17b242dc68710cd 0x11843d345ed9462) (w 0x115436f487b88b6 0x1f4a443c87b0dba 0x1c16747d3800e 0xcf6003833c859f)) (q (w 0xcea19cc0070671 0x1c19b433b800e 0xb4e00382d2866f 0xb4216ac00705a9) (w 0x1c12c42d1800e 0x96e003825a84b3 0x1f7a12bc00704ad 0x1c4a947df800e))) (q (q (w 0x223e00389629113 0x2632455c0071315 0x1c3eb48b1800e 0x1f7600387dc8faf) (w 0x17e2284c0070a11 0x1c4bf45f9800e 0x17f600385fc9197 0x27ba25fc007097d)) (q (w 0x1c4f248e1800e 0x66e003819a9213 0x24e2486c00713cd 0x1c393491d800e) (w 0x1a5600386948e4f 0x7fa00ec0070039 0x1c13641ff800e 0x1f8600387e084db)))) (q (q (q (w 0x100a45cc0071171 0x1c3f34403800e 0x107e003841e8fcf 0x2542156c0070559) (w 0x1c4ff492f800e 0x24ee00389be9273 0x13aa41ec0071079 0x1c3ea44eb800e)) (q (w 0x17de00385f68fab 0x202a3dcc0070f71 0x1c52b480b800e 0x25060038a52927b) (w 0x2a1a4a1c0071359 0x1c1194945800e 0x183e003860e8467 0x1f0227bc00709ed))) (q (q (w 0x1c05547c1800e 0x15de00385768157 0x1ac2142c0070509 0x1c29046b1800e) (w 0x19c600386708a43 0x15ea288c0070a21 0x1c49f457b800e 0x220e0038882927f)) (q (w 0x222a309c0070c25 0x1c1ff488b800e 0xb7600382dc87ff 0x23424a3c0071441) (w 0x1c48548d1800e 0x25260038ab09217 0xba302c0070c09 0x1c4ca402f800e))))) (q (q (q (q (w 0x1e00386a69297 0x10a2353c0c511a9 0x160416948d583ae 0x25461468260929b) (w 0x254e0eb835d0525 0x258e3c684c70e15 0x25fe39f84c70e01 0x262e1ea805b0821)) (q (w 0x2636498830f1065 0x1bca4b1c97f12c6 0x16a24bfc6630356 0x298a4caca630bbe) (w 0xcea4d6c87b0b82 0x55c0c4487990f2 0x26fe2c8897a935f 0x191435f88470e25))) (q (q (w 0x211e4ca874f135a 0x1d3c4e7c0310039 0xa6c49849d1932a 0x1dc417f89d10c3e) (w 0x21ec39b8785108e 0x12f435f484794c6 0xbfc1a049d18e26 0x99c138877113bf)) (q (w 0x264412d49e58e9e 0x1f442b389b9021e 0x1afc2a18177023e 0x12b442389d10e26) (w 0x19143a785a90972 0x298c4ca89e5135a 0x194334484790f6 0x19144238713132b)))) (q (q (q (w 0x24743d44847935a 0x724417833c9373 0x206c170811304ce 0x27462568a131206) (w 0x2fc17c83db1325 0x27441a983751332 0x5dc1c987370f0a 0x26b432280731372)) (q (w 0x211c3d087130df2 0x274643d8a630b52 0x20b443082e10679 0x724226854b0312) (w 0x206c08982670876 0x27440f683531206 0x1be40bb80731372 0x12b439b87850e26))) (q (q (w 0x1e841c989ad0c8a 0x26e62d4887b108e 0x112c0c480c511f9 0x267c4308a0102ae) (w 0xe4c4dc877105fe 0x16a44d688470f42 0x1cdc3c2887b14c6 0x47c54587a08b53)) (q (w 0x5941a048478226 0x1a9e07586a690f7 0x267a47ec0b50215 0x3dc4b649ad8896) (w 0xf544c940f7930a 0x3544f487ac9373 0x76605e81d893a3 0x1b7247ec8fd0159)))))))) (q (q (q (q (q (q (q (w 0x67c0e145a98b52 0x34c26f808b02e2 0x43405080a5019a 0x27962a68523021e) (w 0xcda4f3c06d0cd1 0x132c17485fd105a 0x279e4f3871293d3 0xc44034829b0c3d)) (q (w 0x1cdc3c288490cd2 0xc4638989e70ee2 0x5e42188a850f4d 0x17a42dd849f02de) (w 0x47c28487d70a9a 0x1be44e686bf07da 0x16a433481b50dba 0x1ea426389e70ee2))) (q (q (w 0x11da188c7130622 0x26f62a387c5137a 0x1e844f7c9c71261 0x1dc439b87850622) (w 0x21b4465431193ce 0xc444ca864493cf 0x3540cd43118e26 0x16a417087de932b)) (q (w 0x220c36e49f38622 0x8442ba49ff8622 0x5e436e457592e2 0xcf42c8854d0fee) (w 0x27fc2ba874f04e2 0x1afc3d384cd0622 0x1afe16d87608aeb 0x1e9c2ba82e105d2)))) (q (q (q (w 0x1d860da8a5c8aeb 0x248e39b87851245 0x1cdc3c281e710cd 0x27fc0fb892293ff) (w 0x27fe1f686129247 0x12249ac4331269 0x130a024c0f301f2 0x130e41d876312c6)) (q (w 0x1d8e47284d314a9 0x18743b784d10e0d 0x1c4c29586c68c3b 0x1c2437f870d0e1e) (w 0x1dc429586d09077 0x1d9c390876b0eda 0x14ac269883a8a57 0x25404c87628a57))) (q (q (w 0x134c380483b8136 0xc8444a49638e46 0x134c3864a038986 0xa3441d4a058ed6) (w 0x134c3874a1d919e 0xe7c1754a218eda 0x1b4426986c6945f 0x295609d86f694a7)) (q (w 0x219c4f5839d153d 0xc8430e4a5794ce 0x28bc2434a638986 0x134c3894a2f873e) (w 0x4bc20944d38ee2 0x27ac1ee84a3145e 0x219c1448a03073a 0x2874261832112c6))))) (q (q (q (q (w 0xc3c30e412f94c6 0x7ac1138ab30bce 0x4be09781e103d2 0x4bc190896310cd) (w 0x4be5318a1d0986 0x4bc148828f0c39 0x14ac00e412f84c2 0xfec234847f02de)) (q (w 0x225430e85a71056 0x8c43e384a30986 0x187444a84c310ce 0x219a251c9631076) (w 0x187426184a312c2 0x128e41c89631076 0x1d8c295c14f0859 0xd4c2208a4d018a))) (q (q (w 0x206c1ed82f9133a 0xe4c4b6898501ee 0x225409784c30946 0x4be4b1883b0c3a) (w 0x12ac053813b0a35 0x1ed2251c4af095a 0x4be097883b12c6 0x1b1a257c39310c5)) (q (w 0x188228dc62f00aa 0x163c03145e79016 0x163e19084c280c7 0xa6c424412f825e) (w 0x225641988488c3b 0x130c530847b090d 0x4bc508499d825e 0x128a4f5ca63073a)))) (q (q (q (w 0x85c06a8a05068a 0x134c09783531442 0x12a421883b9003a 0x27ac3b180f301d6) (w 0x20e44ec8a530226 0xe744ce812f111a 0x130c4b1883b10ce 0x2a7c5318a030b1e)) (q (w 0x20ec4b18867073a 0x4bc2618a030b1e 0xd4c10b412f94c6 0x1fac39744a387a2) (w 0x26141b182928987 0x2664509835289a7 0x134a2c7c39f111a 0xcea269c99f135a))) (q (q (w 0x230c3b1c54b105a 0x18443a182c10d5e 0x3dc1ef84d304ce 0x4bc3818a4707ba) (w 0x163c1c98863135a 0x21840b7899f089a 0xf6c1d5868c8583 0x3dc4c28a310006)) (q (w 0xd8c22682c101ba 0x26b41c988630b1e 0x1f5c1534003933e 0xb0651b8a56854f) (w 0x1c1c37685fb0cb9 0x44c43c43ab825e 0x185c50d819d00ea 0x4bc38587690d0e)))))) (q (q (q (q (q (w 0x219c0ea826489a7 0xa4414684d30512 0x1fac43344d384ce 0x134c160461787a2) (w 0x134e277847c8583 0x13be21088c50bf1 0x196c24381a30415 0x219c190839d0cb2)) (q (w 0x1c6c09d84210862 0x150c2fc88c50e8e 0x13a438186cd0fae 0x1ba409782c10006) (w 0x1d3c1a282c10e9e 0x1d241d485a71056 0x1d2a105c0030582 0x121e160820b1042))) (q (q (w 0x674190865b0389 0xd44285891502de 0x82c3a583d1090e 0x13a438187d70a86) (w 0x82e09780030582 0x121e1a8844109a5 0xb0400187470e36 0xb0410589271042)) (q (w 0x20ac43f420b8006 0x1d1c38d848709a7 0xe10580030582 0x16f4105ca4911ed) (w 0x12cc25a83bd080a 0x150a160c3430e92 0x24540ce81c30416 0x1c0c097811f0582)))) (q (q (q (w 0xd0c3a484b3096a 0x1abc1bd816f06a2 0x134c1a8850b111a 0x21fa105c0030e9a) (w 0x82e105897501fa 0x1c0a160c8b5097d 0x49c2034487922e 0xb562c082d4824f)) (q (w 0x6c405a80290799 0x43c01f84070292 0x16f43b087f7038e 0x159c2a6852309e6) (w 0x1042014c0690ade 0x26a4284403f8522 0xe5e1cb84128363 0x134e3ae84670db1))) (q (q (w 0x13a651489a31301 0x13ce23e89af0909 0x142a2b7c5b1097d 0x14e4424468793f6) (w 0x1abe138833c8d1b 0xf8604b844d07c1 0xe42385c0bb1365 0xdec3e4476982b6)) (q (w 0x1f26208840d0226 0x1fd241cc1bb02cd 0x1b3c36347f587ee 0x20ee4f384a08d9f) (w 0x664431c3bd13b5 0x156a0ccc1ab0bd6 0x156a173c2e305ce 0x13aa43cc26f04d6))))) (q (q (q (q (w 0x25342fe48f7898a 0x1f5a48bc3f503f2 0xfac4a5494d8922 0x238448485649297) (w 0x13416781dd0552 0x161424985670af2 0x7e41fa833d0fc2 0x694246883a809b)) (q (w 0xaa6187834083bb 0x1b8a2b2c56f0765 0x1ab22b7c6fb02f2 0x66a356ca8d0a72) (w 0x42a41dc4610276 0x21645034909823e 0x17ec33448599486 0x1c4c09786f90622))) (q (q (w 0x25c41f9880a92c7 0x11443d449818f36 0xf04089898107a2 0x151c3e2847706f6) (w 0x16a440683bd12c6 0x1be400e82e10622 0x1c4c36e8179025e 0x13dc19087a88783)) (q (w 0x16a41e087a108a3 0x1c4c37c801d0622 0x16a422886f88783 0xc4400e87a10e26) (w 0x11442ba877088a3 0x114623487130f42 0x20b416d8aaf0671 0xc4433485fb0a96)))) (q (q (q (w 0x1b740bc812f0df2 0xc844e645758e26 0xfe4413874e9333 0x17ec2a189990fae) (w 0x7418885a90cd2 0x1b740bc812f0df2 0x15d43b884510e26 0x99c49e87708aeb)) (q (w 0xdec30f8413108e 0xfcc4688113023a 0x16a43cd89711302 0x5e4097801d0622) (w 0xb8422887130dba 0x1e143da48478aea 0x19c433449818e6e 0x260440683d10f52))) (q (q (w 0x1b740bc83110b52 0x15d417084510e26 0x27343eb4671908e 0x1d3c2a183d107f2) (w 0x16a41e08963101a 0x5e4097801d0622 0xb8422887130dba 0x19c43b888470aea)) (q (w 0xf0415d82928783 0x11442ba86710ee2 0x1ea21e0c7370f0a 0x4741fc826d1092) (w 0xa7c146861f0e9e 0x1cdc3c285a90532 0x1c4c37c801d0622 0x1d3c49180028533))))))) (q (q (q (q (q (q (w 0x1e14287445187f2 0xa641e087a70e6e 0xe4c18485248aeb 0xfdc1f987930f36) (w 0x1e9c00e87370f0a 0x772338c5750782 0x9b40898411077a 0xa642ba87a90ce2)) (q (w 0x4bc37c83110b52 0x235c35f42998e26 0xf8c3a7837b061a 0x104401f840f0f26) (w 0x19140ee83bd1326 0x167430f8a0702ee 0x17e4089811d0a86 0x1e142d4826d0fae))) (q (q (w 0x1b7400e83110e6e 0x1e9c389812f0df2 0xfe4e687a90782 0xfc1fb87270f25) (w 0xc443d489cd034a 0x1e9c38986f9003a 0xfe14c87710782 0x1dc4097897113e5)) (q (w 0xfc00e84510532 0x206a2bac3c10f4e 0xe4c2ba82b9048a 0x1e9c01f87370f0a) (w 0x25c43ef45758782 0xb842ba83511042 0x1dc409783110b52 0x1e9c01f84510532)))) (q (q (q (w 0x8ca14cc01d0782 0xcc01a807f1072 0xcfc29981150232 0x25c406a8509050a) (w 0x16a43c187350f36 0x1e4c41080a70df2 0x1c4c09786dd06a2 0xa64001801d08a2)) (q (w 0x114601f83c10f4e 0x55c1a986a70771 0x85c4cf84a3081e 0xa64228839310c2) (w 0xfe1e087a7007e 0x2664416897b0ee1 0x16a452e86130a96 0x4bc10bc89f07da))) (q (q (w 0x74188803f0f42 0x99c41e42998e26 0x1dc4101866904ba 0x1cdc3c2899910ce) (w 0x227c30943c18df2 0xa643a783c1081f 0x13dc3d4811f07da 0x1be4188803f0f42)) (q (w 0xa6638985a9003a 0x148c0e381910fe9 0x17743a741918a9a 0x1dc42c8897b0676) (w 0x47c09789990322 0x1be4188803f0f42 0x7414c87930e26 0x1e841f6840f0dba))))) (q (q (q (q (w 0x16a400e8713007e 0xa24433403f8622 0x5e44af85c28513 0x12ac3b142998956) (w 0x15e44d843c184e6 0x12f422985430836 0x24b4242440f8966 0x246220dc47f0896)) (q (w 0x1ed40b244518fe6 0xfbc1e884c282cb 0x114e2a088990b2a 0x17d2251c34509dd) (w 0x4bc2fe44ef823e 0x1e9408f87168aeb 0x9fc511876e8b2b 0x17f61f6876e84ff))) (q (q (w 0x184e379848d0f2d 0x62230fca671521 0x110c34d8a83061a 0xc36048809707be) (w 0x1cca322c22103b1 0xa4c18c4669895e 0x21844b682bd1166 0xb4a15eca1b1506)) (q (w 0xfdc302431980aa 0x1c4c55484a28c0b 0x128e097870f0e1a 0x19c625987ef0fed) (w 0xcf234dc2e90671 0x124c38746a785d2 0x2a7454c46bf8dc6 0x1be6234804505d2)))) (q (q (q (w 0x186a393c11f1391 0x122a39ac60b0926 0x124c332474f8642 0x1b435f47718ca6) (w 0x1e1655187710f07 0xa1c15447938e9e 0xaa60f58834850f 0x29723cdc4c7140d)) (q (w 0x1422947a189a2 0x1abe26786ae88a7 0x229a2cfc3f70b3d 0x7bc55d47a787d2) (w 0x1fbe22a88dc8f53 0x1d82104c1e70411 0x130449a476189a2 0x59650d8164906b))) (q (q (w 0x1492063c8cf018d 0x133c1ff452594ce 0x20e622b894687ff 0xba423c9731305) (w 0xfdc19f402f898a 0x1f4e26587d2867f 0x27a225bc1e7096d 0xfbc4b7489988b2)) (q (w 0x1c2e1ab870a913f 0x2162453c463122d 0x75420d4859898e 0x11460f484508837) (w 0x25da186c4af0619 0x13143ef48b39416 0x13062608948898b 0x2742003c4c9000d)))))) (q (q (q (q (q (w 0x4bc33e48cf81c2 0x81e10382dc8cfb 0x1f2216ec4cd0f95 0x118c02644cd899a) (w 0xa3e1478260809b 0x1e9a0e3c12f038d 0x78c3d447a788ae 0x1ea624487ee83c7)) (q (w 0x2422104c1eb0411 0xfb41ff47c987da 0x1326264883887ff 0x227a0f7c1ef096d) (w 0x131c0ee44b788ca 0x11460f5845083bb 0x252a260c4890981 0xfb400344c7899e))) (q (q (w 0x128e55684a2800f 0x81a0c8c4ab0321 0x119416e420788d2 0x1ae03583c085bb) (w 0x264c4b6830d11a5 0x1cb424986e4861b 0x10b421887d28783 0x1e4c4b884b305d2)) (q (w 0x133e4cd898f02f2 0x207c267874f1545 0x133e35f848b12e2 0x1c2a3e5c2e90fa5) (w 0x84c04447ef822a 0x233415885a69073 0x21dc245842f05ae 0xac64b884cf008a)))) (q (q (q (w 0x1f4a41cc83905bd 0x1f3c5518a7302fa 0x10c44cd83250642 0xac421681d705c2) (w 0x122c3c984b3085e 0x25c4267804510ee 0x122c40f898e8563 0x2172158c2b112e2)) (q (w 0x123437647938352 0x15a4477485d8eea 0x1cba2b4c1f908c6 0x1bb243bc6e70466) (w 0x110c28f489f954e 0x116c0be87dc8a3f 0x1dcc3df858a919b 0x162e40188930ede))) (q (q (w 0x1e8a2b7c56f0d89 0x224e36d871102f2 0x234e36284650de5 0x194a46ec1790f35) (w 0x265244dc89b1582 0xfa4386490987e6 0x27f43a649178e22 0x1b1424886dc9247)) (q (w 0x25404c8a788dbb 0xc944e6492d8136 0x154207801c926b 0x29f437b8a71113e) (w 0x24ac15c89fb145a 0x25c4371893505f2 0x1244373892d139a 0x1cda207c6dd007e))))) (q (q (q (q (w 0x2a9a39bc6e70922 0x1ffc2de8311129a 0x97443f8a811142 0xef453e822d0452) (w 0xc841bd88670586 0x9c23e815508f6 0x12cc25a84ab0d0a 0x1cdc207892d12e2)) (q (w 0x2732013c9cd089a 0x55639b892d10ce 0x25c453c83d90771 0x10c528444d939a) (w 0x29c36e47ff8062 0xb6c51687ff0ad2 0x74226863701de 0x97453c887f04e2))) (q (q (w 0x8a411a83a114f6 0x29f40aa8399045a 0x24b425a837b1332 0x9e5408027081e) (w 0x194c371806d102d 0xc4410b871281df 0x55424880ee82ab 0x27341908a7d0956)) (q (w 0x2a04207848502de 0x1edc00e887f004e 0x24b439b89cd10ce 0x1b8c2488712804f) (w 0x7240b7848481df 0x22bc19d85910a9a 0x99c1f1811314fa 0xe743e389d9142e)))) (q (q (q (w 0xf44077886703d2 0x24b42078737004e 0x9e2558971139a 0x724077c11302c9) (w 0x1cc4ae85910a9a 0x1afc5518a73142a 0x5bc15c83150606 0x12ac5268321111a)) (q (w 0x7ac0f381e1004e 0xf544e54155873a 0x12143e380c5042f 0x78449581fd0552) (w 0x122c1ce81eb03ce 0x181c37041fd82aa 0x31402d89ca8553 0x1c5a1d0c48b0623))) (q (q (w 0xcc444f840f891a 0x96c4f686128663 0x16142b389cf11de 0x28343a9825b8676) (w 0x122c01384b50956 0xe84242444d8c46 0x7840fb80dd0826 0x159e1ce81eb03d2)) (q (w 0x784303c2f905b5 0x272a389c1eb03ce 0x7841ef829d0bae 0x96a1efc39d03d2) (w 0x123430586e904e6 0x9c25a84ab089a 0x85c4ec425b8916 0x27ec24283a1030e))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c022825b0662 0x7ac0f381e10ace 0xf7c42e848b073a 0x11fa0aac15503fa) (w 0xe740aa84450a56 0x14ec1954155804e 0x11f449887b50576 0x61e04d844511aa)) (q (w 0x235423f831102c9 0x61e013848b030e 0x7f615d87b50ae1 0x17fa0c3c18706c6) (w 0x24c4221832b0492 0x9c0c38a6708fa 0x7c41d389ca830f 0x122c0138443088a))) (q (q (w 0x85e0c3839f06be 0x85c12dca330901 0x85e0aa80270976 0x7c402d80db1511) (w 0xd7c10b82bb02ca 0x9c24584bb030e 0x213c433418782aa 0xc4622088d5042f)) (q (w 0x5560138155030e 0x28c20c3c311004d 0x324415881f029e 0x53e01384410a16) (w 0xc0c2e98813103d 0x11041ec814f062a 0x53e1908187004e 0x110452686b30ba5)))) (q (q (q (w 0x2a5c4cd43118642 0x1644113853306ee 0x1141cc895d111a 0x5bc4158a3d0b4e) (w 0x7ac2598a730622 0xac4098818703ce 0xc8455187710f06 0xc460138915029e)) (q (w 0x22341cc85a71055 0x61c0a78311062a 0x6e20a7c027122a 0x6220dcc4a708f6) (w 0x61c18a81b90122 0x6e60a784a708f6 0x23b44bd859b06d1 0x20ac12e83430416))) (q (q (w 0x12d438888190e1a 0x22341bd84950966 0x10c13f4311804e 0x10e255833b04ba) (w 0x20b402189bb0ed5 0x7142a1854b0f7a 0x12cc25a84ab0622 0x114190888d06f6)) (q (w 0x82c013882b0686 0x1a430a404384ba 0x82e55c865d0e0e 0xc8435980430092) (w 0xe640b7819d02aa 0x223411a8229045a 0x3242f680f901e6 0x129c23d84410372))))) (q (q (q (q (w 0x53c013818703d6 0x2934118850a8087 0x10e01381870086 0x126324848d0c59) (w 0x7a40f383330655 0xd0442e40f98086 0x10c116823101f2 0x12cc25a851c81f3)) (q (w 0x1c441388702829f 0x6e655a86e8830f 0x1212118c0430ac1 0x3e411883119256) (w 0x3e60f081e703d6 0x10b41d180930281 0xd340f882bf0906 0x24e4d581d706ba))) (q (q (w 0x24c0f0c24504c1 0x26ac0eb835d076e 0x3e42458155004e 0xaec42a40938086) (w 0x1c5c2ca883c81f3 0x6e442e887304e2 0x55400e848d0cda 0x1b8a0f5c0430126)) (q (w 0x194c37e801d0ec2 0x21cc4bd85910a9a 0xc564b486e28463 0x2172198c89b0dc5) (w 0x1b8a118c1b90462 0x194c118836380da 0x55442e809303d6 0x123437340938086)))) (q (q (q (w 0x27dc28c41eb8e7e 0x9c19582bb057e 0x7ac49881550916 0x1c5a118c0430f1a) (w 0x25ec2c8854d0bf6 0xafe0b7848d0956 0x6e415f806d0e2d 0x24c118824504c2)) (q (w 0x21cc498866d10ba 0x12343c681eb02aa 0x10c2b082318086 0x55435e8026857f) (w 0x10c11881e70916 0x148451e80448743 0x7409089cf04ea 0x554439829b0c46))) (q (q (w 0x6e40f3848d0f1a 0x184c11882bf061e 0x10c15480430742 0x7ac4218340857f) (w 0x7dc0f4848d0f1a 0xcac02182bf0462 0x10c11881e703d2 0x16442a683148463)) (q (w 0xafe37e81b912f6 0x26ac3f9834d01f1 0x9c13081590f6e 0x1bc40f5848b02aa) (w 0x194c15f80430462 0x2174118815510e6 0x24e049816f0086 0x8c404983630ca5)))))) (q (q (q (q (q (w 0xaa2049c04310ba 0x11427486130a42 0x9c1a08831045a 0x9d400e81210916) (w 0x273c14d860b0372 0xa6c30587b70372 0xc7c495815510e6 0x10c0f580931262)) (q (w 0x24ea013c2310de2 0x111421440438226 0x182c24686228127 0x194c246866c81f3) (w 0x56648887c082ab 0x10c42168131032d 0x20dc256848d093e 0xb6c022423190da))) (q (q (w 0x280215fc2e105d2 0x7218ac39303fa 0x48429043639496 0xf9c37a41218062) (w 0x23c43ce43a18dee 0x21221d1c70f0db2 0x68c38143a78732 0x35428843d98cb2)) (q (w 0x49e13a812687bf 0x191c310868d0ee5 0x1cec032806900da 0x50c26d444d8f12) (w 0x50e0b881750cde 0xcfe0698033067d 0xeba23dc05714bd 0xdaa11fc23f0486)))) (q (q (q (w 0x25b21d7c0bd016a 0x96a123c993048e 0x96e06e84430576 0xa142a1815b0b75) (w 0x3540af87d70466 0x1b43174483834a 0x1972253c6250c72 0xd1437944ab80ca)) (q (w 0xba43f044e98dea 0x14ae06a87f48a3b 0x14ee15d81f703e1 0x24c2207c40f0dc5) (w 0x2fc0f645618a72 0x5aa05fc86b1326 0x166436188d10592 0x12fc3f2836b0696))) (q (q (w 0x174a164c5090a66 0x1104343850b1256 0x159e03688888a17 0x1a431f85610c31) (w 0x15c63bc872b00ca 0x253c2b18553071d 0x13e445a80250476 0xa412c80a1078e)) (q (w 0x221432685450a92 0x6d43b080610062 0x1e5c3a4821b0c32 0xc844878931123e) (w 0x1ddc1338571063a 0x1b5c34787790e56 0x11a408f84d107da 0x1de43958254804b))))) (q (q (q (q (w 0x9618f8663004a 0x24ac01288330f21 0x1de4395831f1262 0x1aec4d181f0804b) (w 0x204412282a08053 0x1c443d785f480c3 0xfb4160894e8437 0x90407382388477)) (q (w 0xd8c153423986b2 0xba416742c18226 0x1e54353876a871f 0x13dc3ba44d18eb6) (w 0xb4227cc6ed0ede 0x44c07f42d18b02 0xa9a07fc1c9038a 0x126a2a4c11f07da))) (q (q (w 0x70c34c855b086e 0xe243eb85e90a86 0x154e3eb85bd080a 0x150c16288c70f51) (w 0x20bc357457190b2 0x20e40a945958fee 0x16a423380450b37 0x200c2ebc4610ba7)) (q (w 0x17d64d389528bdb 0x27604e8a3110d5 0x11403385c113c1 0x1daa2ffc80308ce) (w 0x11423285ff13be 0x161a2ffc80308ce 0x1e5c19c897f0462 0xb8417f84790ed6)))) (q (q (q (w 0x12b433185ff05b6 0x200c232872b0ef2 0x16a423380450bae 0x1ed416d423188c2) (w 0x1de423380450462 0x8c62eb84650e56 0xa0c544898b01b5 0xe7c17584848507)) (q (w 0x7c428f82d685d7 0xefc0ee439f85f2 0x1bec3ce81dd87ce 0x88c2378a4e895b) (w 0x90c1e640bd817a 0x11be0be816a879b 0x147e1f5827111ed 0x185a18cc2ef0631))) (q (q (w 0x53442045878c02 0x11cc071821f05e2 0x17e43e281c511a2 0x1d8a0a6c7d70a86) (w 0x80c48245a984e2 0xa06140825c8407 0x109228ec4590a39 0x13542aa81370556)) (q (w 0xf3c26e85b30b6a 0x3c07280bb07fa 0x444142821d0042 0x1f9428485231412) (w 0x90446588db097e 0x3961f983450aca 0x4de31e86330845 0xfa120c1ab0bed))))))) (q (q (q (q (q (q (w 0x4dc16d42ab8852 0xf3e1fb801c826f 0x2232214c3e71271 0xc8415143a7874e) (w 0x6fc14242a3848a 0x20ac01f45558a22 0xa9408081948b67 0x10bc01f45ff8276)) (q (w 0x190c02a86da885f 0xcf6265833c8c4b 0x1d4451c85210f29 0x24dc38d44cb8dbe) (w 0x276442d41d583aa 0x18f640f803e8c67 0x10761a1841d085d 0x58a323c71f06e9))) (q (q (w 0x9d4090464d918a 0x3dc17b809c8243 0x10240e088d085ef 0x1f5c2de838904de) (w 0x26d453b426f825e 0x4bc0e1817f0302 0x129a091c55b0246 0x4bc301469980aa)) (q (w 0x1a9e21882c28c07 0xbd609782f50fbd 0xfa222c445007d 0x10ac01f44498892) (w 0x10b6216803e8857 0xd4a1a6c34d007d 0x109c01f4353882e 0x72609781c8884f)))) (q (q (q (w 0xce20e1c12f0385 0x110401f4339825e 0x11d609784748883 0x11c223bc12f08ed) (w 0x4bc2394471825e 0x101e097840688e7 0x128224dc12f0935 0x4bc20244a1825e)) (q (w 0x1276097849c880b 0xcda19dc12f0675 0x4bc24f4337825e 0x110e221803e893f) (w 0x10220e2c12f0389 0x105c1a84409825e 0x1aee097895486a3 0x22aa35ec12f0fbd))) (q (q (w 0x4bc45846c3825e 0x1c6e4d3803e8e27 0x1f5a38fc7cd007d 0x4bc3ee4737825e) (w 0x1d8609789c48eb7 0x17e2284c12f0a11 0x4bc46545f9825e 0x12fe09784be8ec7)) (q (w 0x28020cdc12f0335 0xcd401f4779882e 0x2e609780b8866b 0x1a52115c4170455) (w 0x54c01f4695825e 0x1e0e09787e082a7 0x100a292c4170a49 0x4bc4a74403825e))))) (q (q (q (q (w 0x1e3609787e68f13 0x205220fc12f083d 0x4bc49c47cd825e 0x13ae09784ea8faf) (w 0x28d2227c417089d 0x245401f47dd882e 0x1f6609787d88fbf 0x1ee23f0ca4d007d)) (q (w 0x4bc11947b9825e 0x1f0609787c08467 0xfa07ec0fd007d 0x4bc14245c98b92) (w 0x1f9e097884c850b 0x1ac23f9c12f1185 0x4bc28846b1825e 0x171e09785c68a23))) (q (q (w 0x1ae23ffc12f1165 0x4bc44546b9825e 0x81e20b82069027 0x234240ac4171399) (w 0x4bc2f54817825e 0x207e20b8a7c8bd7 0x221a108c4170421 0x4bc35b482b882e)) (q (w 0xb7616e803e8d6f 0xa9a25dc4bb007d 0x4bc4f242a7825e 0x20ce46a803e9063) (w 0x26f2420c88d007d 0x1a1c01f4843825e 0x213620b89988d0f 0x17ea41dc12f1075)))) (q (q (q (w 0x4bc3e145fb825e 0x215609788a68f87 0x15920ccc12f0331 0x4bc4a64565825e) (w 0x136097804c90d7 0xfa34dc12f0d35 0x4bc43b430d861a 0x128e20b84a290ef)) (q (w 0x1e4a223c447007d 0x24c01f4793825e 0x1b7620b86dc8127 0x6c20acc12f02b1) (w 0x4bc09341b1825e 0x21fe0978908824f 0xfa442c12f1199 0x105c496425b84b6))) (q (q (w 0xe8e09783a2910f 0xb0219fc12f067d 0x142c01f42c1825e 0xc5620b83148a17) (w 0xfa1efc12f07bd 0xa401f459b8b36 0x134609784d08053 0x18122a4c12f0a91)) (q (w 0xe7c01f4605825e 0x8ee097823a873f 0x154a2fac5f5007d 0x4bc07f4553825e) (w 0x120e097848281ff 0x2022164c12f0591 0x4bc0a64809825e 0x16a609785a8829b)))))) (q (q (q (q (q (w 0x39228ec12f0a39 0x4bc21440e5825e 0x22260978a768853 0xa8a1d3c3a7007d) (w 0x4bc2aa42a3882e 0xfe17b803e825f 0x1bda17bc7590c19 0x13e438344178d6a)) (q (w 0x15560bb81b089f3 0x1ad62a185291485 0x29fa353c19d0d4d 0x72445c4bf068a) (w 0x1e34379488d87e6 0x117444548a18dea 0x101c32284049117 0x1bcc25b86c48c8b))) (q (q (w 0x9f451d48a78dea 0x12de25b86c69157 0x1c3a457c5d10205 0x21fa25bc70d096e) (w 0x10c43ad48b18276 0x1af2459c42d1002 0x18ac32886dd00ce 0xb8417e83050da2)) (q (w 0x256c35e42fd8d4a 0x18ac16f80670426 0x6ac2fb86df060e 0x194436286750da2) (w 0x219c49882a90dc2 0x1a9417086cb0daa 0x20ac17e406785b6 0x1b1a033c0670606)))) (q (q (q (w 0x1b7435e42fd80da 0x117c32886c700da 0xb843528067008a 0xc0c19086d08607) (w 0x1b2c36a8a0e8607 0x1b4417e84c4860b 0x122432882e1060a 0x11422f83030dc2)) (q (w 0x178217ec6a500ce 0x17a432886c7036a 0x11422f84890e6e 0x1b8417e86df00ce) (w 0x1582033c6a50606 0x1824032862b0d96 0x1b1c03686d100d2 0x10b20dac6d50ca2))) (q (q (w 0x6940d842fd8262 0x1b140da86e10552 0x1514436849c8607 0x200c17f85ca860b) (w 0x12261538706860f 0x118415584410bd9 0x1f7c0798a948c57 0x75c2f683dd0132)) (q (w 0x1032315c4610c56 0xbda352c6b31022 0x1f2c156848704e6 0x21bc26642ad85d2) (w 0x10341bd82ad0e0e 0x1d4413984ca855b 0x97415687730c42 0x276408989d7120e))))) (q (q (q (q (w 0xd3426784ea855b 0x1dcc3a884cb07f2 0x1f2c02f85ee85ef 0xd34267405f8416) (w 0x148439b882d09a2 0xc41fc85430a96 0x21bc30a874301fe 0x8bc17b805f0e0e)) (q (w 0xab413380dd0f6a 0x10c421386a5008a 0x62c105801d0952 0x4ac31b80f301ea) (w 0x24404b89d90226 0xc841ee83230c56 0x202a02fc09910ce 0x37638388bd1546))) (q (q (w 0x1c3c44686bf0d79 0x37417487cb02f2 0x22343eb86fa81bb 0x37433587150f3a) (w 0x82c47a84a90862 0x44c095863701e6 0xf7404c8091012e 0x1144ec83210c56)) (q (w 0x17c04c886707ba 0x12ec1928099147a 0xe7421d841480bf 0x1f7c41980f310ce) (w 0xf7404c805f0882 0x3cc04c8a9480bf 0x114c4094091912e 0x67407d80910dce)))) (q (q (q (w 0x13a048c05f112e 0x141c2b985a5016e 0x107c11f82b503be 0x87c2ce88c50b62) (w 0x17e425f83450d7a 0x1cac247806d09d6 0x195c380872308a6 0x72c39286690986)) (q (w 0x1f1a027c46907f6 0x1f1a05bc4eb04ce 0xc435840dd87ba 0x18543198113003a) (w 0x2dc3b580dd07c6 0x219c25283230006 0xc840488431009e 0x17c31583dd0132))) (q (q (w 0x1c1c0bb82c0816f 0x27ec19c84150c72 0x2dc17087b50572 0x13c433839d064a) (w 0xf7419080910862 0x17c39b85850132 0x4ac20a40b78c56 0x9c05b40dd853a)) (q (w 0x219c1ce80dd0416 0x18ac0488431009e 0x17c19083dd0132 0x9c2758488816f) (w 0x1ed4089848502de 0x2dc4c2899304ce 0x219c1ce80dd0416 0x18ac0488431009e)))))))) (q (q (q (q (q (q (q (w 0x17c19083dd0132 0x741fc8002816f 0xe7405b840d0f6a 0x244218804f10ce) (w 0x18ac1ee80990642 0x21dc54a404f80be 0x6743158099003a 0x4ec027844f01e6)) (q (w 0x8cc00e409180be 0x2443738a94816f 0x13c22780f30132 0x113c07683b900be) (w 0x13e1ee805f009e 0x17e38a844d0cd5 0x1b8c329806d0dd9 0x3764eb89d28123))) (q (q (w 0x6c2076c5430bf5 0x1c0c32c86e90346 0x16ac3b4810281e7 0x5d428284e30ba2) (w 0x46427a40f582e2 0x5a4008816681f7 0x3fe446878e8023 0x14da0b4c2e90991)) (q (w 0x6fc2ff418b844e 0x89e03984aa83bf 0x129c1138a1f0e0d 0x82a117c321044f) (w 0x1b4331429d8642 0xbf2156c76b0e1a 0xbc0cb82b58862 0x6d436282a90356)))) (q (q (q (w 0x13b443386510dc2 0x108c36886af0b22 0xb8436686cb0daa 0x79c51e402f836a) (w 0xbe36a86db005e 0x19440b280430d8d 0x1b5421186d105c2 0xbe01786c50d96)) (q (w 0xbc36586d5076d 0x3740f8402f85b6 0xd344ea83d10646 0x11044b088288087) (w 0x15340e240dd90ce 0x120419d816f0b22 0x596208816504ce 0x17e2160c3eb0ded))) (q (q (w 0x2adc41f42f7918a 0xede0d08162868b 0x1a6428d85490c49 0x5e40e243dd8d86) (w 0x14242a681c2882b 0x226c4908716884f 0x18a44368762889b 0x20bc34d444f87ce)) (q (w 0x222a244c41508a7 0x221c3aa448f877e 0x286c3138746894b 0x26404a83f9081a) (w 0xd7e00e836106be 0xed43be84830da9 0xd841ae8a1b0226 0x1a8c47286f1094a))))) (q (q (q (q (w 0x7404d8099012a 0x12941ef435f86be 0x118436a440d803a 0x20843be840d094b) (w 0x1982254c35f06ba 0x25447284a90346 0x1bc43aa80990136 0x2084446877c8953)) (q (w 0xd7e1af84a906ba 0xed2254c8ab09d5 0x10321aec35d06c2 0x1e041ae877d07ce) (w 0x213c35181a506be 0x26404d809511ca 0x12943aa40958de2 0x2665598095812a))) (q (q (w 0x1b8c379845d0a91 0xb542ba409b8dee 0xd7651287aa85ab 0x1e22198c44d0661) (w 0x110428c435f823e 0x103611888d286c3 0x259c33a84650a81 0x7c604a81f0889b)) (q (w 0x1f3a22ec0951091 0x2541d244a5812a 0xa4e04a8292874b 0xc2a255c0951255) (w 0x2544cb430b812a 0x132e04a87788987 0xae217cc09505f1 0x25423c42b9812a)))) (q (q (q (w 0x133604a8a1688f3 0x143a21dc0950875 0x2544fd44cf812a 0xc2604a830889a3) (w 0x247a283c09512b1 0x254487450f812a 0x148604a8a3c8a33 0x29d214ac0950529)) (q (w 0x2540114537812a 0x150604a89308047 0x18721f1c09507c5 0x2540f24573812a) (w 0x164604a889483cb 0x27722d8c0950d0d 0x25435645ef812a 0x187604a88448c2b))) (q (q (w 0xa22310c0950d19 0x25420d4289812a 0x7f604a81fc8837 0x96a188c0950621) (w 0x254285425b812a 0xc5604a83148a17 0x185a014c0950051 0x2541cf4617812a)) (q (w 0x27604a809c873f 0x2632313c09513dd 0x25429d4629812a 0xe9e04a83a68a77) (w 0x181a2b0c0950ac1 0x25412a4607812a 0x161e04a858684ab 0x108a01fc095007d)))))) (q (q (q (q (q (w 0x2540214423812a 0x25604a80dc8087 0x18f206ec05508dd 0x154361846f8262) (w 0xe6410b462b88ce 0x223406a85648c67 0xf040e981cf003a 0x1b921e0c6e50752)) (q (w 0x161a31bc3c10462 0x5e40e485878226 0xd344ea80288c73 0x26615d80988caf) (w 0x7440e9849111f5 0x259c10680988cc3 0x1a1e1a681528133 0x18dc396834d0769))) (q (q (w 0xf5406d85c8876b 0xed631b872d076a 0x1cf21eac1cb0c4d 0xa9402781050b76) (w 0x61404e86ab0dfe 0x1ce4430834f02de 0x18c41ea872105d2 0xb3c2bd82e100aa)) (q (w 0x14cc2a681d1039a 0x1d8c2e685810b9e 0x1244230866111b6 0xb415c4105876a) (w 0x26438c402d92ce 0x41438e86ab07f2 0x198446d87630396 0x1b941da849108c2)))) (q (q (q (w 0x1cf42c3810a8133 0x59c372848d0326 0x148c3f284bf0a66 0x7340e9836f0b46) (w 0x119435583f7014e 0x242a082c0990e52 0xda40b0837b103a 0x9c2fc859d06de)) (q (w 0x5e40bb87390c62 0x1ca423281d3039a 0x160437f816f0132 0xfdc053836f0b42) (w 0x74c0e681050d56 0x41604c872908ca 0x119408283c10e59 0x62204cc0990e52))) (q (q (w 0x16742fc410589a2 0x74c0e688ea82c3 0x62604c873107da 0x1c820e9c0df0a25) (w 0x11e401143698642 0x1cf40e58323064a 0x47c37283ed0906 0xdbe04c87310d56)) (q (w 0xd3439e893302bd 0x47c1b7872d01fa 0x118422d87390dfe 0x26439884b3081a) (w 0x1cf20afc6e50d56 0x15b44a187b106d2 0x1ca40c485a10fca 0x73c0e68153069a))))) (q (q (q (q (w 0x26439886ab07da 0x57c1e0872d0dca 0x198424882f686df 0xfb40af836f05ef) (w 0x1b9404c87310d56 0x1aac1f682f682bf 0xbde37280990e62 0x95c170824f0e41)) (q (w 0x15f42b582cf0f62 0x73c0e685f9097e 0x1cc435583ed03a2 0x57c38e84670132) (w 0xb3c1748368849f 0x1c7423381d1039a 0x15ac3d8836884af 0x1ce439e82570afe))) (q (q (w 0x57c1278027091a 0x26439881cf039a 0x1a1c394415f8dca 0xbdc0c4872d039f) (w 0x15fc3f286ab0782 0x95e17f8966849f 0x103423385ed0e3a 0x1cf2167c15f0e32)) (q (w 0x6243f289430642 0x1aac1f685df0e52 0x1c6437280990e62 0x6240e7436982be) (w 0x1cf44a187e5039f 0x242c02a86310c3a 0x93c39683690e3a 0x72c16783c105ee)))) (q (q (q (w 0x26439886ab07da 0xb3e0af87190dca 0x9c2fc859d039d 0x26439886ab07da) (w 0x73e1e0872d05ee 0x7360e881cd071d 0x85a0e8c34d046d 0x250c39e82378f6e)) (q (w 0x74439481890fca 0x73c39c81cd0e3a 0xf0417b824f0e5a 0x1cc435583ed0396) (w 0x57c38c86e50132 0x1c7204cc2cf0e42 0x26420684670bbe 0x246a04cc15f0e32))) (q (q (w 0xe920afc21703ee 0x195c19a41898502 0x26604c86c88397 0xcea0e6c3e30821) (w 0xf7436d41cf84d2 0x6fc25441d18a92 0x1942fd41f78132 0xb7c1098086849f)) (q (w 0xa2043c87d0562 0xd3443e82db12e6 0x237437b4213810e 0x1e9438886db0f46) (w 0xeec43e80848503 0x6c2042c34d134a 0x1cdc2a187a11126 0x1d3424385488563))))))) (q (q (q (q (q (q (w 0x14e42ed81f0859f 0x9c436782b310a2 0x138c003837d10f2 0x202c36586d30dae) (w 0x1ec05a8a5901be 0x212c45a810f021a 0x47c1588149097e 0x152403187bb059e)) (q (w 0x1b4205ac0991006 0x1b5c00382710ac2 0x18c08f86cb0dbe 0x1eac27b86fa800f) (w 0x21ba159c0630c42 0x220c47c82b312f6 0x2d40188759000e 0x1eec2ba882d0a92))) (q (q (w 0x1352003c803059e 0x2d604c80350066 0x2d4088818d0ded 0x202c02581450cde) (w 0x1e8c449816b02ce 0x1dfc34b86db0ff6 0x17e429682cf000e 0x200c15884bf1096)) (q (w 0x10c421540078f76 0x239c34741458262 0xdaa159c07b0102 0xcf20b0c46302c2) (w 0x6ac26042f785d2 0xda635989e2866b 0xdbe38884170361 0x17ea0efc1c103bd)))) (q (q (q (w 0x5dc127438f8d6a 0xe9605380dc849f 0x35a1dac1a50f49 0x26400040d78132) (w 0xeee04c84de8003 0x15621e0c09909c1 0x26429343d58132 0x104604c855a87bb)) (q (w 0x136220bc09909a9 0x26405c44638132 0x119604c89b48173 0xe0a243c0990b11) (w 0x26443843838132 0x1fe04c807e8953 0xb9a259c0991061 0x26402642e78132))) (q (q (w 0x2f604c80bc809b 0x53226ac0990aa5 0x264072414d8132 0x26604c812281cb) (w 0x1fec284853302d5 0x16bc36d801d0f76 0x1d6c15a86c28247 0x136622b8aa0856b)) (q (w 0x11ea093c3eb024d 0xd5c05e447b88ce 0x137e1f7888a817b 0x37218cc4590631) (w 0xfd42b440dd88b2 0xfa61f4848e87eb 0xe92247c4611161 0x115410343a588ae))))) (q (q (q (q (w 0x1b8c40986c6840f 0x219404686da88ab 0x114233885f09a6 0x1bd446e879c811b) (w 0x115e3cf86d90e1e 0xf72269c95b02a5 0xc408643dd882e 0x1064168410d823a)) (q (w 0x15444286c30aea 0xfac2c1405582fa 0xfb400e42d18d06 0x1962270c7110833) (w 0x2294036801d07f2 0x138420c88568a27 0x2ae428980530666 0xfc40ea87328833))) (q (q (w 0x39426f43f187ce 0x190c49183188a27 0x14e652a86da8a4f 0x1abc0a4822303b1) (w 0x150c2c281c70392 0xd9e1b3842083b3 0x154e3d283eb0ea5 0xe5a2acc70b08e5)) (q (w 0x39c0ec4397825a 0x1322203c409080e 0xc7c2f744c982fa 0x334069807e8ab7) (w 0x142427681970a22 0x2a41bc84208ad3 0x188c03a877486f3 0xc040f2456b8e2e)))) (q (q (q (w 0x92c02041e58412 0x1416d84a5048a 0x7960f2820b0036 0x156a042c085010d) (w 0x7941138005052a 0x21c29b8070810f 0x4da043c00503ca 0x20fc2c980650306)) (q (w 0xd143454137810e 0x204a043c087026e 0x12b43d541378662 0x18d426386428307) (w 0x121440e82e10fd2 0x1e620f2c16f010e 0x826089811f14b6 0x89e16484e70bf1))) (q (q (w 0x101404580e30941 0x10dc2f8848707aa 0x91413e8898848b 0x17640bd817308e2) (w 0x1cdc40b886d0b7a 0x1992122c2e90ec6 0x65214ac70f00da 0x136c0a180cd02b6)) (q (w 0x5c40de84b3016a 0xb2629181c102ea 0xc063c187e3102d 0xbe41cf81e90045) (w 0x1004209879883d3 0x44c230847306f6 0xa9437a434584ce 0x14bc23085090a66)))))) (q (q (q (q (q (w 0x29c4b3878e873f 0x9e413481290e96 0x7dc1cf80b3029a 0x13ac1a2846b086a) (w 0xe8c3ae81b101c6 0x1a4c17482f10e1e 0x1cdc2ec85430ef6 0xb84234852f08c2)) (q (w 0x34007878c8253 0x7de3198840829b 0x1552134c3d50b2d 0x4c420e4345834a) (w 0xe7e05388f302da 0x102a200c2671019 0x68447e440b834a 0x71e0d081c6883b))) (q (q (w 0x18aa026c04d0d75 0x44c4b6443582ee 0x6ec47f446b84ce 0x150c136879b090f) (w 0x12863b188370e6e 0x912227c1a5089d 0x1434008424586fa 0xd2c1e085988023)) (q (w 0x444393810e8783 0x12b63f387868223 0x2a6a273c1b30ab1 0x1c5436f87ab034a) (w 0xf443f5802c8a1b 0xdfe1bf8044805b 0x1d4436688dd0ea5 0x1bf22acc7030dd2)))) (q (q (q (w 0x156e37d856f111e 0x15ee17089671531 0xba42bec9670089 0x8340c4457f85c2) (w 0x764204418992ce 0xcc42fb41d984e2 0x9cc19d420d8dfa 0x9ce555881f148a)) (q (w 0x85a19dc3bb0a29 0x135e37383d109ae 0x176417981af09cd 0x20ac39b855b0362) (w 0x10cc40a856f0cee 0x762273c6fb0dfa 0x150c0e383eb0b7a 0x7661018540838f))) (q (q (w 0x14562a085191231 0xc8440c83310bc1 0x1a6c376455b8666 0xb9c19c45878df6) (w 0x1b14273880a8b13 0xbc419c44e78dda 0xcbe0e7832f0822 0x10c41d883430855)) (q (w 0x124c0688793078a 0x1ec3e486968823 0x164e01788008857 0x116c01745978bda) (w 0x108c011445b9002 0x2222011c31d063e 0x46c13584d5037a 0x1bf41df811f09de))))) (q (q (q (q (w 0x1ba437d86f50dee 0x1cdc2f485bd0dde 0x5e40c1426b8916 0x73c1ea431d9126) (w 0x72211c1ad0116 0xf141d845af8b7e 0x39c1e643b181a2 0x6040dd897d0812)) (q (w 0x7120bfc37d02fe 0x16da182c3bd060a 0x87c33f82f107aa 0x87e27586bd047e) (w 0xbc0a986390b4d 0x206c11480c6847f 0x2094063422987a2 0x180410b43c587a2))) (q (q (w 0x18603083c4879b 0x12721eac54d0bf5 0x127a24ec35b06b2 0x65c098842d0862) (w 0x16de246883710da 0x125e3e984970911 0x9ba2e4c28904c1 0x9be043804505da)) (q (w 0x173637d848d0f55 0xa9c0b78a3f0c2d 0x176e40d89030226 0x206c21d844b07c5) (w 0xfe175803e8bc3 0xbae222818508fd 0x722222c44b03e1 0x1622092c175024a)))) (q (q (w 0x11e416d444b8eee 0xf661ec89fe88f3 0x1e7a182c3051325 0x22e43cb45898942) (w 0x16f420387c08bdf 0xdec0f244078e6e 0x1a3c152836b02ee 0x1674296807b0102)) (w 0x5f18bf2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(1,1139547611097399374),(3,614090803521155576604651806752),(4,83567246262305),(8,3456776135999118595776742640310019450462339106),(11,127558852821160),(14,46),(17,127008694264002),(18,9187514500323555680303),(19,2039931),(20,8671010165468115255410),(21,13691658381),(22,9335137998015349579983),(23,14429339702),(31,9187564043225643221106),(33,9335137998015349407858),(34,1753174),(36,138548666654744),(38,1315899152588400770656036755213302217394372640),(39,139104395567159),(40,1080943079298834479),(41,16174932113),(42,2474753588802565778960947456958489),(45,15772033197),(46,108206203191135883620007974),(47,139104864895009),(48,5132063720829809803322129833902224),(49,16644243513),(51,14563565622),(53,11843363691407314493457),(56,123155504037921),(63,247605841542286926641138581510),(65,9150666051478059868354),(66,127008022421618),(67,1761313),(68,1859718),(69,14905419600110310195234),(70,623994323983048612288792231968),(71,13020536966),(72,15032860705),(73,136904365744242),(74,9335174030111171690610),(76,19084645348475511712807257684449959421792433208489828447322146),(77,594280736593133872960999120928),(78,9187564043223227007144),(81,109411956121223638827786285),(84,11437526291494759424041),(85,7708187196958725082319566899257424),(86,3367562266169254628227101940138291628173754402),(87,11275657350),(88,15436415143),(90,14351922699557398528015),(91,531483583928819762),(92,63140865403077601988299147267443097672),(94,4132543599405718667321),(95,1121528814205984994),(97,1892547),(99,9150670557827942711496),(100,136905573990569),(107,264949393471234821048244518918),(108,10994736881380184383498),(109,1409195),(110,11437526309087280939033),(114,11327998195403995034260151152720303148608314982434),(116,128452353101016640017219596),(118,15200409883151800991773),(119,132505715359793),(120,1925346),(121,62264181247192622032158752),(122,152227149931790796823375566850071189089234074355595033652524056610),(123,1121528813870252205),(124,138548129783824),(125,2194623419960374022632331398065737456455309199766775447586),(126,1139547610694869106),(127,128658296397926),(129,61816606602597945616106508825640992818),(130,75263639076779645098950824),(134,91277958020420826636304401),(136,747788327911118221981916643342),(141,13577348635934796931113),(144,34155954825249060334985233),(145,8855473050372605935638),(146,11806425149669825126432),(147,13577312604387052888081),(148,38882373333030289541381161382014541856),(151,2474746158742633523336544753336353),(155,1134970335398420535),(159,2312442300355490579888528234397714),(160,1474739),(161,528168414049450039926121873413647613870114),(162,124252666609715),(166,517972787932028935),(167,304564685535858085533243981838),(168,1548467),(169,1851506),(170,16912441372),(172,594254744688025697820531458080),(175,139102651015362),(176,36876296250373398602637350),(177,276878198174164375577057872769416134793868303904604194),(178,41377170873507230268754380967624802336),(180,36876702119275416791998520),(191,4103505916690493064431364189883695536332546082),(193,76171477274690489366224961),(195,1080977166776803392),(196,1040455223410811074),(197,127008157278374),(200,8782587922763075694665686288031776),(204,114859538477082701292068893),(205,4501537039218259673130),(211,11585118260682304167978),(216,36876591425279282448367648),(218,442401),(219,2515266397298923014271456770277404),(220,138552290533454),(225,1441187618913452080),(226,1441187618913452064),(227,560805281397808215825753889620395223695392),(228,1441187618644951072),(229,9187564045425672994930),(230,8892393609601316421777),(231,1585320400450592800),(232,2676394342082242603919694406745498724438761504),(233,2150183024433192946639856491315210),(234,132506252238926),(236,1085494518890488002),(238,4612217505313005772859),(239,52178486683627208630595030628176355361),(240,1695949),(241,16980385997),(242,338961118999201947257859024281483218460696),(244,9187518998432471072882),(245,16913031291),(246,1121528813870399656),(247,136355616964813),(248,116561924391106),(250,297137346941367964621597106216),(251,9335174024612338483314),(254,1085495068109373634),(255,6937391257021560563716393039151176),(257,132506654990537),(258,132505044328583),(259,5111761500856814107760605793026104),(260,579426063720700743885124935727),(261,15033565217),(262,1134973634269265978),(264,129206508904563),(265,1139537713747157106),(266,963883583378350214),(267,16980181186),(268,1049465171377447046),(269,911196409776442062087251296303),(271,270891887467658358353502426125289330970499495659667488),(275,91302292196268988587651733030526026784484050283577378),(276,76473708761182573487063239),(277,1135044009322422387),(279,16979787809),(280,7986438199),(281,4353913519544891490351),(283,16980238530),(284,269894505384981744420605149194),(285,36876591438811523149332527),(287,6490997543674680040477981527253024),(288,4612231017211600789533),(290,1393962652810188404703934132644093767966973986),(291,1121528813870227632),(295,11806208973589176360985),(296,127008090284233),(298,1121520016233693378),(299,1121523315909517519),(300,12322920481182758551566),(301,9187564031130411221106),(308,1598832848935682120),(309,2810231495004430554250950403789448228995612705),(310,37783285789990254262222880),(311,2474753588802491991979703876984865),(313,106393737195253085584121888),(319,1080987069696835665),(320,11807051250635759288352),(321,132506923425997),(322,36876591425269935727001638),(323,136904298848457),(324,1139543210903331010),(327,15101190289),(329,1085491219483205826),(330,128649974784033),(332,304569822068571345210478739488),(333,123709555286161),(334,16979722273),(337,75264487721590875659305075),(338,11437499272096421175334),(339,36876591425279282179866656),(340,16912441398),(341,16376414322),(342,126458870415393),(343,1761369),(344,5030631829801062672950152346853408),(345,108207346889268452538310691),(346,2474753588802528885472797957480470),(348,9335137998014409965762),(350,616566985868110797346587410584),(351,8120967257),(352,131948845064250),(353,1139544862318485692),(355,91277958146518317667762190),(356,324037750319839670292619503166489596215102225370062866),(357,1117021357562339383),(359,5030631855188652494845898872184864),(360,131955220856943),(361,12618104419557713690646),(362,36876591425291378552782870),(366,8539194059085304921652456417845286),(371,15052993577442018517068),(373,1121523862712033394),(378,36876702141797263219097625),(379,12987052816778589241376),(380,1121515618656944322),(381,14430150809),(382,16375496755),(384,40046563379204777310824982701777813536),(385,9297690498383145795638),(386,338961285132300141320990048942753392820256),(387,126458938466423),(388,75264524660127665011499202),(389,1013429226861772953),(390,623997044324487282061497999474),(392,9187523507529656582328),(394,76171514199764862575853683),(395,132505044304017),(396,12618117929805699014681),(397,9150598488137800417432),(398,623996742056138828126928445495),(406,100949106403997718168330257),(407,123323420653510604347793440),(408,2064445),(410,309521584070576445756839034909),(411,193520556769360),(412,193520556769312),(413,1346594981489491974),(414,12987052816778656350240),(415,36876037883342183842832395),(418,2535603293493414690874673615601689),(419,194620672491619),(420,194621209362531),(421,194621209395299),(422,129208120270962),(423,1121523315305160857),(424,15436898419),(425,15705333875),(430,9298276029016866521177),(431,13577312602188096741423),(432,76473745650164371560136818),(433,15705358447),(435,7504793646388295530875908052631591),(436,127008023060646),(439,72540050713918071676272672),(444,18582121522517540959410012720362951926188301827520526056521762),(447,127007485272150),(449,299613227610234533879222730786),(451,132506252411025),(454,13282160193960348811304),(455,284745856257174233466464870422),(456,59822521210100598451419113466395688998),(458,1085494517279621265),(459,1085494517749325969),(463,59489240650537099651588922201820487702),(464,131957099716666),(465,11807033228531675299872),(466,93696215596118192817561625),(467,76473745609629226134683762),(469,1441275032503779360),(471,108203214782563297027104809),(472,896306371875979284963266093101),(474,9298239938637196664891),(475,18580981345835045394245698303812050753216790850322510811299874),(477,1823976541990764550),(480,34458297014635613919461382),(482,76473708761182573487120592),(484,309519165923789298674753200160),(485,14020088512500852465771),(486,1139543212648054960),(487,909415),(490,15975173134247602159645),(492,4178478471389310734228937186336800),(494,247613398103517339262421909510),(495,36876591425302372192575535),(496,9335174029561348718773),(497,1085484072456175761),(498,1135039063399170220),(500,37783433386487233576230954),(504,123708145262699),(506,31435871731116696058249230),(511,34155991763778151293124625),(512,4888645058752955142966269727670304),(513,13245271208861257801798),(514,13577312605488510992432),(515,11145288189992101352132631173076522646023889502240),(516,13577312605488242360368),(517,309521584070535900715809177632),(518,15436013623),(519,16912441408),(520,7708211971777888548759245957849133),(522,11806461178467179749408),(523,1751918947952836614),(524,7449878561),(525,9335174025161289031864),(526,225993278131884311654934208343272492151325775781773346),(527,36876591452328371359072338),(529,32154151190583307593406650247561024454675923206173),(531,36876591425279282448367664),(532,292188005373649856338816401437),(533,11142914320168420458531),(534,16376021106),(535,15168061554),(538,5132066160739880587974342074621977),(541,1121530463204810946),(542,13724936101522781667380),(543,11585037196439035723823),(544,139104933027954),(545,136905641074802),(546,9335174032308114620610),(547,139102516559986),(548,139104664068210),(549,1010265466014958086085598085152),(550,972895730904645751),(551,37783433399998032458031163),(552,1040445326866530449),(553,1445722007349682208),(554,63229301096508),(555,11807051250635356586016),(557,136347562991730),(558,139103322046658),(561,1769933346462318598),(562,309519165997517732022256468002),(565,1121528813869211697),(567,139104931954739),(568,13872496543863466164312),(569,13872496543863466164280),(570,13872496543863466033208),(571,13872496543862660726840),(572,139104932782274),(573,11437373171306787553299),(577,2535603291075452371180973009010735),(579,777463221151760962194873180209),(580,36573585103541737923993632),(581,16913350779),(583,4501523526770110160943),(587,170161622795368170024054815252565350342688),(589,1711436586065756268),(590,1711436586065633340),(591,1711436586065756220),(592,2535603293493599360980692746297376),(593,70730646481218248536227890),(594,977399330331181209),(595,123155503128600),(596,3367562265836156610353361436879653547649679366),(597,1121520016837673154),(598,1693489807252824152),(599,136905372786883),(600,126457662529600),(601,589387338420409371715776586611874708209678),(603,108207494967626950400016431),(605,1597554),(606,96718234826095207838384153),(607,233104653336686),(608,37783396492990288788684832),(609,9298280541963685781712),(610,37783433399996382519689248),(611,36876591438807675395760160),(612,36876702119275416187756569),(613,9298280541963484332147),(614,76473450479742294186164418),(615,1139547610023592130),(616,1121515617918664857),(617,15436890231),(618,93547250088518151465653288351970067069216225801601058),(619,9335137998015349006394),(620,13872496542763753201720),(621,14315123789751604543522),(622,307042983687456028022492430370),(623,4501523527323087593514),(624,16107036736),(625,15089887040847405711394),(626,13893156945),(627,2810231492343702722354796372004656780092588064),(628,1053968764360220730),(629,4501537039220810055712),(630,3547451),(631,111225787599529898595065903),(633,1121523865060966552),(634,32702437340622753242139986128594480859506234671138),(635,37783285803501053144326176),(636,76171182081748212751130656),(640,14499591230488700059682),(641,14647165183078376472610),(642,14794739135668052885538),(643,968386083359834265),(644,237502699847790),(645,76473745533056486120816754),(646,11585690321743191629883),(647,1013426478418247825),(648,4501537039218326855722),(649,1382812279712401732627615663737584875747983394),(650,127008694198466),(651,3187043),(652,123709085573314),(653,83568722706455),(654,36876702105761318703857696),(655,37783433399998031787057184),(656,1761484),(657,3547439),(658,1135044010866049139),(659,6937178365188563638535128731017271),(660,3383607),(661,91277847448039477437923375),(662,3449143),(663,15704481907),(664,2810167),(665,3547447),(666,3383611),(667,15101255874),(668,131949113770035),(669,119310904819906),(670,29922832695026112912244742),(671,7261394825205829871600076165931055),(672,15101132994),(676,36876591438790081061969952),(678,3547457),(679,131957100691567),(680,127008090284167),(681,1135039061318140015),(682,302093036955887881816960663577),(683,3318099),(684,11807051250633477308448),(685,1711491561580027968),(687,96718529974000387191210001),(688,123708078497937),(690,36876591425302374742835242),(691,3579064702805016444957),(692,20273120532430231961042141114987249670),(693,1135030261064368161),(694,3514703),(695,16643473465),(696,3579439765654531617179110517549393493321203744),(697,1139534415279964305),(698,235303676592238),(699,37783285776497049512304672),(700,3383639),(701,9150625515233054761018),(702,127008090218582),(703,1040445321497026649),(704,3514711),(705,16107225200),(707,12987624843750253477920),(708,343043508249928840215815257148279870644256),(709,113648177709826071799431264),(710,123709488152729),(711,9335174030110903435433),(712,1139543211977146562),(713,136347428732982),(714,279803768576604373966018437152),(715,16643973234),(717,15503908978),(718,3449191),(719,31435871654542306642878486),(723,15705358563),(724,1445717609303105568),(726,3416427),(727,15436726383),(728,76473745488014991617630322),(729,139104932872306),(731,1878069771741134907),(733,11806479192865622130736),(735,126457662529583),(736,16711868569),(737,11437526296992653131814),(738,4501537040870077562959),(739,23878683284360327426474001),(740,139104395845826),(741,15436791927),(742,138555109105784),(745,127001579896887),(747,15503122487),(749,42041886283447405633812867346667675680),(750,1695825),(751,15503909071),(752,76473745654670721040269457),(754,13960339527),(755,5030394145313224529364710766936080),(757,1711436585125765149),(758,16643973175),(759,5111736708205662643491837755932714),(760,186345845829492741338688114556698487813145969667006499),(761,1121530461929537689),(762,75264524642110517722882162),(764,230905630081134),(765,11806208973589243494429),(766,1080987063321100335),(767,52178486683627208446127590441239322671),(769,11806425149670160793647),(770,302093036697633462585466814481),(771,136903627735234),(775,4612217505313005895728),(777,138553901146214),(778,1013423728632209553),(782,1139534414675984537),(783,9187491977384999534737),(784,1139534413803233425),(786,1080947480969535511),(787,132506252230809),(788,136905372737730),(789,5132066160739880587974341470642201),(793,1139547610560651458),(796,792358098593123057195991621664),(798,139104932479090),(802,500915584819742856622223042931777964703778),(803,127558852821169),(806,315040928928148912577192491121303717003124014466793506),(807,1103510016911671490),(813,123159127375905),(820,136904701403248),(823,117269494144196338226946082),(824,2495016175345144809887089119510560),(826,1097782),(828,1097786),(830,72543149784940151925645400),(834,1139547609419391129),(835,15772475506),(840,122105197422654854925770786),(842,1860049875405430843),(845,1585333595798167584),(847,16644096120),(851,1139543212647424061),(852,13825335350),(856,4501469454986541129742),(859,11807033183448947097632),(860,299614738804488115304308080678),(862,4501537039220810121248),(863,15704481856),(864,136904298930370),(865,36876591425274334310449174),(878,8255332406),(885,1008923972396064826),(892,8634085150468600701017),(901,277330306866150144393750085666),(905,36876702105755818997989401),(909,9187564043226247241842),(911,1058473471284658290),(922,128652525133840),(923,227057339383918),(928,106696078934285724953665574),(935,15705317499),(939,131955220668463),(941,36876702141800562626854968),(943,9150666047630171045977),(944,7627077364375673550625158113984584),(945,228706606825582),(946,1085466478122246202),(952,15704481820),(961,36876591425296876513656864),(962,128657893842977),(969,114852565098911132379734061),(973,11806479192865622130720),(976,11806425149670160719904),(979,13208413754460270542886),(980,13651153631026661179442),(982,13429788191944845393964),(983,131951059410991),(985,131956832059503),(988,4501537039218326855730),(989,16108011631),(990,3383655),(991,9150621011627119288416),(992,36876591425279282448302112),(993,96723215802784978410266656),(994,3449209),(996,11142342363015744405542),(998,32341164021669329658839087),(1000,3383599),(1001,36574359997414816984006688),(1002,4501550553319300980824),(1003,292187098679285145366935371805),(1004,4464580488031405129753),(1005,1117010365533331514),(1006,9298239943588489093232),(1007,1139547610761625714),(1008,1139547610493157490),(1010,3481959),(1011,1693419988264460376),(1014,118211460325511),(1015,2271889873847502041422045460684834),(1016,111225344855148633803726895),(1017,11806208971939372072977),(1018,11142297321521979711530),(1019,11806425149669892284448),(1020,1695815),(1021,1080990361922691111),(1022,34156139337725794375295008),(1023,113648177709826064551198776),(1024,16644751479),(1025,16644882551),(1026,11142315338119512449038),(1027,96718677547955175890878481),(1028,36874635845224188527067168),(1029,36876702105743724370067488),(1031,34714767716475112885402438281566097306805923577890),(1032,14430118089),(1033,517974434314149943),(1034,16912441459),(1035,36876702141797263689318456),(1036,8322285632),(1037,1139543212648366288),(1040,139104396075234),(1041,9298280541963685781730),(1042,1139543212648227017),(1043,132506252411087),(1045,16643973235),(1046,3514721),(1047,2892097),(1050,113643639274792352479641625),(1052,15504007383),(1053,4501523528419377602602),(1054,3579028674007930372125),(1055,1097792),(1056,1139547610493419634),(1057,794830351709645935934788272184),(1059,15772434637),(1062,15100502131),(1064,1035951066040360999),(1065,1053968764360220736),(1066,4501469473131100495894),(1067,1080987063387955233),(1068,309519768837001462063827255318),(1069,139101644275900),(1070,138553498493024),(1072,1121528813870317752),(1073,15771476011),(1076,1117015867252219958),(1077,1860051525008474171),(1078,3416445),(1081,138554572234864),(1082,131955220668480),(1085,1085491219214647472),(1087,4501537037568992231471),(1088,131957099815024),(1089,36876702119254523252170784),(1094,909419),(1095,4612231017211601027128),(1096,123708480913472),(1097,136355548889145),(1100,4501550550019692224592),(1102,126450682830909),(1103,123155503333409),(1104,8634112117636982063142),(1105,113257147269167),(1107,108207494967626950399967279),(1108,279805884750272098667825020966),(1110,13577366650333038239821),(1111,66468904587845151171269833536622198834),(1112,36876591447820370262286383),(1113,5030567473844128931299793006428216),(1115,16108044399),(1117,1053965465556877359),(1118,128657893744736),(1119,127007553347719),(1120,11585118287070851620893),(1122,3449203),(1123,3383667),(1124,101716705247376),(1127,60486364449180741304786930597185806368),(1129,15436013626),(1131,108202698242195238399959087),(1132,113643491624268673533354039),(1134,96718677800160054364004384),(1135,1116976274834137143),(1136,827043686681513352301898203206),(1137,213862662881379),(1138,98967590600768),(1140,118760544059456),(1141,886400735498758529246915125295),(1142,1035945575864393792),(1145,108202661326189092844003375),(1152,128646484713515),(1153,1139543212648366256),(1155,1085497268072218825),(1158,846853145456902604333588840518),(1161,1080943079768596527),(1163,131956831281216),(1166,616566985867709923645450575904),(1169,8855473096552094556231),(1170,1080977166776803382),(1171,128658297176175),(1172,14430101639),(1175,302093036956031999753815719961),(1182,302093943945603180294606290976),(1183,302093036956031999754084155421),(1184,36876702141797263219490848),(1185,15643401989337891323963),(1186,37783285803524145505853482),(1192,16175079631),(1195,8255332416),(1197,15436013683),(1202,127007620407462),(1205,13356005721448725102666),(1210,128656685883470),(1212,1117021358501781547),(1213,1585329197751590944),(1214,13577348635934797389872),(1218,1121528814205984976),(1219,111225640025577860217970735),(1220,9298244509318174744777),(1223,136355146326136),(1224,127000640020519),(1225,1121528814205984944),(1229,15704481846),(1231,1121530463808970968),(1232,13355929156955920621615),(1237,138554573152482),(1243,15053101674829869383732),(1244,9187564045425672847533),(1247,1945617167941230624),(1248,127008023109713),(1249,1116976276444995642),(1251,132506252288153),(1252,1080992560945946667),(1258,132506923581645),(1259,132506990485703),(1263,136904298914000),(1272,12987070831177098764368),(1274,136901546647641),(1276,96718677764131257345048623),(1279,36876591438790081330405408),(1292,1135035757279698987),(1299,128658296397882),(1301,9298244509318174679241),(1304,124806650757288),(1312,886401642488316187993707397158),(1313,11437499272096421175318),(1317,128658296397871),(1324,1117019159478525991),(1325,1085495067438088337),(1330,1121520015294005401),(1332,96723363782084074471358512),(1333,128656685785135),(1335,8634040080387332194393),(1345,1121530463808970936),(1348,132506923409578),(1350,123709555335313),(1351,15101190349),(1353,136347697217651),(1356,1117015867252219962),(1361,128657893843040),(1362,1117024664419237999),(1372,9664471073),(1374,94909974480682438044827695),(1375,767595368392159919226258604079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20434989450d41 0xc7c0f445f780fa 0x17ce22185f283d3 0xfae3a183eb0edd) (w 0xb6a160c2c10dd1 0x80c18a44a5894a 0x1543164601895e 0x223414a88bc80ab)) (q (w 0xa5614a876c8c2f 0x18c616d82e10d79 0x172040c0810781 0xa2c10b405d814e) (w 0x914022428b84c2 0x17241544245810e 0xfa61f485128783 0x4d41f481fb01ad))) (q (q (w 0x5b44508381027a 0x19dc37780a7114e 0x14b437a86c50de6 0x234c51385f90b3a) (w 0xd461a880f087d3 0x8060f882010a0d 0x1bea0bec17d08ed 0x141e053862d01ba)) (q (w 0x1bcc37481210c15 0x18b426486fa8a27 0x13c2264c6f30dee 0xdfa01bc03708c6) (w 0x15d441686bd0d36 0x39607288ea86ff 0x13a437985e511d5 0x1fd4070822688c7)))) (q (q (q (w 0xe407440e192fa 0xe640788050352 0x85c1e889d704b9 0x169c26940e98512) (w 0x19c22f857c84bb 0x134e17484c68513 0x2682065c0cb1075 0x1d040a940e581ca)) (q (w 0xe7c16a44f192f6 0xcfc23d808100b2 0xea405381f911e6 0x17e42ce85090a66) (w 0x54c41c85a685ab 0x85c4088906873f 0xd0c2d389a1077a 0x14b63b185ad02a6))) (q (q (w 0x15d42bec82d0d35 0x17ae1df85ea8bcb 0x127a026c1f90099 0x17a40d584c513ea) (w 0x5f437d449f8e6e 0xd9c239417d8c5a 0xd9e09d8433054a 0x1b9c37b86210a25)) (q (w 0x75e0eb80f088e7 0x1322262c92311d5 0xc6432044c98fb6 0xdf446b46378f3a) (w 0x1bdc37986fb0dd2 0x198602c80808caf 0x1bec028837d01c1 0x148c37786770dee))))) (q (q (q (q (w 0x29c39b85bd0a12 0xe941be864280a3 0x1f6c02a86fa81c3 0x21c0224055808a) (w 0xf401d810e8cff 0xf61ce81f08077 0x5602380150431 0x866479833f0cc1)) (q (w 0xde406681a90329 0x14cc27688c502e6 0x4ec28485f9111e 0xe64222848086f3) (w 0x10440988232888b 0x1452208c80f0352 0x264406e451583ae 0x270c0be83190cc3))) (q (q (w 0x5f637d84670c5a 0x1bb437981690ded 0x19fc441801c8633 0x1b8c37d86f70632) (w 0xb742a343198ade 0xdf42b786e30fee 0x42a16ec0a70df6 0x89c29180cd022e)) (q (w 0x45e053837d0a12 0x112113c1d7046d 0xadc0ff46838d36 0x14042e8855d087a) (w 0x6840cf81ff8a0a 0xe241c586030d1e 0x5a61ab82e902d2 0x10c40b482fd157d)))) (q (q (q (w 0x1d6c2c085430a66 0x15d439b8509102e 0x19fc17487bb049a 0xdf405384f0856f) (w 0x1c3438387110e06 0x19c217ec7b3081a 0x29c16e87f50326 0x1fdc2a187d1023e)) (q (w 0xe2c4bd87488717 0xd443fb854b105a 0x7411380070f66 0x199c1ea85a289e3) (w 0xb7c1a181f311d6 0x149a1eac6f702a6 0x3863c880e10a62 0x104023824b0055))) (q (q (w 0x99c13f80e10036 0x1140fc804d0d72 0x10342c182bf07aa 0x1a5c37b81790f66) (w 0x13c43a687fb0f22 0x89c1a882fd02f2 0xe2c3b7401b803a 0x5e4003801b0ed6)) (q (w 0x89c3d9835105fa 0x42b1401b803a 0x14cc2b688e108f6 0xd42d185a10806) (w 0x22a41fa87a70042 0x1c0c476837d014e 0x1c343838711030e 0x63d986e30cf6)))))) (q (q (q (q (q (w 0xae17485c502d1 0x1d34091847b0431 0x167401587910ff6 0x1d6c2c085430a66) (w 0x1cdc28485f9102e 0x1ecc20683190aea 0x170a015c2e902f2 0x1ba43018035831e)) (q (w 0x178c0fc854d0a66 0xdf405388d90d72 0x215c020c2e902f2 0x1ecc24a802b055a) (w 0x6c043867f0002 0xea41a88227003a 0xb9417683dc808f 0x15c02c80330806))) (q (q (w 0x167c0a788d70d72 0x1efc08b811f03f2 0x1dac3b788510e86 0x11c37686890ece) (w 0x21c33f800102f2 0xd4420683a90036 0x600e82270f66 0x1bec0038191137d)) (q (w 0x1e8c08f87950ea2 0x204479401b8e2a 0x17e4299859d08f6 0x17c00d40478a12) (w 0x89c00e80010ee6 0x6e0eb85c88003 0x100417b404d8002 0xf8c1e240e185d2)))) (q (q (q (w 0x18619181d700c2 0x114479857d0b41 0x1c1c00d870300c2 0x20841a1870d0e2a) (w 0xb7a0a7c001003a 0x184000416983e6 0x1dac4798742831f 0x63c02280e10433)) (q (w 0x152c3de882d009a 0x103431c81790a86 0x74410834307a2 0x1120c7c14f0002) (w 0x17e42ce88f300c2 0x168c479422787ee 0x18408980450322 0x6c3a88227079a))) (q (q (w 0x53c0c786fb0f2a 0x20841a181d7081a 0x62030c001003a 0x31c058883f046a) (w 0xf8c096881b0452 0xcb43068323079a 0x1c0c47985a10ada 0xf4438687070036)) (q (w 0x74410834303ae 0x66030867f0002 0xdec40d82671131 0x98a058c2e9102e) (w 0x862063c2910452 0x16fc2fc80b10b3a 0x70c35384748163 0x168c3de854d0bb2))))) (q (q (q (q (w 0x19fc089865b11e6 0xba415683cd02f2 0x20841a1867f03ae 0xd40e1412d881a) (w 0x168c089854d0a66 0x21443a188f3079a 0x2c409686ed0ed6 0x75c2068179009a)) (q (w 0x400e88210686 0x17c00c80610cfe 0x1fe41b6400180c2 0xdf43f2801d014e) (w 0x1c4448b87171286 0x6620686e30e1a 0xc6444183b50561 0x184a01ac7bb081a))) (q (q (w 0xd41a888730716 0x640bc801d0f76 0x12344a040198002 0x1b8c38381870e2e) (w 0x643d98001081a 0x1dd44bd8752806b 0x694026c5850f4a 0x103418c81b10e6e)) (q (w 0x72030c1790f66 0x205443986130716 0x1ecc01a817900c2 0x91200cc0010032) (w 0x1c4448b8717091a 0x19ec384870d0e0e 0x15a201ac40d0dc6 0x464091806180b2)))) (q (q (q (w 0xadc0d285bb0c06 0x19fc17482070fce 0x1cdc2ec854302f2 0xa9408b40b1803a) (w 0x1d9c3b5876f10a2 0x14cc00e80b10d12 0x5e433f83a90a12 0xd43dd840d0632)) (q (w 0x552058c0190002 0xd4058885d00da 0xeea058c0010032 0x22c23d833f00b2) (w 0x1e443fd874d0246 0x180c08a81190d2e 0xac0d285bb0872 0x81c3ad87e7003a))) (q (q (w 0x5e433f83a905d2 0xc640008019006a 0x14cc39b85d90a86 0x2c43d9840d0a12) (w 0x10dc21c80988057 0x162c13788ad034a 0x1dbc3a187bf0eea 0x17a401586890ece)) (q (w 0x1cdc2a185bd0bb2 0x6401a840d0632 0xae05887b30002 0x21cc30980410039) (w 0x2c43d9802b10ba 0x400c867f006a 0x1e8c27b801c8033 0x1b4335402b8f56))))))) (q (q (q (q (q (q (w 0x1c543b9802b006b 0x420680190df6 0xae17d82008033 0xa0c01582f50c5d) (w 0x1c5c24687070e02 0x1cdc2c286830dc6 0x12343838019081a 0xf3c37180010e2e)) (q (w 0x1234318402b8e1a 0x10625886e30e2e 0x104045c5e50089 0x1c5c2468707081a) (w 0xac25886e30002 0x19b422985fa8057 0x266022804182f2 0x1664058c34b11d5))) (q (q (w 0x98c27182a503e6 0x464299859d033e 0x17e40d88291022a 0xfdc311880b0a12) (w 0x1e2c3cb8605014e 0x5e420686fd0d42 0x1814029860a8247 0x664331412d8de6)) (q (w 0x6c429a886d07ee 0x23740d285430a8a 0xea400e8123025a 0x5e400c8001081a) (w 0x24a433c41238056 0x1143758496825b 0x4b60bc86fd025a 0x123404c82830a41)))) (q (q (q (w 0x42068123025a 0x6c204cc02b0032 0x742df81238662 0xac0bc8001081a) (w 0x5a447540998132 0x10520a7c7bd025b 0x53c2a181698662 0x205425a81530686)) (q (w 0x1141988488829f 0x264309801d029e 0x2660158001081a 0x1dd40d283cf0361) (w 0x264376876b10ba 0x4206802b02f2 0x13f413c80768057 0x12641c185010156))) (q (q (w 0x1642b481a90356 0x5ac1c284370872 0x29c17488170eb6 0xe9439b85e90b0a) (w 0x12341fb85090a66 0xa4410540998cfe 0xec44c40ab84c2 0x6ac28084fd00ee)) (q (w 0x1424291867f0352 0x65203bc48d07ee 0x1640ae853d019a 0x1c0c4798855067e) (w 0x5ec0b980770156 0x16741d2847b0132 0x14242fc853309da 0x123400e80a707ee))))) (q (q (q (q (w 0x19ec384870d0e2e 0x64000840d0dc6 0x1de015867f05d2 0x164097818d0ad1) (w 0x14cc1c285c302d6 0x29c1fb8509102e 0x103437e878b0f2e 0x109a04cc1790cfe)) (q (w 0x12c09f81b3022a 0xe1421c85c302d6 0x205c447875b0a66 0x1bcc05383f70a12) (w 0x5e420686770dde 0x29c030816a8157 0x109c08c85090a66 0x155c486406182f2))) (q (q (w 0x1a3c3858691043a 0x10dc21c811500c2 0x1d6c213858106ae 0xba42ba8817111e) (w 0x16fa066c1a502f2 0x2ac0668ab900a6 0xfec000840d0132 0x1dc00e867f05d2)) (q (w 0x1b40aa80190056 0x1de015800100ee 0x74030c3f700c1 0x1dac42e8775034a) (w 0x1dc37687070ece 0x4206802b0cfe 0xe44409834a8057 0x45428b85010b4a)))) (q (q (q (w 0x9b40ba81710286 0x6943c3869d0362 0x17e42ce85090a46 0x4642b4407787ee) (w 0x14cc0b5842700b2 0x1da04cc3f70a12 0x1e5400e8a59006a 0x1c543b985cd0f56)) (q (w 0x641fd802b0df6 0x620683a90002 0x5140b340198642 0x1cdc2ec84d9054a) (w 0xdac1a185090a66 0x17e42ce837d014e 0xd60bc81228057 0x1f5416682e111d1))) (q (q (w 0x4ec21987a902da 0x7cc46285090a66 0x1de2fc859d0f4e 0x1dc08b858d0e09) (w 0x1e9c0f9802b00c6 0x1c243868717014e 0xea444186e30cf6 0x17e42ce80190002)) (q (w 0x16da055c01d081a 0x17643b183670662 0x231428485330e6e 0x1c34371840d0bf2) (w 0x189c03140cd8e2e 0x3360008701019a 0x150c0558281006a 0x2ae00c840d0e6e)))))) (q (q (q (q (q (w 0x4fe41381ef0a75 0x741fb85bf0e56 0x2ae00080ab0f76 0x12c37b80811481) (w 0x5ac0c9800b003e 0x29c3fa8299021e 0x1ef429487d1096a 0x47c0bc81c90a86)) (q (w 0x206207881510e6 0x14a406e85370089 0x12419884150a86 0x7405380810c4e) (w 0x640f58613081e 0x420683a90156 0x45c05380768103 0x1c2438687110e2e))) (q (q (w 0x1eec20686e30cf6 0x1bf421987fe80ef 0xb143d487968157 0xa9409d8a43014e) (w 0x1cdc2ec82070156 0x17e446285090a66 0x42a055c40d0f76 0x1ebc0288427031a)) (q (w 0x14cc05381670a46 0x180c3a640518a12 0x4bc069818d008e 0x164028828f0cae) (w 0x4053816702d6 0x142429987370a86 0x10343dd85f90b3a 0xea403b81790156)))) (q (q (q (w 0x20433f8019003a 0x1e444fc8796808f 0x1dc0bc80470de6 0x10341d487370a86) (w 0x1eec00c80810cfe 0xec2044047803a 0x168c3de85230b7a 0xd0c147836b01f2)) (q (w 0xee207811f01e2 0x6e4090856101f1 0xdf43ec80490076 0x7ac3098873014e) (w 0x420687bb008e 0x7400c80810cfe 0x1c341fb80cc8077 0x11e01d801d0032))) (q (q (w 0x141c31d833100c1 0x142429983a50c4e 0x420681d707ee 0x7400c80810cfe) (w 0x1862028c0470076 0x44c08e887b053e 0x4fc2df40618e56 0x1e5c0d28061084e)) (q (w 0x5e402886f30e56 0x7400c840d008e 0x552023c0010076 0x103c313804900ca) (w 0x6401d804703d6 0x1ada00cc0010102 0x47c02f80070c3a 0x1cec38a8001003a))))) (q (q (q (q (w 0x103439b85430f46 0xd2a003c019154a 0x3c0b688eb0276 0x11ec28b841700b2) (w 0x43c069867f0286 0x47c3e484f70c06 0x1eac0d2801d14b2 0x148c299859d000e)) (q (w 0x1cdc28485f90a86 0x1c5437d840d0752 0x1e8c3ca87870d3a 0x1732003c019154a) (w 0x4003803b8642 0xdec26640078032 0x20841a1836b064e 0x11e3ca83f70e76))) (q (q (w 0x1f0c089829f10f5 0x237a024c1a504da 0x19fc04c80518c4e 0x11c3d581a50092) (w 0x1cdc2fc85430b3a 0x103400e8a5907ee 0x1cec3c387150df6 0x400380190f2a)) (q (w 0x600080190076 0x11ec03e80590951 0x1e05387f502da 0x7c0e94019831a) (w 0x19dc37986b10fea 0x1c34781628077 0x52401d813b0342 0x47c4ff81250a92)))) (q (q (q (w 0x14cc29187370a86 0x10342fc88c50a12 0xb842728782800f 0xdac0f9837b1082) (w 0x1c3438380a711d6 0x11e3dd85f90b3a 0x142a030c1d702bd 0x23aa03bc54902de)) (q (w 0x2ae3c880818ff2 0x11c03081e100ee 0x75c1a885b30686 0x743dd85f90b3a) (w 0x11e2068001004e 0x186388897b0e05 0x1eec39b85850e0e 0x1082066c40d004e))) (q (q (w 0x140a06ec35b06aa 0x1eb401d85b50be2 0x10141ac80e70486 0x12540f2837b0476) (w 0x142429187370b7a 0x47c013840d0f76 0x235c3a240f98292 0x11400383570eee)) (q (w 0x27fc092854901f2 0x150c24a8469097a 0x1eec2fc859d0e6e 0x3e6066840d004e) (w 0x11423d8059082d 0xcfc0bb86430b82 0x14e4152816d0286 0x1e4437b87fb0e9a)))))))) (q (q (q (q (q (q (q (w 0x33407c86970efe 0x1eec28485330a46 0x1c0a066c40d004e 0x1034371870d05aa) (w 0x1f7a07cc001004e 0x27fc03b819d07ae 0x1dc262879080ef 0xd0c23c804501f2)) (q (w 0x11c06685b30976 0x1eec2fc859d0752 0x10340008027003a 0x364025833a808f) (w 0x7c005807d01be 0x1fd4152816702d6 0x58a005c0a70d62 0x684152819f0142))) (q (q (w 0x2c379868f0276 0x33608f840d0c06 0x13440b7862b094d 0x36633f88410fc2) (w 0xab4087c0a702c1 0x7841a180d906f6 0x9c0eb83510b66 0x19fc00e87bb0002)) (q (w 0x2c3014117808e 0x1d401b400b823e 0x1a040fd801f08f6 0x1ac43fa86e90e86) (w 0x148c05388f311d6 0x17e42ce85090a66 0x47c156801f8cfe 0x19fc07c8027081a)))) (q (q (q (w 0x48600085b30686 0x4843c888f30e99 0x45c1a885b30686 0x17e42ce80470cfe) (w 0x9c206801d0f76 0x125440c40478002 0x6f40cb41178666 0x4940b8803a8243)) (q (w 0x484066403b93fe 0x336206813b01ba 0xd84420822d099d 0xd4425d81e30956) (w 0x112023c001008e 0x161403041218b82 0x6940cb412f8e6e 0x13639b804c827f))) (q (q (w 0x1bdc08f803b0a91 0x1cdc2a186ef0dc6 0x10343dd85090a46 0x516040870c8077) (w 0x17e42ce80810f2d 0x13dc055414f8f76 0x3c41a18145029e 0x1eec2fc859d008e)) (q (w 0x9c00e803b081a 0x13e2055c3a90002 0x1cdc2c2804700c2 0x9c206801d0f76) (w 0x482030c0ab0002 0x1e443a6864305aa 0x13403084f7068a 0xd44023840d0156))))) (q (q (q (q (w 0x9c00e803b0f76 0x17201dc3a90002 0xbfc0a982d70686 0x167438680f9008a) (w 0x103400080270bf2 0x1762b08642809b 0x1864ff81590aaa 0x103419880ab009a)) (q (w 0x1eec25d8047004e 0xd44000803b003a 0x17e42ce80808077 0xec0788343055a) (w 0x742068001004e 0x1fc443187c8809b 0x1bcc37b86e9014e 0x148c39b85bd0dda))) (q (q (w 0x103400080270a12 0xec33f804d01f2 0x1d4a040c01d06a2 0x7a055c79705aa) (w 0x1a040e0814311c6 0xea405382d50132 0x69424e85090a46 0x13404080ab01f2)) (q (w 0xd4401d867f003a 0x103439b85e9008e 0xb4a0a2c001004e 0x11940fa80570446) (w 0xf1c0ba81710592 0x1fc430189f10812 0x1e443a4811f04e2 0x12740a2868f0ed6)))) (q (q (q (w 0x3e404080ab034a 0xd440238469009a 0x16142a1803b0cfe 0x13b439b85e90b7a) (w 0x9c2ba85810a12 0x13600e840d0002 0xdc28b800f0161 0x1ac403e80d30286)) (q (w 0x11ec04c81c10fea 0x14cc291867f014e 0x3e2fc859d0a12 0xde33f83a905aa) (w 0x2063b582d50e85 0x182a026c7bb0099 0x194c1898069151a 0x146412a40998012))) (q (q (w 0x1341a884bb151e 0x3e400e40b18002 0x2c401d867f06a2 0xc4c221861e81a7) (w 0x23cc1a180090556 0x1bcc37b86e90a26 0x9c2fc859d0cfe 0x2c4069801d081a)) (q (w 0x402684bb0076 0x1a432c414386a2 0x9433f82d5006e 0x2ac0d2849d003a) (w 0x2c4069801d0286 0x9c20687370bd2 0xec33f8351008e 0x963dd8001009a)))))) (q (q (q (q (q (w 0x1fd40a481750031 0x14cc29187c1054e 0x12ec30340198a12 0x17cc01e84848077) (w 0x96c130403d89a2 0x401283510976 0x1d4c2508702808f 0x2c60ce82c2809b)) (q (w 0x16740a983430259 0x114069c0270bf2 0x16fc206870d01f2 0x740008351008e) (w 0xd142e0863e825b 0x103406986f30f2e 0x11c2df8479004e 0x7400083510976))) (q (q (w 0xb8c13440d3825a 0x73c35e834b0446 0x1bcc37488f311ae 0x1cdc2c286ef0dda) (w 0x10342df85f90b3a 0x17cc1e981cc8287 0xf631a8611007a 0x138c3b581cf0895)) (q (w 0x45401e82d50566 0x5d40b8849d0226 0x201c0d2826d02de 0x50c05583450f36) (w 0x16142a180250752 0x17e42ce87370bd2 0x9c023801d0b7e 0xd4400084bb081a)))) (q (q (q (w 0xf60698045025a 0x1f043b5811302c9 0xd0c1bd819d021e 0x208422085db0fbe) (w 0x34c022803d07a2 0x94013840d025a 0x12ec023801d0b7e 0x1ba201ec3510002)) (q (w 0x16fc20686f30a7e 0x1d1408e800e81a7 0x34c15682d5003e 0x20843ef8343033a) (w 0x17e42ce83a907a2 0x4012840d004e 0xd4401e867f01f2 0x3e023801d0b7e))) (q (q (w 0x110c3b283e30825 0x182c1bd82ab0126 0x34c03a88d70686 0x9437686f30dd2) (w 0x103401385f90b3a 0x19fc07c80010976 0x742df8351007a 0xdc156401f808e)) (q (w 0x17a40d2849d00ea 0x2ac04085bf0e6e 0x19fc07c800f003e 0x742df8351007a) (w 0x11c0008027081a 0x3c0eb8628801f 0x1c0a000c001004a 0x1c54383871109a6))))) (q (q (q (q (w 0x2cc03d8010801f 0xa9c15281a1033e 0x37428485330362 0x124409d85f9118a) (w 0x7e310829c8023 0x96022882f01c1 0x11201bc5710815 0x15ec34d833d1382)) (q (w 0x1bec37685a90dd2 0x2054190854b105a 0x15bc37b88830fee 0x400e86fb0dc6) (w 0x1c1c34d8714807b 0x27c1b48216808f 0x1c5c2848533054a 0x1c441f686550482))) (q (q (w 0xee2040c0010922 0x18c25283d70196 0x195412087170102 0x21ac2c28047008a) (w 0x17b438a871107da 0x11e01e8491003a 0x17b41b785df0ead 0x124444181790002)) (q (w 0x20600e8047007a 0x1e941b782370ead 0x220c040875f0816 0x124400e85ed02f2) (w 0x1932040c047007a 0x17e40ba81710342 0x152427b809393fe 0x1a743c387a307da)))) (q (q (q (w 0xea402380810157 0x7400085ed06ca 0x11e01e84910276 0x195419082410e2d) (w 0x7438a871107da 0xdba040c047007a 0x2ce24881890eae 0xe3c3ab861d0c49)) (q (w 0x220c0bc866706de 0xdc14040cb8922 0x2cc02280cb0f4a 0x742f681791106) (w 0xf4248813b0002 0x2040558081008e 0xea401e813b0922 0x7400085ed06ca))) (q (q (w 0x22642ee867c806f 0x19fc38382e909c2 0x11e2198378807b 0x21ac2f4855b0079) (w 0x1b8c38a895709c2 0xda01ec0370bda 0x41c25940818122 0x1ec3dc883b037e)) (q (w 0x231402b82a501ba 0x14242fc86c30a66 0x1ee248813b0cfe 0x20403d84190bf9) (w 0x5e401b801d0bda 0x7c1984081807a 0x21c2f68055084e 0xfb40408179006e))))))) (q (q (q (q (q (q (w 0xf400e86f7023e 0x7e00f822e8157 0x14cc27685ff0b75 0x3c2059c1a50a9a) (w 0x2cc2e784210686 0x7c3d287dd0197 0x2ac09d807b07da 0x17b40bc8081109a)) (q (w 0x7e01e8037003a 0x20603d81bd0f71 0x2a4c3d1813b07da 0xdc01e801f0df6) (w 0x85a00fc01d0bda 0xabc1bc4037904a 0xea401b87170866 0x1c2433d800106ca))) (q (q (w 0x161434189570dc6 0x7c00e85ed10d6 0xde38387150dc6 0x3a438b83350ca9) (w 0x1c1c01b88a30afe 0x1c54371801f003a 0x17a42ad40378002 0x1c542f686e310d6)) (q (w 0x2ae0ec88a2807b 0x740008037007a 0x135c1394037803e 0x150c2a58737105a) (w 0x42f68639005a 0x2054273402d8df6 0xb401240e18df6 0x1bb407083d10c72)))) (q (q (q (w 0x17b41b286fb0ade 0x5a2012c3fb0002 0x21ac2a1802d8c72 0x58a070c5ed004a) (w 0x24fc0ba8171022a 0xea424a866b0bf6 0x374435854306ca 0x124409d85f9118a)) (q (w 0x3843b9850d0d3a 0x94248850909da 0x7c00e80010bda 0x213439b4025806e) (w 0x7c2f686390a86 0x38637d8025006e 0x15bc07088150245 0x1f0a070c0370bda))) (q (q (w 0x19ac15c81a30ae6 0xb402487ab0652 0x94070886b0a86 0xdc00f801d0bda) (w 0xb607486e8804b 0xb437e84330fa5 0x15bc37686e90af6 0x2c40ca402d8df6)) (q (w 0x170c21081090862 0x150c2948535118e 0x2c609d84b50c72 0xd0c05880e90ea1) (w 0xfe401680371042 0x17b400e801f004a 0x4242e140e18002 0x6942948535032a))))) (q (q (q (q (w 0x12d42ac87530a86 0x1043ba40f987f2 0x173c3d44041808a 0x102c42c80b3058a) (w 0x3e42ef80450082 0x4ec25a800102f2 0x84434f4041803a 0xb407080410ea2)) (q (w 0xdc00f80010bda 0xb600e802507f2 0x4020c1d90dd1 0xb400e802507f2) (w 0xd0c05840e1803e 0x76407c40b19042 0x17b4070813b0162 0xdc00f801d0002))) (q (q (w 0x1d4201bc02d004a 0xb401b80b183b2 0x74000802507f2 0x6743dc4025803e) (w 0x231421084310586 0x124409d85ed0bf2 0x1064383402d8686 0x10640748742806f)) (q (w 0x74410802d07f2 0xb600f80250122 0x1c1c38b82e9008d 0x17e446280dd0cf6) (w 0x1ea023c4910276 0x19fc1d4804702f2 0x1c5409f87aa808f 0x17b428484ed008e)))) (q (q (q (w 0x32a023c4910276 0x5e420c87750866 0x11c01b84910276 0x742f68091005a) (w 0xde000802506ca 0x11c01b84190ee5 0x41b28091005a 0x152016c025003a)) (q (w 0x21c00f85ed0c4e 0xde0168025109a 0x401b83f90081 0xde00f802d003a) (w 0x17b401e805100f5 0xb4012801f003a 0xae42c8403d806e 0x2cc2f140418652))) (q (q (w 0x76431a8753106a 0x2ac0bc84910c4e 0x2c402083f90cfe 0xb401b803d07f2) (w 0x74000801f004a 0x7e000868703ae 0x9637b85950dd1 0xb8429d84c70e05)) (q (w 0xde2688684805b 0x85a01ec63309e5 0x75c00f82f904a2 0x111424240418002) (w 0x18cc23e404789a2 0xd0c2108431005a 0x17e4462832501e2 0x1b8c388813b07da)))))) (q (q (q (q (q (w 0x740eb8461004e 0x5a016c01f0002 0x1d5c35e40178c66 0xdc01e82e10a76) (w 0x3c40eb80271462 0x7c000801d064a 0x11c316403788c2 0x1bdc2a484bd02de)) (q (w 0x40eb801f004e 0x13440b781d0807b 0x108421880c908fe 0x150c462803d0276) (w 0x118401387370bf2 0x7c1cd801d03ae 0x8442c140518002 0x11fa02ac3ed0eae))) (q (q (w 0xe64218847d020a 0x25c09d82170842 0x150c4628037007a 0x15439b85f900a2) (w 0x10402280f10686 0x1184013802d064a 0x7c000801d03ae 0xde08f8404805b)) (q (w 0xdd41b980c10835 0x24c2a4403d8736 0x1d9c3b7813b07da 0xb437687070d12) (w 0x9c23483650752 0x400e849508c2 0xc9415c402d803e 0x240c2f088c910c2)))) (q (q (q (w 0x7c0168393009e 0x5a016c00103ae 0x7c0eb8847007a 0x134411740178002) (w 0x4ec048403d88fa 0xe6401e84310842 0xd0c0eb8325042e 0x5c20c85f9118a)) (q (w 0x7c0138001005a 0x11c253401788c2 0x15403d816f02ee 0x7c2308325003a) (w 0x1bb4016800103ae 0x11a00bc0170e0e 0x1c4464803d864a 0xe4c02789030bc2))) (q (q (w 0x75c00f802d002e 0x101a00bc3210002 0x36c1dc402d823e 0x14600b83e50083) (w 0x14426582bb0655 0x1460008017003e 0x1bb437e851f0dd1 0x92402040558dee)) (q (w 0x71c3d2404180a2 0x128424386a10eea 0x1424026801109da 0xeda008c4610e6e) (w 0x15244ff812502e2 0xd3c0c2809c809b 0x14625784d110c2 0x40618211011d))))) (q (q (q (q (w 0x21d427540718082 0x23e2308707030e 0x1d4c138802d0021 0x118435087a50aa6) (w 0x5bc24f86668023 0x743ab84f70362 0x1540478011034a 0x1c41b2846908c2)) (q (w 0x400f8027002e 0x1dd41f584a08023 0x154047801108c2 0x5c230801f004e) (w 0x2a24150401180e2 0x26e4115812b01d6 0x7c038801101ee 0x4602080170002))) (q (q (w 0x5c43a833108a9 0x20202ac071005b 0x4ec230801d0eae 0x7c01380550122) (w 0x26e2008c0710022 0x400f801100b6 0x26437140118082 0x428a80108083)) (q (w 0x1cfc16884a080ab 0x7c01380050dce 0x1602a801708c2 0x182016c0550059) (w 0x9c00e87570662 0x7c008801708c2 0x16016800500aa 0x12bc1c983090a49)))) (q (q (q (w 0x5c000800500b7 0xd7a002c01f0022 0x149400e826706f6 0x16f400483130682) (w 0x1b8c37b82c10e6e 0x193c2404061804e 0xc7c0b784ab0622 0x74061875700f6)) (q (w 0x11840008061005a 0x15400f8011002e 0x5c008805b000a 0x26aa002c001003e) (w 0x7c008c34d01fa 0xfa00bc0050002 0x110c01481f1044a 0xe4c155871f13aa))) (q (q (w 0x141a684bb002e 0x1992000c001003e 0x22ba002c641049e 0x53406b8505027a) (w 0x5c408887c901be 0x29c1be83810f42 0x1bd437186f70136 0x1bbc37984e9114e)) (q (w 0x148c39b85430cee 0x17e4462859d0a12 0x1184000852f0a9e 0xff44d04017803a) (w 0x1c3c42984b70a56 0x48200fc70d0e22 0x3743cc8641000e 0x5c00f88c50276))))))))) (q (q (q (q (q (q (q (q (w 0x16743b185ad003a 0x153c28485230bf2 0x11a4000852f08c2 0x1e6444184bd0f3a) (w 0x5c00f87370a86 0x16743b185ad003a 0x153c28485230bf2 0x1e000852f08c2)) (q (w 0x29c29581bb0549 0xa609d84610466 0x7c0038233113a 0x14cc29180170276) (w 0x16b42fc859d0a12 0x14bc230854f0ec6 0x1e24a801d0002 0x1424291801f0dc5))) (q (q (w 0x1d8c2d685f90b3a 0x429784610a9e 0x51c20f4017803a 0x1f2416680d7084a) (w 0x23ac1c0805900ae 0x1bd437b83e9014e 0x1bbc37984e9114e 0x23142ce85090a46)) (q (w 0x4297854f0bf2 0x7e00b801d08c2 0x1e3c06681790015 0x148c39b85430f32) (w 0x231428484ed0a66 0x4297854f0bf2 0x125400b801d08c2 0x123c003867f003e)))) (q (q (q (w 0x14bc003867f003e 0x1ba2003c01d0002 0x7cc129826704be 0x23ac4b584ef0222) (w 0x1bd437b86fd014e 0x1cdc2de86f309d2 0x17e42ce85090a46 0x11842a787630b5a)) (q (w 0x5c00e80010a5e 0xa42f7400b800e 0x7e09d846101aa 0xb600f813f0f3d) (w 0x5c003800b0276 0x148c29984ed003a 0x14bc230854f0a12 0xc8404840078002))) (q (q (w 0x1c441f3870e8017 0x15603e842a802f 0x15bc373816f0079 0x1cdc2a186f70fee) (w 0x6cc322403d8dc6 0x18b401e86fd077e 0x27fc44184bd02e2 0x1b8c37b811f0fee)) (q (w 0x1c1b286770dea 0x22dc39b85bd0a86 0x42978461003a 0x1c3c297848e807b) (w 0x16600e803d0002 0x16e3cc811f0745 0x22dc39b8543091e 0x1343cc406188c2))))) (q (q (q (q (w 0x4ec06e87370a86 0x148c02a85f9118a 0x123c23088b70a12 0x12541b2806108d2) (w 0x14bc00e800700b2 0x1622003c03d0002 0x1c02c8abd08c2 0x1424276803d0276)) (q (w 0x4297801d116e 0x123c387400788c2 0x4297801d0dc6 0x2e0058006807b) (w 0x4297848f0529 0x740058321009b 0x244003400b800e 0x24189834080b3))) (q (q (w 0x1841e586fa80c3 0x1bf4277826700b2 0x17a42de86f50dee 0xf400580070e6e) (w 0x42978461116e 0x1340034059803a 0x1902026c059003a 0x5bc18e817714ca)) (q (w 0x1cdc2a1872f14d2 0x42978461116e 0x13402c803d0016 0x14bc00e8059091e) (w 0xf402c81df0002 0x142429984ed000e 0x1184297801d116e 0x2e2d980078002)))) (q (q (q (w 0x18b2026c0070425 0xbfc1898045086a 0x16600585a7074e 0x1cdc2a181690df5) (w 0x99c45f867880e3 0x11454c82f7004a 0x1bcc2a5804d105a 0x15bc16e880b0fee)) (q (w 0x47c00083a10df6 0x1bb437186f7003a 0xc942d84025800e 0x1524497816f0c5a) (w 0x1bb4371811f0dce 0x16a43d0407d804e 0x1f7c1de87fc8103 0x1ba4040c081033a))) (q (q (w 0x1f423380450bbe 0x1c012800b0b4e 0x1bdc37180010742 0x1912012c6ed003a) (w 0x1cdc0b881b30b7a 0x220c08f854913fe 0x17a405c857680fb 0x183c39b827d04ee)) (q (w 0x23e1df8883023e 0x1142ef87fd0dd1 0xefc047846711a6 0x1bb4012848b0dfa) (w 0x1bd41d086ef000e 0x7437b86e30002 0x220c02c86fa804b 0xe8437380070e9e)))))) (q (q (q (q (q (w 0x7437b86e30002 0xcc44ff4059804a 0x4245840d011f 0x7a402240938dc6) (w 0x24c1b2807d08ce 0x1bf444183bf0df6 0x7401280590916 0xe843738677000e)) (q (w 0x1bdc37180010dea 0x11ca02cc091004b 0x2c3a784c90c3a 0x7433f80870dce) (w 0x42d3802500b2 0x261c03086fa80fb 0xefc30785bd04ce 0x1f424586fd0e6e))) (q (q (w 0x437a83a10de6 0x47c012867f08ce 0x16437186f7003a 0x1b9c30e817c80fb) (w 0x9d41d682588127 0xc608681270062 0xc430586210011 0x1bd437380930dd2)) (q (w 0x1f437186f7003a 0x148c39b85d90b7a 0x16042b685090a66 0x119c02c874f0aea) (w 0x41d080250cfe 0x143c018860a8013 0x2402080610dd2 0x15d42de85230ada)))) (q (q (q (w 0xc9c3a787370a12 0x437a83a10dce 0x19fc23386f70dc6 0x2602c801d004a) (w 0x135413d828f0c15 0x1bec2b7826b0236 0x183c2de826700c2 0x122c37e8737077e)) (q (w 0x7408f80590012 0x1bdc012867f08ce 0x1bbc1d086f50dc6 0x54a004c0010cee) (w 0x400380258b4e 0x4003839e8083 0x14742ee800e80b3 0x1c1c38a8059008a))) (q (q (w 0x3e2f68001116e 0x25e43e4815b10fd 0x3c441854900b6 0x1cdc28485430a46) (w 0x24000801d116e 0x22dc1b7400f8bda 0x17b4000800f1126 0x140c1a480a2801f)) (q (w 0x16627d84ff0a2e 0x11c202bc0570169 0x10c414289a107fa 0x10bc216815b0686) (w 0x16b439b85d91166 0x4c406a83e70ec6 0x21c38382e910fe 0x18614a85ed0cfe))))) (q (q (q (q (w 0x12b43ad838903fd 0x1cdc2ec82e911b2 0x1f60bc85750b02 0x26841d980210471) (w 0x1d9c27185990692 0x20143b185ad00fa 0x3543e480a1023e 0x6840cf85090a46)) (q (w 0x1cdc2a181790c06 0xba42e2407d87ce 0x1fc38980788127 0xcc049876700b2) (w 0x67c0d0807d0062 0x201405080a50346 0x5e408f87c90c06 0xd9424a806100aa))) (q (q (w 0x1cdc2de85430cfe 0x15d42b685090a46 0x17b41f387630b5a 0x7402f829501aa) (w 0x3c00380410012 0x15c36140318002 0x1c4202bc07f09b6 0x3e007803110ae)) (q (w 0x20b417b82670105 0x16c2ca854b12ea 0x13402286f9003a 0x22042498179052a) (w 0x3c35f898f1546 0x2400080410976 0xdc421d400f800e 0x169c220826104ca)))) (q (q (q (w 0x3c00580070976 0x8c409740318002 0x22dc01380090e0e 0x10600780310002) (w 0xf640d180810cb9 0xb8433e404d93fe 0x8c4026876f03ee 0x9c00480310082)) (q (w 0x2c2d380070976 0x400e88b7001e 0x674237843e8063 0x16b44d083bd0fbe) (w 0xa5400583430ec6 0x19fc233850909da 0x7445b80270062 0x1c00780090002))) (q (q (w 0xc60d283de801f 0x1cdc2f485eb0ca9 0x1c3c388848b0012 0x3c38b8001002e) (w 0x1e5a00bc0090462 0x47c27b879f0a56 0x1360d285108083 0x10402cc7a51392)) (q (w 0x2420685090a46 0x22dc00b800f0916 0x66a020c001003a 0x148c50c87c902b6) (w 0x24284854909ee 0x445b800f0916 0x24118801d002e 0x1e642eb803080c3))))))) (q (q (q (q (q (q (w 0x2402080610f4a 0x22dc00b800f0916 0x113a020c001003a 0x19b442b867f08ce) (w 0x1dd2030c29500da 0xa54030876f03ba 0x3c245867f08ce 0x10400b80010012)) (q (w 0x11da00bc321001f 0x29bc32086370cc2 0x113c3214041808a 0x1cba030c3450c82) (w 0x45c007406d87e2 0x1ebc08685e680f3 0x148c30e8621059e 0x220c39d407d8a12))) (q (q (w 0x152433340818e66 0x354040807d00c6 0x1e4158805b0346 0x243a787370a86) (w 0x400e88b7001e 0x86c4be803880b7 0xefc06a87af0c1a 0x1f638085608073)) (q (w 0x1f4031802b0821 0x1c38a87170072 0x17a42de84bf001e 0x1d8c2d685090a46) (w 0x150c22b82810bee 0x16c45b848b0e6e 0xae00e80090002 0xa0401588830305)))) (q (q (q (w 0x16c24587370a86 0xae000801d116e 0x169c1d3830f08b9 0x3c003800b0976) (w 0xf7a005c0010056 0x2c00480398662 0x22dc01580270e1e 0x1e7a02dc001003a)) (q (w 0x23a03ec79909ee 0x2c00e802b004e 0x17cc30f408180b6 0x564189816f0107) (w 0x1e940d280610f36 0x3c00380090102 0xac01387370a86 0x16c0058001116e))) (q (q (w 0x1cfc227873280c3 0x2c02d807d00c2 0x74004802b004e 0x2e00482310002) (w 0xae30d80690cc9 0x16e311806f0c91 0xe2030c3130105 0x2438786bf00f2)) (q (w 0x22dc005867f08ce 0x66a01cc001003a 0xd242b2802100fe 0x3405084e30b32) (w 0x286429588050f92 0x29a40cf81a10f16 0x1c08f86030b76 0x15439b85430012))))) (q (q (q (q (w 0x5c24585090a46 0x22dc005867f08ce 0x8601c801d0002 0x122c004831d00b2) (w 0x2c33f8467002e 0xe400e8001116e 0x1924241800480ab 0x120c320400580c2)) (q (w 0x150c0028a6500b6 0x1633f84670e6e 0x1439f81dd0e5d 0x47c010816f02ee) (w 0x122c0078009000e 0x2c33f8467002e 0xe400e8001116e 0x19402e400580aa))) (q (q (w 0x1e6424189130cce 0x122c00287330f4a 0x7445b8039002e 0x4004800f0016) (w 0x12544e38890800b 0x1c0429686e2800f 0x435f870f07e6 0xf400285ed003a)) (q (w 0x15d441687150d06 0x17b4387801d07e6 0x2638380010d7e 0x296c148801504c5) (w 0x21540ae88b28017 0x14ac089800b0e06 0x1c3c1f987150e1a 0x1124216400f8262)))) (q (q (q (w 0x111c1f1839711ca 0x82c43f8131001e 0x24043867f05d2 0x1b8c38a8701009e) (w 0x741f985090a46 0x1afc00285ed0e1e 0x26383803d0002 0xfcc00280010a59)) (q (w 0x146c17782b4801f 0x18bc458800f008a 0xfcc004800700c6 0x1c3c35f8715003a) (w 0x17b400086e30e02 0x87c26f4007800a 0x12c09a801301ae 0x1bbc37a84e91142))) (q (q (w 0x29c152816b0b86 0x141fd8001113a 0x142429981790362 0x46408a87630b5a) (w 0x108c32940099016 0x123c007c6770dde 0xbc4179857f01e6 0xeac00483010252)) (q (w 0x5e40d884950002 0x1cdc2a18575105a 0x45408980050bda 0x1c00e880b0232) (w 0x4e05a82c68013 0xeac2f2823f0089 0x1c0bc87370a86 0x5600480050bda)))))) (q (q (q (q (q (w 0x3c0d1852d0cc9 0x12ec00a857f01e6 0x179417882f3008a 0x46400483ab0d7a) (w 0x6c44168543022a 0x42ba87371016 0x5e400e80050bda 0x14bc0124009800e)) (q (w 0x1224003400f8002 0x1cd42288216802b 0x5e000852f0976 0x11400b84530abd) (w 0x2a8c00e8007010a 0x5e000852f001e 0x86000852f0425 0x12ec0028395042d))) (q (q (w 0x161a01cc0010a5e 0x44c0e4854b105a 0x157a01cc0070072 0x1ba401c873500d6) (w 0x1c0bc801d002e 0x3c01080450ee2 0x540d180011546 0x1dc40078021008a)) (q (w 0x1c00080091546 0x4e40ad80128013 0x148c3e082330cde 0xf7a007c1710a12) (w 0x1e7433580138346 0x400486fb131e 0x2600e80070bda 0x152c00ac82d0671)))) (q (q (q (w 0x1e742bf86650bf6 0x29ac45d86f50596 0x40048a4b07e6 0xc5a004c01d000e) (w 0x23ac069860b03e6 0x1bb437984e900ea 0x185c33f800500f6 0x28402b40178002)) (q (w 0x1e12006c00d0066 0x24400440218002 0x185c1ef82948067 0x197c325800c8073) (w 0x68c0cf8805050a 0x196c01c81bf0342 0xcc06a820b00a6 0xa5433f800702f2))) (q (q (w 0x17b401085090a46 0x40048617000a 0xc84004805f003a 0x46409a81b6800f) (w 0x6c4153816701c6 0x1fd2004c5090a66 0x3ea006c0cf022a 0x6c41538009035a)) (q (w 0x141fd84e901ea 0x1bbc33b8469092a 0x17e4462859d014e 0x10342848523001a) (w 0x1b8c3798007004e 0x169c2d980010dea 0xaf2004c0070002 0x163c060804705f2))))) (q (q (q (q (w 0x2fc0f6864707b6 0xa9a010c39306ea 0x112019c78308d6 0x5bc019846708f2) (w 0xd4c42087e105c2 0x7400483930042 0x437386e30dda 0x260038027000a)) (q (w 0x214c06a80a701c9 0x167433d870f0e1a 0x4ec06e87630b5a 0x198a01cc5f9118a) (w 0x150c15285fb014e 0xe428485330e6e 0x9c0048231003a 0xf60008495000e))) (q (q (w 0x11400c81bb032d 0x148c01486410b82 0x37428484ed0a66 0x5dc2fc88c50276) (w 0x6443f878e8033 0x409d8039007a 0x9c0048231092a 0x169c2d9801d000e)) (q (w 0x1c1a014c0070002 0xcc1d5403d8d7a 0x1f84170816f007a 0xe4c01083531082) (w 0x1cdc2a180290cd2 0xfec00080090462 0x260038027000a 0x24014c00106c5)))) (q (q (q (w 0x41a98020807b 0x1400383fb0cd2 0x27c0c581fc8043 0xe4c42083fb0cd2) (w 0x5bc2378166808f 0x1fcc104861a8097 0x12c29485430392 0xfcc535870f008e)) (q (w 0x843f0816f003a 0x2425c803d0726 0x2600380050002 0x34426f80e70329) (w 0x40c1d785d10a0a 0x128c38688530296 0x1424276867b0e1e 0x17e446280dd0b3a))) (q (q (w 0x261908008807b 0xe400e40478122 0x119c02384950002 0x1c01380090cfe) (w 0x12c00b801c8097 0x1c01385f90b3a 0x5e004867f08ce 0x5c01e81bd016d)) (q (w 0x11a424a80470276 0x19fc2338007004e 0x5e0048001052a 0xa5400b83ef01fd) (w 0x16cc19080090002 0x5e00380010b4e 0x79c0fe40218042 0x12ac30b80d8807b)))))))) (q (q (w 0xe4c0108841007a 0x9c00480170cd2 0x141fd8001000e 0x1c10686fa800f) (w 0x3ea004c007026e 0x150c0e282a7035e 0x5e2fc859d0e6e 0x5c0b8817509e9)) (q (w 0x1bcc37e80a7001a 0x1bbc37a86e309d2 0x148c00283fb0cee 0x122c2fc859d0a12) (w 0x362068001000e 0xe411984991341 0x16b438784a310a6 0xbc13b0ec6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925175),(1,1139547611097399374),(2,1966135),(3,2072631),(4,136347160264759),(5,8892366589103936241809),(6,569488690089109930130574532640),(7,91302018075499478680875574633736079081970189564395552),(8,1121528264383062130),(9,302093036956077035750357852189),(10,235851754438688),(11,38884584133010666307191851117575594031),(12,22747228584227808250557684928260273896946655420448),(13,139104396075215),(14,46),(15,422000318450541282567754933230782177009711),(17,127008694264002),(18,15705358450),(19,2039931),(20,15435948087),(21,1053921484755968033),(22,234991015192393455086374732932589235418779282842206255),(23,14429339702),(24,309521886412770371097309175855),(25,338961285132166441680684236133946001653792),(26,623958656501973455810230411296),(27,111225344864161882050142255),(29,136903627735154),(31,9187564043225643221106),(32,34349102326696513110832663499082234538155168956471),(33,9335137998015349407858),(34,1753174),(36,3568456831920442669141401416824422892629778464),(38,37783433399996380371968042),(40,9187564043224837619865),(41,16174932113),(49,16644243513),(51,14563565622),(54,128657961541743),(56,5111781275256297920730339603832864),(59,2821383227901990374308574940789943609588047904),(61,2393609092687791129364055028260897),(67,1761313),(68,1859718),(69,64682032899937079458013216),(70,623994323983048612288792231968),(72,15032860705),(74,9335174030111171690610),(78,9187564043223227007144),(84,11437526291494759424041),(86,3367562266169254628227101940138291628173754402),(87,11275657350),(89,8782592880267475180787442743959599),(94,4132543599405718667321),(97,1892547),(99,76473708761182573487054993),(105,886434588963460076969784696879),(116,1139543212648161474),(118,15200409883151800991773),(119,132505715359793),(120,1925346),(123,1121528813870252205),(160,1474739),(168,1548467),(175,139102651015362),(191,4103505916690493064431364189883695536332546082),(211,11585118260682304167978),(216,36876591425279282448367648),(218,442401),(229,9187564045425672994930),(231,1585320400450592800),(234,132506252238926),(235,1925315),(244,9187519003930767409266),(248,116561924391106),(251,9335174024612338483314),(254,1085495068109373634),(257,132506654990537),(258,132505044328583),(266,963883583378350214),(267,16980181186),(280,7986438199),(281,4353913519544891490351),(285,36876591438811523149332527),(291,1121528813870227632),(299,1121523315909517519),(302,15705358455),(310,37783285789990254262222880),(321,132506923425997),(322,36876591425269935727001638),(323,136904298848457),(324,1040445321362956342),(325,139102114037905),(329,1085491219483205826),(330,128657893703713),(333,123709555286161),(337,75264487721590875659305075),(339,36876591425279282179866656),(340,16912441398),(344,5030631829801062672950152346853408),(357,1117021357562339383),(371,15052993577442018517068),(373,1121523862712033394),(385,9297690498383145795638),(386,338961285132300141320990048942753392820256),(387,126458938466423),(389,1013429226861772953),(390,623997044324487282061497999474),(394,76171514199764862575853683),(397,9150598488137800417432),(407,123323420653510604347793440),(411,193520556769360),(419,194620672491619),(423,1121523315305160857),(424,15772467315),(425,15705333875),(430,9298276029016866521177),(447,571990864562561298481797668896),(451,132506252411025),(454,13282160193960348811304),(467,76473745609629226134683762),(472,896306371875979284963266093101),(480,1085481322669891638),(484,309519165923789298674753200160),(486,1139543212648054960),(496,9335174029561348718773),(511,34155991763778151293124625),(518,15436013623),(526,225993278131884311654934208343272492151325775781773346),(531,36876591425279282448367664),(532,292188005373649856338816401437),(542,13724936101522781667380),(545,136905641074802),(550,972895730904645751),(555,11807051250635356586016),(557,136347562991730),(561,487323234015129842931326904533920535470127),(568,13872496543863466164312),(570,13872496543863466033208),(577,2535603291075452371180973009010735),(581,16913350779),(589,1711436586065756268),(591,41375953641694464864259366644810514461),(595,123155503128600),(607,233104653336686),(608,37783396492990288788684832),(609,9298280541963685781712),(622,307042983687456028022492430370),(625,15089887040847405711394),(628,1053968764360220730),(629,4501537039220810055712),(630,3547451),(633,1121523865060966552),(635,37783285803501053144326176),(644,237502699847790),(648,4501537039218326855722),(654,36876702105761318703857696),(657,3547439),(660,3383607),(665,3547447),(672,15101132994),(676,36876591438790081061969952),(680,127008090284167),(684,11807051250633477308448),(691,3579064702805016444957),(693,1135030261064368161),(698,235303676592238),(700,3383639),(703,1040445321497026649),(711,9335174030110903435433),(713,136347428732982),(715,16643973234),(717,15503908978),(718,3449191),(723,15705358563),(726,3416427),(727,15436726383),(729,139104932872306),(735,126457662529583),(736,16711868569),(739,23878683284360327426474001),(741,15436791927),(745,127001579896887),(751,15503909071),(754,36876702141797263219548192),(758,16643973175),(762,75264524642110517722882162),(764,230905630081134),(768,9298280541963484258419),(778,1013423728632209553),(779,128657893744673),(787,132506252230809),(798,139104932479090),(820,136904701403248),(826,1097782),(831,704545),(835,15772475506),(842,1860049875405430843),(852,13825335350),(862,4501537039220810121248),(864,136904298930370),(878,8255332406),(909,9187564043226247241842),(923,227057339383918),(944,7627077364375673550625158113984584),(945,228706606825582),(946,1085466478122246202),(961,36876591425296876513656864),(969,114852565098911132379734061),(973,11806479192865622130720),(976,11806425149670160719904),(985,131956832059503),(989,16108011631),(992,36876591425279282448302112),(993,96723215802784978410266656),(994,3449209),(998,32341164021669329658839087),(1003,292187098679285145366935371805),(1008,1139547610493157490),(1010,3481959),(1014,118211460325511),(1015,2271889873847502041422045460684834),(1017,11806208971939372072977),(1024,16644751479),(1025,16644882551),(1027,96718677547955175890878481),(1028,36874635845224188527067168),(1035,36876702141797263689318456),(1041,9298280541963685781730),(1043,132506252411087),(1045,16643973235),(1046,3514721),(1054,3579028674007930372125),(1057,794830351709645935934788272184),(1064,1035951066040360999),(1069,139101644275900),(1072,1121528813870317752),(1076,1117015867252219958),(1077,1860051525008474171),(1085,1085491219214647472),(1103,123155503333409),(1115,16108044399),(1117,1053965465556877359),(1120,11585118287070851620893),(1122,3449203),(1127,60486364449180741304786930597185806368),(1132,113643491624268673533354039),(1152,128646484713515),(1166,616566985867709923645450575904),(1170,1080977166776803382),(1171,128658297176175),(1172,14430101639),(1182,302093943945603180294606290976),(1183,302093036956031999754084155421),(1192,16175079631),(1197,15436013683),(1202,127007620407462),(1218,1121528814205984976),(1220,9298244509318174744777),(1225,1121528814205984944),(1229,15704481846),(1231,1121530463808970968),(1232,13355929156955920621615),(1243,15053101674829869383732),(1263,136904298914000),(1279,36876591438790081330405408),(1301,9298244509318174679241),(1333,128656685785135),(1345,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e7c3c780190165 0x740068017003e 0x148c299800908d2 0x4003848b0a12) (w 0x360148009881a 0x7c00b40198122 0x148c2998019003a 0x1034003848b0a12)) (q (w 0x185c000800d052a 0x118a006c001001a 0x3427480d3051a 0x122c2fc859d000a) (w 0x742068001000e 0x5a004c0090cfe 0x74004813b005a 0x1424291853309da))) (q (q (w 0x103400080070916 0x244a889268013 0x940028001001a 0x8843b040098002) (w 0x1c0c2bf893d08e2 0x1e4c27185ab065e 0xfec09d84330152 0x16140048365000a)) (q (w 0x14cc39b85e90bb2 0x3540d387090cf6 0x4245850909da 0x3600387170dc6) (w 0x342f2859b0089 0x1c000848b0012 0x1c1c4c48540801b 0x243808715001a)))) (q (q (q (w 0x17b439b854308ae 0x4003848b000a 0x17b4038400d803a 0x3400080070916) (w 0x1c2458034802f 0x14c2ac40198002 0x6943cd87c3001e 0x643c387ab0d3a)) (q (w 0x1cdc2a18457002e 0x1c24580050bda 0x36006801d0002 0x28440b80bb0509) (w 0x13b4460400f82f6 0x7438786550a12 0x1b8c000848b0bda 0x3200bc0070e2e))) (q (q (w 0x76c4db40198122 0x4cc08a87ef09c6 0x10f200fc233084e 0x16ac2ea838d03b6) (w 0x7c0d0819f09c6 0xd7446c8475001e 0x1764350878b0eea 0xc406a81790e6e)) (q (w 0xfec0bc801900f6 0x142f6800906ca 0x19fc04380070916 0x414a8017003a) (w 0xc43d5400f801a 0x17b414a800f0df6 0x3400080070916 0x1502006c017003a))))) (q (q (q (q (w 0x2400689890186 0x360028001000e 0x13ac19b82e70cfd 0x1c1c08580a109c6) (w 0x264c13385f50226 0x26841de83c3130a 0xd0c1a981a70762 0x16b400e882301aa)) (q (w 0x1d8c2c2852309da 0x1c5c11887370a12 0x1b8c33d87090e1e 0x4003848b000a) (w 0x126a007c00d0012 0x267c4c98431077a 0xcc15382e10226 0x3c0068009000a))) (q (q (w 0x424587370bd2 0x7f200bc0070dfa 0x5c0b788611456 0xe4c1fd86690dda) (w 0x340048007000a 0xc3431140178002 0x1e6c15387f30226 0x1cdc2a1882306a6)) (q (w 0x68426e89a08033 0x9b43e0879f0d42 0x7c411e82470226 0x21845418a2b0886) (w 0x640b7817102ea 0x122c3b185ad002e 0xd0c00783fb0cd2 0x1400e882306a6)))) (q (q (q (w 0x40068009000e 0x1441183530ba6 0x40068009000e 0x182c3b2830c802f) (w 0x1bb444f807505d6 0x208c1a9800f0726 0x340048007000a 0x129a00cc0170002)) (q (w 0x1cc095829700a2 0x44c24187750ad6 0x26841de89851326 0x119c3b185ad0032) (w 0xd0c00b867f052a 0x122c002801d1046 0x340048001000e 0x19a418a400f801e))) (q (q (w 0x3c4c483fb001a 0x1400080070012 0x1c6c14984c2802f 0x19a40008007002e) (w 0x14004800d07f6 0x430b800d801e 0x152c2bf8014801f 0x29ac45d84570f3a)) (q (w 0x1c000801d07e6 0x3e0078009001a 0xb8418582491085 0x1f140118041104e) (w 0x150c2a385290af2 0x115c3ce82cb051a 0x12e400e83f314d6 0x24007800d00da)))))) (q (q (q (q (q (w 0x560028001000e 0xa3418d86150055 0x741f98a6b0e1e 0x1b44c48015010e) (w 0x240038001001e 0x1e7a007c00d000a 0x185c38786f5123a 0x400e83f31176)) (q (w 0x14007800d000e 0xa3426140158012 0x240078001000e 0x72002c015000a) (w 0x4006800514d6 0x5fa002c1b50003 0x1a5415885490b7a 0x1b7c36986730dba))) (q (q (w 0x1b1c0da86db09ee 0x1822003c0010d8a 0x1b44145886907fe 0xdf40da86cb003a) (w 0xc84000802f0dbe 0x1b5c27b86e1000e 0x1b140da86db1006 0x743dd80010d8e)) (q (w 0x22407840078752 0xac40d186508013 0x1b140da88031336 0x743dd80010d8e) (w 0x4c3284007800e 0xfdc00086c50d8e 0x200c00486d9003a 0xf02004c0010dae)))) (q (q (q (w 0x1b82006c0010d96 0x1f0c403819d10b6 0x1af2007c6cb0c12 0x4e401833310d2) (w 0x1b8400980490da1 0x3c06382910fda 0x200c39b85430d96 0x3e10286d707ee)) (q (w 0x114170820f05b1 0x4e36f851d0f06 0xa14009828d10a1 0x99c1488609023a) (w 0x24007890104c2 0x200c36b83f7001a 0x7400086c70d8a 0x1e00081b5000e))) (q (q (w 0xdc11d8243119d 0x16e41a3842108da 0x2b4271818d0b32 0x150c2de8523118a) (w 0x17e40cf81a10302 0x27fc2a487370a12 0x1302004c11f07da 0x67c20e400d834a)) (q (w 0x14244ff85490a46 0x1b74004400f823e 0x1b4c33986c50d8e 0xd9434380098002) (w 0x2002009c01d0752 0x1b6c36f80130bbe 0x1b82009c0070002 0x1b1436380e9001a))))) (q (q (q (q (w 0x1b7c003857f0d96 0x1b4400386870002 0xdfa006c0130002 0x436f80070512) (w 0x1b7a009c01d07e6 0x741f9800106fe 0x1b64009845b000e 0x436f86d11336)) (q (w 0x209c36d400d801a 0xd9400e80670012 0x4003800d0752 0x21ea004c0070d0e) (w 0x1f5c009c28d0226 0x1b644ff83f30db6 0x19440d180091336 0x436386c50d96))) (q (q (w 0x436f800d003a 0x11642ef80448013 0x436f8009000e 0xf82003c001036a) (w 0x57c03b400982a2 0x1c0eb8027003a 0x560d189fe801b 0x194200bc0010d89)) (q (w 0x256c36c811f0852 0x7400086c70db6 0x1b1a00bc01706a2 0x3436d40198002) (w 0x13dc370400d8002 0x7e00086c50db6 0x5c00e8019001a 0x6601785ca801b)))) (q (q (q (w 0x3600b800d0002 0x1b641e485b30dc1 0x1b1c36286d10db6 0x5c003801d0002) (w 0x1942006c00d0b4e 0x1c0138289127e 0x1b6c08f83ed0d8a 0x4400e80010d8e)) (q (w 0x3400380010da2 0x18f40048140802f 0x3c3708289000e 0x1b6c48086d90792) (w 0x1b1433986d30da2 0x1c01380010d8e 0x5c45b800d06ca 0x2c3044009803a))) (q (q (w 0xfdc1368113023a 0x72a005c6d70b96 0xea006c6cb0c02 0x3400583510506) (w 0x1c00e801b0dc2 0x3600086c50d8e 0x169c101839303f9 0x93400180670b66)) (q (w 0xe00086cb000e 0x2a007c9290ce9 0xc370800f123a 0x1b1c36286d1001a) (w 0x1c004801d0002 0xc1c494844c8007 0x19440d189ff0b96 0x436386c50db6))))))) (q (q (q (q (q (w 0x1c0018027003a 0x403388268013 0x36004800b8006 0x3e12681d50025) (w 0x68c00780190f81 0x1b1436b865107ee 0x9c00e80010d8e 0x340048003000e)) (q (w 0x1b6c00a86508013 0x7400086c70d8a 0x11422f8007004e 0x1c001800904ae) (w 0x68c4808808801b 0x1b6c3288011023e 0x7400086c70d8a 0x340038009004e))) (q (q (w 0xfa005c00b001b 0xa341c9800b03fa 0x24143800d03aa 0x6d4003824d0006) (w 0x20f432840038002 0x74492811f0d8a 0x436d86c70006 0x7a003c0010da2)) (q (w 0xbc2e580098642 0x1e842a186d70d2a 0x1b1c36286510346 0x1ecc00e80010db6) (w 0x1b1a005c0070006 0x7400380010012 0x441585928013 0xa8c4ef400d8012)))) (q (q (q (w 0x4e14d8540801f 0x11417f8003001e 0x1c006800908be 0x4e3608012801f) (w 0x23200ac007001a 0x1b34304801104ea 0x5400480030002 0x3c003800d03d2)) (q (w 0x1c00683a70016 0x34360800b001e 0x68c2e34007800e 0x1b3430486511202) (w 0xc00086c70d8a 0x400386da8013 0x40da80010d96 0x2e00185ae800f))) (q (q (w 0x40417180bd06d9 0x1b74045400d839e 0xc36683f91056 0x436f86d1003a) (w 0x3e000806705b6 0x18c43580ed0ca1 0x436386c51056 0x3e00780070c4e)) (q (w 0x4600180010d51 0x3e00081b5001e 0xddc4b285c10429 0xd3c04e80af01ee) (w 0x267c0ab83930006 0x1c000806710c2 0xe7410b86e0802b 0x19c0038485093e))))) (q (q (q (q (w 0x19440d181b102de 0x6d400780270d8a 0xc00e85bf12b6 0x1b4200bc0010d8e) (w 0x4743048017070e 0x19444ad81a30f82 0x1b1c36281b500ce 0x1c00780270002)) (q (w 0x5e001801d0b7e 0x163c06283050dc1 0x1142a8801509e6 0x5bc21881b108be) (w 0x68c1fc8861133e 0x1b1436680670ca2 0x9c00180010d8e 0x7400780070726))) (q (q (w 0x1af2002c005002e 0x159a007c8690552 0x1af44cd83cd0226 0x1b44003802f10d2) (w 0x1b1436386510346 0xbc00780050002 0x3e00080050da2 0x189c03183210605)) (q (w 0x2c0078007002b 0x2e00086c71006 0x11436f82a90bc9 0x1af2007c001005e) (w 0x21a400780431336 0x2c002802f0022 0x165c00086d1000e 0x165c00a400b800a)))) (q (q (q (w 0x2c0088005000e 0x40da80010d8e 0x1f9400686bc8017 0x7e4136804d105a) (w 0x1b841818575097e 0x72c04a85cb0dae 0x1b14363802707f6 0x4400186cd036a)) (q (w 0x74000802f008a 0xe00380050016 0x1f32006c1a30a21 0x7dc3f0816f01de) (w 0x1b1436386510346 0xe4c002801d0002 0x1b82007c0070016 0x3412e800f123a))) (q (q (w 0xc00e86d91202 0x1b1c0058007004e 0x1b4400881b50d8a 0x1f02001c0010ca2) (w 0x2408e81cb0b96 0xbc009801d0c12 0x440da8005004e 0x2c00186510346)) (q (w 0x436286c7000e 0xc00086ca8007 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h95 h101 h105 h109
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u80 := (R u95 (R u79 (R u77 Z753 77) 79) 95)
  have u75 := (R u95 (R u79 (R u77 Z762 77) 79) 95)
  have u71 := (R u95 (R u79 (R u77 Z764 77) 79) 95)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1777,Z2878,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,(R (R Z3120 u123 123) u128 128),Z3993⟩,⟨Z1130,Z2256,Z3488,(R Z4066 u96 96)⟩,⟨Z1412,Z2654,Z3722,Z4146⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1811 34),Z2934,Z3916⟩,⟨Z922,Z2059,(R Z3201 u46 46),Z4015⟩,⟨Z1192,(R u110 (R u109 Z2358 109) 110),Z3542,Z4085⟩,⟨Z1502,Z2693,Z3791,Z4162⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R u34 Z1911 34),Z2992,Z3935⟩,⟨(R u82 Z998 82),Z2171,(R u63 Z3265 63),(R Z4032 u87 87)⟩,⟨(R (R (R Z1282 u73 73) u91 91) u93 93),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3613,Z4103⟩,⟨Z1623,Z2757,Z3829,Z1623⟩⟩,⟨⟨(R (R Z695 u13 13) u46 46),(R (R (R (R Z2008 u71 71) u101 101) u111 111) u119 119),(R u63 Z3031 63),(R Z3954 u78 78)⟩,⟨(R u18 Z1083 18),Z2223,Z3327,(R Z4049 u91 91)⟩,⟨Z1349,(R u98 (R u82 Z2586 82) 98),Z3661,Z4121⟩,⟨(R u98 Z1730 98),Z2802,Z3863,(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨Z88,Z1781,Z2884,(R Z3901 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2043,(R u63 Z3125 63),Z3999⟩,⟨Z1142,Z2261,Z3495,(R Z4071 u96 96)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2664,Z3760,Z4150⟩⟩,⟨⟨Z262,(R u98 Z1828 98),(R (R (R Z2959 u105 105) u123 123) u125 125),(R Z3922 u87 87)⟩,⟨Z938,Z2068,(R (R Z3225 u125 125) u128 128),(R (R Z4019 u87 87) u96 96)⟩,⟨Z1205,(R u110 Z2369 110),Z3572,Z4091⟩,⟨Z1509,Z2700,Z3799,Z4166⟩⟩,⟨⟨(R Z405 u80 80),(R u110 (R u98 Z1948 98) 110),Z2998,Z3939⟩,⟨(R u82 Z1011 82),Z2179,(R u63 Z3269 63),(R Z4036 u91 91)⟩,⟨(R u18 Z1299 18),Z2512,Z3617,Z4108⟩,⟨(R Z1631 u31 31),Z2768,Z3835,(R Z1631 u31 31)⟩⟩,⟨⟨Z791,Z2013,Z3071,(R Z3958 u78 78)⟩,⟨Z1100,Z2229,Z3335,(R Z4053 u93 93)⟩,⟨(R Z1364 u31 31),Z2615,Z3683,Z4134⟩,⟨(R u98 Z1736 98),(R u63 Z2811 63),Z3873,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1791,(R (R Z2909 u119 119) u128 128),Z3906⟩,⟨(R u82 Z906 82),Z2047,(R u63 Z3137 63),Z4006⟩,⟨(R Z1155 u31 31),Z2267,Z3505,(R Z4075 u96 96)⟩,⟨Z1456,Z2673,Z3764,Z4154⟩⟩,⟨⟨Z310,(R u98 Z1839 98),Z2965,Z3926⟩,⟨(R (R Z965 u87 87) u91 91),(R Z2089 u45 45),(R u63 Z3235 63),(R Z4023 u87 87)⟩,⟨Z1235,(R u63 Z2399 63),Z3578,Z4095⟩,⟨Z1514,Z2722,Z3806,Z1514⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1964,Z3016,(R (R Z3944 u78 78) u91 91)⟩,⟨Z1032,Z2193,(R u63 Z3273 63),(R Z4041 u91 91)⟩,⟨(R u82 Z1319 82),Z2538,Z3632,Z4112⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2781,Z3847,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z795,Z2019,Z3092,(R Z3982 u87 87)⟩,⟨(R u82 Z1109 82),Z2235,Z3384,(R Z4058 u93 93)⟩,⟨Z1395,Z2623,Z3697,Z4138⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z2820 63),Z3879,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z1796,Z2922,Z3912⟩,⟨(R u82 Z912 82),Z2054,Z3195,Z4010⟩,⟨Z1187,Z2271,Z3536,Z4079⟩,⟨(R (R Z1471 u13 13) u31 31),Z2681,Z3774,Z4158⟩⟩,⟨⟨Z357,(R Z1874 u45 45),Z2978,Z3931⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),(R u63 Z3241 63),(R Z4028 u87 87)⟩,⟨Z1247,(R Z2458 u46 46),Z3594,Z4099⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z2750 u101 101) u119 119) u125 125),Z3817,(R (R (R Z1547 u78 78) u93 93) u96 96)⟩⟩,⟨⟨Z532,Z1982,(R u63 Z3024 63),(R Z3949 u78 78)⟩,⟨Z1048,(R (R (R Z2218 u75 75) u105 105) u111 111),Z3319,(R Z4045 u91 91)⟩,⟨(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3639,Z4117⟩,⟨(R u34 Z1719 34),Z2788,Z3858,(R u34 Z1719 34)⟩⟩,⟨⟨(R Z799 u15 15),Z2026,Z3111,(R Z3986 u93 93)⟩,⟨(R u82 Z1119 82),Z2252,Z3452,(R Z4062 u93 93)⟩,⟨Z1401,(R (R Z2646 u119 119) u123 123),Z3716,Z4142⟩,⟨Z1763,(R u63 Z2826 63),Z3883,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1778,Z2880,(R Z3896 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2040,(R Z3121 u123 123),Z3994⟩,⟨Z1133,Z2257,Z3489,(R Z4067 u96 96)⟩,⟨Z1413,Z2655,Z3756,Z4147⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1813 34),Z2935,Z3917⟩,⟨Z926,Z2060,(R u110 Z3220 110),Z4016⟩,⟨Z1197,(R u110 (R u109 Z2361 109) 110),Z3543,Z4086⟩,⟨Z1503,Z2696,Z3792,Z4163⟩⟩,⟨⟨(R Z402 u71 71),(R u34 Z1917 34),Z2994,Z3936⟩,⟨(R u82 Z1000 82),Z2172,(R u63 Z3266 63),(R Z4033 u87 87)⟩,⟨Z1288,Z2488,Z3614,Z4105⟩,⟨(R Z1628 u31 31),Z2761,Z3830,(R Z1628 u31 31)⟩⟩,⟨⟨Z788,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 Z3035 63),(R Z3955 u78 78)⟩,⟨(R u18 Z1087 18),Z2224,Z3328,(R (R Z4050 u93 93) u96 96)⟩,⟨Z1350,(R u98 (R u82 Z2587 82) 98),Z3665,Z4122⟩,⟨(R u98 Z1731 98),Z2804,Z3864,(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1782,Z2897,(R Z3902 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,(R u63 Z3126 63),Z4000⟩,⟨(R Z1151 u31 31),Z2262,Z3496,(R Z4072 u96 96)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2665,Z3761,Z4151⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z3923 u91 91)⟩,⟨Z940,Z2074,(R u63 Z3232 63),(R Z4020 u87 87)⟩,⟨Z1224,(R u110 (R Z2381 u78 78) 110),Z3574,Z4092⟩,⟨Z1510,Z2706,Z3800,Z4167⟩⟩,⟨⟨(R u1 Z420 1),(R u110 (R u98 Z1949 98) 110),Z3003,(R Z3941 u78 78)⟩,⟨Z1023,Z2183,(R u63 Z3270 63),(R Z4037 u91 91)⟩,⟨(R u18 Z1303 18),Z2513,Z3618,Z4109⟩,⟨Z1659,Z2776,Z3837,Z1659⟩⟩,⟨⟨Z792,Z2014,Z3085,(R Z3959 u78 78)⟩,⟨(R u82 Z1103 82),Z2230,Z3337,(R Z4054 u93 93)⟩,⟨(R Z1366 u31 31),Z2616,Z3684,Z4135⟩,⟨(R u98 Z1737 98),(R u63 Z2814 63),Z3874,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1792,(R (R Z2910 u119 119) u128 128),Z3907⟩,⟨(R u82 Z907 82),Z2051,(R u63 Z3139 63),Z4007⟩,⟨Z1182,Z2268,Z3517,(R Z4076 u96 96)⟩,⟨Z1465,Z2678,Z3765,Z4155⟩⟩,⟨⟨Z316,(R u98 Z1840 98),Z2966,Z3927⟩,⟨(R u18 Z971 18),Z2117,(R u63 Z3237 63),(R Z4025 u87 87)⟩,⟨Z1236,Z2435,Z3579,Z4096⟩,⟨Z1515,Z2726,Z3810,Z1515⟩⟩,⟨⟨Z516,Z1971,Z3017,(R (R Z3945 u78 78) u93 93)⟩,⟨Z1037,Z2195,(R u63 Z3274 63),(R Z4042 u91 91)⟩,⟨(R u82 Z1323 82),Z2539,Z3633,Z4113⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2782,Z3848,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z796,Z2020,Z3093,(R Z3983 u91 91)⟩,⟨(R u82 Z1113 82),Z2240,Z3399,(R Z4059 u93 93)⟩,⟨Z1398,(R (R Z2641 u119 119) u123 123),Z3703,Z4139⟩,⟨Z1746,(R u63 Z2821 63),Z3880,Z1746⟩⟩⟩,⟨⟨⟨Z172,Z1799,Z2931,Z3913⟩,⟨(R u82 Z914 82),Z2055,(R Z3198 u46 46),Z4012⟩,⟨Z1189,Z2273,Z3538,Z4080⟩,⟨(R (R Z1473 u13 13) u31 31),Z2682,Z3784,Z4159⟩⟩,⟨⟨Z362,(R Z1877 u45 45),Z2989,Z3932⟩,⟨(R u18 Z983 18),(R u110 (R u98 Z2154 98) 110),(R u63 Z3242 63),(R Z4029 u87 87)⟩,⟨Z1248,(R Z2459 u46 46),Z3595,Z4100⟩,⟨Z1617,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3823,Z1617⟩⟩,⟨⟨(R Z534 u15 15),Z1983,(R u63 Z3025 63),(R Z3950 u78 78)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R (R Z2219 u75 75) u105 105) u111 111) u123 123),Z3321,(R Z4046 u91 91)⟩,⟨Z1343,(R u34 (R u18 Z2561 18) 34),Z3641,Z4118⟩,⟨(R u34 Z1720 34),Z2793,Z3859,(R u34 Z1720 34)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z2027,Z3113,(R Z3987 u96 96)⟩,⟨(R u82 Z1120 82),Z2253,Z3469,(R Z4063 u93 93)⟩,⟨Z1403,Z2647,Z3718,Z4143⟩,⟨Z1766,Z2859,Z3884,Z1766⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1779,Z2881,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z2041,(R (R Z3122 u123 123) u128 128),Z3995⟩,⟨Z1136,Z2258,Z3491,(R Z4068 u96 96)⟩,⟨Z1436,Z2656,Z3758,Z4148⟩⟩,⟨⟨Z249,(R u98 Z1826 98),Z2938,(R Z3918 u78 78)⟩,⟨Z934,Z2063,(R u110 Z3222 110),(R (R Z4017 u87 87) u91 91)⟩,⟨Z1200,(R u110 (R u109 Z2363 109) 110),Z3546,Z4089⟩,⟨Z1504,Z2697,Z3794,Z4164⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R u110 (R u98 Z1942 98) 110),Z2995,Z3937⟩,⟨(R u82 Z1007 82),Z2174,(R u63 Z3267 63),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 Z1293 18),Z2499,Z3615,Z4106⟩,⟨(R Z1629 u31 31),Z2762,Z3831,(R Z1629 u31 31)⟩⟩,⟨⟨Z789,(R (R (R (R Z2010 u71 71) u101 101) u111 111) u119 119),(R u63 Z3036 63),(R Z3956 u78 78)⟩,⟨(R u18 Z1089 18),Z2226,Z3331,(R Z4051 u93 93)⟩,⟨Z1356,Z2594,Z3670,Z4123⟩,⟨(R u98 Z1732 98),Z2805,Z3866,(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1789,(R (R Z2906 u119 119) u128 128),(R Z3903 u96 96)⟩,⟨(R u82 Z901 82),Z2045,(R u63 Z3128 63),Z4004⟩,⟨(R Z1153 u31 31),Z2265,Z3498,(R Z4073 u96 96)⟩,⟨Z1452,Z2670,Z3762,Z4152⟩⟩,⟨⟨Z304,(R u98 Z1837 98),(R (R (R Z2961 u105 105) u123 123) u125 125),(R Z3924 u93 93)⟩,⟨Z941,Z2080,(R u63 Z3233 63),(R Z4021 u87 87)⟩,⟨Z1227,(R u63 Z2388 63),Z3575,Z4093⟩,⟨Z1512,Z2710,Z3803,Z1512⟩⟩,⟨⟨(R u1 Z421 1),Z1958,Z3004,(R Z3942 u78 78)⟩,⟨Z1025,Z2185,(R u63 Z3271 63),(R Z4038 u91 91)⟩,⟨(R u18 Z1306 18),Z2525,Z3619,Z4110⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2778,Z3840,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z793,Z2016,Z3086,(R Z3960 u78 78)⟩,⟨(R u82 Z1107 82),Z2231,Z3339,(R Z4056 u93 93)⟩,⟨(R Z1367 u31 31),Z2619,Z3686,Z4136⟩,⟨(R u98 Z1739 98),(R u63 Z2815 63),Z3875,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1794,(R Z2911 u128 128),Z3909⟩,⟨(R u82 Z909 82),Z2052,Z3177,Z4008⟩,⟨Z1184,Z2269,Z3524,(R Z4077 u96 96)⟩,⟨(R Z1469 u31 31),Z2679,Z3769,Z4156⟩⟩,⟨⟨Z319,(R u98 Z1841 98),Z2969,Z3928⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),(R u63 Z3238 63),(R Z4026 u87 87)⟩,⟨Z1239,Z2453,Z3589,Z4097⟩,⟨Z1516,(R (R (R Z2747 u101 101) u119 119) u125 125),Z3813,Z1516⟩⟩,⟨⟨Z522,Z1976,(R u63 Z3019 63),(R (R Z3946 u78 78) u96 96)⟩,⟨Z1038,Z2196,Z3317,(R Z4043 u91 91)⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3635,Z4115⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2783,Z3849,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z797,Z2021,Z3094,(R Z3984 u91 91)⟩,⟨(R u82 Z1114 82),Z2242,Z3422,(R Z4060 u93 93)⟩,⟨Z1399,(R (R Z2642 u119 119) u123 123),Z3704,Z4140⟩,⟨Z1751,(R u63 Z2823 63),Z3881,Z1751⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z1802 34),Z2932,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),Z2056,Z3199,Z4013⟩,⟨Z1190,(R u110 (R u109 Z2356 109) 110),Z3539,Z4081⟩,⟨Z1500,Z2690,Z3787,Z4160⟩⟩,⟨⟨Z373,Z1905,Z2990,Z3933⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),(R u63 Z3244 63),(R Z4030 u87 87)⟩,⟨Z1251,Z2460,Z3596,Z4101⟩,⟨Z1618,Z2753,Z3826,Z1618⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R (R (R Z2005 u101 101) u111 111) u119 119),(R u63 Z3029 63),(R Z3952 u78 78)⟩,⟨Z1076,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3324,(R Z4047 u91 91)⟩,⟨Z1344,(R u98 (R u82 Z2577 82) 98),Z3644,Z4119⟩,⟨(R u34 Z1723 34),Z2794,Z3860,(R u34 Z1723 34)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z2028,(R (R Z3118 u123 123) u128 128),(R Z3988 u96 96)⟩,⟨(R u82 Z1121 82),Z2254,Z3470,(R Z4064 u93 93)⟩,⟨Z1404,Z2652,Z3719,Z4144⟩,⟨Z1768,Z2872,Z3885,Z1768⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1780,Z2883,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2042,(R Z3123 u128 128),Z3996⟩,⟨Z1141,Z2259,Z3493,(R Z4070 u96 96)⟩,⟨Z1440,Z2657,Z3759,Z4149⟩⟩,⟨⟨Z261,(R u98 Z1827 98),Z2947,Z3921⟩,⟨Z935,Z2067,(R u110 Z3223 110),(R (R Z4018 u87 87) u93 93)⟩,⟨Z1202,(R u110 Z2367 110),Z3559,Z4090⟩,⟨Z1507,Z2699,Z3795,Z4165⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R u98 Z1943 98),Z2997,Z3938⟩,⟨(R u82 Z1009 82),Z2177,(R u63 Z3268 63),(R (R Z4035 u91 91) u96 96)⟩,⟨(R u18 Z1297 18),Z2511,Z3616,Z4107⟩,⟨(R Z1630 u31 31),Z2767,Z3833,(R Z1630 u31 31)⟩⟩,⟨⟨Z790,Z2011,(R u63 Z3037 63),(R Z3957 u78 78)⟩,⟨(R u18 Z1094 18),Z2228,Z3333,(R Z4052 u93 93)⟩,⟨(R Z1363 u31 31),Z2598,Z3680,Z4133⟩,⟨(R u98 Z1735 98),(R u63 Z2808 63),Z3868,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1790,(R (R Z2907 u119 119) u128 128),Z3905⟩,⟨(R u82 Z902 82),Z2046,(R u63 Z3135 63),Z4005⟩,⟨(R Z1154 u31 31),Z2266,Z3501,(R Z4074 u96 96)⟩,⟨Z1454,Z2671,Z3763,Z4153⟩⟩,⟨⟨Z307,(R u98 Z1838 98),(R (R (R Z2964 u105 105) u123 123) u125 125),(R Z3925 u96 96)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2086 u45 45),(R u63 Z3234 63),(R Z4022 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),(R u63 Z2390 63),Z3577,Z4094⟩,⟨Z1513,Z2721,Z3805,Z1513⟩⟩,⟨⟨(R u1 Z426 1),Z1959,Z3015,(R (R Z3943 u78 78) u87 87)⟩,⟨Z1027,Z2191,(R u63 Z3272 63),(R Z4039 u91 91)⟩,⟨(R u82 Z1316 82),Z2537,Z3620,Z4111⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2779,Z3841,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z794,Z2017,Z3091,(R Z3981 u87 87)⟩,⟨(R u82 Z1108 82),Z2233,Z3341,(R Z4057 u93 93)⟩,⟨Z1394,Z2620,Z3688,Z4137⟩,⟨(R u98 Z1740 98),(R u63 Z2817 63),Z3876,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1795,Z2912,Z3911⟩,⟨(R u82 Z910 82),Z2053,Z3184,Z4009⟩,⟨Z1186,Z2270,Z3531,(R Z4078 u96 96)⟩,⟨(R (R Z1470 u13 13) u31 31),Z2680,Z3773,Z4157⟩⟩,⟨⟨(R Z322 u15 15),Z1850,Z2977,Z3929⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),(R u63 Z3239 63),(R Z4027 u87 87)⟩,⟨Z1245,(R Z2456 u46 46),Z3591,Z4098⟩,⟨Z1525,(R (R Z2748 u119 119) u125 125),Z3816,Z1525⟩⟩,⟨⟨Z528,Z1979,(R u63 Z3023 63),(R Z3948 u78 78)⟩,⟨Z1039,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3318,(R Z4044 u91 91)⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3637,Z4116⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2787,Z3854,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z798 u15 15),Z2025,Z3096,(R Z3985 u93 93)⟩,⟨(R u82 Z1115 82),Z2250,Z3428,(R Z4061 u93 93)⟩,⟨Z1400,(R (R Z2645 u119 119) u123 123),Z3706,Z4141⟩,⟨Z1752,(R u63 Z2824 63),Z3882,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1810 34),Z2933,Z3915⟩,⟨Z917,Z2057,(R Z3200 u46 46),Z4014⟩,⟨Z1191,(R u110 (R u109 Z2357 109) 110),Z3540,Z4082⟩,⟨Z1501,Z2691,Z3789,Z4161⟩⟩,⟨⟨Z377,(R u34 Z1906 34),Z2991,Z3934⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z2160 98) 110),(R u63 (R Z3247 u31 31) 63),(R Z4031 u87 87)⟩,⟨Z1260,(R u110 Z2472 110),Z3602,Z4102⟩,⟨Z1620,Z2755,Z3827,Z1620⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R (R (R Z2006 u71 71) u101 101) u111 111),(R u63 Z3030 63),(R Z3953 u78 78)⟩,⟨(R u18 Z1081 18),(R (R (R (R Z2222 u75 75) u105 105) u111 111) u123 123),Z3325,(R Z4048 u91 91)⟩,⟨Z1345,(R u98 (R u82 Z2583 82) 98),Z3651,Z4120⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2795,Z3861,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z2031,(R (R Z3119 u123 123) u128 128),Z3992⟩,⟨Z1126,Z2255,Z3471,(R Z4065 u96 96)⟩,⟨Z1407,Z2653,Z3721,Z4145⟩,⟨Z1769,Z2875,Z3886,Z1769⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
