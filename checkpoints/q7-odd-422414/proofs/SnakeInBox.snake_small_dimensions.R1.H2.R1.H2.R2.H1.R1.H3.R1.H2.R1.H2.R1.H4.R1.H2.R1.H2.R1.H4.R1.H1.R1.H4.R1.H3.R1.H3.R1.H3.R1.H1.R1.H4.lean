import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2519971 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 15944730714125) (lf 14630469699) (lf 15944730714125) (lf 15944730714125)) (lf 101167352135846) (lf 118761685827734)) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (lf 106113677910161) (lf 139100905971869) (lf 139103053717661)) (node (node (lf 97316510998665) (lf 10201374744) (lf 97316510998665) (lf 97316510998665)) (lf 11342766217) (lf 14564270279) (lf 130307900334251)) (node (node (lf 6715326495144419672198) (lf 1884323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 96768768688270) (lf 53331750412365) (lf 139104664395965))) (node (node (node (lf 4764803079) (lf 3506479) (lf 4764803079) (lf 4764803079)) (node (lf 8117288054694580748428) (lf 16644685902) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297257) (lf 136903762026649)) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (lf 352291) (lf 12953559201) (lf 15101305041)) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (lf 58827831861259) (lf 99740291233316286277107722) (lf 139104127639757)) (node (node (lf 101715094462601) (lf 11677769774) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849709) (lf 114912858284177) (lf 3227907))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 87971601793174) (lf 131956025983066) (lf 87971601793174) (lf 87971601793174)) (lf 103916399648939) (lf 120410684874907)) (node (node (lf 113809185431691) (lf 3539325) (lf 113809185431691) (lf 113809185431691)) (lf 1482915) (lf 1745097) (lf 1908965)) (node (node (lf 10182981046451145187346) (lf 113260301500446) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3288703019) (lf 6241755211) (lf 16175177905)) (node (node (lf 32437539397643) (lf 1884342) (lf 32437539397643) (lf 32437539397643)) (lf 3959857203) (lf 6107603027) (lf 3195149))) (node (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 35736342732825) (lf 2031845) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 68725987057741)) (node (node (lf 7600842263877932630150) (lf 15436218384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 127005338427527) (lf 127007486173319) (lf 132506789404873)) (node (node (lf 87421443301523) (lf 12483584058) (lf 87421443301523) (lf 87421443301523)) (lf 15906250925) (lf 14832738445) (lf 16712114409)) (node (node (lf 120407060603019) (lf 16644522042) (lf 120407060603019) (lf 120407060603019)) (lf 7852236853) (lf 102762974726248130400632852) (lf 3424537)))) (node (node (node (node (lf 9518817198302440800262) (lf 3326245) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 85837127663781805736280084) (lf 15704342595) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 100617260679318) (lf 53332287234073)) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106113677893785) (lf 9298023808194401632412) (lf 9298167940976811278492)) (node (node (lf 114910844690577) (lf 16644243480) (lf 114910844690577) (lf 114910844690577)) (lf 15637815465) (lf 15638077641) (lf 1062978719843958954)) (node (node (lf 31337759301641) (lf 2031651) (lf 31337759301641) (lf 31337759301641)) (lf 35737416622125) (lf 62128917192783) (lf 2072801))) (node (node (node (lf 2617434119) (lf 3391803) (lf 2617434119) (lf 2617434119)) (node (lf 8117414157133615890572) (lf 1753189) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 8265118743802991411352)) (node (node (lf 43431850270727) (lf 3506545) (lf 43431850270727) (lf 43431850270727)) (lf 1466531) (lf 869298094524989600) (lf 15101206689)) (node (node (lf 12013707411) (lf 15436316700) (lf 12013707411) (lf 12013707411)) (lf 102816082665643) (lf 129207314784459) (lf 9298240007368016167084)) (node (node (lf 119309428072601) (lf 131953073193006) (lf 119309428072601) (lf 119309428072601)) (lf 106114751783057) (lf 123709085556881) (lf 3293443))) (node (node (node (lf 40133315338247) (lf 3260741) (lf 40133315338247) (lf 40133315338247)) (node (lf 1318945) (lf 15369764960) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 120960977551514)) (node (node (lf 96217938927759) (lf 86871082516496) (lf 96217938927759) (lf 96217938927759)) (lf 1482925) (lf 1876181) (lf 128108608643239)) (node (node (lf 99516071190675) (lf 10604027934) (lf 99516071190675) (lf 99516071190675)) (lf 4094042157) (lf 7315628109) (lf 958563)) (node (node (lf 32437673615371) (lf 16912924796) (lf 32437673615371) (lf 32437673615371)) (lf 102816485367955) (lf 120410953375891) (lf 3457297))) (node (node (node (lf 1812062219) (lf 3293529) (lf 1812062219) (lf 1812062219)) (node (lf 53330676293661) (lf 16108011632) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 123709890978005)) (node (node (lf 1187857) (lf 138548129792016) (lf 1187857) (lf 1187857)) (lf 8486322021408760414342) (lf 1035945575462789254) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 1335363) (lf 100615985504407) (lf 100615985504407)) (lf 8707709976289488486540) (lf 43435743043599) (lf 16712016057)) (node (node (lf 102815008776331) (lf 14362869824) (lf 102815008776331) (lf 102815008776331)) (lf 12148170901) (lf 14295916693) (lf 3293467)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 103914386186389) (lf 14362984526) (lf 103914386186389) (lf 103914386186389)) (lf 1405154423310975000) (lf 119311441764505)) (node (node (lf 9887797121270329483274) (lf 3359083) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 123708011454621) (lf 11806208974138999439392) (lf 53332555735073)) (node (node (lf 7674638256168252850316) (lf 10940022812) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 68727060930667)) (node (node (lf 84626873552489231146975240) (lf 12215238702) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737416622097) (lf 53331750395921) (lf 2040001))) (node (node (node (lf 11208302727) (lf 3326269) (lf 11208302727) (lf 11208302727)) (node (lf 10551681742394114621454) (lf 16107880560) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 9150449853405433594024) (lf 50033349713947)) (node (node (lf 25840603750411) (lf 3449251) (lf 25840603750411) (lf 25840603750411)) (lf 368681) (lf 811075) (lf 126459139874978)) (node (node (lf 14161207443) (lf 138548935098396) (lf 14161207443) (lf 14161207443)) (lf 102816082649227) (lf 120410416439435) (lf 62129722695729)) (node (node (lf 7969822186296669536392) (lf 12886392896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106114751733905) (lf 132506252353681) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (node (lf 53328528793629) (lf 16644833376) (lf 53328528793629) (lf 53328528793629)) (lf 102816283967642) (lf 53332555817037)) (node (node (lf 113810124955787) (lf 102264245534736) (lf 113810124955787) (lf 113810124955787)) (lf 1368103) (lf 1468213065706651654) (lf 127558852821158)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (lf 7315365933) (lf 14027432139) (lf 811091)) (node (node (lf 85232590957988797898440714) (lf 14362820666) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 837768498751226002) (lf 5973385299) (lf 3178773))) (node (node (node (lf 5033385995) (lf 3490139) (lf 5033385995) (lf 5033385995)) (node (lf 53330676293649) (lf 16644915306) (lf 53330676293649) (lf 53330676293649)) (lf 103916399665309) (lf 139103053766869)) (node (node (lf 44531361882121) (lf 95667712540696) (lf 44531361882121) (lf 44531361882121)) (lf 7046766631) (lf 4899528713) (lf 1925227)) (node (node (lf 118209782161559) (lf 1753251) (lf 118209782161559) (lf 118209782161559)) (lf 1360113478899417102) (lf 1504245711217672206) (lf 2072701)) (node (node (lf 120409073868939) (lf 15369502784) (lf 120409073868939) (lf 120409073868939)) (lf 12685058197) (lf 16443416725) (lf 3522845)))) (node (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 121506572181645) (lf 15369617486) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719529) (lf 136903762043081)) (node (node (lf 112709673787531) (lf 3539307) (lf 112709673787531) (lf 112709673787531)) (lf 8265006124671624773784) (lf 1441187618644951072) (lf 1585320401323032608)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 50033081278475) (lf 68727060930605)) (node (node (lf 101715094462613) (lf 113261375242286) (lf 101715094462613) (lf 101715094462613)) (lf 62126769446953) (lf 132505178595533) (lf 1135043461647171776))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 88521357615255) (lf 14630559834) (lf 88521357615255) (lf 88521357615255)) (lf 1414163272303001642) (lf 1558295504352788506)) (node (node (lf 43433863536647) (lf 3391869) (lf 43433863536647) (lf 43433863536647)) (lf 827445) (lf 696397) (lf 860261)) (node (node (lf 7748434236364146507923) (lf 12215107614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6862972516324592599178) (lf 1053955576194228362) (lf 1657386792527724592)) (node (node (lf 17044376608787) (lf 14631223386) (lf 17044376608787) (lf 17044376608787)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 3178761))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 110511187435657) (lf 110511187435657)) (node (lf 35736342749201) (lf 15705350250) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026781) (lf 68725718605901)) (node (node (lf 113811198697607) (lf 14362476560) (lf 113811198697607) (lf 113811198697607)) (lf 100616656707719) (lf 127008023060679) (lf 1908841)) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (lf 11611234445) (lf 14832771277) (lf 2007157)) (node (node (lf 120407194837147) (lf 15369453626) (lf 120407194837147) (lf 120407194837147)) (lf 4094107701) (lf 7852466261) (lf 3326229))) (node (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 123705863954589) (lf 16913465468) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 139103053766813)) (node (node (lf 88520417992841) (lf 113259898847256) (lf 88520417992841) (lf 88520417992841)) (lf 7046897705) (lf 5973286921) (lf 1630362445917470762)) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (lf 97318524477583) (lf 114363102478478) (lf 1711436585662906428)) (node (node (lf 8043618172539944263818) (lf 16644571200) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 101717107957911) (lf 118211661586583) (lf 3473695))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 51129237069837) (lf 15033172035) (lf 51129237069837) (lf 51129237069837)) (lf 101167352135830) (lf 118211594469526)) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (lf 123705863954577) (lf 139100905906333) (lf 139103053652125)) (node (node (lf 114908697043081) (lf 15369175064) (lf 114908697043081) (lf 114908697043081)) (lf 15637749927) (lf 15638012103) (lf 129207851638955)) (node (node (lf 7895918115861830975622) (lf 15704809578) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 96768768655502) (lf 62127843434573) (lf 1139544861982818492))) (node (node (node (lf 1543626759) (lf 3522863) (lf 1543626759) (lf 1543626759)) (node (lf 8117414157133615939732) (lf 138552290541646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 123709622395033)) (node (node (lf 918828892453707914) (lf 3408241) (lf 918828892453707914) (lf 918828892453707914)) (lf 811043) (lf 12953526449) (lf 15101304993)) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90067113590792198824411146) (lf 120410416455883) (lf 130307900154029)) (node (node (lf 119309428007063) (lf 15369355310) (lf 119309428007063) (lf 119309428007063)) (lf 106114751783081) (lf 132506252353743) (lf 3252619))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 87971601793166) (lf 16644784218) (lf 87971601793166) (lf 87971601793166)) (lf 103916399648923) (lf 120960977617098)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 1417385) (lf 1876169) (lf 1941733)) (node (node (lf 10182981059645284720658) (lf 14362591262) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094009387) (lf 5167996941) (lf 16175145169)) (node (node (lf 50031738724379) (lf 15704965226) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 6107586579) (lf 3244301))) (node (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 53328528777241) (lf 16912449637) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 68725987057693)) (node (node (lf 7600842271574581174410) (lf 128652524994576) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 127005875298439) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 100615582834835) (lf 12885426211) (lf 100615582834835) (lf 100615582834835)) (lf 12684992653) (lf 15906480269) (lf 16712114393)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 7852171285) (lf 14564368595) (lf 3522841)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 16107044931) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1515577) (lf 1549287205720621080)) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (lf 123705863938201) (lf 9298023808193998979228) (lf 9298154428528259072156)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416524425) (lf 14027399305) (lf 129758144315562)) (node (node (lf 48929945346057) (lf 2031779) (lf 48929945346057) (lf 48929945346057)) (lf 62125695688749) (lf 53331750412305) (lf 2072769))) (node (node (node (lf 4764917767) (lf 3506491) (lf 4764917767) (lf 4764917767)) (node (lf 1302559) (lf 1876182) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 9150593986187708924056)) (node (node (lf 25840603766799) (lf 3539313) (lf 25840603766799) (lf 25840603766799)) (lf 1859747) (lf 581699) (lf 1013430876934635680)) (node (node (lf 14161191059) (lf 128653330300956) (lf 14161191059) (lf 14161191059)) (lf 129204361732267) (lf 120410282221707) (lf 9298226494919463764140)) (node (node (lf 6789122479188201341064) (lf 16644423726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849681) (lf 132505178579089) (lf 3326211))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 40133852209159) (lf 40133852209159)) (node (lf 18144022470681) (lf 15436873824) (lf 18144022470681) (lf 18144022470681)) (lf 103366643826858) (lf 120410617757850)) (node (node (lf 113810124972175) (lf 10939924496) (lf 113810124972175) (lf 113810124972175)) (lf 1876141) (lf 125358554317000) (lf 128108608413863)) (node (node (lf 117108257235091) (lf 15369224222) (lf 117108257235091) (lf 117108257235091)) (lf 3288702989) (lf 6241755149) (lf 958547)) (node (node (lf 50029859659787) (lf 105565599039546) (lf 50029859659787) (lf 50029859659787)) (lf 102816619585683) (lf 117661972979858) (lf 3490065))) (node (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 35736342700049) (lf 2031846) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187757) (lf 123709890977997)) (node (node (lf 26939175854093) (lf 85772107743256) (lf 26939175854093) (lf 26939175854093)) (lf 8486322024707295297670) (lf 1646665) (lf 8855486620552901755048)) (node (node (lf 118208171548823) (lf 13825064995) (lf 118208171548823) (lf 118208171548823)) (lf 1433647) (lf 1504246261309063238) (lf 16711884985)) (node (node (lf 120407194820747) (lf 119859653066816) (lf 120407194820747) (lf 120407194820747)) (lf 16443154611) (lf 14832836821) (lf 3375389)))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 121506572230797) (lf 119860592590926) (lf 121506572230797) (lf 121506572230797)) (lf 106115288719541) (lf 123709622509769)) (node (node (lf 9887797121271134789642) (lf 3391851) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 106113677861009) (lf 1441187618913452080) (lf 1585320401323098192)) (node (node (lf 7674638256168252850312) (lf 95667980976156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1400875) (lf 1663051) (lf 62129722712141)) (node (node (lf 84628054144109948558278664) (lf 102266258800686) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 62126769446959) (lf 62128917192777) (lf 1974497))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 1288047087694594070) (lf 2031830) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 9150449853405299277976) (lf 1558296054712647754)) (node (node (lf 43432789794827) (lf 3187075) (lf 43432789794827) (lf 43432789794827)) (lf 434217) (lf 598083) (lf 128658163130530)) (node (node (lf 12013756563) (lf 10603487262) (lf 12013756563) (lf 12013756563)) (lf 129205167055019) (lf 129206509461643) (lf 62129722499121)) (node (node (lf 7969822190145161576584) (lf 1491011) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030800529) (lf 8855446076609906966728) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 3424585) (lf 110510650499207) (lf 110510650499207)) (node (lf 18144022437905) (lf 138553498501216) (lf 18144022437905) (lf 18144022437905)) (lf 1548349) (lf 68725987057755)) (node (node (lf 113811198697611) (lf 105562780467216) (lf 113811198697611) (lf 113811198697611)) (lf 1324080283297005574) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 117108525703317) (lf 16644292638) (lf 117108525703317) (lf 117108525703317)) (lf 7315234829) (lf 14832738507) (lf 811059)) (node (node (lf 87421711769747) (lf 119859250413626) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 7852433491) (lf 3227925))) (node (node (node (lf 5033517067) (lf 3539291) (lf 5033517067) (lf 5033517067)) (node (lf 88521357631641) (lf 138554169589866) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021045) (lf 121510733455517)) (node (node (lf 82209907429036952849072140) (lf 12215058456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3825606697) (lf 5973352521) (lf 59930564976683)) (node (node (lf 100615985488019) (lf 14630469667) (lf 100615985488019) (lf 100615985488019)) (lf 1360113478899384334) (lf 113813078204559) (lf 68726792364093)) (node (node (lf 6862900449933387776138) (lf 15436611648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16443220149) (lf 119311441748167) (lf 3359007)))) (node (node (node (node (lf 1006706695) (lf 3359023) (lf 1006706695) (lf 1006706695)) (node (lf 121508719730837) (lf 15436726350) (lf 121508719730837) (lf 121508719730837)) (lf 106115288719513) (lf 119311441666201)) (node (node (lf 112710479093899) (lf 3244397) (lf 112710479093899) (lf 112710479093899)) (lf 8265006124671624741008) (lf 11806208974138999439392) (lf 1585320401054597152)) (node (node (lf 5570207763) (lf 10469531676) (lf 5570207763) (lf 5570207763)) (lf 32438747488267) (lf 58829174300683) (lf 110016382146554406048989228)) (node (node (lf 119307280507029) (lf 14362722350) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446929) (lf 114912858316945) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3473729) (lf 11208417415) (lf 11208417415)) (node (lf 88521357615247) (lf 15369715802) (lf 88521357615247) (lf 88521357615247)) (lf 1414163272303001626) (lf 121510733439179)) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (lf 10773348927599370633250) (lf 827469) (lf 893029)) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (lf 8633913991695816810658) (lf 1053962173263995018) (lf 1657386792259289136)) (node (node (lf 17044376608779) (lf 15033876576) (lf 17044376608779) (lf 17044376608779)) (lf 8855301943827497287824) (lf 8855446076609906933904) (lf 3211529))) (node (node (node (lf 900803498022609030) (lf 3359055) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 53328528793617) (lf 16107044965) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311931) (lf 68725718605853)) (node (node (lf 113811198828687) (lf 119856431841296) (lf 113811198828687) (lf 113811198828687)) (lf 127005875314855) (lf 118210990497927) (lf 62129453998121)) (node (node (lf 17044108140563) (lf 1490979) (lf 17044108140563) (lf 17044108140563)) (lf 15906218155) (lf 15906513101) (lf 8389566549)) (node (node (lf 102814874558611) (lf 15436562490) (lf 102814874558611) (lf 102814874558611)) (lf 3825639445) (lf 5973385237) (lf 3211543))) (node (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (lf 88521357598865) (lf 106115557138589) (lf 123709890928797)) (node (node (lf 97316511015049) (lf 14362542104) (lf 97316511015049) (lf 97316511015049)) (lf 7046766601) (lf 7047028745) (lf 1630362445917274154)) (node (node (lf 118208171532423) (lf 1335397) (lf 118208171532423) (lf 118208171532423)) (lf 96218744414351) (lf 114363102445710) (lf 1711436585126035516)) (node (node (lf 8043618171440365453450) (lf 138551351017536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 101717107859607) (lf 118761685926086) (lf 3490079))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 33537050976269) (lf 1876035) (lf 33537050976269) (lf 33537050976269)) (lf 828762948696850582) (lf 1777753)) (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (lf 123708011454623) (lf 9298023808194401697964) (lf 9298167940976811344076)) (node (node (lf 114910844559501) (lf 15436283928) (lf 114910844559501) (lf 114910844559501)) (lf 12416589993) (lf 13490512009) (lf 129758144512202)) (node (node (lf 7896026205551422750854) (lf 16107044899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 96218677297294) (lf 53331750412361) (lf 2072825))) (node (node (node (lf 2617368583) (lf 3211577) (lf 2617368583) (lf 2617368583)) (node (lf 8117414157133615939724) (lf 14631485530) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703129) (lf 136904298930329)) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (lf 1368227) (lf 12953526433) (lf 15101272273)) (node (node (lf 10134659219) (lf 10469810204) (lf 10134659219) (lf 10134659219)) (lf 90068884478223274941366282) (lf 129206509478091) (lf 132507057627309)) (node (node (lf 119307817394325) (lf 15436464174) (lf 119307817394325) (lf 119307817394325)) (lf 97318524493969) (lf 123709085573265) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 13745036271623) (lf 13745036271623)) (node (lf 87971601760398) (lf 138553095848026) (lf 87971601760398) (lf 87971601760398)) (lf 103916399583387) (lf 990912328639266970)) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (lf 1482921) (lf 1745101) (lf 2007269)) (node (node (lf 10182981059645553156114) (lf 119857371365406) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3020251149) (lf 7315529805) (lf 132506789224625)) (node (node (lf 32437673615379) (lf 16107618416) (lf 32437673615379) (lf 32437673615379)) (lf 102816619602099) (lf 120410953392339) (lf 3293453))) (node (node (node (lf 1812045835) (lf 3424597) (lf 1812045835) (lf 1812045835)) (node (lf 35736342732817) (lf 16913309820) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311901) (lf 105180088500219139439820828)) (node (node (lf 7600842271574581174406) (lf 131951059927056) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 6715398561535624495238) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 118207768879251) (lf 12886237248) (lf 118207768879251) (lf 118207768879251)) (lf 15906349229) (lf 8707854109071898132620) (lf 136905641238745)) (node (node (lf 102815008776339) (lf 12885450816) (lf 102815008776339) (lf 102815008776339)) (lf 12416622771) (lf 14832804051) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736230924) (lf 2031683) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542169) (lf 123709622509781)) (node (node (lf 24740957921293) (lf 3309929) (lf 24740957921293) (lf 24740957921293)) (lf 106113677893777) (lf 1581121) (lf 9298167940976408625308)) (node (node (lf 7674566190327676371080) (lf 86871887822876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15637881001) (lf 15638143177) (lf 129207784521898)) (node (node (lf 48932092846103) (lf 16912449571) (lf 48932092846103) (lf 48932092846103)) (lf 35737416622121) (lf 62127843434513) (lf 2040049))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 18144022454287) (lf 1884374) (lf 18144022454287) (lf 18144022454287)) (lf 136901614182553) (lf 1794139)) (node (node (lf 43432789811215) (lf 3359091) (lf 43432789811215) (lf 43432789811215)) (lf 368675) (lf 614467) (lf 1859683)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 102815948431499) (lf 129206375243915) (lf 9298240007367613317292)) (node (node (lf 7969714099905612644488) (lf 138550143057966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766673) (lf 123709085524113) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3342661) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 18144022470673) (lf 128657893703776) (lf 18144022470673) (lf 18144022470673)) (lf 103366643826842) (lf 1810525)) (node (node (lf 113811198713999) (lf 95667175669776) (lf 113811198713999) (lf 113811198713999)) (lf 1876149) (lf 1630279) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 15436333086) (lf 99516339626131) (lf 99516339626131)) (lf 7315267629) (lf 7315496973) (lf 958515)) (node (node (lf 50031738740763) (lf 12482797626) (lf 50031738740763) (lf 50031738740763)) (lf 6863008549520194945170) (lf 119860996235410) (lf 3522833))) (node (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 53328528744465) (lf 16913318012) (lf 53328528744465) (lf 53328528744465)) (lf 106115557187741) (lf 139103322218715)) (node (node (lf 18143082815497) (lf 86871619387416) (lf 18143082815497) (lf 18143082815497)) (lf 3825541159) (lf 5973286983) (lf 9150634525732254580904)) (node (node (lf 100615582834823) (lf 13825761358) (lf 100615582834823) (lf 100615582834823)) (lf 26941189349391) (lf 1504246261309063182) (lf 136904835801273)) (node (node (lf 120409073901723) (lf 123158187999296) (lf 120409073901723) (lf 120409073901723)) (lf 12685090997) (lf 16443482325) (lf 3391773)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 121508719763613) (lf 123159127523406) (lf 121508719763613) (lf 121508719763613)) (lf 101717107974297) (lf 136904298930391)) (node (node (lf 86321394720907) (lf 3457387) (lf 86321394720907) (lf 86321394720907)) (lf 123705863905425) (lf 1441187618913452064) (lf 12986944727638820388896)) (node (node (lf 7674638256168252833928) (lf 12215091228) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 50033081294923) (lf 62129722712109)) (node (node (lf 84628054252200188107210760) (lf 105564793733166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 62125695688721) (lf 62128917192721) (lf 1974465))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 1288047087694594062) (lf 16913186940) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1531963) (lf 1558296054712647706)) (node (node (lf 25840603750407) (lf 3219847) (lf 25840603750407) (lf 25840603750407)) (lf 434221) (lf 630851) (lf 1876069)) (node (node (lf 14161240211) (lf 10940039198) (lf 14161240211) (lf 14161240211)) (lf 129204361715851) (lf 129207314768011) (lf 1657386792527921232)) (node (node (lf 7969822190145161560200) (lf 13825917006) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 110511187370119) (lf 110511187370119)) (node (lf 35736342749209) (lf 1884261) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 53332555816989)) (node (node (lf 96217938911367) (lf 9664225296) (lf 96217938911367) (lf 96217938911367)) (lf 100617059377319) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 954862087250813074) (lf 138549069316126) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879686315) (lf 15906480331) (lf 679987)) (node (node (lf 87421711769739) (lf 123157785346106) (lf 87421711769739) (lf 87421711769739)) (lf 3825639475) (lf 5704933397) (lf 3277077))) (node (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 88521357631633) (lf 16644964464) (lf 88521357631633) (lf 88521357631633)) (lf 103916399599773) (lf 139103053766861)) (node (node (lf 82209907429036952849072136) (lf 102264782405656) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7046832169) (lf 7047094345) (lf 58830516477995)) (node (node (lf 118208171532435) (lf 14631067738) (lf 118208171532435) (lf 118208171532435)) (lf 1360112928808026126) (lf 114363102478534) (lf 1711436585663037532)) (node (node (lf 8043492070650799079562) (lf 128655746220096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 9002857885867424759956) (lf 119311441748119) (lf 3408159)))) (node (node (node (node (lf 1543577607) (lf 3408175) (lf 1543577607) (lf 1543577607)) (node (lf 121508719730829) (lf 128656685744206) (lf 121508719730829) (lf 121508719730829)) (lf 136902151184567) (lf 136903762043033)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 8265006124671490523280) (lf 12953559225) (lf 12986944727638820388896)) (node (node (lf 1812127763) (lf 113260167282716) (lf 1812127763) (lf 1812127763)) (lf 58827831894059) (lf 99739700883462732043010058) (lf 110016824868412175078228012)) (node (node (lf 88520954929289) (lf 119858445107246) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 123709085573321) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 87421577519247) (lf 15436824666) (lf 87421577519247) (lf 87421577519247)) (lf 1414163272302936090) (lf 121510733439131)) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (lf 1384611) (lf 11953940565911115726914) (lf 958565)) (node (node (lf 29138736029715) (lf 105563719991326) (lf 29138736029715) (lf 29138736029715)) (lf 8633859947400709554314) (lf 1053962173398212746) (lf 132507057856689)) (node (node (lf 32437673631771) (lf 1491045) (lf 32437673631771) (lf 32437673631771)) (lf 8855301943827363070096) (lf 8855446076609772716176) (lf 3326217))) (node (node (node (lf 900812294115631238) (lf 3408207) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 53330676293663) (lf 16108003440) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860085) (lf 68725987057749)) (node (node (lf 6420178585566483398790) (lf 123154966773776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 100617059360903) (lf 127008023109831) (lf 1621353596925313064)) (node (node (lf 17044108140551) (lf 1491107) (lf 17044108140551) (lf 17044108140551)) (lf 12685025453) (lf 14027432077) (lf 8389566517)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (lf 7852204085) (lf 6241820693) (lf 3277079))) (node (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (lf 106113677910169) (lf 106115557073053) (lf 123709890863261)) (node (node (lf 114908697059465) (lf 119856968712216) (lf 114908697059465) (lf 114908697059465)) (lf 11879653543) (lf 99135754527527676485877768) (lf 1630361895557480490)) (node (node (lf 118209782210711) (lf 1876131) (lf 118209782210711) (lf 118209782210711)) (lf 792729753094504590) (lf 113813011087502) (lf 16980484317)) (node (node (lf 8043618172539877081226) (lf 13825065027) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 100617327796375) (lf 118761685926038) (lf 3522847))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 51129237020685) (lf 1884227) (lf 51129237020685) (lf 51129237020685)) (lf 101167352037526) (lf 53332287332377)) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (lf 88521223381137) (lf 9298023808194401697948) (lf 9298167940976811344028)) (node (node (lf 114910844559497) (lf 131951596797976) (lf 114910844559497) (lf 114910844559497)) (lf 11879653513) (lf 14564335817) (lf 129758144512170)) (node (node (lf 1253401) (lf 16107462768) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 62127843434569) (lf 2072817))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 8117414155484147122316) (lf 15034138720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280857) (lf 136903761928345)) (node (node (lf 43431850270731) (lf 3482023) (lf 43431850270731) (lf 43431850270731)) (lf 1400995) (lf 12953460897) (lf 15101272225)) (node (node (lf 10403094675) (lf 15369207836) (lf 10403094675) (lf 10403094675)) (lf 90068884532266470469812234) (lf 113813212455051) (lf 9298240007368016167116)) (node (node (lf 119309428007061) (lf 128654538260526) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849705) (lf 132505178595473) (lf 3285391))) (node (node (node (lf 22541129293831) (lf 3227973) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421510402190) (lf 15033213024) (lf 87421510402190) (lf 87421510402190)) (lf 102816351084699) (lf 120960977617050)) (node (node (lf 113809185431687) (lf 85771570872336) (lf 113809185431687) (lf 113809185431687)) (lf 1876137) (lf 1876173) (lf 128108608643271)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (lf 7315234859) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 50029859659795) (lf 2031798) (lf 50029859659795) (lf 50029859659795)) (lf 100617462112403) (lf 118211795902611) (lf 3326221))) (node (node (node (lf 5033271307) (lf 3211609) (lf 5033271307) (lf 5033271307)) (node (lf 53328528777233) (lf 15705358442) (lf 53328528777233) (lf 53328528777233)) (lf 95509714816837451367415836) (lf 105181121517887267174711324)) (node (node (lf 7600842271574514024582) (lf 16644177936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8486285992611741450374) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 87421443301511) (lf 548899) (lf 87421443301511) (lf 87421443301511)) (lf 15906218125) (lf 1695823) (lf 16712016089)) (node (node (lf 120407194820755) (lf 113262583201856) (lf 120407194820755) (lf 120407194820755)) (lf 12685058227) (lf 16443416787) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 35737953443865) (lf 136903762043093)) (node (node (lf 42333143965709) (lf 3342697) (lf 42333143965709) (lf 42333143965709)) (lf 123705863938193) (lf 35738221944865) (lf 1843297)) (node (node (lf 7674638247921714299016) (lf 10469269532) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15637749897) (lf 15638012041) (lf 1941613)) (node (node (lf 48932092846101) (lf 16912769148) (lf 48932092846101) (lf 48932092846101)) (lf 62125695688745) (lf 62128917192781) (lf 2040033))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 10551681742394114621454) (lf 15705227370) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 7084382990303170461848) (lf 51133398212635)) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (lf 434211) (lf 680003) (lf 13060772240729089523746)) (node (node (lf 12013723795) (lf 16644276252) (lf 12013723795) (lf 12013723795)) (lf 129205167038635) (lf 129207314800843) (lf 1974385)) (node (node (lf 7969822190145161576596) (lf 12483739706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 132503030833297) (lf 132505178546321) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 3162439) (lf 84122371432583) (lf 84122371432583)) (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 103366643761306) (lf 53332555817045)) (node (node (lf 96217938911371) (lf 12214992912) (lf 96217938911371) (lf 96217938911371)) (lf 1026919682631073954) (lf 43435608825863) (lf 127558852821190)) (node (node (lf 117108525670547) (lf 128653464518686) (lf 117108525670547) (lf 117108525670547)) (lf 4094009357) (lf 59929625468941) (lf 7852417075)) (node (node (lf 85232590831888008332066826) (lf 113262180548666) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 819754100241744018) (lf 1744981) (lf 3424531))) (node (node (node (lf 2885902347) (lf 3473755) (lf 2885902347) (lf 2885902347)) (node (lf 53330676293657) (lf 131957099724906) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 123709890977949)) (node (node (lf 26939175837705) (lf 10939990040) (lf 26939175837705) (lf 26939175837705)) (lf 2751782921) (lf 7047028807) (lf 9150666052578913616040)) (node (node (lf 118207768879239) (lf 1753123) (lf 118207768879239) (lf 118207768879239)) (lf 1360113478899417126) (lf 1504246261309030414) (lf 1121530463204868280)) (node (node (lf 120409073868947) (lf 12885729344) (lf 120409073868947) (lf 120409073868947)) (lf 12416622741) (lf 14832803989) (lf 3490077)))) (node (node (node (node (lf 89070240874630) (lf 3309867) (lf 89070240874630) (lf 89070240874630)) (node (lf 103914386137229) (lf 13825253454) (lf 103914386137229) (lf 103914386137229)) (lf 136901614297269) (lf 123709622509721)) (node (node (lf 95117487743115) (lf 3506539) (lf 95117487743115) (lf 95117487743115)) (lf 123708011454617) (lf 1441187618913386528) (lf 1585320401323098144)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (lf 58827026571307) (lf 58829979639883) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 11677491246) (lf 84122774184073) (lf 84122774184073)) (lf 62126769446957) (lf 123709085573325) (lf 1843393))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 1288047087694561294) (lf 123159932829786) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 33539064422427) (lf 1558296054712582170)) (node (node (lf 43432789794823) (lf 3375485) (lf 43432789794823) (lf 43432789794823)) (lf 827437) (lf 696387) (lf 827491)) (node (node (lf 14161436819) (lf 95668115193886) (lf 14161436819) (lf 14161436819)) (lf 129205167022219) (lf 981897982156300426) (lf 1657386792527921200)) (node (node (lf 1269787) (lf 1753270) (lf 1269787) (lf 1269787)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (node (lf 53328528793625) (lf 1884389) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 68725718605909)) (node (node (lf 113810124955783) (lf 113259361976336) (lf 113810124955783) (lf 113810124955783)) (lf 127005338443943) (lf 113812943986823) (lf 127008761233574)) (node (node (lf 954862087519248530) (lf 11677319203) (lf 954862087519248530) (lf 954862087519248530)) (lf 12684992683) (lf 13758980237) (lf 1666395640378834994)) (node (node (lf 102815008792731) (lf 12483076154) (lf 102815008792731) (lf 102815008792731)) (lf 3557187605) (lf 6241853525) (lf 3293461))) (node (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 121510733389981)) (node (node (lf 114908697059469) (lf 105563317338136) (lf 114908697059469) (lf 114908697059469)) (lf 3825541129) (lf 7047159881) (lf 1630362445917470794)) (node (node (lf 118209782145171) (lf 15033172003) (lf 118209782145171) (lf 118209782145171)) (lf 97318524510351) (lf 936862535504150670) (lf 1711436585663037500)) (node (node (lf 8043618172539944263826) (lf 131954281152576) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 101717107957927) (lf 119311441649815) (lf 3440927)))) (node (node (node (node (lf 2617319431) (lf 3457327) (lf 2617319431) (lf 2617319431)) (node (lf 6936696433977169445004) (lf 131955220676686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 123709622493337)) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 319523) (lf 12953559217) (lf 15101305049)) (node (node (lf 3422740499) (lf 14362574876) (lf 3422740499) (lf 3422740499)) (lf 58827026554891) (lf 99740291179273090748661770) (lf 132507057873069)) (node (node (lf 101715631349911) (lf 123156980039726) (lf 101715631349911) (lf 101715631349911)) (lf 97318524526737) (lf 132505178595529) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 720663361889681550) (lf 128657491050586) (lf 720663361889681550) (lf 720663361889681550)) (lf 1414162721943142426) (lf 121510733373595)) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (lf 1417379) (lf 1679561) (lf 1876195)) (node (node (lf 10182836931263069331474) (lf 10603749406) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 8633913990596238000266) (lf 1679437) (lf 16175177937)) (node (node (lf 50029859676187) (lf 1876150) (lf 50029859676187) (lf 50029859676187)) (lf 1466419) (lf 1728595) (lf 3178765))) (node (node (node (lf 900812294652502150) (lf 3457359) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 18143888220177) (lf 2031717) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860061) (lf 53332555767837)) (node (node (lf 7600770206283894702214) (lf 15369109520) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 127005875364007) (lf 118211393151111) (lf 136905372803303)) (node (node (lf 1252013892092182534) (lf 12482723875) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 11879686285) (lf 15906611405) (lf 1135041811574325428)) (node (node (lf 102814874558603) (lf 131953878499386) (lf 102814874558603) (lf 102814874558603)) (lf 4094074901) (lf 7852433429) (lf 3293463))) (node (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (lf 123705863954585) (lf 139101174472861) (lf 139103322218653)) (node (node (lf 97317584773263) (lf 123155503644696) (lf 97317584773263) (lf 97317584773263)) (lf 12416524455) (lf 14027399367) (lf 130307900334283)) (node (node (lf 118209782145159) (lf 1884195) (lf 118209782145159) (lf 118209782145159)) (lf 96768768688294) (lf 1712209) (lf 16980353213)) (node (node (lf 1286173) (lf 1753155) (lf 1286173) (lf 1286173)) (lf 828762948696850582) (lf 972895731106496662) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ee46e8395133d 0x29f61ca839b1329 0x29f4466839311a5 0x29fe2c4856a94fb) (w 0x15e2540c5070995 0xdc2541c57d09fe 0x230c3f94a858156 0x20d2544c835150f)) (q (w 0x2a2424b4a8b9186 0x2a3e0e68232951b 0x15e2548c07f01b9 0x2a560668a938b36) (w 0x20f254bc7b5107d 0x2a663fd84990f66 0x18aa54dc1cd13a9 0x186c2654a9d8a0e))) (q (q (w 0x2a86461881a953f 0x276a551c25d0d35 0x21e2552ca3d039a 0x2aa611b8aa7950e) (w 0x2382555c8c3104d 0x2322556ca690b2a 0x206a557c9510b2a 0x14bc3214a8b9516)) (q (w 0x2ace20584029563 0x15ea55ac3030ddd 0x15445404ab7806a 0x228255dc57b1573) (w 0x16842654abd9186 0x149c2654abf8b36 0x2b0e3da87fc9583 0x1c7442388af1135)))) (q (q (q (w 0x220c3e5471d897a 0xe12562c8a90f97 0x2a844504ac78666 0x2b2e1c984989593) (w 0x2b3652086551259 0x2b3e40f88a70ff1 0x90a568c4591259 0x100a569c245025a)) (q (w 0x5bc3004ad582b2 0x2b660e6823495af 0x2aec2be4adb84ba 0x1b5418684009577) (w 0xc741b84add85b6 0x97412c88dc95bf 0x2b8e17086d495c3 0x2b9651284dd1479))) (q (q (w 0x91a573c2830489 0x116c2494ae982fa 0xe4c1b78a8b15d7 0xc6018805e95db) (w 0x2bbe27f85070c01 0x20d21e6c3e50799 0x2bce21c8af19556 0x2bd612e845b092a)) (q (w 0x201404984bb0575 0x1f543d187a70f86 0xc000813f0fa6 0xa2c4f644bb800a) (w 0x19b44fd4af78512 0x294a57cc9eb13da 0x2be423f8a450cde 0x2be657b821f0442))))) (q (q (q (q (w 0x248448e852f1255 0x1ec440f837295f7 0x2bfe11b87f915fb 0x6c00f80ef01da) (w 0x22bc3e94b01803a 0x24c25c81409607 0xc00087bf0fa2 0xa4423f82248973)) (q (w 0x23fc47b890b0cde 0x2ae257ccaf911fa 0x1e244984ab98bc6 0x2be657c8b059246) (w 0x12f443a88af108d 0x1ddc2a785dd0cca 0x2c0c43a454f8ef2 0x152c3328b038282))) (q (q (w 0xa4447b46658bba 0x1c2a78af8960f 0x6dc09d80490116 0x12ec1f183df0572) (w 0xd140228201008e 0x152c58186668a9f 0xb7c3684b038bba 0x26c44f986df1613)) (q (w 0x2c2e4fc89f7132a 0x3b40018b030d31 0x1ddc022820101e2 0x80425d83e307be) (w 0x1a52581c045008e 0x1f4c0a085db0bba 0x153404987c30f46 0x22dc248854f1606)))) (q (q (q (w 0x1fcc3db883510f2 0x6c00e8003046e 0xf6c07880ed01de 0x73402384bb07be) (w 0x12e43ce88130646 0x1458080450402 0x12ea248c001068a 0x1dd43bd83e1069e)) (q (w 0xf7c1f1877887c3 0xf861f083530976 0xd3e1a783df0975 0xf7e337828b0441) (w 0x153e24b8a89046d 0x1f4425c82b5027d 0xf8457c413f8006 0x6dc09d808b0cca))) (q (q (w 0x12f215ac2010006 0xf5c42484bb056e 0x5043ea84390f4e 0x1c00185dd0a96) (w 0x1a6415a44b9869e 0xd3c07880ef0a9e 0x1fcc3db88b710f2 0x1fd43d788290972)) (q (w 0x3b400d801d046e 0x1f94000800303a2 0x804248813f0f3a 0xad60228049008e) (w 0x12464fd846d13c5 0x124433f847f13d9 0x23fa25cc21f0442 0x2c1425c8af7160e)))))) (q (q (q (q (q (w 0x1edc3f982368973 0x1934332c3e1116e 0x153c25c8af70442 0x3bc0768047069e) (w 0x8040e6801d0036 0x22c022813b036e 0x11b410f4695856a 0x23dc47a87a38522)) (q (w 0x4ec045869511fe 0xad42a781cd036e 0x1140238201069e 0x7400d80ef01da) (w 0x1f5444f88488d2b 0x5060a084bd0f4f 0x1c00186570cb2 0x12e434a89250cca))) (q (q (w 0x6dc09d80490116 0xd3c15a854f039a 0x3b402280470402 0x12e600e801b01de) (w 0x124423f84791395 0x195e55486988923 0x196624882270c9a 0x199645c88bb10f5)) (q (w 0x194c34ac3e10d32 0x193c32881408f87 0x195c3e8c0070006 0x12e43e18659124a) (w 0x22c00d801d0a9e 0x3c4076804901de 0x8041a781b70276 0xad40e68045008e)))) (q (q (q (w 0x12e60b58240856b 0x91232cc47f043d 0x27a406d87d382d6 0x21264ca89e7127a) (w 0x2be649b84b91335 0x5a4580c16b136d 0x10a40da4b038482 0x2c1e1678617160b)) (q (w 0x2c36139828b128d 0x24d44a58b071285 0x2c3e4b88016960f 0x2c4630b816b0359) (w 0x2c12589c93d13d2 0x2c1626582cf0c46 0x26d258ac9351296 0x5a58bc99101b6))) (q (q (w 0x2c664c8895d019e 0x2c5258dc7b7116d 0x2c5649e847b08fa 0x2c7651589711609) (w 0x2c7e4c78a651609 0x2c76120816b1639 0x87c021847b08fa 0x6dc110867b0cfa)) (q (w 0x2c54589813b0116 0x87c021867d0cf6 0x4ec04581b70442 0x5a44dd4b21856a) (w 0x11f416784290356 0x29244f6894708f6 0x2bdc10f8b2112f2 0x6dc09d808b0086))))) (q (q (q (q (w 0x5a44e44b21856a 0x132c31181ad1647 0x19f433d8a6512aa 0x186c0d64b258cfe) (w 0x132c5138b2782d6 0x251c52986830d02 0x19341f08b251492 0x4ec04580430442)) (q (w 0x20dc3d788b9036e 0x2c8407682b5092e 0x1140238201069e 0x2c3615a8b0d01de) (w 0x20dc24b879711ed 0x242c1f088b90f5e 0x9e4110864d0cfe 0x22c58688ff11da))) (q (q (w 0x6dc09d80ed01de 0x8040228047069e 0x11fc4aa4b0d856a 0x2c8c0d54b21927a) (w 0x263c53282cf0852 0x2c8e23f847b08fa 0x2c962658b2713d1 0x27c44fd86830d02)) (q (w 0x20f424b8b211646 0x193434c88810f66 0x2202591c21f0442 0x2cae41e8b299106) (w 0x2cbe24b8b2d8d32 0x252449e8b318fa2 0x10c59182730512 0x9dc32c4b338276)))) (q (q (q (w 0x1ecc41e849711ee 0x242c3e886991102 0x1f0c599890111da 0x124077808b161a) (w 0x6dc09d80f101da 0x1f940e78047069e 0xc022813f0f3a 0x196615a82010002)) (q (w 0x24523e8c8a710bd 0x248a42fc24102d2 0x9f413f89191662 0x2434475892510be) (w 0x3b402480ef0cb2 0x11c1a781b701e2 0x4fc3ce87e5039e 0x8040008003008a))) (q (q (w 0x220c430413f856a 0x15bc100c821039f 0x102c41b849a856b 0x188c45c81b50f5e) (w 0x255458a84cb07c2 0xd3c33f867d0cf6 0x884326821f03fe 0x19664a5813b0116)) (q (w 0x1ebc302887b0d39 0xf8421488b9036a 0x11ec23e8b21059e 0x24d40ff813b091a) (w 0x1ed446047e59296 0xd3c24b883f07c2 0x24f40ff80ef10bf 0x11c07680f10fca))))))) (q (q (q (q (q (q (w 0x25123f2c043008a 0x1f944aa86791666 0x3bc0218659128e 0xd3c07880ed0092) (w 0x87c022804703fe 0x4ec04582210c9a 0x1f9658d87f28cb3 0x74430c22f07c2)) (q (w 0x3b402380450036 0x27645824901827e 0x240458f4b0d92c2 0x4ec021847b08fa) (w 0x21844fd4b1583fe 0x11c022801b003a 0x8ba58fc13f01da 0x2c5458f4b21951a))) (q (q (w 0x87c33f867d0cf6 0x4ec04582210c9a 0x11c0ff834f1642 0x3bc076813f008a) (w 0x1a6258ac01d0036 0x2cc61188b1f954e 0x7fc23f890114a5 0x3b4078813f1662)) (q (w 0x2cc44f6801d0036 0x193432c8b21162a 0x6c00e821f0442 0x3c407680ef0116) (w 0x7fc1a7813f0276 0x20da32cc045008e 0x50258ac8b91176 0x1c00185dd0a96)))) (q (q (q (w 0xf5c1a284ba8a97 0x1a621a2c43b087a 0x2cba2eec7b31102 0x20f424b4b35869e) (w 0x2cba59bc8810f66 0x25244a3893d0a96 0x2cc259cc1ff069e 0x2c8457b89ef0a96)) (q (w 0x196414582891672 0x124077801b003a 0xd3c09f80f101da 0x1966022804703fe) (w 0x10c23d847d160d 0x10ac4a94b078276 0x132c3118b39836a 0x2c1c114867d0cf6))) (q (q (w 0x252c09d808b0086 0x7740f08016960f 0x150c2ea81409677 0x1c00186370c6a) (w 0x77c00b41418a96 0x230c4354b3d83b6 0x5045a0c879167f 0x152c4a38b438d32)) (q (w 0xd125a2c9451292 0x125c41a87b7104e 0x2c1c49e4b47869e 0x24ec5a28b470516) (w 0x6449a8b3b167a 0x11c024804501de 0x7fc09f80f101da 0xd3c1a24b078cb2))))) (q (q (q (q (w 0x19fc23f8228868b 0x1ebc4148344968b 0x74117c22f0fea 0x3b402380450036) (w 0x278a5a4c1ff027e 0x7400c8b3d10c2 0x3b402380450036 0x2d265a481ff027e)) (q (w 0x745a48861131d 0x3b402380450036 0x12ea430c1ff027e 0x20aa15bc2b70572) (w 0x8bc4ea42b98f66 0x645a28979167a 0x114045801b003a 0x4fc09d80ed008e))) (q (q (w 0x22ec41444bb83fe 0x272a5a4c7f51053 0x12ec4b28b3d045e 0x2c84598886115ee) (w 0x7400c8659160e 0x3c407680ef0036 0xadc2a5834f027e 0x11402481ff008e)) (q (w 0xae615c8870845f 0x12ee4ea847914a5 0x19664b08b3b13a5 0x77c430c975002d) (w 0x196632c81e303b6 0x88433e867b1639 0x4ec10f847d08f6 0x294a57bc08b04e6)))) (q (q (q (w 0x21e445b869907c2 0x2bdc0a0886b0f6e 0x11fc0ff82b70a96 0x22c139813b043e) (w 0x28ec4ba8b0495ef 0x8841ef867d0cf6 0x25d610f847d08f6 0x22dc3db88270689)) (q (w 0xf845918a52868b 0x10c57b8975068a 0x4fc07880ed01de 0x11c15b854b069e) (w 0x8ac022804903fe 0x9cc09d821f08fe 0x22da4bac08b045e 0xf840a08af7967e))) (q (q (w 0x2c1e09d8b12960b 0x2c1c4f687c31665 0xd3c07880490086 0x22c11782730456) (w 0x4fc0ff8b4712ea 0x3bc022804701da 0x19dc3398b248f87 0x2d1c4f887c313d6)) (q (w 0x4fc07680ef0086 0x88402281ff008e 0x4ec045822f04e6 0x19f458647c392ea) (w 0x17ac43d869d13aa 0x22e40da87af0c0a 0x276416783e10852 0x11ec23e849112c2)))))) (q (q (q (q (q (w 0x7fc09d848d08da 0xadc2a58b0492eb 0x132c5938a34960b 0x7fc09f8b0514ca) (w 0x10c02280470092 0x88433d867d0cfe 0x4ec045822f04e6 0x132c5938a24960f)) (q (w 0x19f433d8b071476 0x22c09d822107be 0xf7e021822f04e6 0x2c1e34c849713d9) (w 0x12ea586c83710f6 0x22e41f08491165e 0x25d41ef8b0d0f5e 0x3c407680ef0086))) (q (q (w 0x11c15b854b069e 0x87c022804903fe 0x22c11782730442 0x5a1efc7c30276) (w 0x22dc1f08491931e 0x2d140a0886b0f6e 0x152c09f813b0116 0x1240ff8047056e)) (q (w 0x7544308273008a 0x641ef81d903a6 0x259400b4141845e 0x1f0e4bc80168977) (w 0x2d1c25d81411686 0x4fc07880ed01de 0x7fc02382b70a96 0x75443080450092)))) (q (q (q (w 0x8bc1ef81d903a6 0x258400b41418032 0x74c0ea814112c3 0x8bc00c83df03ae) (w 0x242c1488b448283 0x2cc448088f711fe 0x22c00d801d1642 0x4ec07880ed01de)) (q (w 0xadc2a5834f027e 0x11402481ff008e 0xd141f0422f8282 0x88433f82919216) (w 0x152c09d808b04f2 0xa421a2c1ff056e 0x23dc13b821f08fe 0x22c1a288ff166a))) (q (q (w 0x7fc15b854b0276 0x74c0ea80168523 0x6411788ed0522 0x3b4023804901de) (w 0x504477813f01e2 0x1e8c47f422f808a 0xa465908b3111ee 0x19bc4858b0511f9)) (q (w 0x9e410f822108f2 0x2cf40ff813b0116 0x242a1a2c01911de 0xf7e0ff84790d2a) (w 0x242c33c8b4311f9 0x23fc1ef82270d2a 0x2cf414888ed068a 0x7400c822f11ea))))) (q (q (q (q (w 0x3b4077808b0036 0xd3c09f813b01e2 0x7fc02382b70a96 0x1140a088ef0092) (w 0x1f5444f88048283 0x1754117c1430576 0x21ac21d863507ae 0xa460028003104e)) (q (w 0xf8c25e87a70285 0x1af400380030bbe 0x250c30b8b388007 0x8c449e82970276) (w 0x1fcc00d801d0086 0x20dc24b88b70f6e 0xc3bc88b90f5e 0x251a14bc0450092))) (q (q (w 0x2132118c2310d32 0xd1640484bd0f5a 0x1fcc43d82970461 0x22dc45c87b70f5e) (w 0xc00d801d0ef2 0x132a118c0450092 0x13742ba42978b3a 0xa5e335829687af)) (q (w 0xf7e4aa8b3114a5 0x11fe33a85230c91 0x6c22eac611153d 0x1a5620d867f82e2) (w 0x1af65908b3113d9 0x1e8e4a38b2f1279 0x36c50947a78d7a 0x22e43bc4965933a)))) (q (q (q (w 0x20dc04787af0006 0x152a42fc49710be 0x207a103c207056e 0x2bf441d42b78f62) (w 0x207e13f8b108a97 0x2852102c205069d 0x267a1a7c7c301a2 0x8c24baca1501b6)) (q (w 0x3c407680ef011e 0x8140248207027e 0x2432118c045008e 0x81c0a082311202) (w 0x8c60228049008e 0x24064fd8b2112a9 0x7de0fc801103ed 0x5a0fcc5970995))) (q (q (w 0x2c3a4bec4cb12fa 0x23c0014a9f82d6 0x23e3128a328007 0x1fca312c4230cfd) (w 0x1ed4455467f957a 0x20fe41f87f38e76 0x8c43cb87891201 0x3b4077801b003a)) (q (w 0x1140238205027e 0x2bf64ae80169203 0x2c1620d81690355 0x28ca586c7b51045) (w 0x4ec40f8b118f1e 0x102240fc9010086 0x2cc4513490185be 0x19d42654b139286)))))))) (q (q (q (q (q (q (q (w 0x7411883de963b 0x4fc07880ed0036 0x1140248047040e 0x22ec45c4231903e) (w 0x1fee3d987fa87bf 0x2c8e4a98b3114a1 0x26e2118c78b0461 0x21e40f387b70522)) (q (w 0x26f434c808d002e 0x644dd891512ba 0x904122807d040a 0x8c413e816b160a) (w 0x4ec07880ed0086 0x1241038141027e 0x23640f8045008e 0x3b400d801d1625))) (q (q (w 0x11c103813f01e2 0x23440f80450092 0x9f458289b68283 0x4ec021808d0282) (w 0x12ec0f589ea811b 0x5062df81350c6a 0xaec41288b51001 0x20f424b89f88523)) (q (w 0x294434c88810f66 0x1896102813b0c4a 0xefc42481a90805 0xdcc21d856f092e) (w 0x206c413885b107a 0x21e444087b70f66 0x189430e8a510d32 0x5ac00f80210086)))) (q (q (q (w 0x6c09f86bd0f46 0x81440f808d003a 0x1140248047040e 0x189607780ed01e2) (w 0x504400c0db048d 0x15bc24b899513ce 0x216c435883d06e6 0x22043db87b31036)) (q (w 0x644dd869910f2 0x1af43d1801f0042 0x81400e801b027e 0x1140248047040e) (w 0x50607780ed01e2 0x17f4412c61d138d 0x1e8c0b586250282 0x7400d813f0d7a))) (q (q (w 0x81c102881f011a 0x3c40228049008e 0x24020a0c0ef01da 0x10ec24b8995077e) (w 0x206c413883d06e6 0x21e444087b70f66 0x18965358a270d32 0x212641a8879160d)) (q (w 0x1894435c4230805 0x209c21d83bf02d2 0x5044db88490f6e 0x207c04686bd0f46) (w 0x3bc00f801b003a 0x81c09f80f101da 0x11402382050092 0xe0018778811b))))) (q (q (q (q (w 0x7a40a0c0d10485 0x1af63c489c88c4b 0x814103800307c1 0x28ac4b882ce8007) (w 0x1e8e42184bc87c3 0x209e532898f059d 0x2022047c617011d 0x21343d6c2bb0f5a)) (q (w 0xe12404c4bd07b6 0x4cc1fb801700fa 0x2126194844f0896 0x9024b8c5310c91) (w 0x2c1e0f2898f82c2 0x2c4c34a861d1645 0x3b400d801d0086 0x81c09f813b01e2))) (q (q (w 0x207c0228049008e 0x1a5413e8b048d2b 0x112a34ac13b0086 0x113a582c44d0106) (w 0x2a8443c446f88de 0x1e445194b1386e6 0x10c0d5816b1647 0x2c96118827d0276)) (q (w 0x26bc4ae8b07002d 0x5ac122824100fa 0x9f4592842b1466 0x23400c86950462) (w 0x125c595869c8463 0x17f234ac9cb13aa 0x34425d495d8b92 0xa941548408964b)))) (q (q (q (w 0x2cce0678246964f 0x2c944f34b3583d2 0x2754596849a964b 0x79400b4b399396) (w 0xb9c2044b3d83d2 0x2d0e06d84dd0796 0x2cf41238a15069e 0x2d0c592434f964e)) (q (w 0x1ecc41e849b13ce 0x91c1a786991102 0x15ba1a7cb27167a 0x20d45a1c7b710b6) (w 0x8400d89ed0936 0x81407880ed01de 0x8c440f8045008e 0x2d16199870a8937))) (q (q (w 0x1a645a1cb4310f1 0x18041a7849b168f 0x2c9c59e82410352 0x2ce40b58019083e) (w 0x8c43d3808d0816 0x11c1038205103e 0x3c409f80450092 0x6c01080ef01da)) (q (w 0x2cf4123434f803a 0xdcc34c899e8937 0x1edc3d9881b1102 0x27e424b8835107a) (w 0x2cf400b8247019e 0x2cf62018b270796 0x1ecc44086991375 0x2cf44d88497107a)))))) (q (q (q (q (q (w 0x6c4302861d0d2a 0x25d424d41b182d6 0xdcc2b7869912f2 0x1ecc40d885b1102) (w 0x125c41a883d0f6e 0x102c1a78b391362 0x23400c816b0362 0x81440f82310f4e)) (q (w 0x1140248047040e 0x3b4078813b027e 0x6c010801f01de 0x289a010c043003a) (w 0x20f43d988810d32 0x8c401089e9092e 0x3c407680ef103e 0x11c1028049040e))) (q (q (w 0x4cc00b4021808a 0x914120840300fa 0x1a72021c28502fa 0x2c6c42d408d8cca) (w 0x23dc3cb88fe8277 0x6c00e8b211662 0x4fc07880ed01de 0x11c1028049040e)) (q (w 0x242200dc0450042 0x23bc021813f883a 0xc3c5890a8087 0x1a6443d87af1172) (w 0x3b400c804311fe 0x11c024820701e2 0x84022801b11da 0x1a643c488fe8007)))) (q (q (q (w 0x20f448587b31102 0xc47b849710be 0x81c07880ed01de 0x8402382050092) (w 0x11401088f3008a 0x6e2a584968007 0x5cc021c1e70481 0x8400188fa808f)) (q (w 0x230c42d4003808a 0x21b2022c8790043 0x1b7c53b40499176 0x1f443fc40ed94da) (w 0xb5c37186d481df 0x17bc10d815681e3 0x20406e41b187e2 0x55a102c57b0aea))) (q (q (w 0x14c432142078422 0x86e16f86d48423 0x21c118c2df0709 0x34c2bd857909d2) (w 0x116c22c8930850b 0x276c22c8928869f 0x244c23289ac8937 0x1a7654c82368d2b)) (q (w 0xa4652f82910821 0x5a208c959002d 0x25b400b47a7964e 0x1ece1f481568f5f) (w 0xe023dbc6770441 0x207e069881b8662 0x1c962cc87250e8d 0x184442fc5c70bf9))))) (q (q (q (q (w 0xb9e15282e69173 0x276c4a681bd1251 0x11a41e2844a92db 0x58c1e5840292eb) (w 0x141c2a885bc92f3 0x229258dc57b0afa 0x1c2c3594b218f62 0x196c51b4b27810a)) (q (w 0x1c2a598c92314a6 0x2cf61ab8b3986ca 0x2d2e361855b0e59 0x2d3626084c50b79) (w 0x15ea448c8c31121 0xc7421e4b4f89c2 0xe4424c4b5188be 0x2d562a5849896a7))) (q (q (w 0x14ea5abcac90e6d 0x230c4564b598aa2 0x230e1398240915b 0xb242184b5b82d6) (w 0x154c29c4b5d8586 0x36c5afc6470c96 0x2d8e1e5844c96c3 0x12525b2c2150915)) (q (w 0x74c1204b67962a 0x1446186851096d3 0x2dae0bd8175002d 0x1132395c6c30e55) (w 0x10ea5b6c3e507da 0x1e6a5b7c49515e2 0x243ff8b719166 0xc5c18f8b738576)))) (q (q (q (w 0x2dd618e8374862f 0x2dde1b88a8b092d 0x1e6e3ce879b0011 0x228a3cec4ff09d1) (w 0xf42bd4b7987be 0x2df60f387c296f7 0x1e762be879d0af1 0x1a3219fc355067d)) (q (w 0x2bc421e468d8bca 0x278418e89aa95e3 0x2e062cf84ca96ff 0x1dea3dac7b51059) (w 0x1afc358482d8e1e 0x2aac45b46b18556 0x2e1606b82449707 0x2e1e04180850e19))) (q (q (w 0x2e26189870f0e0d 0x14bc2be4b8b8eee 0x1fc040870c971b 0x216e55e885a971f) (w 0x1ec441d4abd8e76 0x2e4618983848f63 0x22925c9c03f0705 0x2941b847b18f62)) (q (w 0x19c63388b1c914b 0x2d5c1b84b1d8c86 0x2e560f7864696af 0xe0244ac8a71129) (w 0xe025cbc35706ba 0x22ec4494b9985fa 0x2b2656483709127 0x210c42ac8b310a9))))))) (q (q (q (q (q (q (w 0xa5a28ec4bd0a3a 0x36c20842978cd2 0xe444724b9b81ae 0xdac1c98b9d9352) (w 0x2e7653e8b9c973f 0x139a5d0c7110ef5 0x180c2fe8ba38a02 0x184c2698600974b)) (q (w 0x2ea63888738974f 0x132a5d5c4dd0af9 0x19a43214bad8cd6 0x2ec622f8918975f) (w 0x2ece01d803f0c05 0x15e25dac5eb0995 0x134c2ba4bb781b6 0x279c06b8b249773))) (q (q (w 0x2eee0f38246964b 0x18025dec2c90779 0x184c2654ab99572 0x137c3014bbf8c1a) (w 0x2f0e09a81fa9783 0x10ca5e2c6a70481 0x17942654bc78586 0x19a63348bac9793)) (q (w 0xee61dd82c30771 0x10ba1ddc6a30485 0x2142bc442f8586 0x17942e646a38776) (w 0x2f3619a83849797 0x1ce20fcc59d03f1 0x168c2ba459d9592 0x1fce3f98822979f)))) (q (q (q (w 0x100c411c2ff05cd 0x23bc00b4bd18812 0x245b8884291df 0xaf400b4843897a) (w 0x2dc605e8242857b 0xaea5e9c46b089d 0xa0c1214345868a 0x14042724bd5817a)) (q (w 0x2cde59b869697af 0x1a1e34384c50d11 0x22a2344c5950d35 0x14a432448a99106) (w 0x175456b46758cea 0x2f66297857495af 0x2f6e30185010bf9 0x1a5a5eec3530689))) (q (q (w 0x2f861198bdf954e 0x2f8e32585530c8d 0x1fd25f2c6cd0d61 0x14644214be79176) (w 0x13fc36a4be98a2a 0x18542fe4beb8a12 0x190c042853897db 0x119424a4bef8c8e)) (q (w 0x2fce38886f697e3 0x2fd6019850500bd 0x1e144d8845b1391 0x2f9c4364bf78f22) (w 0x73431b8a8f10db 0x188c30f84ca97cf 0x145c0df86368c3f 0xfac1f9844a8c47))))) (q (q (q (q (w 0x2a9e553869a97f3 0x2b42c58bfb846a 0x2ffe0de823297fb 0x3006529878514a1) (w 0x14da601c27515a5 0x17a602c4cb0b8a 0x301e08a8111005a 0x18da604c4dd0c05)) (q (w 0x2e641c24c0b8ca6 0x1e5c3c4848a9733 0x21403e8578981b 0x18d45a08696981f) (w 0x1eac41988589823 0x912609c0090a3e 0x22a44404c1584f6 0x1a6c022856a9103))) (q (q (w 0x305e229844e9153 0x1cd2553caa70465 0x7544894c198b12 0x306e12b8263126e) (w 0x307616d86e30da1 0x101a60fc25711e1 0x12f2610c2d9083e 0x2c543bd484d909a)) (q (w 0x10ec5c1877a9847 0x5c0f8899308be 0x244c0db83bf0266 0x2fc259dc9591676) (w 0x90a612c885152e 0x2041214c278492 0x17ec01e85fc9853 0x30b62bf85749857)))) (q (q (q (w 0x30be2bc80390ae9 0x10ea618c0c31199 0x112c4c94c3388be 0x30ac27385fa986b) (w 0x30e62c48738986f 0x1004201803b05cd 0x30f65a086989877 0x30d6229845b1869)) (q (w 0x24da61fc44f1325 0x101a620c8cd04b6 0x4c42014c43860a 0x311e16d86d0988b) (w 0x211c25e4c498dce 0x1cd45bc8774908f 0x313627086d69897 0x2ad63678ab50dad))) (q (q (w 0x101a627c6d90e69 0x314e4ca8c51883a 0x59460fcc1f126d 0x31564ac801716d6) (w 0x315e4ca82711199 0x18aa62cc3030dd5 0x316e2fd860302e2 0x5a425c84b0979)) (q (w 0x2dac12281d30186 0x24dc48988cd03aa 0x974134827115f2 0x8da4acc9590492) (w 0x1ff642081590ffa 0x2dae2b680450d31 0x21c262ecb430d35 0x7c432548719106)))))) (q (q (q (q (q (w 0x3096612869698bf 0x17ea630c2d10801 0x2e0c3bc4c6389ba 0x319e056823498cb) (w 0xc2634c4cd0add 0x4a43d940318602 0xf4615483d08253 0xbaa172c2a505c9)) (q (w 0x1b143af42eb854a 0x1ace15586b28ebf 0xce21e7c2a9079d 0xa9c19d4339854e) (w 0xcf6153833c8677 0x1baa174c2a505d1 0x1b0437746eb8d82 0x1cb6361872c8ddf))) (q (q (w 0x1ca2393c6c30e4d 0x1b0437647298d86 0xf3615483cc8ddb 0x2e6a3d9c48d1739) (w 0xa9c19f4b9b81a2 0xc961508324867f 0x1482268c4ab09a1 0x12b428f4521895a)) (q (w 0xc9e15083268a3f 0x1c6a36ec6b90db9 0xa84191471b8d76 0xb4e14f82d28647) (w 0x22e2151c2a30d5d 0x33c5e646af82ca 0x2e760b68c209173 0x1a8a148c9890521)))) (q (q (q (w 0x12b460946a381a2 0x2c9e1558b269827 0x2fa218bc2a1062d 0xafc4244be9895a) (w 0x1ea63d480089093 0x223d5c7ab0011 0x1e84004479f8f3e 0x263d280088f43)) (q (w 0xaea091c7cf0245 0x200c15d47a58ffe 0x1ffe40282ba8f9f 0x12f215dc8070575) (w 0x214c27e44bd908a 0x178643285e089fb 0x1f823f6c8bb0fd9 0x22c409147e19162))) (q (q (w 0x13f645884fc8247 0x1f222f0c8b10bc1 0x220c3f747c9914e 0x1f3642087cc8fdf) (w 0x1fc23f1c8410fc5 0x22cc42747f19082 0x2016459880a9007 0x1f02403c8b31025)) (q (w 0x22d43cf47c1916a 0x12f645a84bc8f3f 0x1f3a3d0c8af0f41 0x22bc42347cf915e) (w 0x2644f80089017 0x1f123ffc89f0ffd 0x21dc3eb47c590ee 0x1f7e43b87de8faf))))) (q (q (q (q (w 0x21a23f4c8770fd1 0x21dc3d4481390ee 0x210643b884a8f53 0x1f1a3dec8330f79) (w 0x20cc3ec47c79066 0x204641988108fb3 0x20c240cc8331031 0x20cc3d548319066)) (q (w 0xa9615280168f57 0x5a160c2c1002d 0xa9c00b42ab8556 0xaa61548016854f) (w 0x5a15fc2bf002d 0x25ec00b483392d2 0x211e49a8016908b 0x5a425c981002d))) (q (q (w 0x244400b484f930e 0x21964c5801690a7 0x5a434c983002d 0x3c16740179196) (w 0x4e00982ce801f 0xa8a00ac015059d 0x1aca151c6b70962 0x17145d742cf8d7e)) (q (w 0xa1600582848d67 0x2ff235bc083164d 0x70c619487784b6 0xf361fc83cc9107) (w 0x227e009800f0551 0xcf2453c4590929 0x4c45e848af8106 0xd5c19e48b1801a)))) (q (q (q (w 0x4d4459c451089a 0x1ec439c48b58022 0x232e07782349177 0x8d449b49118ae2) (w 0x25a6040853a926b 0x1eb24bdc57b0aea 0x1a5424b498188c6 0x5cc155498394fa)) (q (w 0x1ec424b498782f2 0x196c311498b88b6 0x2ebe5908738964f 0x89409283f102a9) (w 0x1bba5fec2410442 0x114c3bd4c21861a 0x31ae03f833c9867 0x104245dc8bb092d))) (q (q (w 0x31b60098015001e 0x1634465c8cb0ad9 0xefc5594c6f815a 0x5dc0bf84109567) (w 0x116c0f1899298e3 0x31ce5f884951226 0x2fa263ac4e30c05 0x18d431b8be98b86)) (q (w 0x31e6266856a98ef 0x15aa63dcaf70c69 0x1c4428b87750276 0x70c63d87788277) (w 0x1f442b84c7b88be 0x220c3a7863498fb 0x8cc49b4c7f8ef2 0x31e663c85fa9903))))))))) (q (q (q (q (q (q (q (q (w 0x1c34641c35b0e59 0x5643004c858e0a 0x322605e8410990f 0x2b52645c0370549) (w 0x210444e4ad5877e 0x323e1a88c8d8e36 0x1922648c0810821 0x30c1224c938a5e)) (q (w 0x30ac0968410992b 0x2142084c978bfa 0x30ac3218647025a 0x104264cc5c50bfa) (w 0x326e3208c0f185e 0x31ea64ec27f0fa5 0x1c5c1a24c7b8cb6 0x79c20843458e32))) (q (q (w 0x1c4439a4c9f83d6 0x1d2c63288829943 0x190a651c65b0eaa 0x14bc6424ca58a26) (w 0x329e2df85fc990b 0x31fe32d81c318fd 0x26aa41fc83f0931 0x196c31a4ca98f1e)) (q (w 0x4dc4584cab837e 0x89409381549163 0xe43014cad8452 0x31b64d18c6c995f) (w 0x1342658c269166d 0x2dc4214cb3804e 0x32de0b585fc996b 0x1a0634086830995)))) (q (q (q (w 0x1252341ca9710c5 0x1c443ba4cb984de 0x25664ac88f09977 0x18042fd81310b99) (w 0x8d40118c76997b 0x226e44d871a98ef 0x32fe26c86e10d9d 0x6dc660c5bf0c69)) (q (w 0x73463b8a8e9987 0xec0b882e498ef 0x25661378958998b 0x15aa663c4d90d9d) (w 0x1802659c56d1966 0x136436a4cc982e2 0x202c43a86669997 0x17240f084108ccf))) (q (q (w 0x148243ac6430c92 0x1b62b7856b00da 0x31540bd816f183d 0x31560bf8c74983f) (w 0x1a5a666c7ad111d 0x33463bc8ccf8cca 0x7c4669c5350c91 0x335e02b831099ab)) (q (w 0x29466cc5130ad9 0x33760b0841099b7 0x337e36b85030da1 0x338622884770679) (w 0x1802671c4591961 0xf9c1e74ce589c6 0x33a62288ce7889e 0x113a675cb1f0465))))) (q (q (q (q (w 0x172a676c33703be 0x100a677c649026a 0x33ce0968cf18266 0x1b6467ac4cd0d9d) (w 0x22d609b88b499ef 0x265413289831329 0x113a4c1c8cd1226 0x1cd267cc46b065e)) (q (w 0x33f62c18cfb8e2e 0x33fe26084d91979 0x1922680c159194d 0x4409a85398a72) (w 0x18d2681cbef0b96 0x19cc2654d019a02 0x2f466e4d058cee 0x7641218241006a))) (q (q (w 0x9a41388913119a 0x92449b8791132a 0x1c342af8c8299bb 0x20541924c838e0a) (w 0x1e344d54d078f9e 0x342e0bd8ce49a13 0x19242e485350822 0x181448981d90c8e)) (q (w 0x343634c869b0cc6 0x336e3248cdb15d1 0x339417187670da9 0x5f466d8c9f09c6) (w 0x343443c80211322 0x180266dc9ab126e 0x336c4d24d0d82f6 0x26b468489a90b12)))) (q (q (q (w 0x90429a8c1e99b7 0x30c2687c2490c92 0x5ec489824504ce 0x9246878c9f03b2) (w 0x3222618c93719b6 0x341436a829d05c6 0x18643b3861d0b92 0x15bc26686010c06)) (q (w 0x268c1208ae9014a 0x315464f4c8982fa 0x1e446448cdb8c7a 0x21e401089a51322) (w 0x34244d485890d32 0x30c432689ab126e 0x23c2618c99f1336 0x1e444ca826f19ba))) (q (q (w 0x2f413688cc9913 0x2be41218c1f11e2 0x9244cd89370482 0x26ac6448c3095f3) (w 0x1e144d54c31933e 0x337626d86009913 0x30c64ce8c891861 0x29f42b6885b0e71)) (q (w 0x144c13b8275014a 0x7643248241048e 0x34463c889949a1f 0x21ec1ef877b0d2a) (w 0x343c48986630d32 0x1c444cd899102fa 0x26ac3c689a90b12 0x24dc4ce89ad134e)))))) (q (q (q (q (q (w 0x1a64332877a9a1f 0x344e331845f0ccb 0x343e6188d0f133d 0x256464f803718a5) (w 0x26440be8241048a 0x92449b89ab1336 0x244c0ec8af898a7 0x26746298d0e993f)) (q (w 0xf941e84c53933e 0xb8c687c409080e 0x1a6a68bc1791a2b 0x32246294d198c0a) (w 0x16243c689a898a7 0x344c68289129a37 0x146c36e832309d6 0x2fcc37c888f102a))) (q (q (w 0x1d743a487ad0f9e 0x1dd43bd82f50692 0x268c38887350e72 0x21e444889571342) (w 0x21ec1ef887f1642 0x2be217ac64d0d32 0x1e344d482f519b6 0x26ac68d899b1322)) (q (w 0x26944d689a7126e 0x136430c86008647 0x266c4c8817d0693 0xc8c33889a51356) (w 0x267c4d18c3118a6 0x31a2191c99d126e 0x146e1238601014a 0x30c630c860f0995)))) (q (q (q (w 0x1c3439180830671 0x1b9436747238e0a 0x331e3728cc698a7 0x104266dc17f19c9) (w 0x192438685c90106 0x331c26585290c86 0x17242fd4d1d9346 0x14d4265841109b2)) (q (w 0x344a68fc9a30a52 0x1adc4c98d218e1e 0x1724489841103e2 0x347c321864910ea) (w 0x32644c88cdb1a3a 0x16244d5899d1346 0x125a68ec99b133e 0x21d415d8695072e))) (q (q (w 0x57405982e30f52 0x103c4c8840d02b6 0x31cc11982350daa 0x2a5c56185f3036e) (w 0x23c444286430c92 0x30c430e8aa30a52 0x266c68e86050ece 0x26a44ca858904ba)) (q (w 0x26844d1878d0f22 0xc8c4cf8957132e 0x31ce4d589ad133a 0x188631386210995) (w 0x2692313c0b31969 0x15645404c7398e6 0x9746884a818bd6 0x144c31d8c78996b))))) (q (q (q (q (w 0x116c59d8c3e98f3 0x1cb43bd8b3d186a 0x26b4387855f0e02 0x325a59dcc830c9a) (w 0x30d64d1864b0d6e 0x116c21c874d0ef1 0x172420883371326 0x2cec3858313186a)) (q (w 0x1e444ca8c791906 0xf7c4cd899119b6 0x21e443d87b50042 0x26b465a8699110a) (w 0x34244d485890c9a 0xb40734b3b9356 0xe1c088811500fe 0xa644c18695092e))) (q (q (w 0x1c2c12b8791132a 0x157c2b0867711e2 0x2a5c618861d0a52 0x2a0434988851336) (w 0x159c4d18b3b0c0a 0x1624326822b1356 0x26944cf8d091352 0x260e4ce832318e6)) (q (w 0x260a59dccef0c85 0x62c11b49839912 0x116c24a4c3581ea 0x31ce0ee8646987f) (w 0x21d429584110b92 0x1a54331866498f3 0x132c12e8c791226 0x1e4464c8cc7132a)))) (q (q (q (w 0x1c444cd899119b6 0x268c3c689a90b12 0x125a332c9ab135a 0x32944544c9788b6) (w 0x1b3c30284cd0be6 0x2c844cd87350db2 0x1624302869b10fe 0x23c430e899a994b)) (q (w 0x1c4465289ab04ae 0xb3c3328d091352 0x26744d289ad134e 0x19964c18323133e) (w 0x1992652c3bf0809 0xbd44d446659912 0x26ac68d878d196a 0x19943c289ad134e))) (q (q (w 0x267c4ce89ab1306 0x17241e742f58646 0x113c09983ce8647 0x32a417a46658896) (w 0x260e30a899a85eb 0x5f42fe8cc30a35 0x179c365876e996b 0x108c2fe8601080e)) (q (w 0x33b40734cc382e2 0x1a5402f810f1326 0xd841b38a7d08b6 0x1ce43bd82c306ca) (w 0x26a44d6870f0e5a 0x182427e4cef932a 0x1dec39881890ad2 0x2b6c63b8c0b092a))))))) (q (q (q (q (q (q (w 0x73422d8c97151e 0x22145618a9710fa 0x21ec1ef8879167e 0x62632985890d32) (w 0x33b40db8b630821 0x1d2c22986950c6a 0x26444d687750ef6 0x1a5668082328ad3)) (q (w 0x18c42fd84cd14fd 0xf2c09c47318b7e 0x10442e3814f02ee 0x6244c9870b066e) (w 0x173c66188f119de 0x26844d184cb0b66 0x21fc590856712ae 0x18b467f887b07be))) (q (q (w 0x244c0db89a519b6 0x1cc43198513037e 0x264465a89370d2a 0x2cfc01088851586) (w 0x26a42c4869910f2 0xbd44d686530f1a 0x26ac3c8899512b2 0x10220a7c99f1336)) (q (w 0x173e0bb81898796 0x1c2c36683370822 0x32f42b4870f0e0a 0x53c0e684c51326) (w 0x1a5439886330a26 0x264466d8cb5126e 0x8459f83df134a 0x221443c887b1586)))) (q (q (q (w 0x26542c489590d32 0x266c3c687911352 0x26b4329862d1356 0x1d7a0a7c99f05ea) (w 0x32240a743f387e6 0x15a602b81b2829f 0x53a34ac98b0e75 0x2fca0a7c9ab0f1e)) (q (w 0x312c45087491122 0x26a42c487110e6a 0x26ac36c89a50dbe 0xbd432989a70a2e) (w 0x17762bf85dc8e63 0x224c37bc7490ded 0x133409d8a7f10ba 0x162438889a50d9e))) (q (q (w 0x194c398878d1352 0x145c16789ab135a 0x267c17a814f134e 0x4ee65489ab0f0a) (w 0x5120a7c5c117d1 0x8b40ca819307b2 0x5640be8937037e 0x5640be8c808327)) (q (w 0x8b63648406832b 0x1f543d184f10325 0x243cd86030ef2 0x16fc3a585c10b86) (w 0x18cc266802700d2 0xf7c2b5856d1816 0x21ec3f18021167e 0x2684349888510f2))))) (q (q (q (q (w 0x266c3298957132e 0xf1420141939322 0x64e30281928e63 0x12c26786db09f9) (w 0x20543d0880b0f9e 0x10fc38c845d064a 0x1d5431887750ef2 0x26843a585c10b86)) (q (w 0x146428b8957132e 0x133e22d8b368097 0x9dc13a899514fa 0x24dc0be824115f2) (w 0x6dc0e181cd1226 0x14fc4c8804b0c6a 0x187447889a31862 0x1ed443e89ab1336))) (q (q (w 0xf7c43c8b3f110a 0xbd4329869310f6 0x1c12025c13b0c0a 0x1c3c20386030d9a) (w 0x1d2c3188775032a 0x144c4c8899b0b7e 0xb6c1e28c6c832b 0xcbc63884070806)) (q (w 0x1c3c61944fd866e 0x6dc27e870b089e 0x9bc4c981950c6a 0x1dac4d489950096) (w 0x2214561878d0f22 0x21ec1ef8879167e 0x269c28986050d26 0x264468d81930a2e)))) (q (q (q (w 0x14fc30e88f10ca6 0x26ac4d1899b1862 0x8b2025c2f50276 0x1e144d641938eda) (w 0x26944d5899f0096 0x12e4d5813b1306 0x133a09dcb670ef1 0x1564265419584de)) (q (w 0xbd622f8c7e845b 0x170606582750485 0x321464184c51675 0x18cc3a88bf28c63) (w 0x1f8e18486ea8fab 0x95c1318c9f126d 0x14941eb89a492af 0x1b3a4c1c9a31862))) (q (q (w 0x307c122498b89ba 0x2be44668c1b0196 0x92412b826d126e 0x266c4c589a49343) (w 0x90a56dc04b1332 0x23340ec8af98196 0x98c13689371226 0x2ac2466c24904ae)) (q (w 0x2e6c49a4b638bc6 0x13f44c94935814a 0x23c453e870b032a 0x260c292859b0ab6) (w 0x26441678c310c3a 0x268c56d899b134a 0x2654302804b1332 0x1d9c3b589ad1352)))))) (q (q (q (q (q (w 0x267c3c687850f22 0x13f61ad8338832b 0x260e26f8ab70c01 0x1b5a4c9c0c10af9) (w 0x262c3738601198a 0x3042084ab789ba 0x307c61e4adb818e 0x15f428985330c66)) (q (w 0x171c3c68b4d15b6 0x13742df8cbd0c02 0x15fc316899f18c6 0x1e8c42a851e96cf) (w 0x15fc05286568a3f 0x24dc2ba857d12ae 0x5c40be853111e2 0x1724300841102b2))) (q (q (w 0x264463184dd19b6 0x12c4cc899b134a 0x260c648857a8caf 0x313a49bc4dd07ae) (w 0x21fc388898b1642 0x2d9c34c89a7059e 0x32f42e389370afe 0x26744cf8c6309ba)) (q (w 0x12c4cc8959134a 0x1e344d48195133e 0x1e144d68791132a 0x14bc31849579336) (w 0x267c32b89568c63 0x6dc49a4195832a 0x24d644087388caf 0x18024abcd050c91)))) (q (q (q (w 0x318c26e89370262 0x13042698cbc926f 0x2d9e03f857892b3 0x195a5b1c5eb16c5) (w 0x14bc55886490b92 0x192409a8c9a8caf 0x30225cdc52f1562 0x104417285c502ee)) (q (w 0x148c29880370996 0x24dc1eb857b0a1a 0x2fa618184dd1346 0x1eb20a5c14b0271) (w 0x26aa60dc3970732 0x17d43b74195832a 0x30ce01b82e4983f 0x268449b861d11e1))) (q (q (w 0x312e2a98bb49343 0x1044627c5330af1 0x16842bd84d715b6 0x14945494c6d95b6) (w 0x268c6368adb0996 0x31b629285749527 0x2ee25c0c5991701 0x25a42bd4bb98b3e)) (q (w 0x90a4b4c4dd07ae 0x154c5e44c71810a 0x31de440869a9793 0x2fa42bf8c7f8e6a) (w 0x13744c586d70db2 0x320636f898a97d3 0x26644cd89ab134a 0x2b0c32b4c918096))))) (q (q (q (q (w 0x1a6c26f88850afa 0x2e6c297857f10ea 0x267433189130c9a 0x26644cf81950ca6) (w 0x2fa44d246578096 0x195c4d382cf0e22 0x194c4ce804b1332 0x195e4d4899f032a)) (q (w 0x339435887231909 0x78c26f857d006a 0x1c8e297864910ea 0x142401d8c790995) (w 0x326449b86010dae 0xb3c4d284dd1316 0x268c32b86050e46 0x267433189130c9a))) (q (q (w 0x267c0ca89ad0ca6 0x15f232bc04b1332 0x2d342088adb09c2 0x2cec358813503c2) (w 0x2ac429786310c92 0x195c4cd44119736 0x132c2e2899a8c63 0x2e6c55885990b3e)) (q (w 0x194c4ce864d1346 0x12c4cc899f032a 0x195c1678c908caf 0x3132318c9ad0c62) (w 0x138436a465785c6 0x178c2e6487585c6 0x318a4d1cc09126f 0x269e26e86010262)))) (q (q (q (w 0x26a609a812d1811 0x2ad2318cc890c61 0x314a59dc6cf0a1a 0xc845b94b9b89aa) (w 0x2fa617e82e48643 0x1a24629c8810e75 0x26844cd4c798b2a 0x187455b49a19356)) (q (w 0x2ade16789ab1336 0x26644cf89a10c61 0x2d8c39149a18096 0x26844d247238822) (w 0x7645498c409343 0x104439186490b92 0x2adc4cf8ab10a5e 0x23c433189130c9a))) (q (q (w 0x194c4ce8631119a 0x12c4cc899f032a 0x1e5462b4195935a 0x6544d244118b4e) (w 0x12c4cc89a10822 0x12e644899f0c62 0x17ea0cac1730481 0x32a402544118c76)) (q (w 0x18c61df84008097 0x1c8e2ca89350d11 0x2336331826719a1 0x23c628683090ddd) (w 0x1cea489c1c30c69 0x4c415249358db2 0x1e144e349998076 0x198c4cfc9c9133b)))))))) (q (q (q (q (q (q (q (w 0x137c30049a18d32 0x15ec26f89b6934b 0x2a4e4038326935b 0xe1c1c983831321) (w 0x90c0ea8afc956f 0x2f457e4c039806 0x24e44798c0302c2 0x97413788cf122a)) (q (w 0x3106124827104d2 0x315e229844f135d 0x19544e484791229 0x2c641c04c898ca6) (w 0x32461c383931322 0x113c2298c89166d 0x133e32984ce9913 0x24543888ced1385))) (q (q (w 0x1ce42298465135e 0x27241c98497192e 0x271c3c68785138a 0x221454b85790afe) (w 0x2cda64cc87f1642 0x1e145fb89c90ca6 0x32244d789c71937 0x1e344e34c899372)) (q (w 0x3244654c9c5193f 0x21c04285311912 0x344c48a4c8995fa 0x26bc4e185c10e22) (w 0x207c0418335119e 0x2bf41c38c910736 0x32d6198844e8b83 0x325c22989af03d2)))) (q (q (q (w 0x2a5c4c885c1092e 0x221464c89c51392 0x271c34d878d0f0a 0x34464485790afe) (w 0xcdc4e145c195fa 0x26bc38881e9089e 0x271c3c28bf71392 0x2fde24b873908a6)) (q (w 0x1d344e4864d0ef1 0x271c4dc87850c92 0x116421e84390386 0xcc413a89af122a) (w 0x21c4c888cf0486 0xe6c189807f0106 0xf7c5fb8c910726 0x21ec54b87b51642))) (q (q (w 0x162434d888510fe 0x2fde2e089b515fa 0x46c1174c899952 0xd2c0c785db07b6) (w 0x82c104863505e6 0x1fc459f8495092e 0x11644428879152e 0x26d42c48ca88237)) (q (w 0x1a642bf8c0f031f 0x26e432a8c890236 0x7a40f58915135e 0x26f44ad81b703aa) (w 0x32dc4db422f95fa 0x181459f86350b7e 0x151c2ed880887b7 0x82c10482f30696))))) (q (q (q (q (w 0x1fac24a84970697 0x26cc0e183db106a 0xf6e27989bd12b6 0x176e12281671805) (w 0x30c57e8c4116d1 0x24e447985db017a 0x97413788cf122a 0x176e124827104d2)) (q (w 0x270a3f5c1d315f9 0x202638787110e16 0x2da624b8c9718ad 0x1802620c31306e1) (w 0x31045b44c578c2e 0x26c2620ca97161a 0xe541c889c50f2a 0x194c32489b89913))) (q (q (w 0x198c6124c998c9a 0x11943318b36984b 0x331619989c29987 0x147c001875b0bc1) (w 0x1cec38884fb1826 0x150c2cc89c50e46 0x2bbc07980f50996 0x144c03883d70afe)) (q (w 0x1f3459f8b210c66 0x221443c887f10fa 0x26e43298c110d2e 0x30242f185bf0b92) (w 0x256c4d989bf134e 0x27042b38117137a 0xdac00680e901c2 0x26dc0ba8c890022)))) (q (q (q (w 0x74c48a4003814a 0x147e12482670482 0xe4db81750006 0x198c59b83931951) (w 0xa0448a89b108ca 0x328c608454384ea 0x26e44d7866308be 0x74c0f381e5122a)) (q (w 0x17862a18241036e 0x162443ecb430d25 0x180c4e28663099a 0x74c09a8795122a) (w 0x9242ed82411362 0x233c06589b50bc2 0x26dc0ba80a50006 0x1e444e34003933e))) (q (q (w 0x3844d389c08bc3 0x1814008800d06d6 0x1a62609c003136e 0xe4c2c48c41110a) (w 0x1e343c289c51392 0x26d448a8655138e 0x26c460980cb04ea 0x9044dc82490bc2)) (q (w 0x18142fe81350b92 0x26dc0ba80a50006 0x304e3c789c68007 0xe0018cef9376) (w 0x31044428c990d31 0x32664cf8c418bb6 0x322403e8081014a 0x26ec06889b50b16)))))) (q (q (q (q (q (w 0x2bf405e88cf1826 0x17844d84d018006 0x26c2680cd011a13 0x15b428985e11932) (w 0x92434d88790042 0x180430280a50482 0x162c01c89b7006a 0x304c4dd80d7136a)) (q (w 0x340406188cf1912 0x1e9440184d09933 0xd0c1ec82ed09e2 0xdc41b980f50ade) (w 0x1f3401084970932 0x221443c8a97161a 0x26f44ad85db0d36 0x6aa278cc890b16))) (q (q (w 0xb1421484a9040e 0x23c4286862b0dde 0x1e443ca89c10daa 0x326411d84f11362) (w 0x26d446786050bc6 0xb401c86030c02 0xd406b80c3006e 0x304c4dd8d010032)) (q (w 0xe4db80a50006 0x180c32a84cd168d 0x79c09a89151372 0x2c5c2c580a503a6) (w 0x233c4db81750a3e 0x264406a8b190192 0x133462e40198006 0x81e2fe86030c0a)))) (q (q (q (w 0x26bc278c33308a1 0x18d428b81c31386 0x21e40108b3f0ada 0x27125a3c6550d32) (w 0x271c3c68c9b0736 0x18144e184f1135e 0x842b6851b0a2e 0x245413b89b110f2)) (q (w 0x4dc2e489b9168e 0x162c28f82070b7e 0x29458b80c9119e 0x2c640ba80190482) (w 0x26dc001899101aa 0x2d1e3c289c88033 0x6434c8653133d 0x147c10385c91372))) (q (q (w 0x233c58b80a50b16 0x35458c81750192 0x33bc4db80031322 0x213436d873a8007) (w 0x174c075871b0f4a 0x82c104835307c6 0x1fc422f8d13119a 0x1a6c43f8b21110a)) (q (w 0xe6c22c84968033 0x1e1c3c589c51362 0x2a5c44e80191392 0x14543d4879b0f56) (w 0x29c60888850a2e 0x195434d88a90152 0x1a9c26689bb040e 0x26bc2fe86030c0a))))) (q (q (q (q (w 0x79409a89151372 0x26cc08b81d303ce 0x9240db89bd12b6 0x342200cc003048a) (w 0x26e40f689af192e 0x29e0db85bf0c6a 0x1d641d383f5001d 0xe0c2238329088a)) (q (w 0x26bc4668799070a 0x18740d481a51766 0xa741178c9708ca 0x2bc4c885e11362) (w 0x29c2fe82070c0a 0x221443c8a97167e 0x26fc4dd86630d32 0x3a400182450492))) (q (q (w 0x26744e489150032 0xb844e040a79826 0xe041c1808315fa 0x29c1c38c891322) (w 0x32a200cc0190006 0x2cb464b40a78736 0x29c4cf80a98ca6 0x26ec4d889b9135e)) (q (w 0x9e413b81d903ae 0xc12282490032 0x117c404877a8033 0x26c42ed822e814f) (w 0x4b44e3879101d7 0x2c0447941a58016 0x230454b8c9704c2 0x271432d88090ef6)))) (q (q (q (w 0x1e4c4d889c9069e 0x6944dd87970f12 0x7ac4d789151372 0x7a40ea8083010a) (w 0x145c2be89b4834b 0x1af44dd43538a26 0x26da1f1c6550cb6 0x147e57e844582f6)) (q (w 0x32420d2c12d034a 0x2adc01d8afd0106 0x1e5c3c989b1138a 0x34222e9c12d0006) (w 0x2bf22edc6990bb6 0x44c088802f00ee 0x2adc4d846a7825a 0x1e1c3c5803b138a))) (q (q (w 0x194c48a89c91806 0x1dea35ec0030caa 0x29c4e246db88be 0x3ac3c587951392) (w 0x7a40418085135e 0x11146018afd122a 0x4b42ed887b07be 0xc1c386a70afe)) (q (w 0x8e42e989bb0d7a 0x26e40f5851e814f 0x233c09681a5014e 0x10f41898380814f) (w 0x27141c980eb9322 0x6dc3da89c70f1a 0x24544d78459070e 0x91414089b104ea))))))) (q (q (q (q (w 0x6964678003014e 0x272439986630ef5 0x26ec3c68785138a 0x24544d7845915ce) (w 0x91414089b104ea 0x23044678003014e 0x147e4d089c7034a 0x24541248ae71376)) (q (w 0xc053824504ea 0x7b40d28885119e 0x18042f18aba8ba7 0x26dc2edcbc109be) (w 0x32a2353c003137e 0xa044d88003156e 0x270c1a986368d7b 0xe0443c8333167e))) (q (q (w 0xe4c2c489911342 0x26d401f8c9f138a 0x2c00681fb0d4e 0xa044d88249036e) (w 0x9d448a83e3070e 0x26ec2e989b90d7a 0xc053824515ce 0x221428f4353919e)) (q (w 0xd4c11781e5034a 0x26c457389bb0492 0x91413a89150502 0x6964678003014e) (w 0x338c30285fd136d 0x4d44dc89af07c6 0x2b9c4dd81e703ca 0x9d448a82811362)))) (q (q (q (w 0x233c00180a7048a 0x2d044d04353834a 0x26d42df85890c6a 0x1e342ed85fd138a) (w 0x26fc30289c7136e 0x26c41a9822f036e 0x92457389bb0502 0x91413a891507c6)) (q (w 0x147e4678003014e 0x26443888cc51011 0x11942a1877b0ba7 0x1e343c289c51392) (w 0xf7c31b8513138e 0x1a5c43c887b167e 0x18b41f181fb0a3e 0x2c13a8915036e))) (w 0xa044d88353045e 0x9244678ae71376 0x147e00180a7048a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12215115919),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,532369228884268739684693827601),(13,19647258394225192422604814),(16,3383631),(24,109962371203209),(33,986376289995899027),(34,2892111),(35,986388934446801043),(36,3416411),(37,1425454),(54,827043686533867342118183862342),(70,14056855883913974382624),(71,15101272217),(83,819742553758949392),(84,309514329630138468605683433504),(117,777481357289904736346256556058),(118,1135044010932404336),(119,2744607),(120,1085494517078286505),(141,480495319308519437382797690381242216980506),(145,127242468005662085500534803),(148,116560246309013),(157,37783211921949166198521888),(159,869296445190242328),(160,932333094467485835),(165,64383048328715367900954771),(167,247615513981987629636415406086),(196,842273746773524627),(199,113261912268881),(201,75264229494205337832972438),(202,824246703410593939),(210,819742553758113808),(216,121508719665298),(231,3514703),(251,981886983952629915),(252,1026944424327389391),(256,2744623),(258,62871780463815627174445190),(259,532377691032703401500782886926),(264,990912328639307915),(269,1044962120432017583),(278,1026942225304133832),(279,450658234820356363642322034720),(280,1040432130981970062),(322,64685206127272410331078795),(328,9149841794328953159704),(331,8412728729038447321295),(337,23757406307),(338,91819019944070),(339,94018043199622),(340,98416089710726),(341,124804368777350),(346,1364634672860545038),(347,3481903),(348,2842939),(349,14905419600110310195234),(350,92918531571846),(351,95117554827398),(352,99515601338502),(359,1917155),(361,161630893957126),(370,819750800968704134),(371,1035923583082487942),(372,1035927981128999046),(373,1035927981531652230),(378,114860719424487787185266717),(395,2170465435547780508135207559380998),(400,145657469730894100294040714567449183404038),(401,8080642294215360282803),(402,10994736874783114616842),(403,10994736881380184383498),(412,837765199746654346),(413,1053944579064430763),(414,1053937981860438154),(415,1053944579265749130),(418,20771479616325677961960456857401491490),(420,1121523315238314134),(421,212523165492200682788326650029407069528578917757329434),(423,1134992872366907451),(425,819742553758916624),(476,1080969475564880016),(477,1013431422864801934),(486,837771247530205330),(487,100067639189650),(488,102266662445202),(491,1040449725382910154),(493,2029584258075000049144553830116583113419391005),(495,3416445),(496,117659825176744),(497,100061799997469),(505,138554908508349),(520,8154447287659701821638),(535,7084382990303170502808),(546,100066229674119),(567,1139516821147566234),(575,1139531116141191322),(584,1134987379708313724),(589,1035930179346112573),(604,968361891486449817),(605,864771402066083904),(606,14499591248083033849922),(615,309514329630174497402702397472),(616,179225227747334),(632,1058448728716075162),(638,1067455377946534026),(648,65289669010057027776749704),(653,827009236169709322316370542671),(654,2028463814962558657141726528421898),(655,819742553758457872),(656,12175328519691929477130),(668,70730278001249820706291850),(677,1445681871819423758),(679,19647258394216945615552526),(692,65288783422205408773849233),(718,34156139261147557071765518),(736,4198909446190384038663859468771360),(743,968376736504135827),(745,61057653792546199937327150),(746,1026940026482163865),(749,8412683685340961161351),(750,1932159145617358880),(752,1581238),(783,1026944424662892697),(784,1121521666105114777),(785,104576031414278396255133725),(786,932347937941610635),(787,16617053865335653605904364094353457167),(792,101167352037427),(811,1040455772629557383),(812,707150362641645626),(818,846779546498138282),(819,2515266406971510306941989988876316),(820,1026944424931451080),(824,1139536064883155144),(826,1139539913039519898),(831,3023135),(832,1139536064882999453),(833,2744641),(835,1135030266232520860),(836,12987016787981636993041),(838,9298167940976341516444),(842,309519165813032273038830600224),(846,19647110820264355939139598),(849,8302030243050049233035),(855,118211795427475),(856,1884387),(857,1013430327111753930),(859,1062974871619985547),(877,14020088505352482938909),(878,197919140020264),(885,1080992019110232232),(886,1117020816129196200),(887,1117024664621220008),(891,1630367393786978378),(910,2515288693821595292415957181939756),(913,34156139337730741036646417),(914,8892375592454766067885),(915,1135039063399416012),(916,1135039063399415980),(917,1135037413930401964),(918,1135039063399170220),(920,842274297670443158),(943,138554908508340),(973,14351864145614343323654),(974,8486466158039661658246),(975,14499438098204019736582),(976,14647012050793696149510),(977,14315123807345938333762),(978,14315123789751604543522),(979,824241204979908742),(980,14942159955973048975366),(981,15089733908562725388294),(982,15089887040847405711394),(983,927821796849270862),(984,3023169),(985,1080959577744744497),(986,3547451),(987,66196252509633430609363084),(990,3350793),(992,3219725),(993,1008886590141939808),(994,3318029),(995,3350797),(996,3481873),(997,3514641),(998,3547409),(999,14647165183078376472610),(1000,3481935),(1001,968361891486441614),(1002,896373165138206968465905639498),(1003,3318037),(1004,3350805),(1007,3318039),(1008,3449113),(1009,1080992019110232241),(1010,3121439),(1012,3318043),(1013,6715331001493094482054),(1014,3416349),(1015,3514653),(1017,1364652816480206896),(1021,3514655),(1022,1950141653927059470),(1023,14794739135668052885538),(1024,932341340804694166),(1025,3187015),(1026,3186983),(1027,3186987),(1029,14647165200672710262850),(1032,3350823),(1033,3318105),(1036,3350827),(1037,842269899086741643),(1039,932347939015483531),(1041,1035929630799093894),(1042,119311441510553),(1043,1135006073687965820),(1044,3416379),(1046,1711498158918041660),(1048,3350845),(1049,80273610948675),(1055,34155991687204313848217632),(1056,14942313105852063088706),(1057,2028448957264014187361744988487686),(1058,80273610948709),(1059,711649014735487006),(1060,56826413437437686706446470),(1061,126453636219014),(1062,15052993570294320398402),(1063,1080944184179867760),(1065,702641815480746012),(1066,3187019),(1069,3023183),(1071,972895731307430035),(1072,981864992377716826),(1074,136349240868998),(1076,1053922586415644778),(1077,1121496924475826326),(1078,2842911),(1080,3514715),(1082,1044962121035997319),(1083,3579064710499651502097),(1086,29319845722925073020010510),(1088,3023201),(1089,11585118278274758623261),(1096,3383659),(1097,3416427),(1098,3481963),(1101,14610325769466728251436),(1103,8412526043962317013138),(1106,1360165705768886314),(1107,11806208973589243494429),(1108,29319698112943136233275424),(1110,3383667),(1111,1053937981860438171),(1112,1035943925054292115),(1113,8633918497494601515146),(1114,1053958323832209555),(1116,1058442130840871051),(1117,34156139261156903793066016),(1121,716158662750707862),(1125,24181431311140196295327758),(1143,684627416971264024),(1144,1117024664621359281),(1152,1040432131183337622),(1160,23879015370781403396653070),(1161,12765561280206010277917),(1178,1657452763560935472),(1179,119861331779730),(1195,8412701696994047139994),(1196,981903480452669641),(1198,986407080079573139),(1200,837749804301860922),(1202,8043496567099238236206),(1204,70730683825120790760251596),(1206,1035930179481075739),(1208,990912328437547147),(1210,869297544702107818),(1212,842274297670213779),(1213,8634058125577939419334),(1214,7822338331537795268742),(1216,1012672734756945604285477224482),(1217,972895730972352647),(1219,1022417731398590602),(1221,1044962122311327951),(1223,720663361889706131),(1225,932356186828841099),(1228,116009685147786),(1230,2072758),(1231,1491068),(1232,12987327536355388686365),(1233,69823509840560302735933586),(1234,972895730904776839),(1235,1040450275608486035),(1236,1040449725315375251),(1238,936862534161514631),(1341,8264925050529462878257),(1342,864786795631353905),(1343,12322934001327489499206),(1344,125359158403281),(1345,113813011112078),(1346,11142049619144025038865),(1347,3383583),(1348,2629919),(1349,2629935),(1350,1292568831210160160),(1351,10551947470165694996502),(1352,6420237140058287759494),(1353,14352044302795322777610),(1354,932357836364963985),(1355,3547457),(1356,1292568830941724704),(1357,8264979067335235330075),(1358,9150593986187708997784),(1359,5866753749205552021638),(1360,3383599),(1361,12986944725439260139551),(1362,1035947773545144347),(1363,29319698112917294823981078),(1364,1589788262728384526),(1365,3383611),(1366,1080990364070584401),(1367,8855148803293056737310),(1368,1058466873409683663),(1369,100615380738099),(1370,74962256293719262832951494),(1372,68916704768359992030445718),(1373,8412692695292820635790),(1374,1508768004556062768),(1375,1026937277300465809),(1376,8412670174545636294795),(1377,3547423),(1378,3023121),(1379,1058448728514674830),(1380,1661854653933240334),(1381,11806425149669892284448),(1382,8855419025868775497821),(1383,2482463),(1384,8855139778499468304443),(1385,87971601735822),(1386,101167351095319),(1387,8412683683694915035271),(1388,10551947470165694996494),(1389,7637735753124997619758),(1390,1040440377856114857),(1391,11142315338119512449038),(1392,1008885485730537503),(1393,1044962120431952007),(1394,119860660592730),(1395,1013397337400287374),(1396,968374535870169230),(1397,11806479192865622130736),(1398,309519164374091654748703113254),(1399,118211527385238),(1400,1445688469694529562),(1401,1445688469694595114),(1402,309514328670813196232205615135),(1403,3121499),(1404,932333094467485841),(1405,7490080713748104462364),(1406,100065357152390),(1407,14508844000472858901004302),(1409,87971601793177),(1410,103366643826827),(1411,842261101920067731),(1412,1044962122311065775),(1413,1017919076418715694),(1414,3547439),(1415,117657543196806),(1416,1843414),(1417,1589797059895279630),(1418,3121473),(1421,72543814295617704243101838),(1422,9335079442422691348680),(1423,1292586425543950368),(1424,3481969),(1425,1753281),(1426,7084265876919165763648),(1427,104576695564619044209549341),(1428,3514721),(1429,2892097),(1430,1445708812874547232),(1431,29319845686888028388589600),(1432,9298167939323382202461),(1433,788217356300238987),(1434,842269348257251467),(1435,29319845722916825407553568),(1436,1058456975791464618),(1437,74962256293719262833090758),(1438,129206173802669),(1439,3383643),(1440,2892123),(1441,1589814654229069838),(1442,1062978718233223343),(1443,16711598204),(1444,2580767),(1445,1135039063399211180),(1446,1080987070167130256),(1447,1040445877024571527),(1448,94905289007684416478355482),(1449,11806208971939372072977),(1450,19647110820272602746191886),(1451,34156139369233948128657422),(1452,1053962173599539338),(1453,968361341596418201),(1454,1116998273120780461),(1455,8634062630277010899082),(1456,579422134822602597914417160330),(1457,1058466323519676623),(1458,76170480961397262013268129),(1459,936862535503929483),(1460,792336637540022449690590445600),(1461,29319845686895725909377038),(1462,102816753819802),(1463,19647258443769736931311642),(1464,720663361889640587),(1465,2028404384168011861222355525255174),(1466,11142315338119445266446),(1467,19647258394225192691040270),(1468,3121521),(1469,936862532081139847),(1470,67707926288481080732336224),(1471,1116994973847085099),(1472,1085492868750647503),(1473,3121467),(1474,932333094467453063),(1475,129207784136843),(1476,129207783759915),(1477,114856623850986658133934123),(1478,1058466322848465038),(1479,129207784038539),(1480,96218408665131),(1481,896313094615187591),(1482,990912328639144083),(1483,103915594293390),(1484,96218677321870),(1485,1121523315976560841),(1486,100616656593031),(1487,1080943079768596527),(1488,14020088508102268911676),(1489,1035947225132884102),(1490,8486470663288824971398),(1491,1013428127551529110),(1492,13577366650333239574576),(1493,1040449725315760270),(1494,8412728729038447345864),(1495,1914091971287842864),(1496,7084252354570109820987),(1497,118211594215559),(1498,1026942225639637192),(1499,936862535503962271),(1500,1085485721589465289),(1501,986375739636080782),(1502,8855301946026721869968),(1503,1026944424662982860),(1504,968389382498336903),(1505,8043730777923791315082),(1506,1013429223841546390),(1507,9150449853405299318936),(1508,1026942225236975816),(1509,121510666330258),(1510,1058442130840731787),(1511,1085491219147604166),(1512,8486326530506415587462),(1513,869297544030929050),(1514,1013397337668722827),(1515,977398780709625990),(1516,1058466322915647686),(1517,118211594494102),(1518,18112759891526742782501742838389424141),(1519,1292586425544015904),(1520,29319845722898681519357974),(1521,120410617782426),(1522,15235342503),(1523,27808651491856696322809878),(1524,819752450638798982),(1525,127007620407462),(1526,1121520016703504534),(1527,8634067138824709456076),(1528,11806479192865420607517),(1529,13356005721448725102666),(1530,109412682498185),(1531,3691792256927833420391626805092384),(1532,134702725243050),(1533,29319698112917294823981070),(1534,544757696257681158551681302668),(1535,10551803340134145040406),(1536,15033401440),(1538,564565645462391544464620978314),(1539,515043509127709532471063355532),(1540,1040449725517127830),(1541,12765709902292852490266),(1542,1013413832088191132),(1543,114363102093451),(1544,29319845736440270149648410),(1545,1843382),(1546,716156463458951310),(1547,102815746965565),(1548,13577312604388730871887),(1549,123616834470152191827386402),(1550,1085494518957400233),(1551,75264635327071961598066839),(1552,1117024664621220025),(1553,1445724207111176252),(1554,37782510927659966457446429),(1555,87421510336545),(1556,914318695958003851),(1557,118761685926023),(1558,113813011087441),(1559,114363102478471),(1560,1121521666105204940),(1561,819750800968704143),(1562,47525417885100442990887960881211252750),(1563,8486475169637500305608),(1564,13577312604388260962352),(1565,8486331036855090659496),(1566,1562802403186180128),(1567,11806479192865622130720),(1568,33566698673440305005627042509644750862),(1569,824256049930616982),(1570,950360688727310483),(1571,1044962122311065769),(1572,1121523315976364201),(1573,1026942225639629000),(1574,1040455772629418119),(1575,1058460275534053515),(1576,1121502422369616022),(1577,1589832797848731696),(1578,1040449725516931207),(1579,1013428126947156118),(1580,8855486620552901755047),(1581,614085967264501865862003212471),(1582,29319698112943135964528654),(1583,986403780672577675),(1584,101167352135719),(1585,1040450275608510671),(1586,1418702609883824188),(1587,10551893412126692425745),(1588,1504311682318065678),(1589,1053937981860438159),(1590,1058460275534569670),(1591,34155069322960886986653713),(1592,914318695957905547),(1593,990912328638898323),(1594,1040449725516660871),(1595,1661881594719895584),(1596,34155991763778151360233489),(1597,4612208486017445355549),(1598,1914073277308387342),(1599,34156139369260888915312672),(1600,9187564043226314367183),(1601,9298240006267967611082),(1602,76171182131347190535807180),(1603,118761685827607),(1604,100058846846993),(1605,91819019985034),(1606,2271899778577775247328590166507564),(1607,2271899778577775247328590166507581),(1608,450661559513934256463302631473),(1609,1058466873409659034),(1610,720663361621205127),(1611,11806479192865622065184),(1614,1013428124329910414),(1615,1974454),(1616,13577366650333239771216),(1617,4612095891627238187037),(1618,828762947891413043),(1619,118761685434451),(1620,1491056),(1621,12765709898993713274909),(1622,544757697290793403921059741836),(1623,968389378673074311),(1624,29319845722916825407553565),(1625,12323893258702270578760),(1626,846779546028163211),(1627,972895731106177177),(1628,11806353092076122865689),(1629,14020088509751939129436),(1630,981903480452710598),(1631,1085494518957662409),(1632,1558361475721682970),(1633,37782510927659965920575517),(1635,1121523315976626377),(1636,972895730301067417),(1637,1044962121573015718),(1638,13318999609771288756258),(1639,1715924790516842528),(1640,37783211944482009621430304),(1641,1058466873409224843),(1642,1058466873409495179),(1643,70124486732194071539032209),(1644,1504313881341321230),(1645,1040450275608289415),(1646,972895730502123655),(1647,127008761258150),(1648,626468389012561405766419038346),(1649,29319845722916825340444701),(1650,1040450275608019079),(1651,6899902037117254189202),(1652,842273197286178962),(1653,29319845686869884500394006),(1654,1058449279075721355),(1655,1491040),(1656,828762947153215635),(1657,101167351947411),(1658,127558852821063),(1659,127008760471623),(1660,1058452027854921882),(1661,13577366650333038248013),(1662,13577366650333038239821),(1663,1040451375187288265),(1665,70730278001254219290099916),(1666,1026942225773822109),(1667,2150183021712667094620374800023562),(1668,1491008),(1669,1040450275608092807),(1670,972895730300870791),(1671,837770147146154130),(1673,37782916796570231252451357),(1674,8523233532199885226119),(1675,8523233532200489205895),(1676,1585386372356243488),(1680,71633466935078354268979229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519971,get4 s2519971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26842bf89ad031d 0x116424b883d1652 0x147c4dc81ed135e 0x8bc0d28275122a) (w 0x26ec14089b106a6 0x91412488cf15ce 0x3aa053c003014e 0x22141c38c890f6a)) (q (w 0x3ae22c869719c6 0x3ac1ed811b0d31 0x26e44d783e308b2 0x79c0f28915053a) (w 0xc4de895b03a6 0x1a3c05380e9036e 0x162c00c40eb891a 0x26fc4db85db136a))) (q (q (w 0x8bc11c80a70006 0x1114117401981d6 0xc00c824515a6 0x1faa00cccef1a12) (w 0x308c64b40eb83aa 0x26c43cb89ba8237 0x696135826d031f 0x24541328267031d)) (q (w 0x694479816701d6 0x29c00c8249048a 0x32245d440198006 0xcdc19889c31322) (w 0x111412340a7889e 0x11420c7c0030032 0x22443ea41a5866e 0x2da43298835167e)))) (q (q (q (w 0x1e144e289c91922 0x14c44dc89c70f1a 0x90c1248011010e 0x17844d880030032) (w 0x144c60989bb031e 0xd4e0ba89b6845f 0x91c11783db95fa 0xc2bc818f0032)) (q (w 0x270c62783da845f 0xc00c8247045e 0xd4c2e0422f831e 0x641218249048e) (w 0x63c2f089b10006 0x2cba1edcc131376 0x233c48a839b0cc6 0xf8e124827b04e6))) (q (q (w 0xbcc20683450ef5 0x2a5c1ef8495092e 0x26cc34c888510f6 0x23cc12489bd12b6) (w 0x26c460989bb07c6 0xc00c82430bc2 0x194c4b889b8888b 0x304c4dd80190c9a)) (q (w 0x182430384448a3f 0x271412183e311e6 0x304c4dd89c70f1a 0x17844d880190006) (w 0x9d405388ce87c7 0x119422d8915135e 0x21fc59083e308a6 0xd4c57e851f0d32))))) (q (q (q (q (w 0xf6c4e3878d138a 0x641218249048e 0x63c2f089b10006 0x8bc2bf8c131376) (w 0xd4c12340a7933e 0x2ea2117c0030032 0x270c24b83538f62 0x192446785350736)) (q (w 0x194c48a89b904ea 0x2bf41f1864d0cc6 0x90c124822f17ee 0x17844d880030032) (w 0x1e344e28589031e 0x26ec05389b5138e 0xf6e4e38b471826 0x264464480af1881))) (q (q (w 0x233c04383310b16 0x24544d78275089e 0x26744e4846508b6 0x8bc57e83db08a6) (w 0x304c4dd80a7136a 0x90c2f089b1031e 0x15e2001c0030032 0x2a2c1b8401981a6)) (q (w 0x18cc3a58778814f 0x7140e487aa831f 0x12541ee8778845f 0xe343d243db88c2) (w 0x2bc464b43dd8712 0x72c3d443e388b6 0x19ec2654445838e 0x1954671451f8cfa)))) (q (q (q (w 0x115420684948a87 0xe241c682ba8b83 0x1af62928a948d4f 0x1c6e22783e708a1) (w 0x26fc00a801315f9 0xdc1bc8be88fab 0x1f5600787d48fd7 0x113a3f8c0c50705)) (q (w 0x1ac438648098666 0x2336069857c913b 0x25c65cc82e90709 0xe124d0c5eb1759) (w 0x190a19fc383067e 0xe0a4d6c649026a 0xb5c3684ab78756 0x2c065a0863295cf))) (q (q (w 0x155429b4b178d2e 0x15b258cc70d0e0e 0x26fc3ea4045808a 0x24e412b89ba8fab) (w 0x2eb60ed822296d3 0x434088830717e9 0x11f423d87d497d3 0x2eb60a68bac97ef)) (q (w 0x454187850f180d 0x308e16b837e9807 0x310622781330895 0x322621284290fa9) (w 0x1802648c1bf0469 0x243264cc4070ed6 0x1ac46424c9b84ce 0x2d445c18ba0998b)))))) (q (q (q (q (q (w 0x31c2bd4ce388be 0x19c43234d0189be 0x346e16883729a23 0x15f4540807d0c89) (w 0x2e8268ec5310aea 0x15d2046c595011a 0x2664300459f8b3e 0xd41544d1f8bf6)) (q (w 0x1fcc1b94d23825e 0x2ea418e8ac88fe7 0x132c2f586469593 0x2eee0ba8bba9a4b) (w 0x122a578caf1092d 0x34a61ae8d2787ce 0xaa2695c9370c01 0x17941164d2d825e))) (q (q (w 0x15ea116c64b0c92 0x2ae42bd4b5996b2 0x10e0ba80429573 0x2dca697c5c91749) (w 0x6a43154b738686 0x34ce1988ce89a63 0x325a692cbe31a49 0x101a1a9c39b06a6)) (q (w 0xa941c24d3585be 0x21c4b84d37854e 0x34e62bd857909ba 0x1b3c36b830305c9) (w 0x116413284969a77 0x2f042f186009a7b 0x169c46e4d3f89be 0x35061c98391149e)))) (q (q (q (w 0x1cb25bec1eb16f9 0x13f43824d438abe 0x5d412044fd8e1a 0x351e28686d49a8b) (w 0x352647d817511dd 0x8b26a5c4dd0dad 0x35362be857909fe 0x132a6a7c1eb0485)) (q (w 0x137469d4d5189b2 0xbfc1e884029aa7 0x355668782e7058a 0x338a6abcd2b0c05) (w 0x1ac43844ce38cc6 0x356e40387a49ab3 0x1afc360898b14ad 0x357e29982ce9abb))) (q (q (w 0x13745d58ab91811 0x2a2e545836e9573 0x358628685030c01 0xfca6b1c45f1259) (w 0xd9c04443f38f02 0xe45d1478186b6 0x1cb25d1c6030bfa 0xdc6874d6586ca)) (q (w 0xe436b4d679aaa 0x13646924d69806e 0x17f2692c6030bfa 0xe4464b4d6b8c56) (w 0x5e40b98b0e9adb 0x35c601e86d69adf 0x35ce32485e50b95 0x33842264d7598be))))) (q (q (q (q (w 0x35de6b7824699c3 0x22926b9cd730c95 0xb4431848a58626 0x2c343da836f0872) (w 0x10040bc8d2c9af3 0x157c3464d7b880e 0x35f638586490c96 0x351a36fc6df0da1)) (q (w 0xf9c1e84d7f89aa 0x360e0ea82429b03 0x155638385550e19 0x23225abc39316ad) (w 0x235a6c2c0af0176 0x36166c289410156 0x31fa6c3c58d0e75 0x11434d4c7f8b12))) (q (q (w 0x248a6c4c589008b 0x96c4694d8b88ca 0x19226c6c9ed127a 0x902335c5290cd6) (w 0x6f448e4d8f83ae 0x24b26c8c9cf1282 0x364e4ef8951037a 0x1c1a6cac6630d2d)) (q (w 0x16242b64d978e3e 0x366e1c989e69b33 0x15543838d65089d 0x279c05d893c9acb) (w 0xe8c1ce889e9b3b 0xe8e0f68450873b 0x59c6cfc0d50489 0xa9c152837e9b43)))) (q (q (q (w 0x322a6d1c013001e 0x322e1c0837f00fa 0xa9a6d2c3cf0891 0x7a42274da78662) (w 0x36ae6208c8a9b53 0x113a6d1c0151b45 0x36b61948dab9b56 0x211a31ec63d1795)) (q (w 0x544a5800f0026 0x5425d4bcb9296 0x36be4f8800f0026 0x91a6d8c0d50975) (w 0x36c26d9c16103ca 0x7a425d4db1819e 0x4dc3254db583ca 0x36e666f84e49b6f))) (q (q (w 0xdfa6ddc3ed0895 0x32526dec30505fe 0x133436b4dbf84f6 0x15602a81ac9b83) (w 0xcfa6e1c1330811 0x113a6e2c3850656 0x1b526e3c329172e 0xf946dd4dc98db2)) (q (w 0x162c2ca8a1e9b77 0x194c32a89309b97 0x2e8e62a8ba29b9b 0x373e14e86150865) (w 0x180427384c10b99 0xb746874dd1926e 0x3756010856c9ba7 0x15b26ebc5170ad5))))))) (q (q (q (q (q (q (w 0x74c6a24dd98a2e 0x35160f28d449bb7 0x2ece5d9803f1a55 0x37760bd80d5048d) (w 0xa9c2e48b611775 0xccc19881ed1bba 0x133463e886e96c3 0x5f43d34bbb8c66)) (q (w 0x377e16e840898fb 0x262a608c6531821 0x1e9a6f0c9a70eda 0x378e0be80bd0186) (w 0x35c01c8d2b1745 0x37960f481ed0f4e 0x91a6f3c1ed089d 0xe46ab4de981c2))) (q (q (w 0x13142e68d6a9bd7 0x17342fe4d6b897e 0x24843318a449bdb 0x1fc2274dcd9b9a) (w 0x11326f7c1e90486 0x3692691c2431a46 0x348a6f8c449025e 0x1b643684d239bde)) (q (w 0x37ce17f83829bdf 0x1a2a58cc3331631 0x2cc26fac4bf0982 0x1c444a74b319b9a) (w 0x17f461581809bef 0x35a417083829bf3 0xdf6062837c9bf7 0x37f62d485ad0995)))) (q (q (q (w 0x37fe01a803b0705 0x14d4700c1e10c91 0x1c1c04387049c07 0x13e400f804c9c0b) (w 0x16e425f85ba803f 0x16d626285b4809b 0x211a2dcc0830899 0x1a622ddc0c1018e)) (q (w 0x1640d64e078b12 0x382e28b86369c13 0x191a2d7c5af0995 0x342734e0d83c6) (w 0x1bba707c5cd197a 0x38463b6830d0a1a 0x2aac1b880690879 0x2512709c31d1542))) (q (q (w 0x1b9c3684e158ca6 0x38663b484069c2f 0x15e270dc78d1ac9 0x3342bc4e1d8a5e) (w 0xb242444e1f8b4a 0x14243774487890e 0x5cc6e181948913 0x1bac3a283809b87)) (q (w 0x13142db4e218a12 0x5dc4234e238982 0x389e03f837e9c4b 0xf42714c5e70b99) (w 0x38ae2038401025e 0x24f4716c79112a5 0x38c6285805c9c5f 0xe0a69cc0d31a71))))) (q (q (q (q (w 0xc0c1c14e279c4e 0x7943d34e338612 0x38d60be8ae903d2 0x38de25f853b1505) (w 0x113422783311a59 0x19343238b309c73 0x12f400382d29c77 0x1b74444888b100a)) (q (w 0x26da003c6b905e2 0x2f454f48898972 0x2c1c1218241006a 0x1416282805c953f) (w 0x2b844648271128d 0x27142c489b495c3 0x38fe03d80a29c7b 0x39061d683b10fa9))) (q (q (w 0x2cba721c0bb1369 0x2682597c45904d2 0x59c57e49a18c26 0x17b41f94e4582c2) (w 0x18f609a863c87e7 0x2b6a62cc6c118b1 0x5f46b74adb819a 0x322620d8c889adf)) (q (w 0x7a570cae11b19 0x32c2dd401f85de 0x36360b48e448b77 0x2eb2351c6a10d45) (w 0x5444f4bad88e2 0x36fe0b38dbe913f 0x1ada6efc17f1bbd 0x2ba46bb46b78d7e)))) (q (q (q (w 0x345e0068d169aef 0x330a69cc00b1a71 0xd45d14cc384d2 0xd1635d83449747) (w 0x3926e7c1a91b9d 0x2562071c0e30016 0x4469940e58c32 0x328e22f8ca292b3)) (q (w 0x18fe042863f0a75 0x34ce52982511261 0x7ca657c035195d 0x4ea722c00b001a) (w 0x14bc6a64e4788ca 0x10642098da29c93 0x392e24383f49b47 0x100a726c5510a6d))) (q (q (w 0xcac1674e4f87ce 0x394e1ef8ba09ca3 0x74c0ca4e5590f6 0x396613189189caf) (w 0x1bba72dc0831915 0x65272ec6d119be 0x360a72fc17319e2 0x5a41204e61819e)) (q (w 0x399616d8e2a9cc7 0x1c1c38280870671 0x333666686dc8673 0x399e6bd82dd0549) (w 0x39a60b981791a6d 0x39ae46e858d1429 0x211a1ffc3d107fd 0x1cb2736c0d901a6)))))) (q (q (q (q (q (w 0x34da737c7070aaa 0x544324e71802a 0x2984739c00f0026 0x36e66dc86d69ceb) (w 0x1e72678c17319e1 0x200273bc00b0a66 0x36c7338e6919e2 0x399e28b86fc99e3)) (q (w 0x37a73cc12d03e9 0x39ee1c18e27006a 0x17a73ec32b06fd 0x1f406f450f8a1e) (w 0x25d4457844c9cff 0x100a457c4690592 0x19f45df4e8182e2 0x368e35f8da29d07))) (q (q (w 0xaaa562cac501e9 0x1afc0078013002a 0x3a1e1e2889e9d0b 0x1d7a744c0150549) (w 0x1ffc4174e8b8bce 0x113c04281f48fff 0x36dc226482f9882 0xccc6d54e8d83de)) (q (w 0x6e43d54e8f9386 0x395470341b98376 0x1eaa72ac6630377 0x78c3244e9182ba) (w 0x2e845bc8ba89d27 0x113c23a8e8696f3 0xf142244e9588a2 0x3141c24e9788e2)))) (q (q (q (w 0x3a6e289870a9d33 0x3a761d683b11d0d 0x3a7e23681db0891 0x3a1c61d82e30801) (w 0xb6474384029d43 0x22045d44ea38076 0x3a9e16f86b09d4b 0x211a754cc1b1099)) (q (w 0x14045da4eab80fa 0x38925dac5fd0c06 0xd42034e259bbe 0xf143af4ead806e) (w 0x3abe16e83848ebf 0x39ba74bc1df1d2d 0xd47554eb188d6 0x3ace2c68b789d57))) (q (q (w 0x39bc75ac3610e0d 0x3ae61ca88c89d6f 0x100a75dc3c50801 0xb7c2004ebd82ee) (w 0x101c16d8e869d7f 0x5fc2034ec18806 0x3b160be8d349d87 0x3b1e6dd8dbd1d09)) (q (w 0x3b2620b84211d09 0x3522239c4730899 0x5e44774d4982f6 0x3c4344ecb82e6) (w 0x3b3652c80150026 0xa9a767c3291881 0x1eba768c015001e 0x286400a8013001e))))) (q (q (q (q (w 0x3b561e384009da7 0x8d456c81bd1241 0x3b6618e8a669daf 0x3b6e15f82e91c4d) (w 0x231276ec31306fd 0x237276fc26704c6 0x2b62770c25304ae 0x239a771c371159e)) (q (w 0x4c00b4ee58156 0x54007884a9dcf 0x15b2774ca570026 0x1bea100c3710402) (w 0x2ec5544eeb8a26 0x1df43244eed9c0e 0x14d403f807d0e16 0x227619b889c9ddf))) (q (q (w 0x3ada778c393092d 0xc9275bc7070e82 0x3bce21c843b00de 0x1b7277ac5630e59) (w 0x2ec50a4ef785e2 0x3bee05d8afe9df3 0x88c10f809f0d09 0xe44055869c9dfb)) (q (w 0x142c07e805c9dff 0x2e7c53e89f680bb 0x3c0618283b481fb 0x44408683070769) (w 0x112c1fb837e860f 0x4dc09785fc9e07 0x2f1e1648bc69e0b 0x3c1e1b383610221)))) (q (q (q (w 0x8d2784c7851465 0x3042bc4f0b8156 0x3c3e32e88409e1b 0x2602788c52f1449) (w 0x3adc6d5498188c2 0x114c22d89d10666 0x7545874f138ee2 0x32456982431e2b)) (q (w 0x250c46c891f1b42 0x92412e827104d2 0x902569c26f11f6 0x36860eb8d239a46) (w 0xcbc5878b9d1d41 0x25e451587071c0a 0x33ee2c78cfa973b 0x39bc75b83651b55))) (q (q (w 0x15ea750c3330e0e 0x207c56d8b0f1726 0xc4c7754adb86d6 0x3341c085791727) (w 0x250c6d0891e9dd7 0x114c124825d04d2 0x1ec4249c4930932 0x2b6c5084da18e6e)) (q (w 0x2b6e39a8c190afe 0x124e575849313a1 0x2a7e48f81d7153d 0x3c42575c06b064d) (w 0x1a445d04f179816 0x22dc41a845b192e 0x2132348c8a11752 0x3baa78cc6610cba)))))))) (q (q (q (q (q (q (q (w 0x1c32775ca110afe 0x2bac1b94f1b8a6a 0x19847874aeb86de 0x3c763878e049e1f) (w 0x2c0e72b8f151605 0x1d4c3a48b8b0871 0xf7c41a8aab0d5a 0x27445c5ca2f106e)) (q (w 0x36fc58189b69e2b 0x23ec4a188d9123e 0x9bc12e827104d2 0x3c5464b8b038492) (w 0x2c4451389d108b6 0xb4470b83e09e2b 0x1c643838aeb065e 0x28bc51686ad0e1e))) (q (q (w 0x10d415188871032 0x23621f0c78d1462 0x9a447d8943153e 0x924137825d04e2) (w 0xb8c0b68406953f 0x23ec4bc8b0f02db 0x1eb4676840f136e 0x11842328463123e)) (q (w 0x124c205849708a6 0x3c7e54f896f1452 0x2bac20b83c518c1 0x26dc3bb871907c2) (w 0xa8c44388190e92 0x3a844cd8a31086a 0x1ab451787710f1a 0xf843b48eba98c3)))) (q (q (q (w 0xb446d086d1136e 0x1eb457582ed05e2 0x3a8423084631336 0x28cc3c68c611462) (w 0x20d441b8aa107be 0x289c78a84351e3e 0x1ab44b78a291622 0x20645178771145a)) (q (w 0x266a1f0c2a3110e 0x2c465188ea10726 0x28ca5c5c45b1715 0x2c465888c618f1a) (w 0x102c4db82df1c55 0x266c1e98ad3092a 0x289c51883931836 0x25bc514878f0f1a))) (q (q (w 0x2e2c5198da1945a 0xf8458889d108b6 0x1ab451782a3110e 0xb8462642a38ee2) (w 0x37fc7138b0e87c3 0x3332443cd3505be 0x2ea439b859305f2 0x1c444b78a290926)) (q (w 0x381c77586989623 0xdc401282d29717 0xf242264c4d86de 0x1d243bb4ebb83b6) (w 0x125c775c83707be 0xa8c3888ad31e2b 0x3bae3888eea9e43 0x164c39a84f70d35))))) (q (q (q (q (w 0x3c8c6d08f189e47 0x22445908b291716 0x1ddc45b88bd117e 0xe6c46c8eeb0e92) (w 0x289c5698f21070e 0x28a44ff8a330f1e 0x116c1518a310e22 0x1d4c21c4da193a2)) (q (w 0x1e3c51386911556 0xa8c18e839308b6 0x27446d0899b1466 0x2c244db47539462) (w 0x20ec59087370db2 0x36863888a2d0d5a 0x78c3248b93089d 0x1dd43268653144a))) (q (q (w 0x228c44883df0e92 0x3684451cb111142 0x11842328463123e 0x1e3c5138f2108a6) (w 0x1d4c1518a310e22 0x2e4e4bc88fa9623 0x1b742068adb136e 0x3c8c787888d0576)) (q (w 0x22445908b291716 0x1ddc45b88bd117e 0x3bac24a840b0e92 0x1c444b78a2913fe) (w 0xe641cb83870546 0x23643c78a27153e 0x1d4c5198b110736 0x1da420048bd9462)))) (q (q (q (w 0x2c2416f8adb9d0e 0x36ac19489b71892 0x2c441c388bd08a6 0x28b43568a2b1466) (w 0x1c4478a48bd8ea6 0x113c0ef8b0e9623 0x13841b783131882 0x333450886cf05e2)) (q (w 0x1cdc79185890db2 0x2a845908b291752 0x28a441a883b107a 0x1c4451686ad12de) (w 0x1194231891f1146 0x2a7c588845308c2 0xa8c388878f144e 0x22f44cd83930ea6))) (q (q (w 0xa8e6308a331462 0xa8c356cf091469 0x34b478e87368547 0x101c200803d0db2) (w 0x27a23a9c6d70da2 0x1d4a151c2a31646 0x28b458482df0ed2 0x3c4c24b883b1642)) (q (w 0x289c5698785146a 0x2e4437c47538f1e 0x36e4696889101a6 0x1cdc01e84011142) (w 0x1b6470c87690dae 0x1472451cb0905be 0x194c330865d0b12 0x1c444518a2c8a3b)))))) (q (q (q (q (q (w 0x1e1451a8753145e 0xe469647538546 0x38cc7138d350802 0x1b5c72e8309061a) (w 0x28b4451cb0905be 0x1d4e4f4872f0ea6 0x2e845d48f230a39 0x2c8459480730a3b)) (q (w 0x20f45f986f907be 0x325c44888371076 0x28a44ff845b0d22 0x1c443c78a270546) (w 0x1472348c785146a 0x20f41ef8b211652 0x1c4424b88371076 0x1d4e3a989b68a3b))) (q (q (w 0x2ec0e68f111421 0x6dc0528d771286 0x22f622d83e316ee 0x14bc5128653031d) (w 0x2cfc28985891422 0x63e41b83df106a 0xb4436c86d11459 0x4842e88842953f)) (q (w 0x2894605863300d2 0x28443b9852f0d2e 0x1cec2c98589031e 0xdbc1b88025153e) (w 0x2a8459f8b211652 0x27fc41a883b107a 0xc4c38b896f1452 0x1c3c38285130e0e)))) (q (q (q (w 0x4865508c4c804b 0x1a5c30486070689 0x1e94402812110f2 0x1dcc5ce88fb081e) (w 0x124c24b840b08c2 0xc4c45e89d1004a 0x1c643838e050e0a 0x25bc51489ff0e1e)) (q (w 0x1e3c5138b031336 0x18cc3a58774804b 0x1c3451285130ca6 0x284418980a51c3a) (w 0x15fc2c4836f06e6 0x2c8439b8739153e 0x20ec5508b3f07be 0x28921a2c835106e))) (q (q (w 0x144c0db81e31816 0x289c3b8870d1c36 0x201409045d18f1e 0xc4c1b782ed0f4a) (w 0x28a45508b3f0ba2 0x176434b45d192de 0xaec78788410eea 0x1cdc39c82f90b1e)) (q (w 0x21e445088b71e46 0x118c4e8891f0ba2 0x125c64b846108ca 0x2c0c01283450926) (w 0x28a44ff878f144e 0x27a4519899b12de 0x25410f40258ea6 0xd160f18c928577))))) (q (q (q (q (w 0x965178025136d 0x145c36b84e11421 0x2c3c5128a2d05c6 0x113c48f81df03c6) (w 0x147422984651882 0x2fcc37c80730626 0x1c441518a2913fe 0x289c581869113a2)) (q (w 0x118c66640738f1e 0x1cdc79182f908c2 0x2ca44508493092e 0x226444b8891152e) (w 0x1e3c5138b0300e6 0x28cc388896f1452 0x964db802513d2 0x1ce3d288051899))) (q (q (w 0x8ca012c0250d59 0x4b427842a382b2 0x34c15583cb0312 0x15e22e8cac701b2) (w 0x236406682310e06 0x247a348c57f0b2a 0x194c3318a25068a 0x5640c843458c9a)) (q (w 0xbe417d8409028a 0x182c1df83c10786 0x1f644338ef30dba 0x3c6425e8817111a) (w 0x13dc331865d1e1e 0x1a6c34c87170e32 0x1f8422d86950e72 0x2ca441d8b211072)))) (q (q (q (w 0x28420a2cc97107a 0x2b6a0c8c5890d22 0x2d1410d83610dce 0x36642b78513099a) (w 0x2b1c1bf8a11014a 0x5144e883330ba2 0x1e3c5138ad30322 0x27fc35882df1466)) (q (w 0x845558a2b1452 0x28420a2c99b145e 0x1c2c290852f1966 0x215c40183130636) (w 0x1c40587a306de 0x1c3c38b84f70cba 0x1ce434d8699144a 0x28a44ff80a90d2a))) (q (q (w 0x2c8451780211542 0x325c41e8b291076 0x28cc3c78a271606 0x28946db84088323) (w 0x8d456c8159036e 0x32c5f28943046e 0x15d406082ab014a 0x284446c8c2f0af2)) (q (w 0x15fc2c48595031e 0x2a1c22d8c970322 0x289c58189b7028a 0x6465178a330f1e) (w 0x3c3c003881715d5 0x1c5c38c84f70cba 0x1cec39c869b0d32 0x20ec41e8b211652))))))) (q (q (q (q (q (q (w 0x2844276806c8637 0x194c33083451e32 0x28a44ff869b0d32 0xc9a036c859145e) (w 0x2bac09082d30002 0x1f3c3d28815100a 0x21fc590873b05f2 0x1264230846300da)) (q (w 0x27fc18d8f1f092e 0x84550896f1452 0x1e3c5138b03145e 0x2dda036c9d11466) (w 0x1c2c2bc8313014a 0x1624508857f031e 0x486519878f144e 0x63e38588a50af1))) (q (q (w 0x1c0c22781b71e2d 0x114c0c7831b8a26 0x2c0c59f8aa10242 0x289c2c48a110afe) (w 0xdca090ca330f1e 0x15e43ad80a5000e 0x1c3c37f87370eea 0x20ec1ef8b210242)) (q (w 0x163c2bf8aa1106e 0x162450883450b26 0x486519878f144e 0x63c15587011881) (w 0x247c676831b185e 0x48424b845308ca 0x1b42bf85891422 0x289c581819113a2)))) (q (q (q (w 0x2a843588a330f1e 0x28bc4db8145167e 0x1b601289e90d5a 0xb3a090c0c7169d) (w 0x9403681458de2 0x1ce43b9869880db 0xaac3038b92831f 0x27fc78f8121109a)) (q (w 0x1ac4249840b1452 0x284446c83450d2e 0x164c2c4859519da 0x63c48f857f0b1e) (w 0x125c4e8845308ca 0x28d44db8b03192e 0x28cc3c78785144e 0x20d401289e9145e))) (q (q (w 0x51403688a110f2 0x152438e4025804a 0x48619a838080db 0x3342724145971e) (w 0xe0c66f86d71ad2 0x63c16f89b6831f 0x10e47648630831f 0xb7c1bf83130656)) (q (w 0x20d4555818f136e 0x23641c3818e8323 0x63e1c9899b0736 0x221c18dced51c55) (w 0x125420589b705be 0xe6c46c83870322 0x1e3c5138ad3145e 0x10d401283931336))))) (q (q (q (q (w 0x1e1451a89e908b6 0x3a9c4db4191945a 0x2744750833306fe 0xe1c39787850322) (w 0x27a401283931336 0x206a0c8ca33145e 0x63c0124345817e 0x1bc41678a2d13d2)) (q (w 0x194c34c40258322 0x6460698380831f 0x1eac249c85109a1 0x9659180248ba3) (w 0xe0a318c5351139 0x2dc2348c0d905ba 0x14c44cc46ad83aa 0x1c762978c2e8dff))) (q (q (w 0x15e23a9c3bf15e9 0x1f8606087d98a62 0x960128c611461 0x385a405c1c90f35) (w 0x1f3c44d481585ae 0x206e2bf8bb68f9f 0x381a41cc3870701 0x221e543885790f2)) (q (w 0x210a0c7c595031d 0x177c08c802309e6 0x1a643bc854700c6 0x82411a82330d2e) (w 0x1fec59488b70416 0x10ec4158aab0fde 0x18e22f81bd0cc6 0x4660e6865319d5)))) (q (q (q (w 0x244a104c58f1d51 0xc6419045478caa 0xc860e2880a8633 0xdc22efc6530ef1) (w 0x20c6a647ef959e 0x182a405c70d171e 0x1c2a421c4bd10ce 0x1bea433c35506c2)) (q (w 0xc743888e130a3a 0xe4c24b88351122 0x16ac2d7451d88b6 0x16be04e81108b57) (w 0x10047138dff1a59 0x10ea44dc2df1a6a 0x2a1c5558a8f15aa 0x22760e68497106a))) (q (q (w 0xc82452c30d188d 0xb5471548bd8052 0x266e05d8ad891f7 0x274653c86531485) (w 0x28a623884750fa9 0x3a5254fcaa90d35 0x133436a4ad383be 0x11441ab848a95ab)) (q (w 0x1f9c0e84357889a 0x2b3c1ba47a18f42 0x2a2411a47e7846e 0x1ffe3ff846695b7) (w 0x153a575c0d31731 0x119448e4af58156 0x2c461998e989607 0x2bd25a7c0d90709)))))) (q (q (q (q (q (w 0x16244724af58722 0x2f825c5cdcb11ae 0x1b9c36a4b93837e 0x2e762f6875e9733) (w 0xca45dbc39f0701 0x311e721893897c3 0x8da626c2d115a9 0xb541c14c938176)) (q (w 0x4c7684da1874a 0x372e37484ca9b6f 0x2dda5c9c6551725 0x1fe2709c391015e) (w 0xe4c61c4baf975e 0x385e29a870a9873 0x234a70dc2a50801 0x381a70ec9e7015e))) (q (q (w 0x3062719cc391102 0x381a721ce071102 0x236a74cc58918a6 0x3a62753c8e90ca6) (w 0x38544aa4ea98726 0x24b42328a769c2b 0x3b4603e81f49d93 0x3b5649681bf1481)) (q (w 0x3bae7038b2b1595 0x3242779c64d0d31 0x102c2034f119586 0x3c4e1b9849905a2) (w 0x20ac24b836d0879 0xbdc3d2436d907a 0x151464742f78f36 0x16ba2a2c7750ef2)))) (q (q (q (w 0x27411245af875e 0x2c00681f48f4b 0x12545658ec8991f 0x4c74384729e2b) (w 0x3c762bf81149e2f 0x3c7e0f881ef0f5d 0x3b9e00780151dcd 0x7f6005800d03f9)) (q (w 0x1e92790c09f0441 0x54c11047a58906 0x6aa793c6731e4b 0xaa470d4f2982a2) (w 0xc0618084069c37 0x3c625bfcb7f14e1 0x107c2b44f2b845e 0x3cb627186d48ad3))) (q (q (w 0x6ba3edc7db02bd 0x15a4739841502a2 0x12b44884e7394c2 0x145c1934f2f8956) (w 0xcbc38f83689e63 0x53c31a471f813a 0x9c4463414f8c6e 0x194c536463784d2)) (q (w 0x28743888a1e9e67 0x3cde54082209e6b 0x6d279ccb2b1c0d 0x544294f3b82a6) (w 0x213a79ec013001e 0x3cfe009800f002a 0x3d065398653147d 0x3d0e24283630441))))) (q (q (q (q (w 0xc0620f83010365 0x188a7a2c2511231 0x2bdc3ba46238caa 0x3d1e0ef84ba95ef) (w 0x8d27a4c3551b6d 0x3c444394f4b837a 0x188e31182511e23 0x3d3628b81bf18dd)) (q (w 0x3d3e4f0831d14e1 0x3d4632a8b1f1921 0x3d4e128825b118d 0x8d475cceb912a1) (w 0x3d565868ac306e6 0x29ba699cd3312a9 0x23927abc9df063a 0x234447188e91592))) (q (q (w 0x3c467888b269eb3 0xede16282c9076d 0x326e7a98c9b1191 0x3d4e4e780bb1275) (w 0x235e50f839511ad 0x36da7adcf511485 0x16727aece6f0d86 0x248a2cec3130e1e)) (q (w 0x95c47b4f5f849a 0x9bc4764f6184ba 0x9444754f6384ba 0x98c4864f6584ae) (w 0x3cfa7b2cf6511da 0x10745194f3f94ba 0x2ec2c48f5a9ecf 0x3d6e4978a751442)))) (q (q (q (w 0x1a64510858b11cd 0x2b0c3e68c349ed3 0x3dae21089f8986b 0x231a46fc8df1dcd) (w 0x3b7e76f88eb04da 0x288a773c663125d 0x24b27b6c91d0cc6 0x29e27b7ca770cc6)) (q (w 0x29e27b4cf690ca6 0x2ec5104ee79dce 0x3dce23e8e749ee3 0x3dd6510858914e9) (w 0x9b44764f778d32 0x95c4624f7984b6 0x29c27bccf791192 0x2364738a75011a))) (q (q (w 0x24b27bdcf351445 0x1dea7bec90704c6 0x55279aca231e6a 0x3dfe10f82250bde) (w 0x3e0614683ad0951 0x3e0e6c28b8b153d 0x192a7c2ce9d1875 0x3da45214f87825a)) (q (w 0xdcc2b788d69ed3 0x3e0246bcd851716 0x1b343014f8188fa 0x7345224f89880e) (w 0x63c4734f8b93c6 0x3e3653c8a4314ea 0x2aa27c7cb3b0c01 0x7344684aa9814a))))))))) (q (q (q (q (q (q (q (q (w 0x8dc11980ab11b6 0x3e4e262862a9f23 0x3e560bb817f0555 0x24ba7cbc0c11755) (w 0x278453c8a4305ea 0x3b96772823685eb 0x3b927ccc1e10c89 0x24ba772c8851586)) (q (w 0x262452f8a7900c6 0x3db27cdc9e1141a 0x3e7634b869b0b12 0x3e3a6c4c0bb1b11) (w 0x3b9a7c7c4dd1aba 0x1a6429a864d1c02 0x219477285951f1a 0x3b9612b8a7511ce))) (q (q (w 0x194c7738e031485 0x3e5a7c6ca790c9a 0x3e347768a210a66 0x95c7728a7510ca) (w 0x264e29989929dcb 0x13744c584890af5 0x1f9c05280bb1442 0xf5a3f3c36b16fe)) (q (w 0x12246318cff0dfe 0x35744c58b3b156a 0x1f9a244ce5d09ba 0x3b941678e5d05a2) (w 0x5fc535815904ae 0x1e44012879502ee 0x341427584d08dff 0x8bc324892f10a2)))) (q (q (q (w 0x57452181b7037a 0x8dc4cd82350ade 0x221443c8ac30042 0x16246c4869b0a26) (w 0x298450682570176 0x73460847e79312 0x178c54e8bd91486 0x302426e85bf0c02)) (q (w 0x61c34787e71442 0x574795485184ae 0x21e411b82351eee 0x15bc43180211586) (w 0x137451080bb0b12 0x18143048601099a 0x297c53c8a7510a2 0x95c4f08a0d1312))) (q (q (w 0x343c17187a690a3 0x943ca8850956b 0x2882428c6ff0f22 0x1e444f08a750fce) (w 0xad41ba47e78f2a 0x2dfc05d8589099a 0x181453a8a210c02 0x39741688f8f0fce)) (q (w 0x1e541b58851059e 0xad637f8791004a 0xad437fc79114d5 0x1f9e1628e64856b) (w 0xad615a84190dfe 0x214605d8589153d 0x1b4a457c3c5115d 0x1e9c2718ce51c22))))) (q (q (q (q (w 0x113c1e583f7065a 0x16e416046d3889a 0x11a61e2897508d2 0x7c41198b3117bd) (w 0x3a147c08cf9036e 0x16e60ac868f1f2a 0xa9458283371d61 0x11a42dc8e5d07fa)) (q (w 0xa922dcc17702fe 0xff473a846b160a 0x16e416788af1cba 0x3e0c0bb817f06d6) (w 0x3e5472e45b982b2 0x12741fd83f9160a 0x3a146b245b98b72 0x34ac7c448af99f2))) (q (q (w 0x7c4042870d17ca 0xa941e28337115e 0x100c1e5840705c6 0x2a7e36086ce92eb) (w 0xc4c5e984cd1d82 0x841ba81b711ae 0x221443c8b0d1eaa 0xb446c28b8b0d36)) (q (w 0x35ac39348d7880e 0x25c5e9836903e2 0x39d423583ad065a 0xa944ba82cf11ae) (w 0x101c1e283cb05c6 0x1b4a1b4c68f0806 0x8d40db8cf9059e 0x162434d88851586)))) (q (q (q (w 0x39d451080bb14ea 0x16e41b48413093a 0xad43ca8791004a 0x22ba1b4c18704ae) (w 0x14cc19b8bab00fa 0x5dc1678f9508d2 0xeb6012848902fe 0x1c0c4178e9f0b99)) (q (w 0x35fc2ba8bd907ee 0x25d43158a9d093a 0x302430082cf0bc6 0xeb401284dd1f1e) (w 0x61c347879106d2 0xda637f8795056a 0x22145108ac31925 0x12a2234ca751f3a))) (q (q (w 0x11a4235c46d051a 0x1c2a234cf830762 0xcdc1eb85b99696 0x1b4e6a582cf0a66) (w 0x5fc0bb82bd08d2 0xb0c16d8ec102b2 0x945358419058e 0x95c15a83690f2a)) (q (w 0x162c6ea43698f22 0x3364324446990f2 0x1fe452186590fa2 0x8dc32686531dce) (w 0x2ec53c84351dda 0x17243d348af8b12 0x194c3d08a4300c2 0x21e411a8f770cc6)))))) (q (q (q (q (q (w 0x15bc43180211586 0x5742fe8601099a 0x1624457815902b6 0x29d45108cdb0176) (w 0x29e45198a0d1312 0xad421a82570f22 0x1e863ca83690c0a 0xeb446bc4dd0c01)) (q (w 0xad43d087911466 0x1bfc3ca83690c0a 0x22bc3698a2086d3 0x29d40ac817f1a5a) (w 0x1e4476084011466 0x106416382c305b6 0x1b4e19b870c875b 0xda43ca83ad0dfd))) (q (q (w 0x3a2215ac257056a 0x18aa1b4c013001e 0xeb62fe86030a02 0x21923d0c4dd1575) (w 0xec47c248af99b6 0x38b43c582b48763 0xf42fb8bd6856b 0x1a241ca8b1297af)) (q (w 0x6fc4e94bdf8156 0x94449741bf922e 0x29d45ef88e69823 0xdac1db8e2b05a2) (w 0x20c2af870a876f 0x2ad410f82290a5a 0x6ac1e385d50202 0x28cc0b88e811ce6)))) (q (q (q (w 0x1f9c73a815114c2 0x14b60ee88648203 0x12a41db8f810201 0xede14487910f2a) (w 0x11f47428f5d0671 0x1f9c1db847d88f6 0x1e543c8890906d6 0x1e4408043b7856a)) (q (w 0x1f9c3ca847d0952 0x96c4738f810512 0xad4484836b076e 0xefc7cd41018f22) (w 0x1e441dbca331d02 0xad43c889091822 0x33dc39d41018202 0x2a840e788a10ade))) (q (q (w 0x2ec2c483731042 0x29d40b88f8f1442 0xb4425483871466 0xa243f382cf1cba) (w 0x73c23d8f72839f 0xad43c889090fce 0xedc080c7950202 0x304415a87911212)) (q (w 0xeda080c7910202 0x1e4448441cf9936 0xf4223ec2b5076f 0x3a040d78f0502a2) (w 0xa243c88a3302e2 0x11f40e78bdf8c0a 0x4a20e7c7910202 0x3a042fe81af0bd2))))) (q (q (q (q (w 0xa4c519812982e2 0x11f45ef8791039e 0x40637f81010c0a 0x73e49782511f35) (w 0x38b2149c5951751 0x106c09f41018202 0x4063c582b50202 0x3d6a09fc39518f1)) (q (w 0xb3c0f881df1f1e 0xb0c196897517a6 0x29843ca81711d82 0x106c4bc816d10ca) (w 0x28cc3c8810108fa 0x219223ec6ff0f22 0x11ac0b68e9d160a 0x298449788e708da))) (q (q (w 0x1bfe20d89790f22 0x24bc47383b108d5 0x106c37f879114c2 0x11f4128825b076e) (w 0x40608082b506d6 0xad616d83090da1 0x3cf21d8c2a70e19 0x1e2c080446b924e)) (q (w 0x14c470d41019c5a 0x35e45d48d6288fb 0x165449646ff863a 0x7540a04975918e) (w 0x24b41ca86fe8283 0x1bfe4ba88c71256 0x2c8437f845f0119 0x3b9c34b888510fe)))) (q (q (q (w 0x23653c8edf13c2 0x75437fcead1c35 0xdba4bcc241048a 0x2e261ca87231712) (w 0x28cc72b817d12f1 0x25e6080879104ee 0x1c3c05286b715d1 0x2e241ca872306e6)) (q (w 0x3e2409b8ab48d6f 0x2c344738b890d6e 0x100c203888505a2 0x28cc773817d0d2e) (w 0x1e443ca810114ea 0x38145c58d208d6f 0x3c1436684dd0f4e 0x5f420184070c02))) (q (q (w 0x29e449789e11466 0x1e443ca86b70c0a 0x25e476f81011a2e 0x239c0578b428d6f) (w 0x13345c58a211eee 0x198c0be86011f1e 0x181453c892f1466 0x3b7c35b82cf011a)) (q (w 0x1e443ca810112f2 0x353a046c79114d6 0xb8c6bd46b7817a 0x156c78349799c36) (w 0x31c2393c7290e4e 0x5e464a4729817a 0x378c0be8244956b 0xa0472f80251687))))))) (q (q (q (q (q (q (w 0x1bfa046c08d0202 0x904122807d1cbe 0x23413e81690dff 0x34455c408d8202) (w 0x3844d487a69713 0xb9c6e14bd380fa 0x142c02f42e7801a 0x232285c10b0222)) (q (w 0x12940464bdf9ece 0x31c60ea82409823 0x5f41208bd30489 0x1d47b98f7e97a7) (w 0x395c43281d50486 0x345c5e98a3298f3 0x23420e810106d6 0x359c1224c119822))) (q (q (w 0x29aa173c17d05ce 0x3046046841d1822 0x31e61408ab518f1 0x18145108f7510f9) (w 0x26a430185fd099a 0x29459882e7026a 0x2d0c12082450086 0x1e5463c8bdf02fa)) (q (w 0x107420c8c110502 0xdac04684130836 0x2882046c1010d1e 0x91a140c8e7015e) (w 0x154c31f42e781a2 0x106e187850e8827 0x3bd202ec02d00b9 0x36c736436786ce)))) (q (q (q (w 0x3f61b580fc883b 0x352211ec23d1d55 0x5a4765450f82d6 0x21f62388eba8c7f) (w 0x3892356c2750d59 0xebc38f4bdf82fa 0x1c7e1f68e4e875f 0x3232608c6b91999)) (q (w 0x1aec3e74c798d76 0x1b635d806c8f9f 0x3bfa57ac25915e9 0x10847324c8d84b2) (w 0x33661268f4c999b 0x3b6a031c25100c5 0x94c61a4cf78586 0x8f6096823c986b))) (q (q (w 0x33321d7c475075d 0x9445c94ccd858a 0x30961348c249727 0x15b267cc2511ea1) (w 0x13042da4d218b16 0x9046f282448b6b 0x5cc1534d2b9a8a 0x131429c4d4982f2)) (q (w 0x14e65af85cb0bca 0xa9403f84a1089d 0x101c20183cb1d5a 0x38d2250cae902fa) (w 0x5f411d81ed1766 0x100c1e584a10477 0x404252817d080e 0x2346958b23011a))))) (q (q (q (q (w 0x2360808b2302fa 0x40646d8655118d 0x2321adc35b1b6d 0x1ed421d408d8f16) (w 0x12960be86fe8943 0x2e122e5c7111499 0x93464846ff82f2 0x23a452289310156)) (q (w 0x16345644b2392aa 0x34ae1e582a8970b 0x254a6a7c2df1cb9 0x226c02541cf839e) (w 0x23747af89469ac7 0x34c73b4c9b9936 0x35e612589229ad7 0x10f2643c4cd190d))) (q (q (w 0x3e6c5284d7b8626 0x37561bb85789aff 0x122247dc2c511f5 0x262c6a58f8f0606) (w 0x2e161ca8b848913 0x379622f81bd0875 0x290a653c605194d 0x2d047054e058caa)) (q (w 0x38960e186551c0e 0x38b64a68bff1251 0x3af2046c08d14a1 0x1e5c0464e4f8796) (w 0xca46db408d9356 0xf2c1e2839c9357 0x397e16f84011136 0x12746d183291e05)))) (q (q (q (w 0x228c35f8e5f0946 0x1276046879514d6 0x397e2bf8c4f1715 0x16e629985b9189d) (w 0x73a090c0bf0241 0x22e403a807d043e 0x12743c58e1b179a 0xfa424f84a7077e)) (q (w 0x4bc35f839d059e 0x228c200889b1a6a 0x29ac3ca808d05be 0xe760bf8024839f) (w 0x29ac0468d35039e 0x39ba0e7c79714a2 0x5dc4ae449d854e 0xdfc7288da2893f))) (q (q (w 0x1e5453582df1a9e 0x73c20c84a3011a 0x3d847b1893c811b 0x43c04a8298839f) (w 0x9b446944198226 0xafc160848a84db 0x129e13a81948947 0x1e2e1e5817717a1)) (q (w 0x35642bc83611695 0xcd429980d30702 0x257613d8b0686c3 0x30525e6c1710f4d) (w 0x14bc4d64c158192 0x194c66785de9ab3 0x102409b8d0e999f 0x39462c48dd69b47)))))) (q (q (q (q (q (w 0x399622784771e2d 0x3c5a15dc2870575 0x3d1a732ce65065a 0x24f4128891903b6) (w 0x11fc2654e6d9b6a 0x114c5bb4e6f89a6 0xf2c1534e738626 0x243273bc44f089a)) (q (w 0x214a744c1e903be 0x125a74ec1e503ae 0x31dc39d4a8b9516 0x3a7e0608c4e98ef) (w 0x6aa136c26d11ed 0x13f2755c147050e 0x120400a44fd8a5e 0x16434087a50446))) (q (q (w 0x24f2240c14700ae 0x35bc3d34eb19e8a 0x23aa765c1e71d77 0x3c6a76dc1d502d2) (w 0x2f344774edf866a 0x3b96143821e979b 0x10ca77ac3cb08a1 0x386c15e82c1030e)) (q (w 0x9744864187979a 0x191a5e6ceb104d2 0x9744a64eb18cf2 0x9744234eff93e6) (w 0x2f3473681db1e07 0x3c0e78184ba9cdb 0x2ba2783c0590219 0x17c41134f17819e)))) (q (q (q (w 0x9ce1398e629e37 0x2e925b3c08716cd 0x3adc0a24dd19ba2 0x144c6164145866a) (w 0xe9c16a837e985b 0x21c0088d749e57 0x3d166f38e771e7b 0x113a65accb51ced)) (q (w 0x311279ece771e7a 0x22c46aa4c45826e 0x3d365c085749e8f 0x3d464fd86631231) (w 0x3d56042807d0f39 0x2312765c1eb1d95 0x39b27adc27104de 0x3a7a736cbcd03be))) (q (q (w 0x9a44294e9f8b4e 0x246413388d29ebb 0x9744f846378c6e 0x1fc5744f5f9296) (w 0x1f827a2cf451bce 0x2acc21d47e18b4e 0x20ae41e882b092a 0x2ace297822d17b1)) (q (w 0xe0c1c283051355 0x101476083d09357 0x1bbc70882c50586 0x17345e044058d82) (w 0x37aa377cd3f001a 0x7ac1734deb801a 0x3dce06d8d369ecf 0x15ea7bac33108a1))))) (q (q (q (q (w 0xe1c7134f778102 0x2e3c5c38ae89f03 0x33861e58ce09f07 0x7c46ba4f8583de) (w 0x14ac3214d758022 0x3e362f481ac9f13 0x386c20481690865 0xb0415e82a50552)) (q (w 0x3e5e0998ae89f1f 0x34ba7cdc5f30c85 0x7c43244d2f82ee 0x303c3244f9d8a56) (w 0xe4c2a54f9f8a62 0x2a7c59d454b9596 0x2cee0688c4e953f 0x269c68f82ab1a95))) (q (q (w 0x17245ca4fa189ba 0x3e267c48bee972b 0x30327d1c3930e6d 0x37944e74c0d86ca) (w 0x190a7d2c941123a 0x7e27d3cbef0a6a 0x20c3224fa98b8a 0x22943f34fab867e)) (q (w 0x3eb65a18bd28fcf 0x35d276ec3871db9 0x56463a4faf8a62 0xf5c2998fa098eb) (w 0x29842654fb19306 0x25a27d9c6150c26 0x2e127dac3d70aa6 0x7b46914b85815e)))) (q (q (q (w 0x3ede13288c49a47 0x305264ac17b1929 0x18f41204fb982d6 0x98413588c69f77) (w 0x3ede7db88ea9f7b 0x3efe472826b120d 0x397224ec2bf0939 0x12727e0c2a5057a)) (q (w 0x7ac669449d8556 0x394e729883699a7 0x44c7e1c35f0145 0x11945d04fc5821a) (w 0x3f2613580169f8f 0x25c237dc7110df5 0x4ac0aa4fcb8662 0x6cc1f781569f9b))) (q (q (w 0x156c3824157835a 0x3ede7de8fb69f9f 0x3ef601c80350c01 0x3f4612c824f118d) (w 0x21b47e9c1cd0c69 0x3b844a34fd5951e 0x24f2770cf7911fe 0x92e48c88f70496)) (q (w 0xdca7bcc25511d5 0x11a434c4c4d989a 0x3f5e2c580af08d3 0x3d6c47f826b11b9) (w 0x20d4543899a9eb7 0x162c58f8c669fb3 0xf3609783cc9fb7 0x2bde3888af71c15)))))))) (q (q (q (q (q (q (q (w 0x3a027eec39b11c1 0x37dc4a84e818846 0x3de61278f789bef 0x222a2e5c5cb149d) (w 0x162452047c18f82 0x145c5f94fdf9426 0x2b5e26d8ad69fc3 0x3f8e50985471239)) (q (w 0x27b4491824f128d 0x5940d64bcd979a 0x16244a84fe5828e 0x5fc66e4fe79282) (w 0x3d6c13689ec99bb 0x215e59f885684db 0x2432568cad113ed 0x92c7bc88ed04c2))) (q (q (w 0x2c0e5818a228497 0x3de6498824f13f5 0x1fc27f4cb151de1 0x16fc5dd47f185c2) (w 0x2d6a5ddc5fd0c02 0x22547f04feb83ae 0x76c155486f90de 0x23be35688ee912b)) (q (w 0x2ea27f6c58914dd 0x2ca44508e07091e 0x123e2c488971122 0x2e6244bc4e315c5) (w 0xb8436b4ae385ae 0x77c44a4b9989c6 0x15bc28b8fec912b 0x37dc7194fed8ae2)))) (q (q (q (w 0x172e2e58a529fdf 0x3fc60ef81db0f5d 0x381a7f4cfe91741 0x114c6d54ff39652) (w 0x2d126d5c495070e 0x30da7fac55f0aa6 0x1a122f5c5e50bd6 0x319a7fbc4c70992)) (q (w 0xcd47ca4ff984b2 0x243413288c89ff7 0x36ae6d584989ffb 0x3ffe528825d12a5) (w 0x40064dd825d1271 0x383a7e8cfd11ff9 0x33fa2f5cc370bd6 0xa9a707c51f1d06))) (q (q (w 0x3ff62048ddf02ee 0x2dba6bfcd7f12a5 0x34d4204840b077e 0xd41c24b6f85be) (w 0x400e1e583fd0552 0x12a757c0351d5d 0x9e448c50058702 0x402612988d2a00f)) (q (w 0x244a174c03705d1 0x2b411b42b98572 0xccc417870c9227 0x40360558236a017) (w 0x3e82807c52307ad 0xf5c2cd80c11862 0xd46f550119756 0x321e643856e9bd7))))) (q (q (q (q (w 0x153a809c0950441 0x383a80ac0ad0736 0x18244264e0f8cde 0xc7410050178c0e) (w 0xe1c6b150198a2e 0x125c77884950816 0x370c16f8bd2a037 0x2b6c69e4bd3801a)) (q (w 0x3042bd4adb837a 0x40761e38ebc9a7b 0x1ce280fc17710bd 0x21e445086990a92) (w 0x5fc4d250218b1e 0x408e05d856e934b 0x40962c086510d31 0x3a2a813c59501e9))) (q (q (w 0x1e1420185fd07d6 0x40a62a885b287d7 0x1baa815c64d1741 0x56c3d546eb9ac2) (w 0x40be0f18e94a05b 0x8da818c30511f5 0xbb41b747ef8fde 0x7600e82f6a067)) (q (w 0x1bc01482ed16e5 0x8d41b98371023a 0xf645618b0d046e 0x2dce2e48c0885ef) (w 0x474014806f0f55 0x324c11a837306e2 0x40d605d8a871542 0xb6c371841f19ad)))) (q (q (q (w 0x344588ba499af 0x75c13a82409163 0x40e617c8c10a06f 0x2d52039d03300e5) (w 0xbdc24b503385a2 0x3c4a17bca970932 0x1dba789ca97161a 0x316420343eb87d6)) (q (w 0x108c30083eb0a06 0x2a040da503b8c3a 0x2a0408a503d8442 0x414114503f835a) (w 0x6960f481a4a083 0x8a22adc55b0e15 0x410e396836706ca 0x88272dc0111cb5))) (q (q (w 0x1c2a822c09503aa 0x2ec48847218e42 0x31762c48c5ca08f 0x3a6a824c4651de1) (w 0x9f4120504b8e1e 0x1c1c5f2857a84fb 0x413619980cd070a 0x2cda390c5250e41)) (q (w 0x14045ec504f8726 0xe5454250518a0e 0x363e13c8d8e950b 0x18ca829c1ed0c91) (w 0x34c15450558ca6 0x2d642be5057969e 0x416642d856e96b3 0x12ea437c86f164d)))))) (q (q (q (q (q (w 0x114c8154b2782fe 0xb741e582a4a057 0x401a82dc4070806 0x401e32989ed0cb6) (w 0x41765d4885b0ad9 0x11a282fc4210805 0xb7c36b44698b16 0x10242238384a0c3)) (q (w 0x79411d8406a0c7 0x5d425d423b82f6 0xd8c08a506582f6 0x21b431c506786ba) (w 0x41a61b9804a90db 0x39c6009800f1ce1 0x2d9c29d8dd50679 0x109c6db435586aa))) (q (q (w 0x11dc2274427885a 0x2d9c06980889bab 0x35d2835c531181e 0x10f2836c33d010e) (w 0xcea837c351068e 0x6dc488433ba0da 0x41b63218d110a26 0x41c60e6886d15b1)) (q (w 0x3992839c133048d 0x2d2421e507583d2 0x1f6606887d8a0ef 0x36aa83cc393107d) (w 0xe6c39c4dab8666 0x2ede1958bb6a0f7 0x417258cc6b11631 0x36ac025505d8a2e)))) (q (q (q (w 0x14bc325507d96a6 0x420633e8f20a0ff 0x1a5a841ce2317f9 0x3dc79b50858ca6) (w 0x3cde0a3822081ef 0xed2843c40b1dd5 0x29a844c2c50592 0x29e1c98acb0176)) (q (w 0x1b52845ca870469 0xc240528c6998d2 0xb5e16b8c23070a 0xba61c082e906fd) (w 0xbec27d85d717b9 0x1fcc39c869901e6 0x165481090270d12 0x22844108b290f96))) (q (q (w 0xbee1ca83731542 0xf3a5eec6531c0d 0x165434c43cf826e 0x423e00f9026a11b) (w 0x2d3a848c5890d35 0xe6c149509385c2 0x42563f5857a8527 0x213284bc25b1271)) (q (w 0x21fa84cc5870b06 0x1f26079869b0f92 0x29a284dc24f114d 0x1e14535509d85be) (w 0x428684e8406a13f 0xdfc6de835d1e7d 0xcc484e90a387da 0x1f465a50a1a142))))) (q (q (q (q (w 0xcc4850800b070a 0x314404650a1a13a 0x428482d4c51a13a 0x429e6b48230a14b) (w 0x3cfc19482cf14d2 0xf148528a750842 0x42a685083cb109e 0x6dc83e8a8918cd)) (q (w 0x20244728fbf12a2 0x2b1c58880d52146 0xca45a78a1f2152 0x29d421184211e7e) (w 0x31444fb90a50816 0x42741e583c5109e 0x2d3e84e84092142 0x389c1c280bf0779))) (q (q (w 0x3cfa83ec33118a3 0x428653a84170842 0x428419490a30895 0x42865a783fb07f2) (w 0xff41c2807d2005 0x5dc0bf884ea007 0x42965a78a312147 0x42a65a7817d1461)) (q (w 0x32d412e84530a9d 0x293c4fb80a5070e 0x1e441c2837f2006 0x2d3c0ac84010f1e) (w 0xcc40058a752142 0x42748548951214a 0x14c4051810c969f 0x400e2a98df500b2)))) (q (q (q (w 0x42760d783e50271 0x42740d08d2d07e9 0x14ec160904d090e 0xfd6066857b0066) (w 0x612243c4511c95 0x6bc24383fd1a72 0x10544e341858022 0x36ec0d74185830a)) (q (w 0x121e35e83330c3e 0x36fc0b082c11ce1 0x3c1c28f46bd848a 0x49c24342138426) (w 0x84c0fa81f71cf2 0x387c35584131ce2 0x23c2d28c0f019a 0x17b42f78184824f))) (q (q (w 0x43402c851f0996 0xd54005807b070a 0x1e3c09387890a76 0x387c2d286ab0aa6) (w 0xe7c1d4808f1ce2 0x4320c2c3a5019a 0x2f242f685ef07ea 0x334801868b1c7e)) (q (w 0x134c01241f58aa6 0x61462781f50a3e 0x1aac2a98e710e5a 0x387c3c48127011e) (w 0xeac2d280cd0af6 0x49e1d483a5073e 0x1aac33790030cd1 0x1e242d285230c3e))))))) (q (q (q (q (q (q (w 0x49c39486bc830b 0x3341d2839f030a 0xaf41da41279c3e 0x147c0514185857e) (w 0x15ec08684d706be 0x28e2d280c7009e 0x154c26586af0049 0xd7c78041f58d56)) (q (w 0x1640a3810d036a 0x49c2b981f51bea 0x1e4c051849d0f2e 0x23c35585530a76) (w 0x2d720fac7890b4a 0x6d40d68f0102c6 0x17bc0a3868a82c7 0x7d42bd80fb02c6))) (q (q (w 0x154c29d80a3093a 0x1e4c355878f0f2e 0x49c3c485a5011e 0x7d62fe80248147) (w 0x4a401241a18342 0x2f243c781a1138e 0x187c02c86ab0a3e 0x20403d8527021a)) (q (w 0x28ca051c5a50146 0x16408685730bf6 0x19bc31d86691f86 0x14c430f86ab0f1e) (w 0x28e2d280a30a46 0x49409585fd1465 0x1e4c3c7869f02c6 0x49404786aa824b)))) (q (q (q (w 0x15e406080fb030a 0x49c2d28793185e 0x93c497408f8146 0x23a07dc9f90147) (w 0x7344ef408f8f2e 0x1e4404641259482 0x49e7b089ec811b 0x58e0d2833719cd)) (q (w 0x3ae20c2c39306dd 0x2c345618371046e 0x7de1d38c228343 0x30e2109c5070b79) (w 0x30b467543558f62 0x1c321b7c1cd17ce 0x8d21fac533066a 0x104e0558595175e))) (q (q (w 0x3bc2243c52f1015 0x22d45af44d7906a 0x3bc229dc01103de 0xa1c704435586aa) (w 0x17b62978a828ae7 0x2b1a100c3130401 0xe06199838105fa 0x33405f8c231631)) (q (w 0x18ee1c08333074a 0x87a35ec1331da1 0xcdc6d4480b83b6 0x2c660849040916b) (w 0x2bfa5d7c0bb0ae1 0x9648064bc98156 0x1cc620a873097cf 0x1a36324868d0c95))))) (q (q (q (q (w 0x286c4f9901511c1 0x313e61b8a2c985b 0x32d42298c2d1299 0x34c03e803502b2) (w 0x33c04680bf15c2 0x30b61988f2b169e 0x1c2c3af84c50e59 0x1b9c1678bd70ede)) (q (w 0x3cac616881515c6 0x20419883f90586 0xd7483e4c2d81a6 0x1e341fe8cb51c4e) (w 0x23403e8035185a 0x32d61d0889e985b 0x339e1e28f2b06fe 0x2322616c78f1859))) (q (q (w 0x49a69cc9511b0e 0x73c47f894704aa 0x125c58a85de824f 0x36a61c98ba8962b) (w 0x25021cec39d1a55 0x15442ad4d399a72 0x37d61988ce68ab7 0x188661886210305)) (q (w 0x38265ce8f1b0ebd 0x27b452785cb1f45 0x392e0be80249c7f 0x28f44a686231251) (w 0x17d462f462394ce 0x39e600581f11e7a 0x25044f38b030a9d 0x27dc76484969da3)))) (q (q (q (w 0x288c82489e69e0f 0x27ea78dca1f123a 0x287a79eca770726 0x2ec3114d9b9b36) (w 0x3aa449e4623929a 0x3aa64a88941128e 0x293c4968b931481 0x2a1c26b89ec9ec3)) (q (w 0x284a26bcc9310a2 0x135c48e8a151726 0x38547544b939ec2 0x3bb450d4ea9928e) (w 0x3f0e77889f29ec3 0x400e6498a87106a 0x284c50a86531ec1 0x3aa453490031446))) (q (q (w 0xf7c3bc8b229ec3 0x15c4431885d1586 0x419c07e8d851da2 0x2cf402f82990a26) (w 0x133427282cf02e2 0xb0c62786d50da2 0xff40ac8b311a4e 0x324c49e4b2388a6)) (q (w 0x400e54b8ac3092e 0x2eba70ace15128d 0x2c52077cc9301de 0x25544a2900d8726) (w 0x40564a88947127a 0x28544f3900d1425 0x3ba806ca1f1446 0x312426682cf1d36)))))) (q (q (q (q (q (w 0x40340128c370bf6 0x11d474a872d202a 0x56422984431646 0x1d6472587910016) (w 0x16cc3b087630d8a 0x13147d384c10f1e 0xe741e28e8b0ebe 0x2c8e3c68785173a)) (q (w 0x3f472f8e6b1e0d 0x13345f482cf2046 0x30dc2fd82990da2 0x1f4441a802502e2) (w 0x56411987f9150e 0x25542329014986f 0x403272fc93d121a 0x397c61b89e71606))) (q (q (w 0x6dc03e807703be 0x30dc591844e986f 0x13142d98b9d1f4e 0xf14745875f0982) (w 0x1e143ac87630ec2 0x1e3472587910f1e 0x313a3b0c3fd073a 0xcb4167889f1892)) (q (w 0x1d8c3628761066e 0xf14745875f0982 0x404a3b0c785073a 0x9245e68ae103be) (w 0xcc461683848ec7 0x2c8e3c2839d07fa 0x1dbc36c86e71ec1 0x13242628e950c42)))) (q (q (q (w 0x30b6227845302b2 0x1b047b086e71d29 0x30de22784530db2 0x2f2c76984d71e7d) (w 0x88407c80ff0622 0x1b54516817102aa 0x30dc3b7860517ae 0x12c0ac8649185a)) (q (w 0x113c23a845301c6 0x3fe26b8a6881f3 0x25444a3904f1279 0x135c07f8a1a89af) (w 0x18145eb86d5185b 0x114c0ac8c370ede 0x372c74a4c49889e 0x19cc2fa876f0d82))) (q (q (w 0x312433b8c5f1aea 0x12c00580f90c9a 0x3e603a807d0102 0x15640b88299180d) (w 0x1a1c3468d75097e 0x381c7f68a408ce7 0x1f4443c8f351c7e 0x2a1c26683df1642)) (q (w 0x8dc36b87f50ff2 0x1a1e1678ea91ec2 0x1dbc3028b9309ad 0x192459886870db2) (w 0x349c1618b3d0ce6 0xf2c3b080f91a52 0xff41fc8159078a 0x12c3c2878f0f1a))))) (q (q (q (w 0x1d404080a50f22 0x114c7258b2301c6 0x3e61ce807d089e 0x54c0cd875f0edd) (w 0x183c3b7419b87f2 0x66c0c181550be2 0x2c1fc83c50796 0x920cdce4b073a)) (q (w 0x4542d984c5197a 0x1b9c187830909ce 0x1b043b38e950dd2 0x2c32487630336) (w 0x1f4040878d0f0a 0x2c8c071839d00ea 0x1e3c07c8bcd0492 0x60a071c7911c96))) (q (q (w 0xc3c4ab81b50bd6 0x1d9c74a86e90dce 0x60e22781b10d82 0x1b545168171024d) (w 0xfcc0c1876f17ae 0x3e41248bcd01c6 0xf2c040807d089e 0xe7400583fd07f2)) (q (w 0x38e3c787911c96 0x8745248c4b0111 0x3e65e681cf0ec6 0x288c50a86531425) (w 0x19343238e1501fe 0x113c22980f9185a 0xf98c0a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491103),(3,472924145463132199),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,936862535503962251),(13,19647258394225192422604814),(14,16616688727486171559200523809223426057),(15,1188999232510689289),(16,3383631),(18,214),(24,109962371203209),(33,986406526632845459),(34,29319698112943136232964110),(35,986388934446801043),(36,3416411),(37,1425454),(38,1080987069898670224),(42,65289410570967669760229511),(46,114910240563337),(49,2535548817783202240660741470543901),(54,307042076882487431396084695084),(57,6125535305539773151177804836323362),(70,1581239),(71,68917073685209472639901841),(81,1116978473857196063),(83,279798327561762288056119066655),(84,309514329630138468605683433504),(113,616556406143736071019142766735),(114,1121516168412782793),(117,819742553893200006),(118,1135044010932404336),(119,23879015370789649801011222),(120,1085494517078286505),(123,4624926718781908451817054773846159),(124,6957769210592664759570523222168638236655531162363783591922465344722427926),(125,1116998271173402655),(126,1080969473349263407),(128,8043483056850581823504),(140,309514329630138465305336471574),(141,309517654212968340240143351840),(144,1058442681200550027),(145,127242468005662085500534803),(146,8855419042361449373723),(147,1008911880251703329),(148,65289927187904618030137497),(157,37783211921949166198521888),(159,34155991763778151293124625),(160,932333094467510411),(162,1135036313881665675),(165,64383048328715367900954771),(167,7017961338679986557122570189225990),(171,534854175943384603354314457224),(177,71031291804385585078091915),(182,1040432681274515591),(194,11142342363015744405542),(195,74961333780850447507079302),(196,842273746773524627),(199,106390084321065885076029457),(200,932341891634380939),(201,75264229494205337832972438),(202,824246703410593939),(205,5111783784384382510400815230017685),(208,8782877617357913024864466516492302),(210,1058448728715944075),(220,123615100178952994481725446),(221,309519165923789313519502458912),(223,8043618171433854951451),(250,14497235094),(251,1085494515534741673),(252,1026944424327389391),(254,981886983952621703),(256,51684530623402246461054990),(258,62871780463815627174445190),(259,532377691032703401500782886926),(260,153824247165813226898073070772647151149090),(264,990912328639307915),(265,8855446081008154804368),(269,1044962120432017583),(278,8412701700842472407194),(279,123615100291544634567647238),(280,1040432130981970062),(285,532370740964006568498822340743),(286,85222285762590),(293,864778000343957537),(310,1008911879848984609),(313,824246153520562329),(318,869282149592932502),(320,1117005966949605391),(322,64685206127272410331078795),(328,9149841794328953159704),(329,111225787599529899735916561),(331,8412728729038447321295),(337,1288112508703596570),(338,91819019944070),(339,94018043199622),(340,98416089710726),(341,124804368777350),(346,1040455771018895529),(347,3481903),(348,11621863147636018077725),(349,56825306493165181198278795),(350,92918531571846),(351,95117554827398),(352,99515601338502),(359,1917155),(361,161630893957126),(363,100953829121806994521063503),(370,819750800968704134),(371,932332544376094859),(372,8486322025807343861928),(373,1035927981531652230),(378,940939013525975996096715374748),(379,71946493676246668789299004826024402958),(381,153824247165768652291024141555170449432590),(384,7969817691493806317718),(387,4868293345967603203088656224075916),(395,2170465435547780508135207559380998),(396,17780452848009533727295386665674227718),(397,837770698042949779),(400,117570471193471488694116358),(401,8080642294215360282803),(402,10994736874783114616842),(403,10994736881380184383498),(412,8707921672960638042284),(413,8634062632473886818475),(414,1053937981860438154),(415,8633913992245169733770),(418,842269899086766219),(420,1121523315238314134),(421,212523165492200682788326650029407069528578917757329434),(423,1134992872366907451),(425,309519165923712737481087778833),(426,279807093454649707523289243680),(427,76169411027718040785748122),(429,1067478468093370536),(432,76171182131349388753494155),(435,138554573168781),(436,1026919682631073959),(438,1059696320886729280101571313679),(439,4198949041531298524770264944992278),(446,6494042137350181625991),(448,1058448728514699406),(462,842273747645948042),(465,986391134678106271),(470,74961665925842512922214550),(471,8892389092256384262289),(472,8670987639219748421766),(475,12953255960),(476,1080969475564880016),(477,1013431422864801934),(486,102266997989527),(487,116010692018355),(488,102266662445202),(491,1040449725382910154),(493,114859759342597481028821024),(494,117269494144196338226946082),(495,3416445),(496,1040455772629491847),(497,37781330205425513064038426),(501,75264192533156596718952598),(505,16443482301),(506,1058470171138973835),(511,56221839838157080735432850),(514,41210936224587150240777467678705238162),(520,8154447287659701821638),(521,2292179709579346624818027962777617),(524,37222603098597377640259602120770150536),(525,128103306305670),(526,932341339932188702),(531,9187505471138766872729),(535,7084382990303170502808),(546,122407096840658888262115334),(564,29319845682389374684241934),(565,810742502202245148),(567,1139516821147566234),(569,1139513522210095258),(574,66196326490279354777616518),(575,1139531116141191322),(576,5132014178744612506526785484234889),(579,8670996659618042208395),(580,9150666051479267893455),(583,7362824205291480153206371719323709),(584,1134987379708313724),(585,224305204486150),(589,1035930179346112573),(590,9298240006262598221958),(591,986407080079843475),(592,1950091627960090650),(593,76169411036712043753324678),(594,968375087236645023),(595,6752224489640446550161),(604,968361891486449817),(605,864771402066083904),(606,14499591248083033849922),(615,309514329630174497402702397472),(616,179225227747334),(632,1058448728716075162),(638,71032730817082911062605962),(642,896308694488260742),(645,435805674616520401644369838214),(647,968361341193633816),(648,65289669010057027776749704),(653,827009236169709322316370542671),(654,20771479611373918284407259527203119136),(655,1026944424931295389),(656,12175328519691929477130),(662,9150571435200397525126),(668,70730241085243671794827402),(669,8634062628076712738963),(673,29319808829428677921341469),(674,517249969260297448407461202620828797698114),(675,12765583798204147130397),(677,34154552733070276633559054),(679,19647258394216945615552526),(682,129207784546474),(685,129206643695786),(692,65288746528717261354746001),(697,65289410557456870878118033),(718,71635164107590728847581198),(719,1085481323207401670),(725,1085492868750647441),(727,72845455256526777952116878),(730,1008923428546789520),(732,623994324019910590635405590667),(733,932325396946477086),(736,11806208973589042167833),(741,9298240005718076661856),(743,968376736504135827),(744,21763284487978060213207046),(745,61057653792546199937327150),(746,1026940026482163865),(749,8412683685340961161351),(750,1932159145617358880),(751,14020088509750865256508),(752,1581238),(758,1058466322848489614),(783,1026944424662892697),(784,616563056342643159948204327046),(785,579425459663677880477241958447),(786,932347937941610635),(787,16617053865335653605904364094353457167),(792,1058472370967634059),(795,864776900026572833),(797,8670951602178338660497),(798,14832787611),(799,824246153117777944),(811,1040455772629557383),(812,707150362641645626),(818,846779546498138282),(819,2515266406971510306941989988876316),(820,1026944424931451080),(821,1058469622188712090),(824,1139536064883155144),(826,1139539913039519898),(831,3023135),(832,1139536064882999453),(833,2744641),(836,12987016787981636993041),(838,76170591763467142023053466),(840,932345739992227975),(842,309519165813032273038830600224),(846,19647110820264355939139598),(849,1013431426086068363),(851,122105197422654854925770786),(854,87421711687819),(855,118211795427475),(856,1884387),(857,1013430327111753930),(859,986376289995858059),(862,8043586647342552670351),(873,1058470170803527819),(877,14020088505352482938909),(878,197919140020264),(879,1121528813870399654),(885,8855486620552029077654),(886,1117020816129196200),(887,981902930159517831),(891,1630367393786978378),(893,13356005721448724906026),(895,932345738918355079),(909,102816485294234),(910,1058466322915647623),(911,103916131229846),(912,1139539912234213546),(913,34156139337730741036646417),(914,8892375592454766067885),(915,76171182140358783877128334),(916,914318695957930123),(917,1135037413930401964),(918,1135039063399170220),(920,842273747780182166),(937,443220316574990212290379595807),(943,9298262511619103187123),(944,5050926644195095388591684244070432),(945,554663635604321152065554440225),(960,8744666513181148037259),(965,69521167570066619963170950),(973,14351864145614343323654),(974,8486466158039661658246),(975,14499438098204019736582),(976,69823878775441777262977166),(977,14315123807345938333762),(978,76472675437228434505547921),(979,824241204979908742),(980,14942159955973048975366),(981,15089733908562725388294),(982,15089887040847405711394),(983,927821796849270862),(984,3023169),(985,1080959577744744497),(986,3547451),(987,66196252509633430609363084),(990,3350793),(992,2957581),(993,1008886590141939808),(994,3318029),(995,3350797),(996,240186966941090537341242687500),(997,3514641),(998,3547409),(999,277331515939561726010775109666),(1000,3481935),(1001,968361891486441614),(1002,100067639132328),(1003,3318037),(1004,986402681496264843),(1005,1765424249612419078),(1007,3318039),(1008,1085487920612253835),(1009,1080992019110232241),(1010,3121439),(1011,1040455771220271273),(1012,3318043),(1013,100067437764751),(1014,3416349),(1015,14508844018487257410486286),(1016,1040428282691068039),(1017,34155991687194967395319822),(1021,3514655),(1022,1950141653927059470),(1023,2515266397298923014271456770277404),(1024,932341340804694166),(1025,3187015),(1026,3186983),(1027,3186987),(1028,1058449279075868826),(1029,56826413324833400558870668),(1032,3350823),(1033,3318105),(1034,1121523315976298665),(1036,3350827),(1037,932356185285451857),(1039,932347939015483531),(1041,1035929630799093894),(1042,119311441510553),(1043,1135006073687965820),(1044,3416379),(1045,1059731987518848873676346228762),(1046,1711498158918041660),(1047,65893947393870761792094364),(1048,3350845),(1049,80273610948675),(1052,96218677100593),(1055,34155991687204313848217632),(1056,14942313105852063088706),(1057,30226429389155004641198104),(1058,80273610948709),(1059,711649014735487006),(1060,56826413437437686706446470),(1061,126453636219014),(1062,15052993570294320398402),(1063,1080944184179867760),(1064,279803768576604364068803043350),(1065,702641815480746012),(1066,3187019),(1067,12802549347244810297376),(1069,3023183),(1071,972895731307430035),(1072,981864992377716826),(1074,136349240868998),(1075,129206173704365),(1076,1053922586415644778),(1077,1121496924475826326),(1078,1292583126337929242),(1079,309519165923793816569373777949),(1080,3514715),(1082,1044962121035997319),(1083,3579064710499651502097),(1086,102816485187731),(1088,3023201),(1089,11585118278274758623261),(1091,10588940058399664103456),(1092,819743103783223449),(1096,3383659),(1097,3416427),(1098,1022419930287661190),(1099,1044962121572802695),(1101,1040432681274704047),(1102,3732416480631746550397719739105311),(1103,1026919683100868776),(1105,9150666051479267631279),(1106,1040455771153162409),(1107,11806208973589243494429),(1108,29319698112943136233275424),(1110,3383667),(1111,74961924184764791938760842),(1112,69521167655635012883234963),(1113,8633918497494601515146),(1114,1058449279075737739),(1116,1058442130840871051),(1117,34156139261156903793066016),(1118,963137300016940955029874106391),(1121,716158662750707862),(1125,24181431311140196295327758),(1126,932356186829086859),(1131,1040450275608486038),(1135,810742502202146832),(1143,48060594291948071934803992),(1144,1117024664621359281),(1149,837770698043023529),(1152,1040432131183337622),(1160,23879015370781403396653070),(1161,10551893412126692392977),(1178,1657452763560935472),(1179,119861331779730),(1195,8412701696994047139994),(1196,842273197621723275),(1198,842260551761551505),(1200,837749804301860922),(1202,8043496567099238236206),(1204,70730683825120790760251596),(1206,1035930179481075739),(1208,8486322025257252274310),(1210,8855139796093801996316),(1212,8523224525001234464906),(1213,8634058125577939419334),(1214,7822338331537795268742),(1216,123617277192009961460531234),(1217,972895730972352647),(1219,1022417731398590602),(1221,1044962122311327951),(1223,720663361889706131),(1225,1058459725174284427),(1228,116009685147786),(1229,86441553765684210439553055),(1230,2072758),(1231,1491068),(1232,8412728729038447386839),(1233,69823509840560302735933586),(1234,972895730905047175),(1235,1040450275608486035),(1236,1040449725315375251),(1237,68915671633582329186009230),(1238,120960977551507),(1256,1135043460169736285),(1300,851283146125410461),(1341,8264925050529462878257),(1342,864786795631353905),(1343,12322934001327489499206),(1344,125359158403281),(1345,113813011112078),(1346,11142342353119804121105),(1347,3383583),(1348,2629919),(1349,19647258394225192691089440),(1350,1292568831210160160),(1351,10551947470165694996502),(1352,6420237140058287759494),(1353,14352044302795322777610),(1354,932357836364963985),(1355,3547457),(1356,1292568830941724704),(1357,8264979067335235330075),(1358,9150593986187708997784),(1359,9150666051479267909830),(1360,3383599),(1361,12986944725439260139551),(1362,1035947773545144347),(1363,29319698112917294823981078),(1364,1589849285690908694),(1365,3383611),(1366,1080990364070584401),(1367,8855148803293056737310),(1368,1058466873409683663),(1369,71032804604059206840533146),(1370,824246703410520199),(1371,1085463728604979342),(1372,8523422700980246069390),(1373,8412692695292820635790),(1374,1508768004556062768),(1375,1026937277300465809),(1376,8412670174545636294795),(1377,3547423),(1378,111526358554691710335696904),(1379,1058448728514674830),(1380,309519165923712734181814820878),(1381,11806425149669892284448),(1382,8855419025868775497821),(1383,2482463),(1384,8855301932278463569979),(1385,68915671624569631903293579),(1386,127558852329543),(1387,8412683683695116361863),(1388,10551947470165694996494),(1389,160950038533970314825782403086),(1390,1040440377856114857),(1391,11142315338119512449038),(1392,1008911880251637793),(1393,1121523314097250473),(1394,119860660592730),(1395,1044962122311000233),(1396,968374535870169230),(1397,932341341543014539),(1398,309519164374091654748703113254),(1399,118211527385238),(1400,19647258443765338347929626),(1401,1445688469694595114),(1402,2398346971400487747601),(1403,309520072839559989372977274906),(1404,932333094467485841),(1405,7490080713748104462364),(1406,100065357152390),(1407,14508844000472858901004302),(1408,1589821252104241226),(1409,9298086840439994327101),(1410,103366643826827),(1411,842261101920067731),(1412,1044962122311065775),(1413,1017919076418715694),(1414,3547439),(1415,117657543196806),(1416,8670811983992216232071),(1417,1589797059895279630),(1418,309520072249192106574746091552),(1419,29319845736440270149992480),(1420,66498631664601462463430801),(1421,72543814295617704243101838),(1422,9335079442422691348680),(1423,1292586425543950368),(1424,3481969),(1425,9187320822455002849431),(1426,7084265876919165763648),(1427,64986847178252377344000064),(1428,3514721),(1429,2892097),(1430,1445708812874547232),(1431,29319845686888028321480733),(1432,1135030266030686301),(1433,788217356300238987),(1434,842269348257251467),(1435,29319845722916825407553568),(1436,1058456975791464618),(1437,1058460275534192779),(1438,129206173802669),(1439,3383643),(1440,2892123),(1441,7932924198398517723281),(1442,1062978718233223343),(1443,16711598204),(1444,2580767),(1445,1135039063399211180),(1446,1080987070167130256),(1447,1080966727188471920),(1448,94905289007684416478355482),(1449,11806208971939372072977),(1450,19647110820272602746191886),(1451,34156139369243293977493518),(1452,8634058125027579117706),(1453,968361341596418201),(1454,1116998273120780461),(1455,8634062630277010899082),(1456,8080642281020750913695),(1457,1058466323519676623),(1458,76170480961397262013268129),(1459,114363102224523),(1460,1008906382692589593),(1461,29319845686895725909377038),(1462,102816753819802),(1463,4685689757393953241241532473016346),(1464,720663361889640587),(1465,8523382168583599734931),(1466,11142315338119445266446),(1467,19647258394225192691040270),(1468,37783101309053563100954672),(1469,936862532081139847),(1470,8265127720761850642528),(1471,1117021362932006955),(1472,1085492868750647503),(1473,3121467),(1474,37783101309046414865981457),(1475,129207784136843),(1476,69823878766430176404488331),(1477,1080977169931051089),(1478,1058466322848465038),(1479,129207784038539),(1480,96218408665131),(1482,990912328974688403),(1483,103915594293390),(1484,1040455773166362759),(1485,1121523315976560841),(1486,9298262516566905512115),(1487,1080943079768596527),(1488,14020088508102268911676),(1489,7933045820878834753671),(1490,8486470663288824971398),(1491,1013428127551529110),(1492,13577366650333239574576),(1493,1040449725315760270),(1494,8117409665079062012051),(1495,12322780866295170981919),(1496,7084252354570109820987),(1497,8043748781876537606279),(1498,8412710711340798935190),(1499,1058442131310518414),(1500,1085485721589465289),(1501,534855082268526168386226962446),(1502,8855301946026721869968),(1503,1026944424662982860),(1504,968389382498336903),(1505,8043730777923791315082),(1506,1013429223841546390),(1507,1116998273120706712),(1508,14508844000472858901004305),(1509,810742502202261534),(1510,1008911880251736097),(1511,1085491219147604166),(1512,8486326530506415587462),(1513,69823399006943233357013136),(1514,1013397337668722827),(1515,119310837670039),(1516,1058466322915647686),(1517,118211594494102),(1518,106390084321065885076414496),(1519,64986515114354246910296094),(1520,842269349196734606),(1521,120410617782426),(1522,15235342503),(1523,10551830369978246414353),(1524,62871485144761566481203340),(1525,127007620407462),(1526,1121520016703504534),(1527,8634067138824709456076),(1528,11806479192865420607517),(1529,13356005721448725102666),(1530,109412682498185),(1531,869298644146520221),(1532,134702725243050),(1533,29319698112917294823981070),(1534,544757696257681158551681302668),(1535,10551803340134145040406),(1536,15033401440),(1537,70427603630808318149271692),(1538,564565645462391544464620978314),(1539,515043509127709532471063355532),(1540,1040449725517127830),(1541,12765709902292852490266),(1542,1067476819429982364),(1543,114363102093451),(1544,3874140543242431954978),(1545,1843382),(1546,788217356233130129),(1547,102815746965565),(1548,13577312604388730871887),(1549,123616834470152191827386402),(1550,1085494518957400233),(1551,75264635327071961598066839),(1552,1117024664621220025),(1553,1040428282691272873),(1554,4612122915974116999197),(1555,87421510336545),(1556,914318695958003851),(1557,118761685926023),(1558,2676402520823804574143400232828634161020665878),(1559,114363102478471),(1560,1121521666105204940),(1561,819750800968704143),(1562,1072082975572320985181528924174),(1563,103679292569262961917878935096043585125394021908142532571819147286),(1564,111225344855148633803726895),(1565,8486331036855090659496),(1566,1562802403186180128),(1567,11806479192865622130720),(1568,103366643761299),(1569,824256049930616982),(1570,116010826260627),(1571,927841589400035343),(1574,91282459710525253729247246),(1576,594269253753459172555980325003),(1577,1589832797848731696),(1578,1040449725516931207),(1579,1013428126947156118),(1580,1080992019110232231),(1581,614085967264501865862003212471),(1582,34155733468823776454246414),(1583,986403780672577675),(1584,1974486),(1585,1040450275608510671),(1586,1418702609883824188),(1587,10551893412126692425745),(1588,100953866267494516076961806),(1589,1053937981860438159),(1590,1058460275534569670),(1591,34155069322960886986653713),(1592,720663362091008139),(1593,990912328638898323),(1594,1040449725516537879),(1595,34155991763778153507848224),(1596,277331515939597768003812868140),(1597,4612208486017445355549),(1598,7932924197847889428614),(1599,34156139369260888915304480),(1600,9187564043226314367183),(1601,9298240006267967611082),(1602,76171182131347190535807180),(1603,100953275899579284265820174),(1604,106115288629401),(1605,792729753094414482),(1606,2398328957001978265617),(1607,981871590655615111),(1608,10551947455322220896270),(1609,10551893420373096783894),(1610,968361891486376071),(1611,11806479192865622065184),(1612,9187446931491174793366),(1613,1008893188419747873),(1614,1013428124329910414),(1615,1974454),(1616,13577366650333239771216),(1617,562999986770894877),(1618,828762947891413043),(1619,118207567044691),(1620,1491056),(1621,12765709898993713274909),(1622,544757697290793403921059741836),(1623,118211594018951),(1624,29319845722916825407553565),(1625,12323893258702270578760),(1626,72846193157825370428661928),(1627,972895731106177177),(1628,11806353092076122865689),(1629,14020088509751939129436),(1630,981903480452710598),(1631,1085494518957662409),(1632,1558361475721682970),(1633,4612122915974116933661),(1634,76171182131349389559062732),(1635,1121523315976626377),(1636,972895730301067417),(1637,1044962121573015718),(1638,1121523313292009641),(1639,37783211944481459865616416),(1640,37783211944482009621430304),(1641,1058466873409265803),(1642,1058466873409495179),(1643,72846303851798961763590289),(1644,34156102417216046910119953),(1645,1040450275608289415),(1646,972895730502393991),(1647,127008761258150),(1648,626468388938756412872705859722),(1649,309519165923789295375412863002),(1650,1040450275608019079),(1651,596756014607177867081553363110),(1652,842273197286178962),(1653,29319845686869884500394006),(1654,1058449279075721355),(1655,1491040),(1656,7637780809464249835658),(1657,101167351947411),(1658,127558852821063),(1659,69519950035413761118060678),(1660,3579078221848289452046),(1661,13577366650333038387277),(1662,13577366650333038239821),(1663,1040451375187288265),(1664,968388282986668167),(1665,70730278001254219290099916),(1666,1026942225773822109),(1667,2150183021712667094620374800023562),(1668,1491008),(1669,1040450275608092807),(1670,972895730300870791),(1671,837770147146154130),(1672,9335079442422691332250),(1673,37782916796570231252451357),(1674,8523233532199885226119),(1675,1040433780786192519),(1676,1585386372356243488),(1677,1360178899908419598),(1678,68916852369334729495330955),(1679,972895730300936330),(1680,12322861933837510909966),(1681,986391685037818015),(1682,69823878784448976383066262),(1683,9298023808193931870364),(1684,9298023808193931911324),(1685,842273747645841542),(1686,98416425255046),(1687,69521315270132644193656966),(1688,74961665934849711506137249),(1689,9298167906338033598497),(1690,1040432681274695830),(1691,788210208669253766),(1692,911196412063986966357514518558),(1693,8523413684433464967302),(1694,936862535235281035),(1695,968391031765778567),(1696,67707557569739948162424879),(1697,1135039063399309484),(1698,968376734960574611),(1699,1040450824424702118),(1700,824252750724522122),(1701,1040455773166624934),(1702,8412701699742960402574),(1703,74962256293718160435437736),(1704,8523422700980582056135),(1705,69823804979453883109982342),(1706,69520097640890996886749318),(1707,981902929555538066),(1708,1058466873409659027),(1709,11031603344631304355874),(1710,15369691343),(1711,124808462950539),(1712,128107534688406),(1713,1040432681274703918),(1714,76171182131347188388020378),(1715,69520097640890996886749327),(1716,127008760782983),(1717,8671005660219421614219),(1718,96718677547955175890878481),(1719,100615985488010),(1720,1040455769877831815),(1721,986405979695562898),(1722,986405979695833227),(1723,824246153319137418),(1724,8264843959342521901081),(1725,1414224295265525786),(1726,623992812456861762415530049690),(1727,623996741465626866982448414752),(1728,103916332540050),(1729,720663362090942603),(1730,927828394320977935),(1731,13577312602188029493265),(1732,279803768576604378913216659487),(1733,8264843975289668640829),(1734,87421443301514),(1735,1013412731167154326),(1736,7600896314770914394139),(1737,8855274911783164182555),(1738,12987070831177165439005),(1739,1085496717980573866),(1740,12322934001327489499150),(1741,8855365002462174257199),(1742,7600923336362504347663),(1743,788217906391597191),(1744,824254950418817166),(1745,950361788238839958),(1746,56826413423925238221193362),(1747,842269349062525062),(1748,111225787599529898595065903),(1749,96722736381154319414001696),(1750,846779546095444141),(1751,864790096045736000),(1752,7084337941660231131200),(1753,842260551761551502),(1754,7084391984856363483200),(1755,1026919682631098536),(1756,8523413693231168536710),(1757,102816753819818),(1758,101716571013289),(1759,87421443252359),(1760,127008760971335),(1761,824250002012627091),(1762,6862977020473640075402),(1763,842269349196808334),(1764,127006881923177),(1766,1135026963334570077),(1767,4401815256244570643064535781703824),(1768,69521278376644494559953030),(1769,6863013050369096958087),(1770,1139513521673158810),(1771,12322906976431257542726),(1772,12322906976431257542670),(1773,968361891486474387),(1774,968370137823658119),(1775,968374537145409671),(1776,75264155684704447117074579),(1777,7932924197847889485967),(1778,11585118260681968443421),(1779,986391685037899935),(1780,510083890325488161882828259462),(1781,119861197004935),(1782,8043753311868604825746),(1783,127008760971369),(1784,56826413423925238221193367),(1785,833262699832221838),(1786,596756014607177867081553330315),(1787,8855491084563197567006),(1788,65289927304997658451706002),(1789,1040455770549117063),(1790,1026944424327389329),(1791,96768768532615),(1792,990912328102027403),(1793,1058466873409249419),(1794,1117012560865632285),(1795,12987016787981905813536),(1796,5111773867565884211597695115280524),(1797,12765628834750780792858),(1798,990912328639144093),(1799,8523422706478744264861),(1800,131957033476281),(1801,23878683284360327426474001),(1802,9298167939323516395550),(1803,1062978719373934731),(1804,1121524412602171542),(1805,828762946549137542),(1806,7600923328665922953231),(1807,1013423729169260689),(1808,70428415436174596618125454),(1809,1080981022584717456),(1810,279806791223248854758038175773),(1811,96768768655499),(1812,134704805863570),(1813,837770698043064486),(1814,86446682316374399376424982),(1815,10603724830),(1816,941344690761965702),(1817,279807093454708262015361998880),(1818,7932942225441410891910),(1819,8634058125027780444298),(1820,6936818041062713122950),(1821,9298167934925336166493),(1822,1080977172481187921),(1824,869294795721678993),(1825,34156139369260889183739936),(1826,837756402579759239),(1827,37783211921949165929889821),(1828,8670996655768945770638),(1829,12282224791),(1830,981899631557959818),(1831,968376736571383955),(1832,100949475383920686996774982),(1833,11843372707404541820988),(1834,309519165923789306371401580573),(1835,824246703410618515),(1836,7084252339176946802713),(1837,96768768565387),(1838,9150666051479267508390),(1840,788217906391654539),(1841,824246703410593945),(1842,76472970648196653763477643),(1843,13355924648408021327914),(1844,6752296548333794738314),(1845,8265069165717538734161),(1846,58035339135439730027274273),(1847,626466576730762747728709083290),(1848,8412526041763293757582),(1849,57128054056024804384047118),(1850,136351522848936),(1851,6936818045460759527558),(1852,542283328886042039363768082571),(1853,62266173752288553118916752),(1854,1058442681200779430),(1855,7600770212331275804806),(1856,1121514516997619865),(1857,8412728729038313152669),(1858,124806650757288),(1859,8412557571359201657000),(1860,842258351797813276),(1861,138554908500148),(1862,986399381686542483),(1863,6936818044912480411754),(1864,1012654900665982928595003260938),(1865,990912328102273181),(1866,68915671624569631903293594),(1867,6899906541816393212043),(1868,34155991763780352463994912),(1870,6899798441129537486876),(1871,1085496716705276043),(1872,9298240006267967332527),(1873,68915671629080378624761991),(1874,13023964328121953026096),(1875,9298140877039728304144),(1876,343044507239979073989135290770696922464286),(1877,55616380669045303061651592),(1878,101167351849095),(1879,824254950485975175),(1880,1139531116342124698),(1881,309519165923766788373264859153),(1882,1058470169125691562),(1883,1135036313881682090),(1884,8855148803289835233310),(1885,824246152782233734),(1886,968375087236792467),(1887,1040432681274720431),(1888,69823878640316744065187990),(1889,968375087236694151),(1890,8523364137141049614495),(1891,8375664084311025746090),(1892,9298239962829606625341),(1893,986388934379659398),(1894,1053941280395296874),(1895,846779546028318867),(1896,41874860519019935651773517105002102798),(1898,8855419025868774957083),(1899,86446239585456102966550542),(1900,1053968760601698347),(1901,55314223010125689078906904),(1902,96218407903275),(1903,1058470171944280203),(1904,1008893188151312417),(1905,225322920576877649162462814222),(1906,56825306493165181198278796),(1907,1135043456008986717),(1908,126455918198952),(1909,279803768724178326555694850080),(1910,279803768724178316658479456278),(1911,1139539913039011979),(1912,11806425149670160719904),(1913,1585388571379499040),(1914,842273747041992851),(1915,197919140020263),(1916,8265069139324829949967),(1917,23878056036510077672480790),(1918,41875225666782005104206695762565955729),(1919,1035933478015475745),(1920,8855301948225745174700),(1921,58034269170230913495998497),(1922,118761685672083),(1923,792357796324581029851909455904),(1924,2072790),(1925,10551749296938616569873),(1926,936862535503716491),(1927,122408351372412926619615298),(1928,309517351944682983435171766286),(1929,1072111387911702669827462397966),(1930,792357796324418850233786949664),(1931,7932924206644854997131),(1932,123315045737123898500644930),(1933,6490995067491484467534683984748576),(1934,6493974569610130817105),(1935,8080601748622762098766),(1936,66498483964537087903039633),(1937,111234162421339913628229664),(1938,66498779112442267255906444),(1939,66196547657538609962229900),(1940,55617266144289887205113992),(1941,1085468127255675049),(1942,1044962121572728967),(1943,2914887322415409610766),(1944,737839769391406242160554893322),(1945,1135033556444880987),(1946,940910601039015841510602686524),(1947,66496823744058005826723980),(1948,11843318655411913613344),(1949,65289853400915678606860424),(1950,9298239982621621100591),(1951,1080962878159519856),(1952,9298212975316300472413),(1953,41875144472763757057525538908229812372),(1954,542274563620424977697719017606),(1955,69521019991610430659412102),(1956,1026919682966642856),(1957,10551803340134145040398),(1958,8892357580805170086086),(1959,1117021362930966571),(1960,9298023790046486437952),(1961,7600896314764337471503),(1962,8486466158036507517062),(1963,8855491099955487432747),(1964,41875550224941885146564326238527291406),(1965,1008889889078911009),(1966,47153494035810483368894497),(1967,1031429878388105249),(1969,711652310518341665),(1970,711654513232846881),(1971,986402128519151755),(1972,871585959134110393705056444448),(1973,864792845563011136),(1974,9298086840441269624910),(1975,9298239962829606887517),(1976,1117005960439914511),(1977,7637740263871517638790),(1978,842270998598467723),(1979,936862535571259531),(1980,9298023790048297885727),(1981,9298240005716868702286),(1982,8855139800492855271457),(1983,465519862336850895076083253388),(1984,96218408640561),(1985,8670987646369057202315),(1986,626468390119366052937771147402),(1987,986403780672282771),(1988,8634067138824709456011),(1989,9298140900131283918875),(1990,65289853522512868277403784),(1991,74960485190077466081837190),(1992,708167595791243854139286085654),(1993,9150593986187239162008),(1994,1022435325195247754),(1995,7932924208843878195342),(1996,8117553796212875042955),(1997,8117553800062038524103),(1998,990912328303599755),(1999,990912328505090187),(2000,8523368657784717525126),(2001,13577312604388730609711),(2002,777488611213829415970521333810),(2004,68917073739273562312286415),(2005,38884381549102805915778324874065657998),(2006,571993284664942018605995933830),(2007,986405980031377547),(2008,8671010164919097753807),(2009,1013429227600117964),(2010,70730683838633239379574991),(2011,702645114417717281),(2012,968370137823649937),(2013,995411526864330902),(2014,118761685377159),(2015,8855121781696299016225),(2016,74962256293718157952106630),(2017,96722551936197495259258912),(2018,515044717463179285298995609736),(2019,114852565058373786924490781),(2020,44131105699797613446176793),(2021,69520134529876093897367686),(2022,954879131560116373),(2023,1058470171273437386),(2024,711654512695713825),(2025,12765561280206010277919),(2026,27808651527885493341773846),(2027,29319845682389375690997777),(2028,97019654687312215718232095),(2029,29319845682366284873023505),(2030,1035907086716248113),(2031,8855419053355559501905),(2032,109412398870107956041179215),(2033,856720401243413320762238025787),(2034,65289927079803932852248712),(2035,8855364983771751915550),(2036,309519165923766780676683456544),(2037,968376734893449369),(2038,827016490425324027076103684110),(2039,2676407954373901273142401584181868917801877534),(2040,7600900817820719300686),(2041,15827815375333176762400),(2042,1058467422225785007),(2043,1135033015212941530),(2044,10551893430268634284049),(2045,71032767692543465094471831),(2046,64986515114354248252702858),(2047,1117015863493926945),(2048,1008906382692851745),(2049,8782758775111743610178588656271382),(2050,96768432914478),(2051,58034379909235001332031552),(2052,7084198277837396107289),(2053,581900130816564151434351984796),(2055,8523382168583667310797),(2056,616563963442885807079053992070),(2057,66496823744058005491163275),(2059,123314123386405014953541657),(2060,264946674421302480245042307086),(2061,96722588789153246367678496),(2062,968375087236817043),(2063,972895731307700371),(2064,15200626076826045120544),(2065,12322785372643577421855),(2066,12986944727088460570656),(2067,673473537104535523494402834440),(2068,8855446076609906958536),(2069,14020520895449146466411),(2070,1012654900665982928595003195398),(2071,68916852234211894783967389),(2072,837770147884556457),(2073,50475051297868320851886094),(2074,8377647825138995449960361045000223),(2075,842260552030011537),(2076,3874140545991747928098),(2077,75264487744112170787610774),(2078,37887237359087562859652910133361606792),(2079,37887480728195765903539943364824760456),(2081,623994324093756131316914692244),(2082,66496823753066854013345931),(2083,23879015370789649801011226),(2084,96718677764131256539545629),(2085,129204025663563),(2088,1058466323519627465),(2089,990912328102273183),(2090,12765709902292852555850),(2091,62568515887658852229988495),(2092,1661872248266997774),(2093,6899911046515867697290),(2094,309519165923762285324668370958),(2095,1121496924475957398),(2096,1040455772025577647),(2097,56524034363536096271450254),(2098,7932964730244871307328),(2099,7674696810111240904840),(2100,1360182748199043086),(2101,8080610766818475344011),(2102,344403642784541989143871934271339628847118),(2103,1414190210337841178),(2104,27506087995559712257204238),(2105,806231754541260942),(2106,76472970648196653763518603),(2107,1292566082363932698),(2108,34155991687204313848209440),(2109,13577312604387119996945),(2111,1058466323049865370),(2112,68009641239055374371422353),(2113,326707630253518696933628729457309870325900),(2114,12987070831177367224352),(2115,458071970269077539887304269856),(2116,1080969475833340078),(2117,1860004240370647054),(2118,12987016787981905428497),(2119,370271082025994422952588069712677409267726),(2120,12987016787981637378080),(2121,1040445325121503367),(2122,7674777888649905578151),(2123,819742000109854737),(2124,123314603015258981840576578),(2125,11806208973589243486237),(2127,2072806),(2129,8855405529915917942896),(2131,8523413676186657964167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b207fc6231435 0x30b407f8c011b16 0x77c5c38b31179a 0x183c0aa80f903e2) (w 0x5640b885f50c32 0x18143c887850f1e 0x3d7c52440f98d62 0x1b5407c8a2c81ff)) (q (w 0x1d8a07cc04b17ae 0x2e743af87610be2 0x12c3c2878f073a 0x60e72587911646) (w 0x25418783090215 0x2f3457081df1d2a 0x28b20d8c6c10492 0x14ac70684cb0b8a))) (q (q (w 0x1ba437389571a0a 0x12c3c28e95186e 0x1e443c781b10d82 0x2e2c7358a4e839f) (w 0x400c431856d043b 0x135e07e8d851da2 0xa622f5c5092051 0x17ac088810f033a)) (q (w 0xd8c044851309ae 0x114c0e78d291a4e 0x1e143c68159089e 0x38c0d88b230096) (w 0xe7472587910f1e 0x15fc39d8f06833b 0x73e085810d070e 0x3c1c7038e6b0e75)))) (q (q (q (w 0x106c14c81cf01fa 0x21e40128f1b02e2 0x1fe45438b21106a 0x77c5988ea90466) (w 0x6740db81f100ee 0x2c0ac86d90362 0x12c3c2878f073a 0x1e3472587911646)) (q (w 0x3e43b7419d81c6 0xf141e580e3033a 0x1e341ce83fd07f2 0x38e0c18b231c96) (w 0x16c18887ef1795 0x2b841dc80fd1b0a 0x38547f740f98096 0x25044a3893d12aa))) (q (q (w 0x2144525419d92a2 0x6760ce8a691436 0x6741248efd1799 0x1864307815501f2) (w 0x181473c8a2d02e2 0x2c0ac876f0da2 0x2b8207cc2cf0096 0x28b20cec2490216)) (q (w 0x8b42d984c5197a 0x21c03c807f021e 0x34e20e7c00b09ce 0x36140d087ef1156) (w 0xc240ce81cf01fa 0x227c37486e7061e 0x3e436c86c10ece 0xcb419b8079010e))))) (q (q (q (q (w 0xc4c03f8441088e 0x2c8c025818301c6 0xf2c3c8878f0f0a 0xff41fc8159078a) (w 0x38e725878d073a 0x29b434c83931d49 0x299c5348a4b13e6 0x2b947998a4a81f3)) (q (w 0x15f42bf86e701f2 0x21c5b38d4d113e 0x1fc223832d066e 0x38c3c6839d078a) (w 0x2c8c02587850f1e 0x920c1c6c10f22 0xb3c07c819d9a96 0x27b47f48a4c8343))) (q (q (w 0x27ca0e7ca4f1802 0x234c69e802509ba 0xc3e2bf85951fd2 0x352c20d87e30831) (w 0x34f4281802502e2 0x27dc57a88e50182 0x1066005815912a2 0x299c20dc4dd0049)) (q (w 0x29b226bc8e31a7a 0xc3c4748d3d0836 0x73c20c859509ae 0x15fc607844f08a6) (w 0x29b220cc2cf0342 0x77c59844d7833a 0x1c4453345eb83e2 0x2c8401287371a96)))) (q (q (q (w 0xb3c1c98ef11076 0x11f623e8e928be3 0x188e3268f5113d6 0x17c4520847d1259) (w 0x193432986630c46 0x293c2f889ec88fb 0x17ac227845308fa 0x2c167841909ae)) (q (w 0x1e4402587850f1e 0xd9422744198db2 0x1b9c2be889f00fa 0x1c2c36986b10d8e) (w 0x1b040c184190a66 0xff41fc83c50796 0x38c725878d073a 0x106c36a41839646))) (q (q (w 0xff429986d30d62 0x10660c180e3073a 0x22404d80950b79 0x16a20dca830af2) (w 0x28b4188817101ca 0x3a5420d80c10772 0x16e3c8878f0016 0x2240608aad0341)) (q (w 0x349c5988363039e 0x38c1ce83f900b6 0x2c8c3c8804b0f1e 0xb3c36887850f1a) (w 0x114c1fe81830832 0x3a2c60f405b8886 0x73e3c28c5f1aea 0xe4c329830f16f1)))))) (q (q (q (q (q (w 0x29745248a5913e2 0x73c02d830f9476 0x1e3c1ce83f9078a 0x106416784d70306) (w 0x1e443c28b230096 0x114c1fe878d01c6 0x2a5c7e18a6880b7 0x1c4452043119182)) (q (w 0x1ddc2e58f410ca6 0x1dbc3ac83110ef2 0x14c4293830f0c42 0xfe41e5845300b6) (w 0x1b443c7839d0016 0x106416784d70306 0x1e443c28b230096 0xff43c68e4b01c6))) (q (q (w 0x17ac2bf81a080b7 0x2cc407c41a1981e 0x15fc2fb876f1c12 0x2d9c2be879d039e) (w 0x113c03f8079010e 0x1b4400583f9078a 0x10640d08183059e 0x1e3c3c28b230096)) (q (w 0xe743c680e30f22 0x110402d407987fa 0x2a043b7405b80f2 0x14c43b183f31fee) (w 0x6c420d83070336 0x1e341fc844108ea 0x77c1248b230f0a 0x2b8404a80e30182)))) (q (q (q (w 0x392c3c7805b179a 0x1a1203cc39d0f22 0x15640b885ef0676 0x3dfc10f832d16ce) (w 0x1e42278ced044a 0x2f3457081df012a 0x1e14591805b0492 0xf141e587910f1e)) (q (w 0x16e0718e4b073a 0x1e66a58d5f1755 0x142a071cb871ac9 0x28c204bc00b012e) (w 0xccc38340f99dd6 0x66e28b88ca8307 0x27d20d0cd351495 0x1cd479e83930e22))) (q (q (w 0x411c02541b18e76 0xc3e2c6856e839f 0x24ba188c4f52071 0xe4c238892d0f1a) (w 0xb4416d8a8b1b6e 0x36da19dc31308a6 0x8c21b1c2ff16da 0x5f47348d6b066a)) (q (w 0x8c47aa439d81b6 0x15442bd43b98106 0x2bfc4a343f38afa 0x177a20cca4f14f6) (w 0x10ec20dcfd30e9e 0x1fd4414804907be 0x11f63298ad9039a 0x101a26bc6cb18b1))))) (q (q (q (q (w 0x148c2bb44f580b6 0x100627a84008a17 0x91a27ac0111f09 0x171468840d781ae) (w 0x5e412345278982 0x132c6188cdc8bdf 0xb6421084008be3 0x16942e28bee85b3)) (q (w 0x1b0c1ad46219bfa 0x188e69e820486b7 0x2f32339c3931ead 0x93446946879d62) (w 0x1b4e7e88919127a 0x3a72374c60d1f65 0xcbc6cb473583d2 0x1d7e006878a8e9f))) (q (q (w 0x18fa253c1d3094d 0x34697463f9db6 0xece1d98cd68ec3 0x42023b1c2752089) (w 0x8447c4478b851e 0x1f8e25f8ad68423 0x23a471c01119c1 0xb0c04b408f852a)) (q (w 0x149e2648526812f 0x341a51dc25b1fb5 0x93c56d4a7b8542 0xee603e83b895af) (w 0x3d12311c00b0c45 0x440b14adb83d2 0x104e1ca841282c7 0x12923f1c4c30fc5)))) (q (q (q (w 0x2c1dc423b8476 0x22c60bb88b08773 0x1012572c1712075 0x2a3411a44058a1a) (w 0x4242286c0ab0722 0x2ec0254a8d8c0a 0x230e0ec88c295eb 0x347a591c1f11ee9)) (q (w 0x35a426e800b0f42 0xafa5bccd531a96 0x2e4e635807f1f7a 0x239226bc50309ad) (w 0x1c446894503815e 0x192432c891691cb 0x2e76316864d0cc6 0x2f2e03e80810459))) (q (q (w 0x2fbe0bf8177057d 0x30067b28d7911fd 0x308a60fcf430445 0x12a573cae70612) (w 0x215c31a4c2d97c2 0x23a405488da90af 0x8d261bc8d111a6 0x310a0dfced7037e)) (q (w 0x4406f4c4385fa 0xca41c24c49801a 0x312e0528d850096 0x312c627c0bb1859) (w 0x3ffc4fc4c4b814a 0x266c33f8c3899af 0x23745c58c3699c3 0x30de1cf81209717))))))) (q (q (q (q (q (q (w 0x24f44a8839b1191 0x34be0b28eaa9a0f 0x251a69cc5d51fc9 0x194c5114d3d9df2) (w 0x254405d8a1e9abf 0x35d60b281389ad7 0xd3c48b846513c5 0x357e6af8a12869f)) (q (w 0xe121d3c3a71969 0x9d455a4cb5a0ae 0x1cdc2c48f7a9af3 0x116c08d4d858e76) (w 0x1c141ad870c8237 0x7ac0f384ba86b7 0x194c3c389fa9b17 0x27b413288dc9b2f))) (q (q (w 0x279a132c6371246 0x277a31bc9f70b12 0xcd46284dcb8b12 0x1a6c2c28f1898a3) (w 0x1bdc3bb4e098d2e 0x3c6237bc3df1126 0x381c848869509ee 0x20d41c98589206a)) (q (w 0x116c778883d1652 0x1bc1a08a7a9c7f 0xd2a1a0c43b0872 0x3ddc5dc434b89e6) (w 0x254a72fc4d31702 0x51c4054e6b8f1e 0x1dec5c1843c9017 0x233c66c89c29707)))) (q (q (q (w 0x6b266cc9c5122a 0x112a1f7c1b307de 0x313a35ec44f0d7a 0x9644674c4f814a) (w 0xb6c2004e799362 0x2544127892c9d17 0x3a762c6907a9d37 0x33fa752c3930e71)) (q (w 0x2047d04bbf977e 0x33fe4c183d70af6 0x1a5a0b6c42302d9 0x125c24a86990696) (w 0x2a1c3f6883510f2 0x26ea1a5c4590fea 0x2ac56b89ed011a 0x293c4918947072a))) (q (q (w 0x21e46ca8a769d53 0x3d2c5fd8a870b2a 0x38ba755c0ab037a 0x3aac75c89551986) (w 0x22f43df4eab81d2 0x1940498373046e 0x1f245fd8b0d1586 0x2ac44287190e2e)) (q (w 0x243c34483950e46 0x25d448689311236 0x326c7548eab125a 0x13cc63c48bd81d2) (w 0xc5450585d90b22 0x423436d87790d32 0x117c3318b51087a 0x1fd41ef8829037a))))) (q (q (q (q (w 0x2ac7a58a8710f2 0x197c27b806c89e7 0x423439d8adf20de 0x29dc2ca83950826) (w 0xadc43c84f3141e 0x1fe454388291642 0x2ac0de8f4b0fea 0x16545978e2e8827)) (q (w 0x3ae44aa89510cc6 0x1ee2209c0e90826 0x409c00f80290642 0x30d41b98237046a) (w 0xe545868ac30f9a 0xacc36e43218156 0x3c3c4468ef705f6 0x22ac846873b09ee))) (q (q (w 0xe540558321110a 0x24c448d8925121e 0x104c4968975121a 0x3a464d8ea9117a) (w 0x210c0c590268567 0x1fcc41084f70f96 0x2ac1ca837315fe 0x1f3461a908e8317)) (q (w 0x223477b873b1156 0xbee78c8f0f0f7a 0x13dc27c8ac50e75 0x246404689148643) (w 0xbec846888505ee 0xc8448789251236 0x62a17dc3950156 0x2ca4810908d0cba)))) (q (q (q (w 0xbec1b988211542 0x2ac1ca89251236 0xdc454987be8317 0x1c5c0328b0d0126) (w 0x2fec44287190e22 0x62c34487230f92 0x243449883950156 0x196074892d12ea)) (q (w 0x2ca4846820301e5 0x14320c5c5950f96 0x2cac80d42fb84b2 0x23da279c6970827) (w 0x13e647588ff04d2 0x42322c8c2611245 0x132a2eccb290c9a 0x10f236dcb6320a2))) (q (q (w 0xcbc1b147b998ca 0x6a46f08bc68f7b 0x1d4473347bf9f42 0x145c02488930c66) (w 0xdd480389e7103a 0x238c19e89fb0f7e 0x12c3de89f5059e 0x173c168837b1046)) (q (w 0xc4c03f82a71c9e 0x37ac052824113e2 0x1efe123862d1362 0x2eec4f6861513f1) (w 0x27ac28b90071fae 0x3aca3e4c9f50492 0x27e43c689f701fa 0x414c56d864d08a6)))))) (q (q (q (q (q (w 0xb0c73289fb0f92 0x5f4052824113e2 0xdc25d808113ea 0x234c6d8804b164a) (w 0x208e5748ef51bc6 0x114410a877f1a4d 0x5f4120905315b6 0x8565748081006e)) (q (w 0x1f2416d8e6513f5 0x234c41182151ba2 0x2c946f182e70096 0xdc77a84bb1b62) (w 0x2940be824113e2 0x3dac83a477f95d2 0x37ac3e484bb13f6 0x12c052817d13e2))) (q (q (w 0x378c4698b251b62 0x108c3c7829c8f93 0x1f247b5902f13f2 0x1dfc0c484071bc6) (w 0x5f41208ae913e2 0x3ef404084ba8eff 0x40bc1b28dcf0e16 0x27c4743832f089e)) (q (w 0x10241208f6b078a 0x5f40c48de3080e 0x3dac74347c995d2 0x12ec2278081167a) (w 0x1f244f58deb0f7e 0x27c40c48409080e 0x3b023e4c17d15d2 0x2046e8870b06ca)))) (q (q (q (w 0xfdc59284bb0ace 0x1efc228844f0796 0xdc0be89f113d6 0x22d2411cae90f92) (w 0x1fc04082151672 0x85641187c915d2 0x393c1e587bd08a1 0x1f2401b82150976)) (q (w 0x89a10acae913e2 0x2f1c0aa85f10cee 0x3ab40d48dcf0bc6 0x378c25d8b93195e) (w 0xf1422082c306b2 0x2d844598c6b0796 0x1dfc03f87bf13d6 0x5f45748241042a))) (q (q (w 0x170c2e8421593e2 0x382c319802700d2 0x8459f8dd90ad6 0x167438640278a2e) (w 0x39e449c40698e0a 0x167629988cc86b3 0x2a7a2f8cfa109ba 0x8fa3bfc6cf0ece)) (q (w 0x8923dec0c302ce 0x2540aa83f187e2 0x1bfc09347bf8022 0x27a237fc08d0492) (w 0x5e406b47c9811a 0xe4405582f69047 0x2a4e0f68822917b 0xd47568e191841))))) (q (q (q (q (w 0x21d45f58b8d0e86 0x14bc61782e309c2 0x2b162f181ac953f 0x2ce653684651251) (w 0x22f25a8c7690801 0x2384503897f14aa 0x102c2004b61929a 0x10241868e869727)) (q (w 0x254a610c6c1080e 0x1212617c90904aa 0x14745364c65a0ce 0x281c52a8a4b13b6) (w 0x195c54f82ce98d7 0x2c7ca86ee953f 0x2a7e54f80250cae 0x31e661f8a89151d))) (q (q (w 0x2692657c00d1ba5 0x2dea6d8c0250c2a 0x26940124b7b806a 0x2a5c6b64dcf8c0a) (w 0x1a6c3c2888514da 0x2ab447089db1b9e 0x22126b6ca9f0f1a 0x173434d8a9316c2)) (q (w 0x5fc5e08d3f0c0a 0x2ab46b68025134a 0x2a4e54f878d001a 0x295c6188abf0a15) (w 0x5fc26f8d3f0dde 0x2a4c0638a9f134a 0x15ea063ca9f145a 0x137c58d8041020e)))) (q (q (q (w 0xe0c01289a502fe 0x1e346d880d905ba 0x36c40638a4a8083 0x10654f80410096) (w 0x1040468a9f13e5 0x9430e89a48083 0x1066d880410dfe 0x27da063c4151e51)) (q (w 0x41e4f688d30d12 0x31da26fc5e91589 0x5fc5e0450b8726 0x2c0698fca8dff) (w 0x4a421189529527 0x2f3412586170492 0x2f343c780fb011a 0x1e3c07d4129811a))) (q (q (w 0x36b207dc08d179a 0x114c1a7804b070e 0x2a7e24a8f150932 0x3f422784530035) (w 0x2cd405e807f0096 0x29401b824910a6 0x24643c682470482 0x247a562c2d10f22)) (q (w 0x100456287350476 0xb8c4944ac580b6 0x34d457a8234966b 0x944428dd11586) (w 0x214c0f885eb1c0e 0x24b4491891d166a 0x243402d84010f1a 0x1e443c78ac5179a)))))))) (q (q (q (q (q (q (q (w 0x24a25b0c1b70f0a 0x2142be802509ba 0x2d84020885300fa 0x2ec55c891c96c3) (w 0x114c00d891f014a 0x12c1968393089e 0xb8c69a8ec110a6 0x16c1688919124e)) (q (w 0x1e34496840116c2 0xf2c5628bcd121a 0x2b1649487910f1e 0x9245e68b7104c9) (w 0xcc40258c3b0676 0xd5c22882c50592 0x24643c2878f124e 0x2b1458284010f22))) (q (q (w 0x1624607891c8677 0x17ac6758b058afe 0x6dc39a8e6d1d12 0x248c3c887850676) (w 0x5643c6892d0f1e 0x100456284030076 0x214c727891e8677 0x2b14201803b0676)) (q (w 0x3af448f433b8802 0x24a430284f28bd7 0x248c2f5891f1e0a 0xd3c3c6892d0f1e) (w 0x1e1419d87911232 0x9240ca8bcc89e7 0x1e143c78e3b09e6 0x13ce6798c450f22)))) (q (q (q (w 0x91455a807d10a5 0x1e3c1248bcd04ca 0x396c70d45eb8f22 0x3bc41c3804b05ba) (w 0x2aac41a85eb092e 0x100c20383bf0876 0x24641a7878d125a 0x1e1419d89170f22)) (q (w 0x12a2f5c1b709e6 0x125c77883871cb6 0x24340be891e8e6b 0x1cd441a8a870466) (w 0xd3c3c6892d10a6 0x1e1419d87911232 0x17ac0ac81b709e6 0x2b160bc8e448e6b))) (q (q (w 0x1cd45e6826f0c7d 0x1e3c49185eb158a 0x17ae19d87911232 0x2f341378e6309f1) (w 0x33c025463f8492 0xdc1cd88530036 0x91c46382d1014a 0x398c0b4827b080e)) (q (w 0xcec1a7878d125a 0x17ac31f84f30f0a 0x1e3c3c889231232 0x2f4574891e82d3) (w 0x1cd62f584f310a6 0x247a2f7cead0bdd 0x17bc39a829d094a 0x1e3c3c885eb02d2))))) (q (q (q (q (w 0x24ac6be892082d3 0x25d41cd83530152 0x24b43c78923118e 0x24643c289310f1a) (w 0x38fc02544a58f22 0x129406080bf123a 0x243c492808100fe 0x24b43c789231236)) (q (w 0x24643c289310f1a 0x20e402544a58f22 0x2cc47f4889d0bdf 0x1c2c346892b1242) (w 0x24b404483670132 0x1e141a789310f1a 0x18fc0b4890d094a 0x1e3c3c889231232))) (q (q (w 0x22619d89170bd6 0x3afc80d83bf15e5 0xd3c3c6892d1252 0x248c48c863f0f0a) (w 0x245c2f5878f0f22 0x248204cc3130676 0x38fc44e891d1a9a 0x22404c804b0726)) (q (w 0x246c4878925124e 0xd3c498878d125a 0x5a448684a50f0a 0x1e4449189190c7e) (w 0xcec48b85eb0f1e 0x38fc44e8afa8113 0x243c49283930a3a 0x24c43c6892d1236)))) (q (q (q (w 0xcec48b8785069e 0x248c48c85eb0c7e 0x5a4486878f0f22 0x12c11889288133) (w 0x129404480870132 0x246431f8169121a 0x17ac3c787911246 0x1922044c33b122e)) (q (w 0x248441e85350bb2 0xd4c44e8c971256 0x22446389750736 0xd3c498878d125a) (w 0x18fc19d89170f0a 0x1e4449189190bd6 0x2260b4890d0f1e 0xb74203817f123d))) (q (q (w 0x10448e8e3f0096 0x5a4486808910a6 0x245c27985eb0c7e 0x246c48789250676) (w 0x1e34496878f1246 0x1e4448c87851262 0x247c2668d0c8113 0x248c8488a7f0c0a)) (q (w 0x2663c6892d0f1e 0x9241378b0709f1 0xcee6a2891e82d3 0xd9e2788d271011) (w 0x16244ba8d011239 0x13e2252c92d0afe 0x9945e6826f1b7e 0x226044891489e7)))))) (q (q (q (q (q (w 0x9245e6872904c9 0x13e405e87d28bb3 0x9245e6826f04ca 0x1e443c785d88bd7) (w 0xe1c1c990048bb3 0x248c2f5891e8c7f 0x17ae3c889190f1e 0x24b43c78b051245)) (q (w 0xd14463468d8f1a 0xe1c1cd804b122e 0x24b424c8f15187e 0x24643c289310f1a) (w 0x1ca6044840b0f22 0x24742bf8f0d12e9 0x20f45948e070d32 0x1e3c49185eb0e52))) (q (q (w 0x24722f5c78d125a 0x2ca470386991036 0x11ac1378a9f107a 0x108c20b842111d6) (w 0x24b43c789230f0a 0x102c3c889190f1a 0xa7419d47358112 0x26ac06a80c910a6)) (q (w 0x249c235842d05fe 0xcee04487910f1e 0x2452216c7351229 0x1f4e0448735882e) (w 0x11ac48e8f39153d 0x248c3c284210082 0x24643c6892d0f1e 0x2454044840b0f22)))) (q (q (q (w 0x1e3c5e687d31037 0x24aa41cc42d0f22 0x2cf41ef889d9742 0x2a7c767883708a6) (w 0x1e14498878d125a 0x2f34044840b1232 0x214c3c8878f085a 0x2452216c5eb1072)) (q (w 0x1f4c216846b0842 0x2cf444e442d8112 0xc4c62084530916 0x15fc2bc80a506e2) (w 0x2a841ef8b290d32 0x247441a8837107a 0x1e3c4918eeb1596 0x22420587851262))) (q (q (w 0x12c3c889190726 0x10b63c6892d085a 0x248c21681691799 0x10b63c889190f1e) (w 0x10b442984f31035 0x1e4448c878f1246 0x10b604487350bd6 0x29406683710095)) (q (w 0x1ccc38585790626 0x1c3c48e857f12ea 0x1dec70386991256 0x2a841ef8b291742) (w 0x125441a8837107a 0x1e34496878f1246 0xd3c044840b1262 0x1e1421687911232))))) (q (q (q (q (w 0x13e42118914885b 0x1e3c491842d04de 0x10b604487911232 0x99427986b710a5) (w 0x1e4448c8249179a 0x248c3c28dcd135a 0x17ae216864d0f1e 0x1022399cab51229)) (q (w 0x1ccc11c8915166a 0x20d4555843b077e 0x23ac1a789171972 0x1e4448c8dbf20a6) (w 0x19240db80890816 0x1e146e689ad10a6 0x10b4326878f1246 0x2a1c62782348473))) (q (q (w 0x3c48e8a9f106a 0x249c20b84210082 0x102c3c889190f1a 0x214c2f581b70112) (w 0x26b411c81f3121a 0x248c3c28dcd0c92 0x2454216864d0f1e 0x1f7480b815e8473)) (q (w 0x8c08f80090f56 0x8d4119843b1546 0x20f45438aab1652 0xd3c48b8729106a) (w 0x7ac0f8868d121a 0x246c487892500c2 0x24c433087911232 0x1e146e68649036e)))) (q (q (q (w 0x10b4326878f1246 0x1c3c45d40098bd6 0x245c21e83130e16 0x373432481b7069e) (w 0x2aac4ba842d0c9a 0x2c84149892b106a 0x102c1cd84991076 0x1e4448c85eb0112)) (q (w 0x8e446387851262 0x24b43c789230012 0x10448e411f8f1a 0x414c4868c67122a) (w 0x126441a8a87023e 0x214c11c88c70736 0x26b40db85eb0012 0x10b43268dcd0c92))) (q (q (w 0x1e34496878f1246 0x102c3c889190f0a 0xbfc23540098112 0x247a08fcbe11356) (w 0x1dac64786411856 0x302a11cc0090112 0x7bc4908b31187a 0x1e3c491823910a6)) (q (w 0x21428987851262 0x17f448f42398012 0x2243b5812d026a 0x10b6252891e85ff) (w 0x21411c82ff10a6 0x243c6878f1246 0x1e3c21689228473 0xc8c61542ff8f1a))))))) (q (q (q (q (q (q (w 0x1dac48e891f0082 0x1e140448b6d06ae 0x12a191c7910472 0x231c05280bb023e) (w 0xbfc1918c6f1196 0x24340048513124e 0x24b4044823916da 0x2cc440d411f8f1a)) (q (w 0x2db43c2878f023e 0x37ca08fc0890472 0xe1c025846b014a 0x126478a8a9f046a) (w 0x1e143c68a971586 0x22420587911232 0x20d4052908a85ff 0x1bea191ca9f1b8e))) (q (q (w 0xd9c227892b0626 0x1e3449683230916 0x1e4448c87851262 0x226400485130816) (w 0x22411c8b6d05fe 0xf2c48a4323921a 0x2474298885306cf 0x20d454382350176)) (q (w 0x2484191804b1596 0x47c17f88731816 0x243411c8b6d06ae 0x1e34496878f1246) (w 0x1e4448c87851262 0x2428980890816 0x32c14988c6823f 0x2946cc891d15f6)))) (q (q (q (w 0x16c48a42398a26 0x7b41ab8239048e 0x2cfc5908c0b1242 0x248c41a883b0042) (w 0x24c43c6892d0f1e 0x144c3c889190f0a 0xcec02542398012 0x8e478a8a9f0e52)) (q (w 0x1e4448c87850f1a 0x1cd408f80890816 0x5a4429411f8112 0x248c5e684f30bb2) (w 0x243c889190f1e 0xcec06a8dc682d3 0x5a408f81b716da 0x26448e42398112))) (q (q (w 0x8459489150082 0x12c5658835107a 0x1e3449688530472 0x22420587911232) (w 0x2660b480090a26 0x2db43c2836706ad 0x2240b4811f036e 0x67c21742398f22)) (q (w 0x90c123848b00b6 0x2640438081089e 0x1e141ab80090472 0x5a408f81b716da) (w 0x25a04cc7910112 0x231c48a84230532 0xd746e3804b00ca 0x21c040844f0916))))) (q (q (q (q (w 0x1e143c6878f1246 0x2db421a80090f22 0x2240b4811f036e 0x312c6cc40658132) (w 0x10441a891d0042 0xfdc2358853153e 0x1e3c49184210796 0x102c48c878d125a)) (q (w 0x1e141ab80090a26 0x5a408f81b716da 0x26448687910112 0x3262032c91500ca) (w 0x133448f8d1f17de 0x1dac3c6892d14fe 0x108423580090a26 0x32e441a8021082e))) (q (q (w 0x248c48a842311d6 0xd3c044840b0f1e 0x1e143c8891900ca 0x944d38928812f) (w 0x25c48e804110a6 0x226044876b122a 0x14c42998b311139 0x200c65940979262)) (q (w 0x198432e84ed0f46 0x16247038a7f2122 0xf7c5948097123a 0x20d441b883d0042) (w 0xd3c04485d90e52 0x2464004851300ca 0x1e44491892d1262 0x24943c7878d0f0a)))) (q (q (q (w 0xb145de40099236 0x22603f8ce880cb 0x25e229844f069d 0x397204cc03b1ae1) (w 0x6ba08fc6d1061a 0x4d4095835716da 0x4e40a4835682d3 0x418c123413982d2)) (q (w 0x24ba0a4c0d505ba 0x137436a40098012 0x8e61678b08833f 0xbfe0bd817510c9) (w 0x872186c0cb1571 0x3bdc1b943238f1e 0xd5e1ca873b0677 0x262c6a587452129))) (q (q (w 0xec2ed436789ba 0xfde6a58d531866 0x225a1f9c3f30995 0x147425d442d8ece) (w 0x213c422883310d2 0x35745bc442f8922 0x13746ae83f288d7 0xf40a48d1687e7)) (q (w 0x129616f90611b72 0x398a279c2791cad 0xde463445d984fe 0x9dc6ed4379814a) (w 0x176e42d8d8684ef 0x42322f5cc530d31 0x1eea346c3951626 0x121c27e46fb8f3e)))))) (q (q (q (q (q (w 0x1ca60ec8b5a89fb 0x6d2399c6791d25 0x19345b547358432 0x1eee32586470a26) (w 0x144c43c8ef30c85 0x6dc11a88cb150e 0x72c00e47bb8f76 0x3d41ed8463023a)) (q (w 0x2d4c24b8237046a 0x2a5c56187cd07be 0x194c34c888510f6 0x3d2a00ec0ab0722) (w 0x2fe23e9cde51692 0xf9448047dd8666 0x15f40438b589037 0x211681690169073))) (q (q (w 0x167a42dc2df0311 0xbf436a459f89aa 0x165c63642fd8612 0x165e1708b108613) (w 0x85244ec35d1d8d 0x36ba463c08d1b6a 0x7dc1d08ebf1b76 0xdfc04689f119ce)) (q (w 0x227422541f785be 0x227616f837f1d7e 0x1b542b686d91579 0x144c46980390b1a) (w 0xd74433839f1092 0x2944f883051d0e 0x279c1bf8387158e 0x27dc16f83cb196a)))) (q (q (q (w 0x7de046833303ee 0xb7c0fb840113f1 0x2e1c25d41f7811a 0x13c444e812d1d5e) (w 0x23419981f71202 0x219c3a083bc83ef 0xb7c1bf808d0e16 0x20405f8ebf1b7a)) (q (w 0x1b641bc47418462 0x1d0425d43799b0e 0x5dc4f44741811a 0x24040468741113b) (w 0x232e7fe89e88e83 0x23416f8741066a 0x1d046ef89e88e83 0x1cf43844741811a))) (q (q (w 0xf1c1608c510102 0x2c245cc8eb5113e 0x1d0416f808d13e2 0x1cf611881f72062) (w 0x34b4628878d13f1 0xf1c1f28d0f1d5a 0x1d0416f89f1113e 0x17fa475c08d03ee)) (q (w 0x27b22ffc6c71c22 0x27e4302861518ba 0x2f4c26685fd0492 0x17fc06f89e70436) (w 0x3400881371812 0x38ac1e889f7079a 0x23ac16483a1073e 0xb7c11880a50e7a))))) (q (q (q (q (w 0x7dc818808d0e82 0xf1c5938d0e81bf 0x40c406f83351e92 0x7dc16f808d13e2) (w 0x3dac44f40df8e82 0x226c1bf83e50656 0x27c43a087c901be 0x37e046899505be)) (q (w 0xddc44d876913f1 0x265406f82cf1612 0x4644f541f7811a 0x27b4093864b0b12) (w 0x1e1449e878f13f6 0x36e457481710bf2 0x418416f808d13ce 0x352c4f443c782b2))) (q (q (w 0xb3c58583c7079b 0x2344ca82df01be 0x21c68789f90016 0x7dc19f80110106) (w 0x265406f82df1396 0xad46ff41f7811a 0x111c7438c211c72 0x27c40fb83290882)) (q (w 0x37c1678b0905be 0x27e20fbc08d132a 0x389c46543c7811a 0xb7c4f884171e92) (w 0xb3c0fb8ebf114a 0xf1c046899501be 0xf46046889c83ef 0x234c220c5db061d)))) (q (q (q (w 0x12ec06980bf13ce 0x2c2436c8b0b07a2 0xb3c8539061099a 0xe1c11880a501be) (w 0x265416f81f706fe 0xf344f343d1811a 0xe7c4fb88d30882 0x24041f28daf074e)) (q (w 0x2941c383d11a6a 0x7dc118837f15ce 0x2c2483086d9099a 0x265416f89f1059e) (w 0x19220fbc08d01be 0x40ac22743cd8cda 0x1be428983130c92 0x24221e8c71117e6))) (q (q (w 0x130472f44418c2a 0x176e26e8cfe888f 0x1d7a2ffc3bf1d7d 0x3ef43d380e1134e) (w 0x92478988628df3 0x1cf60be82410a36 0x37e23a0c78f1211 0x321c48947c98b9a)) (q (w 0x19443d1489d815a 0x395c47748a58c9e 0x123427c88f3156a 0x9247ad88ff1ec6) (w 0x13e41db88f689f3 0x233c05689b4876f 0x239c0568a209197 0x23be431856e91d7))))))))) (q (q (q (q (q (q (q (q (w 0x254c473825b14a1 0x243e442868891ff 0x191a395c72b0e8d 0x41dc7a549138cda) (w 0x93605581bd049a 0x80248bc0bb2031 0x80638287070a26 0x271c382c23114d5)) (q (w 0x173c432470781a6 0x28cc53580d905be 0x1c1e38389c70e0a 0x29ac03e8231138d) (w 0x87412c883e923b 0x239c36c8c5714ea 0x102c7638bc719ce 0x377c06286d512a6))) (q (q (w 0x35a406a817f1d5a 0x28cc2e788650072 0xb7c0fb837f070e 0xdac530808d0462) (w 0x271c383891d14d6 0x3a1c1ae8808907f 0x5fc6ef82cf1886 0xdfc2e788651732)) (q (w 0x29ac4e382df1466 0x212248ec83f14c2 0x310c69a8e7506ba 0x2c843e883789093) (w 0x21240ac82370ff2 0x37d41e28a750b1a 0x29416f800b14c2 0x2fc4738259070e)))) (q (q (q (w 0xdac0fb80cf12a6 0x1c1416f837f08a2 0x247441f87071442 0xccc1bcca6b138e) (w 0x5cc4808a6a8e0b 0x33c06a88650796 0x2fc43247d1938e 0xddc6fd483f818a)) (q (w 0xde45358331054e 0x3a46248705059e 0x173c4e340e98fa2 0xde41bbc37b1466) (w 0x3a607488e7107e 0x36443283770e0d 0x27e206cc0e901a6 0x254c12c88ff0f2e))) (q (q (w 0x3ec4d840e991ce 0x7dc4f94377927a 0x13e627c88f686f3 0x1ec6fe80851e49) (w 0x32b2382c5a90a6e 0x23121afc35f06ba 0x23b2383c8c904aa 0x1c1e383826b04b2)) (q (w 0x10ea3e8c32f0cc9 0x39f241fc1cd08b6 0x116c23e43a18742 0x171458e83609093) (w 0x2a0c52b800b0f3a 0x94447248c58a62 0x14c46828f9891db 0xedc7dc894c91ff))))) (q (q (q (q (w 0x24a4472826311da 0x29b44628a6711fe 0x171462f8b1d13b6 0x15e4541857f157e) (w 0x295c70f8a4b0f3a 0x29a429880c10016 0x331453343b78fc2 0x276c2628a6919c6)) (q (w 0x171458e8a6d18be 0x1e7629884c114ae 0x14c43ce86b31495 0xedc0258a2d0fc2) (w 0x3e7c7d48642876f 0x6431146b38a62 0x19a414b86a309a6 0x13f200cc5310d66))) (q (q (w 0x140c50f429787ea 0x140e04685e087eb 0x277a2f0ca7d20d1 0xc740c246a395a2) (w 0x1ace4e98a41147e 0x33c3e181730341 0x41cc20441a181aa 0xb7c525479d82e6)) (q (w 0x1dac2fe479d8f3a 0x292c4808137144e 0x6863ce81a102e6 0x5223cec0db1571) (w 0x3814528414982f6 0x5260a48002918b 0x8401384ef1bad 0x1a6438888791c86)))) (q (q (q (w 0x26e44e289c31392 0x26cc4ad89bb136a 0x7940f4884a804f 0x1e1472e491d8292) (w 0x140c2458787123a 0xaf416082ab03ae 0x7a40a482bf054a 0x369c154844b03ca)) (q (w 0xaa60f4814903ca 0x114248ecc7d15f9 0xc1e5818906f6 0x52448e8175048e) (w 0x3c5c4ac41498552 0x34920a4c1490552 0x220a154c1e70b92 0x75459942b98572))) (q (q (w 0x247e3da8d7a9107 0x24866ee8b330549 0x920a6c14d044d 0x2abc39c49259756) (w 0x12a495c951128e 0x23416f89eb0d66 0xc4439b46b385a2 0x164c10443118e72)) (q (w 0x24c62c488a88413 0x270c4e28e511369 0x26563c889b092eb 0x3fd44d3c04b2092) (w 0x270c7e389949357 0x27243c689c51356 0x221454b89bf1862 0x98c34b887b07be)))))) (q (q (q (q (q (w 0x193448a861d11e6 0x1e1430a89bb0c0a 0x1c3c3bb49ab938e 0x2bf45ca89b893e3) (w 0x2cfc1a287f11956 0x334443c88cf0e96 0x198c6ca83870736 0x1e144e484651986)) (q (w 0x26ac48a86051382 0x52449c861d1802 0x1fc64e386151376 0x1fc44d5c78d1389) (w 0x1fc64e38995138e 0x221454b89a71355 0x98c3c289c91b2a 0x187430a88f31376))) (q (q (w 0x271c3f889150c0a 0x26ec30a89c684c7 0x2e840e08a7a8fe3 0x10e421d8393072e) (w 0x1d344e287b507be 0x1e34442887b0eba 0x271c6ca8cd105e6 0x9a43318c251986)) (q (w 0x245422c8605137a 0x1fc44cf8263135e 0x98e25f8f928383 0x7064db81c11a11) (w 0x10e64e38615136d 0x4ac0aa83e90899 0x178c0e081e30446 0x271c2ab8c3087d3)))) (q (q (q (w 0xfa42388fcd0442 0x26fc7498e0d0bc6 0x271a1f4c1c103c6 0x26dc1f48d050c32) (w 0x26dc41281c1137e 0x1fc641289b687d3 0x271403282931d1d 0x233c45e804b0f1a)) (q (w 0x27244d9895b137a 0x2bf2149c7911362 0x6dc0ef823318ea 0x24dc149809f044a) (w 0x2b0c4e081c1175a 0x421443f8b21110a 0x26e44e489c71862 0x10e44dd860507d2))) (q (q (w 0x1ecc4d84293937e 0x232c3c880f3168a 0xf5c4678323004e 0x158c2ae809f0f1a) (w 0xa4c656808b0aae 0x1f344e086530382 0x26fc6189085110a 0x26744e489c70c1e)) (q (w 0x23cc4db82570c0a 0x10e44dd83e91372 0x144c77885d28117 0x1d2c3c68b17138a) (w 0x11b4667877b1362 0x2a5c4e3865308a6 0x421443d83df110a 0xb4460186d48527))))) (q (q (q (q (w 0xdd42668387119e 0x2ec8118371150a 0x2d14385804b0626 0x27144da8589004e) (w 0x154c2b0878d07ae 0xa4c0458a810abe 0x271c58680211862 0x421444288791382)) (q (w 0x26dc4ce89c90ca6 0x26e43f888f304ae 0x70430289bf07d2 0x9e49c84391376) (w 0x5642df8be90c05 0x2a3c7e980a51196 0x15844dc83d715b2 0x187461886770aa6))) (q (q (w 0x21e40128ac3167e 0x7043028697110a 0x26bc49c84391376 0x26fc540864d004e) (w 0xa4e12e89948117 0x26ec149808b1381 0x22e4e389390872 0x325413b86ad15f9)) (q (w 0xc8e001893884ef 0x36321f4c42b138d 0x2546c6442b8d5a 0x271a236c23f021a) (w 0x26ec149c9390526 0x3aa2b0c7890aaf 0xc2b045639b7e 0x174e43c86928ac3)))) (q (q (q (w 0xc4dd82511271 0xc8a349c9150f2e 0x245434989b1049e 0x187c39a86aa8647) (w 0x1cd62ea89b68d27 0x9244df8825836a 0x11b480089b09197 0x232c0a8820f1c82)) (q (w 0x434089809f0d26 0x44e1918249137e 0x2bf44d887bd2001 0x85c10781470952) (w 0x85e19180950492 0x157412489bf104a 0x3cec6fe4105820a 0x26fc2ae81050c3e))) (q (q (w 0x3cea082c3230492 0x3902236cdfd0d4a 0x1d8c6c6447b88f6 0x2c6423d89b12002) (w 0x26fc0da81ab1502 0x309a23dc3230492 0x39044d890010ac6 0x42c236847b02a2)) (q (w 0x9244df8113020a 0x30c57e41138646 0x51c2ab847b817a 0x924191846d0226) (w 0xd457e446d937e 0x158e03e812d0953 0x414236903d0356 0x44c1918249137e))))))) (q (q (q (q (q (q (w 0x155c3c5861e820b 0x26fc6c68afd025a 0x6ac01a81b50646 0x882236c1130492) (w 0x2f404a807d0116 0xc8c12481b508da 0x304c800408b8226 0x45472089b1036b)) (q (w 0x92401a8afd012a 0x51c23d8151020a 0x11b608983230116 0x26c42abc4392001) (w 0x1a4c10b46a59c82 0x9244df8115013e 0x41604581050646 0x41419181510d49))) (q (q (w 0x51c23d846d0366 0xc8c12481130116 0x2fdc81f82288117 0x26fc21284291c82) (w 0x69c0d183230492 0x4342d58f00820b 0xfb463241138216 0x74c11f8ee501ee)) (q (w 0x155c0d381a3206e 0xc8c2b08249137e 0x1f5207bc9b10116 0x8a410bc30507da) (w 0x37f433e8b5d022a 0xc8c12489bf0f1e 0xd7458c446d898a 0x42c08681131502)))) (q (q (q (w 0x11b48008c1508f6 0x9244df84c501ee 0x22c0d381a30646 0x3de4df87351362) (w 0x26fc07b809f0e69 0x27408240f78646 0x22c19180f71912 0x83c3de8afc81ef)) (q (w 0x9246c681ad028e 0x416191809501ee 0x54c10c8dfd0d55 0x26c408281b48347) (w 0x22c191809d1912 0x77c254810a820b 0xfb43ea8485060a 0x2d741108229025a))) (q (q (w 0x1584124878f0cf6 0xd7424241a78646 0x69c2159000841f 0x6640828323091a) (w 0x158c10f41a78116 0x10a47208bf70216 0x6641918249084a 0x2d7410b8114884b)) (q (w 0x4b43c78dfd1dca 0x26fc6c68afd2002 0x69c0cc83230492 0x22c08284251362) (w 0x85c05e81b4842f 0x41421289b1006a 0xd7408941b58116 0x59c0758e611dca))))) (q (q (q (q (w 0x4346fe90011b1a 0x26c40d381b50216 0x9244df8199084a 0x44e082808b0646) (w 0x4346fe82452001 0x6b40a98105137e 0xc8c07b82490226 0x10c4182811482cf)) (q (w 0x11ec800878f1bfa 0x22c4df848d02ce 0x51c0a983ef020a 0x3dc1248113035a) (w 0xfa44d840f78646 0x263a045c08b01ee 0x26c4800847b01d6 0xc8c12489c70f22))) (q (q (w 0x3de609808b009e 0x27c081861f0d55 0x90a081c0590a3e 0x2fdc4d8900101d6) (w 0x15c02783230492 0x41660980f70116 0x8fc0cb82bb1b19 0x13c191824901d6)) (q (w 0xa4c08280f70116 0x26ea045cc131376 0x233c3cb8003212e 0xc1ac40f78116) (w 0x6b2045c08b01ee 0x3de04f861f0346 0xc4d882551271 0x2da404588f30f2e)))) (q (q (q (w 0x22e04588f30006 0x8fa082ca291011 0x8444e40eb81d6 0xf7c3bb4113950e) (w 0x1a720cbc83702cf 0x70c52141998816 0x96c00b41a3925e 0x354469d41a78f86)) (q (w 0x14046a341b58016 0xa4e1378590842f 0x13e41498e5913d9 0x8540f68dea8527) (w 0x27a210ac9b113d2 0x85610a89b1118e 0x151215dc9130d0d 0x1a6434b8e070c0e))) (q (q (w 0x26da191c879116e 0xd664df89c71862 0xd4417c83d90ffd 0x30e45658ef10a16) (w 0x2c844428a970b12 0x2fea1f4d09110fe 0x16244d54425836e 0x10ae23589c08853)) (q (w 0x10ac26e8c6d059d 0x11ae4e084c5157e 0x11b60108c4d0add 0xb941b98c95188d) (w 0x31dc36c86d505a2 0x26441c3810905fa 0x221458685890ace 0x142a084c08b2122)))))) (q (q (q (q (q (w 0x42c4d880311b92 0x294623827504ee 0x9de2c485670116 0xb441b983931329) (w 0x12fc08482770daa 0x42444428b0d1322 0x3aa084c55d0116 0x15bc0528c4704ea)) (q (w 0x4242668bd709c6 0xd640e0804d0ece 0x26dc30e89c11322 0x16242b3872f138e) (w 0x26ec84888790042 0x18140458ca90872 0x43401886d4809b 0xc408a40eb97d2))) (q (q (w 0x317426686d50fd6 0xbda075c0eb014a 0x26c449c8c470726 0x1d9c075828d04ea) (w 0x26cc4ad89bd013e 0x42444428567097e 0xd5a075c6050116 0x1c6403380930f82)) (q (w 0x3cc07a8d2109f6 0x4fc1ca8723015e 0x2c8402680eb119e 0x21fc58687cd0042) (w 0x1624848888510f2 0x7040ff808b0c0a 0xd6429f84391376 0x26dc30e899f1322)))) (q (q (q (w 0x1364e08ca9138e 0x1b645868d1b033d 0x1a2409f8395110a 0x1e8423580a5119e) (w 0x26ec4df808b0c0a 0x26441ac84c50872 0x19e65489b71382 0x136033804d1369)) (q (w 0x26e42898a291d19 0xd144ba88a915fa 0x2ea43678387099a 0x20543888c7f0db2) (w 0x16244e182cf1732 0x21fc59088790042 0x22c4da89c52122 0xb5c44a810480cf))) (q (q (w 0x19c1998ea10b2e 0x162484888790042 0x26d44e0878d138a 0x19e3c289c90116) (w 0x19c06687a11381 0x98c31487910536 0x26ec0e089bf0c0a 0xd6426284bf0872)) (q (w 0x26d2033c7f1009a 0x19c01340eb8852 0x7740f08afc804f 0x4163298b4680cf) (w 0x10ec21f83430649 0x4147e98e0b0eaa 0x1ed459f87a9102e 0x2a9c442887902b6))))) (q (q (q (q (w 0x1e344e285892122 0x1e844da80b70166 0x22c4d9895b014a 0x27040e684c5137e) (w 0x26bc4db861d11e6 0xd641b58939004e 0x13430284391376 0x233c06687a0820b)) (q (w 0x27142c48595136a 0x27040828bfb0f1a 0x26fc0458605039a 0xd6426284391376) (w 0x9c4d78939009a 0x403c0754105936e 0x325c4ca40eb8afe 0x27c42b241098116))) (q (q (w 0x270c1a085290e9a 0x144c7cd4277937a 0x1c4416786f70efe 0x233c04f82770de2) (w 0x170422d83990736 0x272408487911362 0x19dc30e88f306d6 0x21ec1ef87b50382)) (q (w 0x221454b878d138a 0x1344db80eb0d36 0x26ec302808b06b2 0x4144dc89c10872) (w 0x9e3c28027135e 0x1544116842d00cd 0x12fc4df89c1004e 0x26e41ac81c1009a)))) (q (q (q (w 0x9e4e389b7020a 0x3d7425d404d8006 0x1f0c13884ba81d7 0x27445284105802e) (w 0xd3c5d889fa8213 0x9de356897c8383 0xc9a146c78f14c1 0x185c65b42d7868e)) (q (w 0xb1c1668ee885fb 0x2c244df43258596 0xc9636086bf064a 0x29405d8e351295) (w 0x1b04368820105c6 0x1b0c35f81830096 0x8063c68a608307 0x29821a0c17f195d))) (q (q (w 0x5fc37743438f0a 0xb2c35f8338868b 0x9da19cc3250d86 0x249c46f8e57156a) (w 0x9a413880ff137e 0xc94025851d0492 0xd0c413833914b2 0x132426384c313b2)) (q (w 0xb1c6d78a050d6a 0xa3452482cb059a 0x249a13bc20114ba 0x9a407f89031fd6) (w 0xb341638daf04de 0x9dc1468a490596 0x108c30e83ea81ff 0x1ec46d4433982e2)))))))) (q (q (q (q (q (w 0x1e1420588271596 0x36bc36086c50ede 0x297416582cd058e 0x1e1453243438402) (w 0x424443f8b211b52 0x296407f83430c0a 0x262c50c85890306 0x1afc5308a2b14ae)) (q (w 0x9dc1468a490d82 0xb341638daf0726 0x26fc1008a5d0596 0x26fa07fc3250096) (w 0x1f0a07fc0ff011a 0x2b8406081839e06 0x1934168868c8403 0x32f4559864917d6))) (q (q (w 0x2943c68951169a 0x1374138868f047a 0x2041eb88c912a6 0x17d4025893d108e) (w 0x10744a680351286 0x9c607f808d0262 0xb444a886d90fe5 0x9de6a58c811316)) (q (w 0x254c13b8271059d 0x211c04083d70afe 0xe444a680351286 0x12c464808d127a) (w 0x9c60528131083a 0x17aa13bc78d1699 0x1e1431f86d91c2a 0x1e404383fb0ede)))) (q (q (q (w 0x16f44a880c12022 0x254c2ed878d0afe 0x251c4d2893d129a 0x3fc0b8808d024e) (w 0x130426285c50bce 0x4c44d288471cd6 0x1a62146c9430bea 0x2b047a642c79602)) (q (w 0x1732165c0ff088e 0x2694423828d0a62 0xb364a181310bea 0x251c1388bab1299) (w 0x9c64a182cd1cd6 0x9c40608abf0aed 0x17e4423828d059a 0x4c44a185f5134a))) (q (q (w 0x3e84425427181fe 0x4c42be80c1051b 0xdfa166c5f5134a 0xa9c15e8bef077a) (w 0x23409880d31332 0x67a192c5f5134a 0x2fac1164343926a 0x3b62116c0ff0bb6)) (q (w 0x3fc35889db052e 0x27cc34e8b93052f 0x1fbc168822d14d6 0x2b82116c08d15fe) (w 0x32f411680ff0032 0x12c06e80fd00fa 0x2340ac8f4d064a 0x9c416685f5134a))))) (q (q (q (q (w 0x25a116c0ff014a 0x32ac53c43258f0e 0x1e3c4978a430f12 0x16fc2a78453044e) (w 0x9c411b87f50092 0xd0c4f9435782b2 0x2345e7835713ee 0xb4411b87f91642)) (q (w 0x1f403a804b15fe 0x17142f485e5119a 0x8b40ac80a504e2 0x27b467c89188687) (w 0xc942a7435793d6 0xa6c2de822106ae 0x5c4046857f0686 0x179403e807f00ea))) (q (q (w 0x130426285c50bd2 0x9c40ac82cd045a 0x1b4a192c575014a 0x1a621a1c2490442) (w 0xd5c6a083910202 0x15d414d857f0442 0x2a1c07e8879179e 0x12c1a18237064a)) (q (w 0x564466807d00ea 0x9c41668171011a 0x17942f485c5014a 0xe1c34e4101845a) (w 0x8b670d837f0816 0xa9c25d80dd0e0e 0x56405281011332 0x17d44d2808d0262)))) (w 0x15f413882cd02e2 0xb360e6886c8203 0xc9646d88d11f22 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491103),(3,472924145463132199),(4,1277980),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(12,8412728727938667241611),(13,19647258394225192422604814),(14,1393932703973667667987760962823637930990624785),(15,1188999232510689289),(16,3383631),(18,214),(19,14564114590),(24,109962371203209),(32,136903090692231),(33,986406526632845459),(34,29319698112943136232964110),(35,986388934446801043),(36,3416411),(37,1425454),(38,1777846),(42,65289410570967669760229511),(45,1121499123834839191),(46,114910240563337),(49,2535548817783202240660741470543901),(50,1080969475833340048),(51,986388384489627782),(52,581900130225930512271197724686),(54,307042076882487431396084695084),(57,6125535305539773151177804836323362),(60,8523364149784292212875),(68,6899902023371748139147),(69,1490977),(70,1581239),(71,8412728721339046895761),(75,9297924710858509262909),(76,127008760848519),(81,1116978473857196063),(83,279798327561762288056119066655),(84,309514329630138468605683433504),(99,55315034689386229911437448),(107,932332544376094855),(108,136351992635535),(111,1058472918306521134),(113,76171182131347188388020363),(114,1121516168412782793),(116,136350046224417),(117,58034195383254618657792033),(118,1135044010932404336),(119,23879015370789649801011222),(120,1085494517078286505),(123,4624946511013085029141205778276488),(124,4868308172533060726889425626587168),(125,824245603696648223),(126,1080969473349263407),(127,229),(128,532377995367560072400005742743),(129,564568665895151981096003018889),(130,67706930105748257946779681),(131,871582331471090706600543387680),(132,1135043460573380701),(137,1022603762376443580140264611857),(140,309514329630138465305336471574),(141,37782916774043986778521632),(143,9150666051479267647654),(144,1058442681200550027),(145,127242468005662085500534803),(146,8855419042361449373723),(147,1008911880251703329),(148,968374535803076641),(156,343040518906877851178566094303334310789267),(157,37783211921949166198521888),(159,34155991763778151293124625),(160,932333094467510411),(162,1135036313881665675),(164,118210050777247),(165,64383048328715367900954771),(166,66497856869814173953056908),(167,7017961338679986557122570189225990),(171,534854175943384603354314457224),(177,8670811987840037240971),(179,1878069771875745852),(180,343040519292256015769087881096148284522643),(182,1121523313090437255),(193,67706930159792552986853409),(194,11142342363015744405542),(195,74961333780850447507079302),(196,842273746773524627),(197,8701433523733667265032464413892622),(199,106390084321065885076029457),(200,932341891634380939),(201,75264229494205337832972438),(202,824246703410593939),(203,1445724207648178236),(204,55915217450096557952253966),(205,264946674421302465400494309390),(206,127008761307302),(207,1044962121573064870),(208,75263897236610637752328288),(209,1117012564824776731),(210,1058448728715944075),(211,67705232996282978609143839),(216,7464550728467797665528642026471471),(218,4685801187413691864390695929626763),(220,123615100178952994481725446),(221,309519165923789313519502458912),(223,86446239720617418101612558),(224,9298023806543120015419),(231,52591188072104872689000474),(250,14497235094),(251,127005874454574),(252,1026944424327389391),(254,981886983952621703),(256,554659706595276793534137548833),(258,62871780463815627174445190),(259,532377691032703401500782886926),(260,18777373921608059924054163248659177506),(263,9298023808194401697969),(264,1053963273782313099),(265,8855446081008154804368),(266,864793943463813184),(267,127008157278374),(269,1044962120432017583),(270,1080987069696835665),(278,2040756411571858826318815416796710891493179406),(279,123615100291544634567647238),(280,1040432130981970062),(284,1053969871657164975),(285,64986662715332832934453383),(286,85222285762590),(293,864778000343957537),(294,18136064221712409658892305),(305,1117015867454496920),(306,1008911880117420065),(310,1008911879848984609),(312,7785458344844214853662),(313,824246153520562329),(315,1121519466813464720),(318,869282149592932502),(320,1117005966949605391),(322,64685206127272410331078795),(326,7969961827571663454342),(328,9149841794328953159704),(329,1008911880117485601),(331,69521315234092849104805931),(337,1288112508703596570),(338,91819019944070),(339,94018043199622),(340,69823878784448972960481427),(341,124804368777350),(345,623994323613861535828511416337),(346,1040455771018895529),(347,3481903),(348,37782326473739374294351901),(349,76472638710391065552306209),(350,92918531571846),(351,95117554827398),(352,99515601338502),(355,29319845736436971480891424),(357,8892299034010014236811),(358,10588840970960316620831),(359,1917155),(361,161630893957126),(363,10994750418568285085706),(364,1121499123834757255),(370,819750800968704134),(371,932332544376094859),(372,8486322025807343861928),(373,1035927981531652230),(378,940939013525975996096715374748),(379,71946493676246668789299004826024402958),(381,2398346971400487780369),(382,1013428127752511641),(383,1117010915759415434),(384,7969817691493806317718),(387,4868293345967603203088656224075916),(388,1058469621383405766),(390,69823878766430176404488337),(391,12322933991431280402446),(392,911158025053197449290488053794),(395,2170465435547780508135207559380998),(396,17780452848009533727295386665674227718),(397,837770698042949779),(400,279801350429790208583092281358),(401,4594123671356724958304684588397862394318290969),(402,36225235769876753771149025336174493712),(403,10994736881380184383498),(412,1121523864993980569),(413,108814466071654692806844430),(414,1053937981860438154),(415,8633913992245169733770),(416,968376186748395655),(418,981902930159788167),(420,1121523315238314134),(421,390660774542806199975480254115423709274138),(423,1135009371148263485),(425,309519165923712737481087778833),(426,279807093454649707523289243680),(429,1058470170803470504),(431,544757696995631995089851752600),(432,76171182131349388753494155),(433,68915671633577930871070874),(435,72846304045475188767637681),(436,1026919682631073959),(438,1059696320886729280101571313679),(439,4198949041531298524770264944992278),(443,864778000343236641),(444,105565397712942),(446,6494042137350181625991),(448,1058448728514699406),(462,8670902060383414247575),(464,1085496714558021798),(465,986391134678106271),(467,8892357563211104788655),(470,74961665925842512922214550),(471,8892389092256384262289),(472,8670987639219748421766),(473,8892371075658583056529),(475,569518614619144127647968370714),(476,7896138809287613046923),(477,1013431422864801934),(483,16644497472),(486,1139534415481356442),(487,116010692018355),(488,7708211984171665776226566818062434),(491,1040449725382910154),(493,114859759342597481028821024),(494,117269494144196338226946082),(495,3416445),(496,1040455772629491847),(497,37781330205425513064038426),(500,1382800026556064457905028199057750219362140188),(501,75264192533156596718952598),(503,7969808679346279465096),(504,66497598520821549844570252),(505,8523364152535823220878),(506,8855364976076176875535),(507,571997215260460429914624344232),(511,56221839838157080735432850),(512,1121499123901980838),(514,5030631863352923613366808732680338),(520,8154447287659701821638),(521,106696226800973937059004448),(524,326708294157513406181957256344753058005006),(525,63145347823020697107979014712485896223),(530,46849454574777929994330126),(531,9187505471138766872729),(533,8338896711798727557294),(535,343044507442738779007729504566237886537760),(544,1013429227599626264),(546,122407096840658888262115334),(564,29319845682389374684241934),(566,8377382952218088548518203918508046),(567,1139516821147566234),(569,1139513522210095258),(574,309514329630048393312789061646),(575,1139531116141191322),(576,5132014178744612506526785484234889),(579,8670996659618042208395),(580,9150666051479267893455),(583,7362824205291480153206371719323709),(584,1134987379708313724),(585,224305204486150),(589,1035930179346112573),(590,9298240006262598221958),(591,986407080079843475),(592,1950091627960090650),(593,76169411036712043753324678),(594,69823804974949733793915039),(595,824246153520504977),(604,968361891486449817),(605,864771402066083904),(606,14499591248083033849922),(615,309514329630174497402702397472),(616,179225227747334),(619,131957033328807),(623,7859263322892843270280),(632,1058448728716075162),(633,1013410532143898771),(634,76473192153242926384005267),(636,1008911879848075288),(638,71032804635591001771557038),(641,193),(642,896308694488260742),(645,279805884528870633537433624608),(646,19647258389713345988214801),(647,968361341193633816),(648,65289669010057027776749704),(653,827009236169709322316370542671),(654,20771479611373918284407259527203119136),(655,1026944424931295389),(656,12175328519691929477130),(659,1139531116678127770),(662,9150571435200397525126),(668,70730241085243671794827402),(669,8634062628076712738963),(673,29319808829428677921341469),(675,12765583798204147130397),(677,34154552733070276633559054),(679,19647258394216945615552526),(682,129207784546474),(685,129206643695786),(692,65288746528717261354746001),(697,65289410557456870878118033),(718,1058459725174530187),(719,1085494517682487497),(725,1085492868750647441),(727,72845455256526777952116878),(730,1008923428546789520),(732,623994324019910590635405590667),(733,932325396946477086),(736,11806208973589042167833),(741,9298240005718076661856),(743,968376736504135827),(744,21763284487978060213207046),(745,1855536378965327952),(746,1026940026482163865),(748,1013410532143874201),(749,1040450275608494287),(750,1932159145617358880),(751,14020088509750865256508),(752,91280983714334314741415950),(758,1058466322848489614),(759,93468018221102),(760,71032915271017248731816070),(767,1040432681274695731),(783,1026944424662892697),(784,4746648415922599919730864003055761),(785,7674777888649368551563),(786,932347937941610635),(787,16617053865335653605904364094353457167),(792,1058472370967634059),(795,8855365002463449587776),(797,8670951602178338660497),(798,14832787611),(799,765690009562390577),(811,1040455772629557383),(812,707150362641645626),(818,846779546498138282),(819,2515266406971510306941989988876316),(820,1026944424931451080),(821,1058469622188712090),(824,1139536064883155144),(825,72544183090809514660061227),(826,1139539913039519898),(831,3023135),(832,1139536064882999453),(833,2744641),(836,12987016787981636993041),(838,279803768724034196522601160718),(840,932345739992227975),(842,309519165813032273038830600224),(846,19647110820264355939139598),(849,8855301948774091194429),(851,122105197422654854925770786),(854,87421711687819),(855,118211795427475),(856,1884387),(857,6125881982252345275668867631603802),(859,986376289995858059),(862,65893393987035604224016527),(873,864778000343892001),(877,8670996655769617293516),(878,197919140020264),(879,1121528813870399654),(884,123709622509772),(885,8855486620552029077654),(886,1117020816129196200),(887,981902930159517831),(892,4381532845129687884114512713998474),(893,9777071615334374522886),(895,968389382498607239),(898,310374907631947247271994028361032832065681),(899,711652313672458273),(909,102816485294234),(910,1058466322915647623),(911,103916131229846),(912,1139539912234213546),(914,8892375592454766067885),(915,76171182140358783877128334),(916,986406526565720217),(917,623994626214584615929455706284),(918,1135039063399170220),(920,842273747780182166),(921,1139531115805499549),(926,294039691734152220993784279180682342031374),(928,15100739608),(935,1085496717980688557),(937,443220316574990212290379595807),(943,8486470650642897944723),(944,8486488680436113793171),(959,1080990919330308294),(960,8744666513181148037259),(965,8301958157414907936913),(973,14351864145614343323654),(974,69823878766430177478303894),(975,14499438098204019736582),(977,14315123807345938333762),(978,76472675437228434505547921),(979,824241204979908742),(980,14942159955973048975366),(981,15089733908562725388294),(982,15089887040847405711394),(983,927821796849270862),(985,1080959577744744497),(986,3547451),(987,66196252509633430609363084),(988,37783211921946417352228890),(989,542281209391555010140188172302),(991,4462655047742850250367179798225035),(993,1008886590141939808),(994,3318029),(995,3350797),(996,539807147055739804713724608658),(997,3514641),(998,3547409),(999,277331515939561726010775109666),(1000,8670816494189987397805),(1001,37781108803955435071840270),(1002,100067639132328),(1003,3318037),(1004,986402681496264843),(1005,1765424249612419078),(1006,1103511113872875695),(1007,3318039),(1008,1085487920612253835),(1009,118210990121095),(1010,3121439),(1011,1040455771220271273),(1012,3318043),(1014,3416349),(1015,14508844018487257410486286),(1017,34155991687194967395319822),(1021,3514655),(1022,1950141653927059470),(1024,932341340804694166),(1025,3187015),(1026,3186983),(1027,3186987),(1028,1058449279075868826),(1029,56826413324833400894414988),(1032,3350823),(1033,3318105),(1034,1121523315976298665),(1036,3350827),(1037,8523229028602338467990),(1039,932347939015483531),(1041,932345738851205255),(1044,3416379),(1045,1059731987518848873676346228762),(1046,1711498158918041660),(1047,65893947393870761792094364),(1048,3350845),(1049,80273610948675),(1052,8634058125027579355278),(1055,94905288935630121780789279),(1056,14942313105852063088706),(1057,30226429389155004641198104),(1058,136129065463146919049809389030130734678022),(1059,711649014735487006),(1060,309514329630070911310925914126),(1061,126453636219014),(1062,15052993570294320398402),(1063,1080944184179867760),(1064,279803768576604364068803043350),(1065,702641815480746012),(1066,3187019),(1067,279803768724232379098615513114),(1069,8523238035801190350995),(1071,972895731307430035),(1072,981864992377716826),(1074,136349240868998),(1075,129206173704365),(1076,1053922586415644778),(1077,1121496924475826326),(1079,309519165923793816569373777949),(1080,3514715),(1082,1044962121035997319),(1083,3579064710499651502097),(1086,102816485187731),(1088,3023201),(1089,788217356501565579),(1091,10588940058399664103456),(1092,819743103783223449),(1096,3383659),(1097,3416427),(1099,1044962121572802695),(1101,1040432681274704047),(1103,1026919683100868776),(1105,9150666051479267631279),(1106,117269494288334069109948482),(1107,11806208973589243494429),(1108,29319698112943136233275424),(1110,3383667),(1111,74961924184764791938760842),(1112,8486470661088258408595),(1113,8633918497494601515146),(1114,1058449279075737739),(1116,1058442130840871051),(1117,34156139261156903793066016),(1118,8782530966338704681682979587874833),(1121,986375740105891990),(1122,1117015867520688157),(1123,7932942225441410826304),(1126,932356186829086859),(1131,1040450275608486038),(1137,76473192009125538680750227),(1138,309519165923789306921090285597),(1141,1117005966949474319),(1142,309519165923789306921090277405),(1143,1945599024791339022),(1144,1117024664621359281),(1149,837770698043023529),(1151,68916852337807882366197899),(1152,1040432131183337622),(1159,15938495839775165251601),(1160,23879015370781403396653070),(1163,264946674421302480245042307103),(1166,968361340858089606),(1167,1950152650922614810),(1168,64986219916900675764797586),(1170,127007486197902),(1173,911196412728069753011326812190),(1176,34155733468823776722993184),(1179,119861331779730),(1195,8412701696994047139994),(1196,842273197621723275),(1198,842260551761551505),(1200,837749804301860922),(1202,8043496567099238236206),(1204,70730683825120790760251596),(1206,1035930179481075739),(1208,8486322025257252274310),(1212,8523224525001234464906),(1213,8634058125577939419334),(1216,123617277192009961460531234),(1217,972895730972352647),(1219,1022417731398590602),(1221,1044962122311327951),(1225,1058459725174284427),(1228,116009685147786),(1229,86441553765684210439553055),(1230,2072758),(1232,8412728729038447386839),(1233,69823509840560302735933586),(1234,972895730905047175),(1236,1040449725315375251),(1238,120960977551507),(1272,1711498158918238268),(1309,3579082724898160984081),(1342,864786795631353905),(1343,12322934001327489499206),(1344,125359158403281),(1345,113813011112078),(1347,3383583),(1348,2629919),(1349,19647258394225192691089440),(1350,12987485171139580911648),(1351,10551947470165694996502),(1352,6420237140058287759494),(1353,8486434621845811880075),(1354,932357836364963985),(1355,3547457),(1356,1292568830941724704),(1357,8264979067335235330075),(1358,9150593986187708997784),(1360,3383599),(1361,12986944725439260139551),(1362,1035947773545144347),(1363,29319698112917294823981078),(1364,1589849285690908694),(1365,3383611),(1366,1080990364070584401),(1368,1058466873409683663),(1369,71032804604059206840533146),(1370,824246703410520199),(1371,1085463728604979342),(1372,8523422700980246069390),(1373,8412692695292820635790),(1375,1026937277300465809),(1377,3547423),(1379,1058448728514674830),(1380,309519165923712734181814820878),(1381,11806425149669892284448),(1382,8855419025868775497821),(1383,2482463),(1384,8855301932278463569979),(1385,68915671624569631903293579),(1386,127558852329543),(1387,19647221500728248306376718),(1388,10551947470165694996494),(1389,66195625441946408410243206),(1390,1040440377856114857),(1391,11142315338119512449038),(1392,1008911880251637793),(1393,1121523314097250473),(1394,9187559539076192723097),(1395,1040455770481967273),(1396,968374535870169230),(1397,932341341543014539),(1398,309519164374091654748703113254),(1399,118211527385238),(1400,19647258443765338347929626),(1402,95662813470735),(1403,309520072839559989372977274906),(1404,932333094467485841),(1406,100065357152390),(1407,14508844000472858901004302),(1409,9298086840439994327101),(1412,1044962122311065775),(1414,3547439),(1415,117657543196806),(1418,309520072249192106574746091552),(1419,29319845736440270149992480),(1421,72543814295617704243101838),(1422,9335079442422691348680),(1423,1292586425543950368),(1424,3481969),(1425,986391134678147211),(1426,7084265876919165763648),(1428,3514721),(1429,2892097),(1430,1445708812874547232),(1431,29319845686888028321480733),(1432,1135030266030686301),(1435,29319845722916825407553568),(1436,1135033560404074557),(1437,1058460275534192779),(1438,129206173802669),(1439,3383643),(1440,2892123),(1441,7932924198398517723281),(1445,1135039063399211180),(1446,1080987070167130256),(1447,1080966727188471920),(1448,1121524412870746278),(1450,19647110820272602746191886),(1451,34156139369243293977493518),(1452,8634058125027579117706),(1453,968361341596418201),(1455,8634062630277010899082),(1457,1058466323519676623),(1458,76170480961397262013268129),(1459,114363102224523),(1462,102816753819802),(1463,4685689757393953241241532473016346),(1465,8523382168583599734931),(1466,11142315338119445266446),(1467,19647258394225192691040270),(1469,114363102060679),(1470,8265127720761850642528),(1471,1117021362932006955),(1472,1085492868750647503),(1473,37782916774041237999403034),(1474,37783101309046414865981457),(1475,129207784136843),(1476,69823878766430176404488331),(1477,343044507239979073989135416893476788502544),(1478,1058466322848465038),(1479,129207784038539),(1480,96218408665131),(1482,990912328974688403),(1483,103915594293390),(1484,1040455773166362759),(1485,1121523315976560841),(1486,542278794823679445675146977338),(1487,1080943079768596527),(1489,7933045820878834753671),(1490,8486470663288824971398),(1491,1013428127551529110),(1492,13577366650333239574576),(1493,1040449725315760270),(1495,12322780866295170981919),(1497,8043748781876537606279),(1498,8412710711340798935190),(1499,1058442131310518414),(1500,1085485721589465289),(1501,534855082268526168386226962446),(1503,69823878811472223750684873),(1505,8043730777923791315082),(1506,1013429223841546390),(1507,1116998273120706712),(1508,14508844000472858901004305),(1509,8412701700842337722507),(1510,1008911880251736097),(1512,8486326530506415587462),(1514,1013397337668722827),(1516,1058466322915647686),(1517,118211594494102),(1518,106390084321065885076414496),(1519,64986515114354246910296094),(1521,120410617782426),(1522,15235342503),(1523,10551830369978246414353),(1525,127007620407462),(1526,1121520016703504534),(1528,11806479192865420607517),(1529,13356005721448725102666),(1530,109412682498185),(1533,29319698112917294823981070),(1534,544757696257681158551681302668),(1535,10551803340134145040406),(1538,564565645462391544464620978314),(1539,515043509127709532471063355532),(1540,1040449725517127830),(1542,1067476819429982364),(1543,114363102093451),(1544,3874140543242431954978),(1545,1843382),(1547,102815746965565),(1548,13577312604388730871887),(1549,123616834470152191827386402),(1550,1085494518957400233),(1551,5111711971772808855189187672096916),(1553,1040428282691272873),(1556,914318695958003851),(1557,118761685926023),(1558,842268247806033966),(1559,1116979579207557153),(1560,1121521666105204940),(1562,1072082975572320985181528924174),(1563,1058442131310518411),(1567,11806479192865622130720),(1568,103366643761299),(1569,100617193595030),(1570,116010826260627),(1571,927841589400035343),(1572,927828394523099279),(1576,594282250333222840224126910603),(1578,1040449725516931207),(1579,1013428126947156118),(1580,1080992019110232231),(1581,614085967264501865862003212471),(1582,34155733468823776454246414),(1583,986403780672577675),(1584,1974486),(1585,1040450275608510671),(1589,5111736740245000817941400785379360),(1590,1058460275534569670),(1592,720663362091008139),(1593,990912328638898323),(1595,34155991763778153507848224),(1596,309512515282083774287235506198),(1597,4612208486017445355549),(1598,7932924197847889428614),(1599,34156139369260888915304480),(1600,9187564043226314367183),(1601,9298240006267967611082),(1602,76171182131347190535807180),(1603,100953275899579284265820174),(1605,792729753094414482),(1606,2398328957001978265617),(1608,10551947455322220896270),(1609,10551893420373096783894),(1611,11806479192865622065184),(1613,1008893188419747873),(1614,1013428124329910414),(1615,1974454),(1616,13577366650333239771216),(1617,562999986770894877),(1618,828762947891413043),(1619,118207567044691),(1622,544757697290793403921059741836),(1624,29319845722916825407553565),(1626,7637758287067730985106),(1627,972895731106177177),(1629,14020088509751939129436),(1630,981903480452710598),(1631,1085494518957662409),(1632,1558361475721682970),(1635,1121523315976626377),(1636,972895730301067417),(1637,1044962121573015718),(1638,1121523313292009641),(1640,37783211944482009621430304),(1641,1058466873409265803),(1642,1058466873409495179),(1643,1117015865776390177),(1644,594281947732747471301391278111),(1645,1040450275608289415),(1646,972895730502393991),(1647,127008761258150),(1648,18777536180887004683810397234389057567),(1650,1040450275608019079),(1652,842273197286178962),(1653,29319845686869884500394006),(1654,1058449279075721355),(1655,1491040),(1656,7637780809464249835658),(1658,127558852821063),(1659,69519950035413761118060678),(1660,3579078221848289452046),(1661,13577366650333038387277),(1662,13577366650333038239821),(1664,968388282986668167),(1665,70730278001254219290099916),(1666,1026942225773822109),(1667,8855301933380122583070),(1669,1040450275608092807),(1670,972895730300870791),(1671,837770147146154130),(1672,9335079442422691332250),(1673,37782916796570231252451357),(1674,8523233532199885226119),(1675,1040433780786192519),(1676,1585386372356243488),(1677,1360178899908419598),(1678,68916852369334729495330955),(1679,972895730300936330),(1681,986391685037818015),(1682,69823878784448976383066262),(1683,9298023808193931870364),(1684,9298023808193931911324),(1685,842273747645841542),(1686,98416425255046),(1687,64986551913254707258335368),(1688,74961665934849711506137249),(1689,9298167906338033598497),(1690,1040432681274695830),(1691,788210208669253766),(1692,564565645203929936007949082760),(1694,8265069173412978876431),(1697,1135039063399309484),(1698,968376734960574611),(1700,824252750724522122),(1701,1040455773166624934),(1702,8412701699742960402574),(1703,74962256293718160435437736),(1705,69823804979453883109982342),(1706,69520097640890996886749318),(1707,981902929555538066),(1708,1058466873409659027),(1709,11031603344631304355874),(1711,9298140911124588765262),(1712,128107534688406),(1713,1040432681274703918),(1714,76171182131347188388020378),(1715,69520097640890996886749327),(1717,8855364983772758269967),(1719,100615985488010),(1721,986405979695562898),(1722,64987511238522682488291475),(1723,824246153319137418),(1724,824246153520488583),(1727,623996741465626866982448414752),(1728,103916332540050),(1729,720663362090942603),(1730,7464550728467797728579036809797680),(1731,13577312602188029493265),(1732,279803768576604378913216659487),(1733,8080538682834816122944),(1735,1013412731167154326),(1736,7600896314770914394139),(1737,8855274911783164182555),(1739,8892195387989014831168),(1740,12322934001327489499150),(1741,8855365002462174257199),(1742,7600923336362504347663),(1743,788217906391597191),(1744,824254950418817166),(1745,950361788238839958),(1746,56826413423925238221193362),(1747,842269349062525062),(1748,111225787599529898595065903),(1749,96722736381154319414001696),(1753,842260551761551502),(1755,1026919682631098536),(1757,102816753819818),(1760,127008760971335),(1761,824250002012627091),(1762,6862977020473640075402),(1765,8855274878243026100282),(1768,69521278376644494559953030),(1770,1139513521673158810),(1771,12322906976431257542726),(1772,12322906976431257542670),(1773,968361891486474387),(1775,968374537145409671),(1776,75264155684704447117074579),(1777,7932924197847889485967),(1779,986391685037899935),(1780,510083890325488161882828259462),(1781,119861197004935),(1782,8043753311868604825746),(1783,127008760971369),(1784,56826413423925238221193367),(1787,8855491084563197567006),(1789,1040455770549117063),(1790,1026944424327389329),(1792,990912328102027403),(1793,1058466873409249419),(1795,12987016787981905813536),(1796,8276094665860160089353458796740640),(1798,990912328639144093),(1799,8523422706478744264861),(1800,131957033476281),(1801,23878683284360327426474001),(1802,9298167939323516395550),(1803,1062978719373934731),(1805,828762946549137542),(1806,7600923328665922953231),(1808,70428415436174596618125454),(1809,1080981022584717456),(1810,279806791223248854758038175773),(1811,96768768655499),(1812,134704805863570),(1813,837770698043064486),(1814,86446682316374399376424982),(1816,941344690761965702),(1817,279807093454708262015361998880),(1818,7932942225441410891910),(1819,8634058125027780444298),(1822,1080977172481187921),(1825,34156139369260889183739936),(1827,37783211921949165929889821),(1828,8670996655768945770638),(1829,12282224791),(1830,981899631557959818),(1831,968376736571383955),(1833,11843372707404541820988),(1834,309519165923789306371401580573),(1835,824246703410618515),(1840,788217906391654539),(1842,76472970648196653763477643),(1844,6752296548333794738314),(1845,15100788766),(1847,626466576730762747728709083290),(1848,8412526041763293757582),(1849,57128054056024804384047118),(1850,136351522848936),(1851,6936818045460759527558),(1853,62266173752288553118916752),(1854,1058442681200779430),(1855,7600770212331275804806),(1856,1121514516997619865),(1857,8412728729038313152669),(1858,124806650757288),(1859,8412557571359201657000),(1861,9187518983037966016681),(1864,1012654900665982928595003260938),(1865,990912328102273181),(1866,68915671624569631903293594),(1867,6899906541816393212043),(1868,34155991763780352463994912),(1869,8855148809891133005857),(1870,13577312604387052888081),(1871,1085496716705276043),(1872,9298240006267967332527),(1873,68915671629080378624761991),(1874,13577312604387119996975),(1875,9298140877039728304144),(1878,101167351849095),(1883,1135036313881682090),(1884,8855148803289835233310),(1885,824246152782233734),(1886,968375087236792467),(1888,69823878640316744065187990),(1889,968375087236694151),(1890,8523364137141049614495),(1892,9298239962829606625341),(1893,986388934379659398),(1894,1053941280395296874),(1898,8855419025868774957083),(1902,96218407903275),(1903,1058470171944280203),(1904,1008893188151312417),(1905,225322920576877649162462814222),(1907,1135043456008986717),(1908,126455918198952),(1910,279803768724178316658479456278),(1911,1139539913039011979),(1912,11806425149670160719904),(1913,1585388571379499040),(1915,197919140020263),(1917,23878056036510077672480790),(1919,1035933478015475745),(1922,118761685672083),(1923,792357796324581029851909455904),(1924,2072790),(1925,10551749296938616569873),(1928,309517351944682983435171766286),(1929,1072111387911702669827462397966),(1930,792357796324418850233786949664),(1931,7932924206644854997131),(1932,123315045737123898500644930),(1934,6493974569610130817105),(1935,8080601748622762098766),(1936,66498483964537087903039633),(1937,111234162421339913628229664),(1939,66196547657538609962229900),(1941,1085468127255675049),(1942,1044962121572728967),(1943,2914887322415409610766),(1944,737839769391406242160554893322),(1946,940910601039015841510602686524),(1947,66496823744058005826723980),(1951,1080962878159519856),(1955,69521019991610430659412102),(1956,1026919682966642856),(1957,10551803340134145040398),(1958,8892357580805170086086),(1959,1117021362930966571),(1960,9298023790046486437952),(1961,7600896314764337471503),(1963,8855491099955487432747),(1964,41875550224941885146564326238527291406),(1971,986402128519151755),(1972,871585959134110393705056444448),(1974,9298086840441269624910),(1975,9298239962829606887517),(1976,1117005960439914511),(1977,7637740263871517638790),(1980,9298023790048297885727),(1981,9298240005716868702286),(1982,8855139800492855271457),(1984,96218408640561),(1985,8670987646369057202315),(1987,986403780672282771),(1989,9298140900131283918875),(1990,65289853522512868277403784),(1991,74960485190077466081837190),(1992,708167595791243854139286085654),(1994,1022435325195247754),(1995,7932924208843878195342),(1998,990912328303599755),(2000,8523368657784717525126),(2001,13577312604388730609711),(2002,777488611213829415970521333810),(2005,38884381549102805915778324874065657998),(2006,571993284664942018605995933830),(2007,986405980031377547),(2008,8671010164919097753807),(2010,70730683838633239379574991),(2011,702645114417717281),(2013,995411526864330902),(2014,118761685377159),(2015,8855121781696299016225),(2016,74962256293718157952106630),(2018,515044717463179285298995609736),(2020,44131105699797613446176793),(2022,954879131560116373),(2023,1058470171273437386),(2026,27808651527885493341773846),(2027,29319845682389375690997777),(2028,97019654687312215718232095),(2030,1035907086716248113),(2031,8855419053355559501905),(2032,109412398870107956041179215),(2033,856720401243413320762238025787),(2034,65289927079803932852248712),(2035,8855364983771751915550),(2036,309519165923766780676683456544),(2038,827016490425324027076103684110),(2040,7600900817820719300686),(2041,15827815375333176762400),(2044,10551893430268634284049),(2045,71032767692543465094471831),(2046,64986515114354248252702858),(2052,7084198277837396107289),(2053,581900130816564151434351984796),(2056,616563963442885807079053992070),(2057,66496823744058005491163275),(2059,123314123386405014953541657),(2060,264946674421302480245042307086),(2061,96722588789153246367678496),(2062,968375087236817043),(2063,972895731307700371),(2065,12322785372643577421855),(2066,12986944727088460570656),(2071,68916852234211894783967389),(2072,837770147884556457),(2073,50475051297868320851886094),(2074,8377647825138995449960361045000223),(2076,3874140545991747928098),(2079,37887480728195765903539943364824760456),(2081,623994324093756131316914692244),(2084,96718677764131256539545629),(2085,129204025663563),(2088,1058466323519627465),(2089,990912328102273183),(2090,12765709902292852555850),(2092,1661872248266997774),(2093,6899911046515867697290),(2094,309519165923762285324668370958),(2095,1121496924475957398),(2096,1040455772025577647),(2098,7932964730244871307328),(2101,8080610766818475344011),(2102,344403642784541989143871934271339628847118),(2103,1414190210337841178),(2104,27506087995559712257204238),(2106,76472970648196653763518603),(2107,1292566082363932698),(2108,34155991687204313848209440),(2111,1058466323049865370),(2113,326707630253518696933628729457309870325900),(2114,12987070831177367224352),(2115,458071970269077539887304269856),(2116,1080969475833340078),(2117,1860004240370647054),(2120,12987016787981637378080),(2121,1040445325121503367),(2124,123314603015258981840576578),(2125,11806208973589243486237),(2127,2072806),(2129,8855405529915917942896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2519971 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276a1a1c40114d5 0x21821abca6715be 0x14cc297896120e2 0x2f24168834306ae) (w 0x323420585130b7e 0x2ac5f387f9056e 0x2344f988e10722 0x1c1c804874086af)) (q (w 0x1e3c13b435995c2 0x3e842988cbd13f2 0x15ec046835906ae 0x564098827102e2) (w 0x9de08085f5134a 0xc9220ec3911791 0xb441fe841d08a2 0x21c042827700f2))) (q (q (w 0x16fc1ab8fa10a62 0x40404683590a26 0x9c42fa89a502e2 0x2a3a13bc1590262) (w 0x1dbc53542cd859a 0x2bac7108e29064b 0x8c41c283fb0af6 0x269469b8531010e)) (q (w 0x9dc02581310bea 0x8b406e42778202 0x2044cc82a70976 0x5641ac8277014a) (w 0x2694138808d0262 0x8b608081710bea 0x17d44d281310519 0x276c1668a3c84ef)))) (q (q (q (w 0xfe40ac8451051b 0x169403c808d024e 0x5c413885bf0af6 0x8b406083fb0a26) (w 0x40413b80850a62 0x9de0808277010e 0x56403c83430519 0x3164192428d8b7e)) (q (w 0x3e2c32989d4864b 0x1acc11982cd0c66 0x22845868ac3167e 0xb344ef43439156) (w 0x11441a181b11482 0x262c02586d90f0a 0xff419282310912 0x2342df8159051a))) (q (q (w 0xb3c2f3857f0bea 0x2afc2d385a1024e 0x9c4046857b0b4a 0x30413b851302e2) (w 0x21c2998531045a 0x386c07f8101010a 0x4c42fa89a504ee 0x1ec04282208203)) (q (w 0x92116c28b0363 0xacc4e541018202 0x17e4012427191a6 0xa1c80941018202) (w 0x169414a86aa84ef 0xa5608089b6851b 0x7060e0834f1395 0x15f42bf8513058d))))) (q (q (q (q (w 0x194c01a803d16f6 0xf64dc89c91376 0x3b844c18b4d0f0e 0x4c408085bf0302) (w 0xa542fa85f9197a 0x27b46cb8698864b 0x26ec00e89c88687 0xd0c4de895b1366)) (q (w 0x8dc2bf8a8710f2 0x761b580ab040a 0x1ac475b82bd05d1 0xba62f88a931b4e) (w 0x14cc34c8aa90af9 0x15fc00b88dd1d4e 0xba40258205003a 0xa24110401d8f2a))) (q (q (w 0x1a647ea89d48513 0x26ec32989c885d3 0x2a1c2bf887905d2 0x16fc1b58f91040a) (w 0x2584329836e840b 0x12c2ce87c30922 0x764dc801d040a 0x8165a685db1381)) (q (w 0x7649c8cbd003a 0x15f403e80750511 0x69c42342898a66 0x69e5708c9b0512) (w 0x69c00e87870409 0x4040ac832502de 0x32f42f285e90262 0x7614a85f50bf2)))) (q (q (q (w 0x4c4080816f15f9 0x16fc01e41a7852a 0x4c408081a70302 0x4040458101133a) (w 0xa542fc801d1326 0x8dc75c892a803b 0x221443f8ac31642 0x19e464d84190d32)) (q (w 0xb4417282c31696 0x1c2c5f5864d0e1e 0x2f2c358804b0c92 0x121c2ce807d00fe) (w 0x15fc5c680a50a5e 0x1c3201ec0ff17b2 0x2afc01e82a70556 0x14bc5ec80351e9a))) (q (q (w 0x56400e85c5171a 0xa542fc81010262 0x352c4e0401d81fe 0x40401ec999006b) (w 0x69e14a801d059e 0x4040d388cd0855 0xa5416785c50bf2 0x14c401e41a7803a)) (q (w 0xa5408082cf034e 0x40449c403d803a 0x26e416689ae834f 0x34c41c8190840b) (w 0xa261678d5306ce 0xbac069883912e1 0xbaa144cd1f0512 0xec4ac82e59aa6)))))) (q (q (q (q (q (w 0x2f341d4819085d3 0x9dc17282e9040a 0x15f42898087010a 0x25ec1448b4d0182) (w 0x56468f803b0302 0x4c40d381010b7e 0x17a4262801d059e 0x17d42fc8cbd0bca)) (q (w 0x2f3201ec03d052a 0xd2042c2490362 0xa5408082cf007a 0x404609401d803a) (w 0xd6001801d803a 0xd400ece4b0039 0x272c47289fa806b 0x24644f689f513ee))) (q (q (w 0x2ea4440818e807b 0x184455d41018b2a 0x2702098c0ff0bee 0x64607f82cf036a) (w 0x69e26286770b99 0x17520dac0ff0995 0x3fc338420581fe 0x7e607f81f88513)) (q (w 0x187a14ac0ff1809 0x3fc00a42e581fe 0x4e07f8012802b 0x30c2007c0ff001d) (w 0x3fc54042e981fe 0xc9607f8d0485d7 0x34721a1c0ff0d01 0x3fc55c434f81fe)))) (q (q (q (w 0xd6607f8d4c86af 0x2c721b3c0ff113d 0x3fc688436f81fe 0xfe607f8d248753) (w 0x2e021fec0ff1bf9 0x3fc743441981fe 0x10a607f8e94883b 0x2ed2215c0ff1d45)) (q (w 0x3fc760442d81fe 0x10fe07f8db68873 0x255a223c0ff1711 0x3fc7a6446b81fe) (w 0x121e07f8e6488f7 0x39ba254c0ff1565 0x3fc33444c381fe 0x132607f8e82898f))) (q (q (w 0x109a265c0ff0a3d 0x3fc2d5442781fe 0x140607f901089f7 0x41b228fc0ff207d) (w 0x3fc738454581fe 0x158607f902e8aaf 0x23a2b1c0ff20e9 0x3fc7a4408f81fe)) (q (w 0x164607f8abe8aef 0x18822cbc0ff15a5 0x3fc1b4459d81fe 0x16ae07f8bca86d3) (w 0x2efa1b1c0ff06c5 0x3fc1d345bd81fe 0x175607f8e48874f 0xc321fbc0ff07ed))))) (q (q (q (q (w 0x3fc27e430d81fe 0x176e07f86da89fb 0x1c122f3c0ff1c1d 0x3fc47f45eb81fe) (w 0x6607f80188bef 0xaa2308c0ff0f39 0x3fc24042a981fe 0x40e07f81028903)) (q (w 0x34e207bc0ff01ed 0x3fc4d0461f81fe 0x105c215840081ff 0x80c04946218592) (w 0x1f2c3fd80f3046a 0x24c410833a8127 0x213425e87c71116 0x1cec35d87150e26))) (q (q (w 0xe5419085d70e72 0x47437d801e8127 0x8d407a829f0052 0x1f3461a8373046e) (w 0x24c4558b0d1586 0x7e1ca86890d32 0xbbc3d4880f05a5 0x3d414f8029023a)) (q (w 0x1f341b98237046a 0x7c4428b0d1586 0x305c778401f872a 0xc744e6846f13ca) (w 0x283c0db86fd0626 0x1fec41a8bf3046a 0x20744108aa11126 0x2832049c4b1095a)))) (q (q (q (w 0x11dc1b384070842 0x26cc22784510e36 0x153a079c2d102b2 0x11bc4f280f3182e) (w 0x27f40208a0c81e7 0x7bc0f888331366 0x12bc25686391402 0x8d43fa80491e5e)) (q (w 0x24c56f89cd036e 0x2b7c4e6837301e6 0x3ce04983710626 0x224445080070e6d) (w 0x3cc507871117e6 0x12c4256809306e6 0x24e25b84b3096a 0x3ce631803511ad))) (q (q (w 0x2d8c23d40f585d2 0x80e29780f309ba 0xbbe25784ad20a9 0x1ba219dc61501e5) (w 0x21e434b43958612 0x12bc25682c688df 0x194c59f85d2858f 0x1e14506447785de)) (q (w 0x265c1c8873c88f7 0x28042e488331e2e 0x3ef423d8a0f0ca6 0x11a445486050bfa) (w 0x92413a88d50b16 0x12ac5748241014a 0x5f404689e5095a 0x2ecc41944699366))))))) (q (q (q (q (q (q (w 0x75c0ea81d31a1e 0x11ee4d9817d03b2 0x1a24505446988d2 0x283407986050f1a) (w 0xe447898885140e 0x11a44fe80db132e 0x2ba4052808d13ca 0x90413a88d50492)) (q (w 0x27fc4d9817d08f6 0x29471a44699406 0x218c3028f1319b6 0x12ac53f89310726) (w 0x5f404689e5095a 0x11ee0a489971366 0x11ec25ac78d1415 0x29fc341901a88f7))) (q (q (w 0x273422c878d1416 0x12b425589fd08f6 0x9a45068a0713fe 0x2344f284691236) (w 0x20ca25bca031366 0x1046048447026e 0x5f45038a0d096e 0x2d5225bc9b313fe)) (q (w 0x265c05288d50722 0x27944808357061a 0xb44201840b011a 0x281c4d9817d0812) (w 0x282c3c38a0e8ba7 0x2794134847a8c53 0x11ee4ff89b3011a 0x20d40108a7f0969)))) (q (q (q (w 0x283423d89cd114e 0x102c2e989fd140e 0x27fc0be84b70806 0x246c13484ad0956) (w 0x26cc04689e508d2 0xd5c4ff44699406 0xb348388159014a 0x24fc12e84af095a)) (q (w 0x26cc04689e508d2 0x20ca166ca071406 0x2dcc1eb90510b56 0x27fc02080f31756) (w 0x14bc50389b3141a 0x27fa23dc2cd1402 0x1934675857f07ae 0x7483f8ab1036e))) (q (q (w 0x24fc12e847b02b2 0x26cc04689e508d2 0x28042978a071406 0x191a166c9cd059a) (w 0x14d414ac529052a 0x11ee1a4846b064a 0x6dc0de8a011236 0x24448388a0d13fe)) (q (w 0x27f407780bb02b2 0x12b425589cd059a 0x11a449f825d095e 0x281c501808d13ca) (w 0xe4c25a42cd9366 0x2ec4318f13141a 0x97425684ab175e 0x2344f28469127e))))) (q (q (q (q (w 0xf5a25bc9b31406 0x94175c0f305d6 0x14bc2e9c6490b57 0x21d410184048c73) (w 0x1040128cdb05c6 0x18e40f881ef1066 0x281c4d984b713fa 0x120c1b44639859a)) (q (w 0xb6c5b6891b141e 0x26a432a86531cee 0x440c483cb1d7a 0x1bbc3028937162e) (w 0x12bc25680f31812 0x2794234893f04ba 0x26cc5038a03011a 0x12dc4fe89ff1402))) (q (q (w 0x27f2241c2cd0c72 0x27fc5618fb11926 0xb1c43986050afe 0x12b432982ef162e) (w 0x11a449f825d095e 0x281c501808d13ca 0xb1e24181591366 0x188c3c380c10425)) (q (w 0x137429987210afa 0xcdc503846901e6 0x12b425580ee85df 0x2794234893f04ba) (w 0x12be50189b3011a 0x5fc0bb82ef1065 0xb1c50789ff1366 0x12bc4fe82cd06d6)))) (q (q (q (w 0x2ac2163c48302b2 0xb1c500852f0b56 0x56425789fd003a 0xb1e50389b30906) (w 0x280428584770c51 0x188c36c834f0afe 0x13744c588330c0a 0x744ff817701e6)) (q (w 0x2794234893f04ba 0x195c1b58a03011a 0xb1c1678a071366 0x9741c98092803b) (w 0x2344f28469127e 0x2832049ca031366 0x2940498a0b1902 0xb3c5038a0906ae))) (q (q (w 0x76163801d13fe 0x2ec04984b51419 0xb1c504801d13fa 0x1cea00ec469127e) (w 0x224c45086fd1dba 0x29fc2c4885d0042 0x1b7c26e8a0b13fa 0x12b42558a0d13fe)) (q (w 0x418416f8a030962 0x1bc41678b090db2 0x281c00e89971366 0xb1e7ca81928127) (w 0x294069857113f9 0x12b425583350462 0xb1c0cf42cd9366 0xb1e16f8d4b01e6)))))) (q (q (q (q (q (w 0x2945058ab711a9 0x15c453f80ad05df 0x27fc16682c713fa 0x12b42558863141a) (w 0xb7c234893f1406 0x281c00e89971366 0xbba163c0931412 0x15ac2b88a7f0b16)) (q (w 0x1cea166c4ad0956 0xf4c50590390b12 0x2adc24b84570932 0x273481883870aee) (w 0x8c4563838311aa 0x12cc4b380a5015a 0x28244f2893f04ba 0x22841638a970126))) (q (q (w 0x281c16f82cd0042 0x11a4501801d132e 0x39f2166c9b3011a 0x108424c8367070e) (w 0x240469a840b07ca 0x2834166823702b2 0x2794234893f04ba 0x26cc16f8a03011a)) (q (w 0x2824503801d132e 0xb1c5618a970126 0x368c60489fe859b 0x97469a840b1b56) (w 0x2344f28469127e 0x744cb82df1406 0x24c50489b3140e 0xb344fe82c7152e)))) (q (q (q (w 0x352c03c8f948127 0x56411b89ff014a 0x2b0c16689fd0126 0x744cb82df058e) (w 0x2794234893f04ba 0x281c50189b3011a 0x743c78a0c803b 0x188416c843e803b)) (q (w 0x2cc0e5823480f3 0x740ad8e908127 0x35e435684ba8397 0x1c42e842c7894e) (w 0x2fec08e802b09de 0x2ec6c4885118ba 0xed2038c01d0b12 0xaf2166cc0706ba))) (q (q (w 0x76c0f181df1bd6 0xb141618485060e 0x27c25f836b059a 0xb363c98789051e) (w 0x32b41629089180d 0xdac1478793059a 0xa3e04f84c5097e 0xdf2162c2d9001d)) (q (w 0x2a6411a42cd873e 0xc1e5a789de85df 0x1c721bec66f0d55 0xe7e642852f1f9e) (w 0xcdc197842b054d 0x17240bb83f887cb 0x14a40da442b9162 0xb8c10b85c508d6))))) (q (q (q (q (w 0x1aaa10bccdb18aa 0x17140da446987fa 0x120e061824688ef 0x7ce32489ad03e5) (w 0x1ebc4238d3715e9 0xa647e244ab814a 0x52e2e3814a8533 0x12b613a8ddb1685)) (q (w 0x12be34285e50859 0x8ca258c4770859 0x94c49e44b3a0ee 0x94e38388f711a6) (w 0x2dca25ac7bf0f15 0x129c6f444b782ee 0x5cc0e98011001a 0x15c63cb89fa8ad7))) (q (q (w 0x95c12a85d194a6 0x1874483425792aa 0x18e621088fa8c53 0x332a162c6210589) (w 0x1ba410946699ac2 0x15f42ba85fb0182 0x3cc30e84888427 0x3f9418581ae8ce3)) (q (w 0xa2e0a386170516 0x3122185c4750fa1 0x38a31dc3810c76 0x1f943bd40e3866e) (w 0x254474d8ec9046a 0x15343e7468194ee 0x2614340820b07b6 0x1fd41ef87ed1d92)))) (q (q (q (w 0x24b453b8bf105e6 0x8d454388351e0e 0x1a041a6848d12a2 0x8d454388351e0e) (w 0x12a105c951091a 0x1d34668434d9202 0x193453b806308be 0xba429481f306de)) (q (w 0x29d42fe8bdb0c0a 0x4b452d89850022 0x9440f789df026a 0x25440ee892d149e) (w 0x18e518801d03ce 0x170421e82f30631 0x2a5c3da909b092e 0x24040e742f3803a))) (q (q (w 0x1a5c7b7836f0a26 0x27dc35182f3110a 0x45c0ae89c5011a 0x4b40db8a5b130a) (w 0x7bc4ef81350266 0x25440ee892d04a2 0x189c2a241cf83ce 0x1a5c3268f6f0cbe)) (q (w 0x2a1c2c2858110f2 0x287c0e78233154e 0x13343028a691352 0x29bc30185fd17b6) (w 0x6dc52d8985022e 0x24b41288135025a 0x740f3895103ba 0x29d2031c68f00c6)))))))) (q (q (q (q (q (q (q (w 0x4d40318a4f17da 0x18c31485fc80c7 0x4d40968a751462 0x172485183f880c7) (w 0x18c00889c51462 0x364c105406394d2 0x3de08180f6822f 0x73e480886b14d5)) (q (w 0x6a46588e4f0d45 0x2b3449689f70c0a 0x2b94535425180c6 0x28c4527825111ae) (w 0x9f44fb88010f66 0x9cc0ca827b02c2 0x1282128c9c50bb2 0x221435181c3077e))) (q (q (w 0x1a645a78307039e 0x2b34128821d01c2 0x9ec1238a4f125a 0x6542ec82730492) (w 0x44006827d138a 0x73e0b080631482 0x73c099886b14e9 0x1a5a0b0c9c502c2)) (q (w 0x30fa0e7cacd1efa 0x29a2128c653165a 0x102c81942738c22 0x3efc3d980a504f7) (w 0xc341ab8c451b46 0x9cc0258a691812 0x5844e2808d13ee 0x28c2139ca31086a)))) (q (q (q (w 0x81a139c27302ea 0x29a416f827d9b46 0x10d4574856b014a 0x27140b981d3143e) (w 0x9e410e8a4f0492 0xbce518827304ea 0xbce1798ddb1461 0x28c40e78ca70a8d)) (q (w 0xc1e4968a41149e 0x4d45b780e115d1 0x4400685fd14d2 0x70c21a86a304e6) (w 0x24b404689f704c2 0xbcc0b98a41120e 0x29d2139c06302c2 0x2ca418382730c2a))) (q (q (w 0x10d4351882b10e2 0x2344fb82610386 0x5cc5208907125a 0x28c4031816105e6) (w 0x29d45f68a3084e7 0x9cc1418195026a 0x20ac4388b29060e 0x5cc4fb86a304c2)) (q (w 0x10d40b08907011a 0x2904179892d0386 0x39da0e1c9c500c6 0x794008800d08a6) (w 0x3cc2139c1c313be 0x405c5dd88190a32 0xdd40e790250c0a 0x20d441e8aa11652))))) (q (q (q (q (w 0x2b3450f8273092a 0x3f41c484a70196 0x231c20582d116aa 0x27140468e4f0b9e) (w 0x91c0258249014a 0x340ba81491a8a 0x241c0318a4114b6 0x70c4ef81e502c2)) (q (w 0x586518801d149e 0xa0c53a86150df1 0x5246a289c5048e 0x7940088a3102ea) (w 0x5860b081c313be 0x29d20e1c50d0095 0x5a42fe41cf8f1e 0x9ce00e831682d3))) (q (q (w 0x1eaa179c01d0f51 0x743334307803a 0xc6600e8840862f 0x21321b7c01d0f45) (w 0x7425e43bf803a 0x123600e879a88bf 0x1112250c01d0f3d 0x741174445803a)) (q (w 0x6e600e81b8845f 0x147225ec01d1e31 0x740364519803a 0xbde00e82f680db) (w 0x40d228ec01d202d 0x744214545803a 0x153600e90988a8f 0x3822104c01d0411)))) (q (q (q (w 0x741a545c1803a 0x184600e88bc8697 0x2112313c01d1149 0x741914629803a) (w 0x7600e801e8647 0x3ea00fc17f0811 0x1bfc5d140fb8456 0xb1e04682c68cbf)) (q (w 0xc2a1afc2c906bd 0x2347c7430b8592 0x62e133818a8ccf 0x192a133c9a301e5) (w 0x14c40f58f67006a 0x27b4055801c8d03 0x7646989f5127a 0x10de24b843706e1))) (q (q (w 0x3cc16585e3069d 0x41aa165c02509ba 0x6d420c8f470136 0x2c2fb80350b8a) (w 0x12a1a7c5311772 0x25344b680d305f6 0xbee29887d90af2 0x1a644428ac31c59)) (q (w 0x17f40ac817d04ca 0x292c2e2860f0cc6 0xbec2bf85a30832 0x29b422d834f1252) (w 0x29ac4ed89f311c2 0xb2c3f0808d004a 0xb0c376872485f7 0x113c2288d271a52)))))) (q (q (q (q (q (w 0xd4192807f0962 0x1e343248bb906b2 0xbec7d781f118be 0xb2e04685310596) (w 0x27ec474850d12a9 0x250c5d5829685f7 0x14c449e893b15e2 0x7ac03e81b7011a)) (q (w 0x2bc44928296869f 0x6dc298850d11a2 0x23407e834f00fa 0x1d344f8870a8963) (w 0x1fd43e989f507be 0x93478580ab063a 0x12c44e588d31232 0x14c417d80fd069e))) (q (q (w 0x6dc04681c10596 0x29b2055c1eb0106 0x29a453388e106a6 0xd842bf89f313b6) (w 0x2ac025823120d6 0x1f4041808d0596 0xedc49440ab80ee 0x2a541188a83036a)) (q (w 0x1f404181b70a62 0x29b41c983e2849b 0x2eac534829713b6 0x1f40db8531004a) (w 0x2ac126804b0596 0x27a45d589f28157 0x1f404685310156 0x169404781108157)))) (q (q (q (w 0x9245e686d30496 0x1f403b81eb0156 0x39ac5e6408f811a 0x3ec124808d0486) (w 0x30406886d28157 0x2532055c08d0156 0x250c15989530676 0x9207dc8c91276)) (q (w 0x2b5c497424d8676 0x1e3c4fc88e713c2 0x174c14b42b3811a 0xacc138853116ee) (w 0x34c02580fd01f6 0xb2c05280c101a2 0x2340e0808f0156 0x2ac29883588157))) (q (q (w 0xd46aa408f811e 0x3ee06983588157 0x9c604781e10a62 0x17dc25f84d30425) (w 0xd47a342138a62 0xa5e516800b0426 0xa6c2018d810449 0xb3c4c586711c22)) (q (w 0x178c70181f9006a 0x84c060807501a2 0x2eac07982eb07ae 0x7841388297004a) (w 0x2342988011011e 0x16544f6408f8596 0x29b200ec8d3003a 0x29a4025801d1fd2))))) (q (q (q (q (w 0x804227845314ce 0xd6400c80c100fe 0x1a0404680610022 0x2c31882cb0c9a) (w 0x14c43248faf05d6 0x7c407d808f03e2 0x29aa00cc531011e 0x130c175860105d2)) (q (w 0x11fc2938649006a 0x3ebc0f88c5f003b 0x192a047c0190a62 0x14c40088d73003a) (w 0x141c2fd401d8032 0x18f414484d30af6 0x344055864281a3 0x14c4008800b1756))) (q (q (w 0x7403e808f0032 0x8c484f401d804a 0x7406983590106 0x26ea00cc5310032) (w 0x26bc48a89c911da 0x4124486401d9386 0x2702047c93d12aa 0x64298864905d6)) (q (w 0x34600c89c08157 0x2ae00c80ab136d 0x1f40688bab136d 0x6629880190156) (w 0xaac00c8d590761 0x8da055c9ad0032 0x11a447440d182b2 0x27ec7bc82590996)))) (q (q (q (w 0x95c48586170f2e 0x131425f89550492 0x7e604689c881f7 0x3ec529825d13f6) (w 0x136c248420192aa 0x84e0a9812b036a 0x6d401986af0921 0x17f41098573035a)) (q (w 0x92469986010067 0x84e3cb8201040a 0x974529803318ad 0x92410989fb1ef2) (w 0x95c485820512aa 0x96c2e840338402 0xcc100c8e904b2 0x84e51a803392aa))) (q (q (w 0x7d2100c20112a9 0xdf40d681470b9a 0x1e5c1fe80591ef2 0x255412481b50402) (w 0x245c02541f585ca 0x278c522863f14e6 0x1c2c1f68485172e 0x784041857f1446)) (q (w 0x410c114807d03be 0x9dc0d786ab051a 0x19ec07b8a770362 0x27ec7bc879302a6) (w 0x25540fc82e50492 0x15c207bc1f50426 0x255407b88e904b2 0x3dc12b890a81ef))))))) (q (q (q (q (q (q (w 0x3dc07d8a3481ef 0x3ee0f0846a81ef 0x6c636e83191119 0xe0c1ff83050aad) (w 0x272c12e893a83eb 0x255412e89fa83f3 0x84e2c487ba8403 0x2b62114c7111c85)) (q (w 0x385a12bc653163e 0x98c2ed425b866a 0x5d4154425d81e6 0x1e043be8d4284e3) (w 0x96c29a81eb019e 0x1d9c47840cf99a6 0xf6427b9038851b 0x21e424b84992122))) (q (q (w 0x2a1c1194297906a 0xace40d8d348553 0xb2e66684211d15 0x18a441882af08cd) (w 0x57432986510a3a 0x1454401836e855f 0x842b7856d09a2 0xe5c157869910f2)) (q (w 0x5740c68499092a 0x2b0c0498ad9046e 0x33e43048607152e 0x1b460c42af8b12) (w 0xb961cc83970dba 0x1cec39c8351052d 0x1441a82e5092e 0x222c11a84d1150e)))) (q (q (q (w 0x117c329862f1006 0x3764812869906de 0x2214455856f0ada 0x182430382af10c6) (w 0x1b439c40058b12 0xabe43188ab1bae 0x10340c68a8f08cd 0x2a5c56184970932)) (q (w 0x19fc119418d855e 0xc1c36e81c70e76 0x63415682b10396 0x200c418888b09a2) (w 0x1944313851d08be 0x182430386530caa 0x1405b80b30b12 0x1a645a0814e831b))) (q (q (w 0x4f409187f6855b 0x24c0e582328247 0x4f60ad82f28127 0x15ba157c21b0095) (w 0x272a172cfed1fbe 0x1f6a17dc9eb039a 0x138c36b43198942 0x234045434f85c6)) (q (w 0x5bc02783ee86a3 0xdf630e8cd686b3 0xe5e30684c917f9 0x55e0ab8f8d0bf9) (w 0x4c61ab813101e5 0x15630d816f00a9 0x11aa1d8c4d90369 0x230c6f543b78a56))))) (q (q (q (q (w 0x5ec1a88c5704ca 0x92412280390186 0x110c69143e382f6 0xb8c68b82410812) (w 0x341248d570116 0x40621f7c4e302f6 0x27dc4f589f50b1a 0x29459289cb11a6)) (q (w 0x185453543ff81fa 0x30c01c826d1a1a 0xf8e1f783e306a2 0x3edc469825f1231) (w 0x9241f1824487df 0xcfc02543e382f6 0x2f343f183248887 0x117e1f18351024e))) (q (q (w 0x92c26d816f18ad 0xd4422f866f098e 0xa3c3db445f87c6 0x314844804b02aa) (w 0x1e4c006810d022a 0x94c374809f0c1a 0x117c35586170496 0x119e1f183510492)) (q (w 0xfc604f83f10f15 0xbc3018da30115 0x3c1f881e317ea 0x1440188c0706be) (w 0x92c129809f08ce 0x185c30686130dd2 0xf8c1a882490d56 0xdf4093402f88be)))) (q (q (q (w 0xd441f1802f08bf 0x3c26d851088cf 0x11a604f809d036a 0x11a423fcfbd0219) (w 0xd640d681b302a6 0x2b840b7804f08ce 0x9240178127179a 0x11fa017c3e306a2)) (q (w 0x132a233c249009e 0x119c57086ab0fc6 0x119e1f183510492 0x1aac265805308fd) (w 0x924233812704a6 0x1f22029c3e306a2 0x1aac33d84cb19ba 0x341a88249024e))) (q (q (w 0x152233c02f07c6 0x15635584cb0432 0x6cc0d6815308d1 0x154570804f06b2) (w 0x924029846702de 0x55a029c3e306a2 0x92c369816f009e 0x341a8824900a6)) (q (w 0x3bfc525405387c6 0x55e0fc89d480ab 0x13c086802f1bd5 0x2f34102809f0492) (w 0x14c30b835115c2 0x5543c541f987c6 0x3140259089051e 0x1834006810d022a)))))) (q (q (q (q (q (w 0x1e4c129809f0992 0x92409380530dd2 0xf8c1a881f90496 0x14f43938564822b) (w 0x3c1f881fd158e 0xb4603835f076a 0x340408a80510062 0x1ba4264809f0f26)) (q (w 0x94c3c4860d0c26 0x14c0fc81270496 0x2c1a88249005e 0x3394535400f87c6) (w 0xb40bf89c6805b 0x94c3c783fd0c1a 0x3e00783e306a2 0xe0c1c283050aed))) (q (q (w 0xbe3c78a6a805b 0x3c30b816f19ca 0x5bc6728054801f 0xd441f1800f024e) (w 0xf8c007812706fa 0x774322400f86a2 0x38040c140518b92 0xd445e6800f00a2)) (q (w 0x22c0b8834880a3 0x49c1928cd700aa 0x1460288351179a 0x17240ee82bb0065) (w 0x2f34093801102ca 0x804529403386a2 0x6cc0b8808a80a7 0x4c02c810b060a)))) (q (q (q (w 0x54c3d28205036a 0x784040852b02a2 0x60c33c8095010a 0x3c124803300a6) (w 0xd445708bcd024e 0x544107403380a2 0x104404a8277044a 0x164086810b09fe)) (q (w 0x14ac7938205036a 0x49c12480950102 0x1dc41a88ae1179a 0xc9402c861e810b) (w 0xf9c60f410b8cee 0x17246ba810b0446 0x9240428183028e 0x2b845e68127001e))) (q (q (w 0x60a042c77106a2 0xcc04281e103ba 0x3c1a88bcd00a2 0x16c424e859c8067) (w 0x185c3c486ab0b52 0x96412a80170e82 0xd4412484bb108e 0x642028c66f001e)) (q (w 0x1214367817119ee 0x142427f8aef041e 0xff40a885b7044a 0x1714116855100f6) (w 0x1aac3c482110c92 0xb3c00783510c2e 0x380c124879303c2 0xcc02880190cde))))) (q (q (q (q (w 0x1efc2f4821080f7 0x1ec12980950442 0x19bc02881e11c06 0x14601983510492) (w 0x1ee004824f12a5 0x144042c3770f1e 0x17f2028c03306a2 0xd44125861702ca)) (q (w 0x19bc639410b8b92 0xcc02885c90216 0x14633786468067 0x98483280810775) (w 0x144004864b0c8e 0x924120816b0e82 0x3b2c045405186a2 0x14600780510217))) (q (q (w 0x902085c00f0215 0x3c42982610a1e 0x3eda08ac2490086 0x92408a84b90d6e) (w 0x97c35b88d2822b 0x246425d84b90e82 0x10c0078351022a 0x30a432441158492)) (q (w 0x1e2460f416f8cde 0xb04394866f02aa 0x1714085811502de 0x10c007835100a2) (w 0x143c46140518492 0x1f0c25d826f09f2 0x924021800f06a2 0x9b2085c03300a2)))) (q (q (q (w 0x42c39482490d6e 0x42e019805106a2 0x8fc05e80eb0f85 0x42c149826502d6) (w 0x924021800f06a2 0x2df2085c03300a2 0x42c0f581d901d6 0x924019804300a2)) (q (w 0x24ba019c00f06a2 0x32dc30e89f904d2 0xa4c01981fb026a 0x1874528404386a2) (w 0x7ec09a8043196e 0x9041a882930066 0xd44149816b0492 0x1462c885788087))) (q (q (w 0x5ac02180bd0489 0xd44124829304ca 0x3ae30280f28087 0x42e02184ad0115) (w 0x31f208ac2491bb5 0x55600782491cae 0xd4400781150209 0x9b40b5824918e2)) (q (w 0x10e021810b06a2 0xbf4082c3ef0e81 0x42e1a8868b0bca 0x1a208ac26b11cd) (w 0xffc2de86b10b1a 0x29f44f38e1d0102 0x39840a08d830096 0xd4446989f70976))))))))) (q (q (q (q (q (q (q (q (w 0x132c1248ddb001e 0x1d042e682fc80d3 0x376c33d8069022a 0x1e3c3c986ab0216) (w 0x1a612487890dd2 0x185c0ea809b072d 0x26c7e484ba8137 0x376c35586170882)) (q (w 0x3c1a882490cfa 0x4161a881048137 0x3274120807d1785 0x416082816b05fa) (w 0x26c034410b8492 0x1e3c21840698216 0x185c64e805d0366 0xaf413587410a1e))) (q (q (w 0x55425d80170582 0x9246ed800f06a2 0x2d6c3c9908280bb 0x5046c180750d42) (w 0x1a4124805d03aa 0x10c0198249020a 0x2d0c160843080bb 0x137c2e381af00ae)) (q (w 0xd441fe8cb70bd2 0x185c124878f001e 0x3eec17e406982d6 0x5ac30b80690d56) (w 0x3eec2fe40698492 0x924355878f05fe 0x2413089f88137 0x185412483511bb6)))) (q (q (q (w 0x3c04d861510ca 0x22a034c0690e82 0x416124809b9686 0x92408281750489) (w 0x42e0ba885e820b 0x2d2c56487091d99 0xaf4248884f0726 0xa9c4b082c1057e)) (q (w 0x12c08584bb0556 0x1e2408280a50192 0x15fc007835107fa 0x16a472686e90b62) (w 0x10c01980690b4a 0x4404d404380ba 0x10e02e80430492 0xd4402ecc2f13f1))) (q (q (w 0x29d2034c78f0086 0x29c44f0831d15da 0x102c11882d10096 0x6bc27389f91a1e) (w 0xd440b8860101ee 0x10c1248153001e 0x1f4041870b0116 0x54c2f582772086)) (q (w 0xcc124867b0f1e 0xff400885ad0b62 0x1a43c485a90dd2 0x1a4094808a80d3) (w 0x407c0c340698086 0xd441fe86e90f1e 0x1a404585a9001e 0x3f941458e3080d3))))) (q (q (q (q (w 0x185c007824902ca 0x5c12c84ba8137 0x5c46f64017908e 0x26c3c98e230116) (w 0x1a412986d30c2e 0x1a6021803306a2 0x15642ae8f370b99 0x9dc0c1409b898a)) (q (w 0x6d4257901f02a6 0x2f3400782490136 0xd44093817115c2 0x16cc3c68cd68137) (w 0x26c09a85cd098a 0x1a427f80330ee2 0x26e2f983510086 0x173426287870b65))) (q (q (w 0x3f9409a848081ef 0x17cc04d805301ee 0xcc5708bcd0492 0x10c034812709fe) (w 0xdf42fe403386a2 0x49c0b8803300a7 0x22c021835100d2 0x10c034845e8067)) (q (w 0x3324045409b86a2 0x1a409380330136 0x152019c3510086 0x2b842cd820501e6) (w 0xcc0218351024e 0x3cc12c88e080d3 0x10c1a882530c2e 0x253403480330b4a)))) (q (q (q (w 0x1694129861701e6 0x1a4019804306a2 0x94c30b80f313e6 0xd4401980690b4a) (w 0xd42fd40338086 0xdda01acba709a6 0x33402540698146 0x6d409a8f208137)) (q (w 0x5940a386af0bfa 0x29ac3c780548147 0x22a07bc04306a2 0x83c08880e71202) (w 0x4d409b821f07da 0x3c12485fd035e 0x59400880f70066 0xdf40218351028e))) (q (q (w 0x6d404f855305d6 0x10c1a884cb0686 0x15ca082c0f70d5e 0x185c1be410b8c36) (w 0x42c08280a30223 0x59402183510492 0x14147f240a3828e 0x185c082c28b18ae)) (q (w 0xd4412480a315c2 0x28e0b28043001e 0x2f32085c24f1cd5 0x10c1a880a3010a) (w 0x179c0348e6a810b 0xd44124878f0d56 0xce07b80330086 0x108c1f584d71a1d)))))) (q (q (q (q (q (w 0x22c034c1711992 0xcc0428cd70f1a 0xd44088804306a2 0x1e3c02e40338086) (w 0x10c019812700bb 0x11c410f403386a2 0x1734029404382a2 0x54c6d2856102e2)) (q (w 0x60c0ef832d043e 0xb0c04e84751016 0xcc00782490592 0xd445708bcd024e) (w 0x2161a8845e80a7 0x21404581710ad1 0x77c021801315c2 0xcc1a88127179a))) (q (q (w 0x147a042c0530492 0x5402b8d2f060a 0x5940a380430442 0x924042818303b6) (w 0x2f340938033001e 0x216029835115c2 0x6d400a83c90295 0x5940a3857300ae)) (q (w 0x60c102861f03b6 0x14c0428095013e 0x9240938bcd15c2 0x14e019800f06a2) (w 0x27c081861f0581 0x15e029800f0492 0x11c402b880b0581 0x15e019800f0492)))) (q (q (q (w 0xb040b283c902d1 0xd4412480570f12 0x14c30b8033001e 0x4e402c84ca80af) (w 0x4dc09586ab035a 0x1abc2fe83fd026a 0xcc1a8824902ca 0x39d2042c6170f12)) (q (w 0x3c04282bf0f1e 0xaf202bc05700a6 0x14c0078057010a 0x5c0b2810480af) (w 0x92430b80570da6 0x174029800f06a2 0xff200bc05306a2 0x15e35582210bd2))) (q (q (w 0x15c337867b0b99 0x14c3c789f880af 0x54c1fe405d86a2 0x432042c2770d56) (w 0x1a8426580590112 0x15c2fe8171010a 0xcc12481df012a 0x14c30b80170022)) (q (w 0x1aac2d280e880af 0x2163c782490996 0xd4042810b125d 0xd6029878f00ba) (w 0x1ba412584b504a5 0xd430b860d0d3e 0x5c02983510492 0x303c2d286d2806b))))) (q (q (q (q (w 0xcc1a8803503be 0x192201ac01700a6 0x442e68ce9010e 0xcc27f8cc90bf6) (w 0xd441298617002e 0x14c3c98e230d42 0x5c41804085806a 0x89423a80130116)) (q (w 0x2140da855d0086 0xd412486a11c46 0x5c01981df0f26 0x14c1a882530c2e) (w 0x1aac2f38a6a8027 0x92412986170026 0x4e029878f06a2 0x1740098057185d))) (q (q (w 0x1e3c03d80530f1e 0x22a009c05300ba 0xcc0f4824102fa 0x247200bc0130492) (w 0xcc00782491a8a 0x355a007c0170026 0x1334300401389c6 0x3c01240178c0a)) (q (w 0x17240ba85fc8067 0x10e0ac882a806b 0x121a029c3290095 0xe04025405783e2) (w 0x1ee571804a80bb 0x28da042c457092d 0x1f9c6a740899536 0x256031884e8117)))) (q (q (q (w 0x28e150829f06e9 0x3a641a81590551 0x226a07bc02d1a69 0x16478e41038846) (w 0xa1c32683250d32 0xdd43398372820b 0x4365b7804a8217 0x3de16f82b301ed)) (q (w 0x4460528ab711d5 0x4563c3884914f1 0x4a62b382df0222 0x4a402580bb0229) (w 0x290c5288cd713c2 0x1e4c11589f9138e 0x153c7c08864822b 0x4440ac817f02ee))) (q (q (w 0x2dba088c2df16de 0x3124687412982b2 0x20fc20585fe826f 0x2a3c3fa882918f2) (w 0x4a60e6845b0252 0xdb208ac1151441 0x11f484281399652 0x4a422d86050096)) (q (w 0x278453c80f3039a 0x50651989f914a2 0x271c3c98787022a 0x51e1528d4a822b) (w 0x45601981151485 0x1432883210a8d 0x2fec1cd8a3b0bae 0x297c47588e714ea))))))) (q (q (q (q (q (q (w 0x2944510821d039a 0x3dc7fd82308297 0x2fc7ca827c82a7 0xb7c4518153014a) (w 0x22c16785891466 0xa5a0b4ca7502ab 0xadc39d8371068e 0x16241c98ce11642)) (q (w 0x29d43fc8a871312 0x5a402580bb1336 0x52e0a58a511442 0x290a0b4c12914f1) (w 0x271c08a89e10296 0x266c544901a8297 0x5a453c804b08b6 0x27845108a750f12))) (q (q (w 0x290c4e3814b022a 0x5a60528bfa8297 0x29444738b1b0b2a 0x3340a9416b8c0a) (w 0xc44327806c819b 0x164c44288ab0d2e 0x5be1c98bfb05ee 0xd5c5d585331f29)) (q (w 0x5bc22a901a8307 0xbbc5438315106a 0x60c0528ad91dc6 0x5ac066804b0726) (w 0x181416787710de2 0x137424481cd0282 0x26245218a5101e6 0x4545198a7514be)))) (q (q (q (w 0x1222066c9e10296 0x3cc01241418306 0x1ba418482ce82d7 0x28cc07984dd0912) (w 0x52c08a80cd02df 0x3cc26e8394819b 0x33606689c6822b 0x3320a5c0c1109d)) (q (w 0x18140b440cd8066 0x27e2098c0f30262 0xa5c39d40cd819a 0x56407b41698b12) (w 0x1aec39b4183814a 0x4440e141878d72 0x12a0c8c1bd08b2 0x1364442821b0c22))) (q (q (w 0x193419286990dc2 0x18140db8876835b 0x380c4328cdb042e 0x17240c8892f035a) (w 0x2944475858b0f76 0x239c52f898913c2 0x3da0c8ca331442 0x33209bc2df026e)) (q (w 0x1d4c7fe41918322 0xdfc53c840b0626 0xb7c3c3889b0242 0x20b438541218756) (w 0x380c29a864d035b 0x1a620d9c0e700fe 0x17020e1c5810cc2 0x10343d681dd8a3a))))) (q (q (q (q (w 0x3c9c27d41f98386 0x7ee143809d0b5e 0xa441d983d31cea 0x30fc0d981f91212) (w 0xe341c48a7908b6 0x20d443c84370f0e 0x1fe454383df056e 0x12c4c48a5f0fea)) (q (w 0x1a9c00d41fd836e 0x806207840d05a6 0x2ca40e186290b81 0x20341008c3f107a) (w 0x5740e584a105e6 0x2ca4082420188b6 0x1d40d98e03117e 0x14a4102407581ce))) (q (q (w 0x54402c81af08d6 0x7ec73a80c7082a 0xa400d838700ea 0x242418c83b3050e) (w 0x1e1c53c845b0402 0x85c0fe823702b2 0x6f40e481c5125e 0x297c510822b036e)) (q (w 0x28cc090804b1312 0x1d60fc829080b3 0x10ec1c683890782 0x29e422d8c97187e) (w 0x20a441a88790f0e 0x16411a87f5150e 0x12c4c48a5f1442 0x12c05d8a330242)))) (q (q (q (w 0x28844f08a510242 0x1660c880cd1466 0x17241928e0315f9 0x180467285fd09b2) (w 0x380c14a846a818f 0x16602c89c6820b 0xbbc0c5883d0931 0x5a2056c0ad0736)) (q (w 0x172443241219142 0x380c323821702d3 0x2ec0aa804a8317 0x6dc7fc823511ce) (w 0x4845438a330316 0x115c22c892f0cf2 0x41ba0c5ca751312 0x15240368317037a))) (q (q (w 0x381c84884f70bae 0x2aac5908b290e76 0x22ec41a883b107a 0x1bc4316818b2036) (w 0x29d42c48a5f0ee2 0x12c0aa88e680db 0x29d403683930736 0x271c4f08059019a)) (q (w 0x5561648c5080db 0x1e62036c06d1441 0x12a02cc06d00b2 0x164528406d8116) (w 0xb4c037837480b3 0x20d404281208317 0x3341018a32810b 0x15fc212412180b2)))))) (q (q (q (q (q (w 0x181430d84a9014a 0x3cc26e814107ae 0x2944519852f04ba 0x271c0908059019a) (w 0x6dc098405993f2 0xf5c30d84a90afe 0x48629780f309ba 0x14d4374849f115d)) (q (w 0x3a480d41318a52 0x24bc0e08601037a 0x131c337866d09b2 0x3d2a074c9e1019a) (w 0x406c05d8835150e 0x24bc11884590096 0x1924701808300fa 0x127c66d886501d2))) (q (q (w 0x33402c813113c2 0x20d405d908a81d3 0x116c5b7901b0096 0x190c53c81b70bea) (w 0x3a407f87890c92 0x2784098879314ea 0x9406680591442 0x45401240e9938e)) (q (w 0x1664fc805901d2 0x3a626a85a10ae9 0x28ca02cc03300b1 0x3fe1678289197e) (w 0x1d340888b7f0f71 0x29e44978d7f037a 0x704088c22b1466 0x16406689e101fe)))) (q (q (q (w 0x418457a40ff8c9a 0x13640de834b1e96 0x297c4c48a51125e 0x29e2098ca331442) (w 0x24bc2c4828911ca 0x29d40988a5114e2 0xb3c07f89e11442 0x271c066864d00b2)) (q (w 0xb3c65f802481ff 0x4184025413180b2 0x29c453c84d90a32 0x28cc53a8a5f14a2) (w 0x4c44e389e1059e 0x33407f8679064a 0x3fe1158cd700b2 0x7040888ee714a1))) (q (q (w 0x44602c89e10f0e 0x4c62608cbf1a05 0x78432383b708ed 0x6be2fc8da28323) (w 0x5a462a852d0c8d 0x7e461f41698322 0x5a20d9c83510f2 0x5a61678a33069e)) (q (w 0x7161188087067d 0x16407f81690221 0x12fc0984111819a 0x16416780cd0222) (w 0xdc207fc9c701fe 0x2ec1c980851542 0x27845288a7516fe 0x22c02589891442))))) (q (q (q (q (w 0x271c07f8059059e 0xd2c0ac8bfe81ff 0x116c0de866316de 0x8ac66b80fe8223) (w 0x12dc01240ff93f2 0x64167865710ca 0x271c066c059019a 0x352c25b82a48263)) (q (w 0x3fa0b4c6570032 0xc6c70d40ff8262 0xe4c17b413185be 0x26120fec04b0176) (w 0x29e2107c29f030a 0xe4c5bb845b0f12 0x22c0258b7f0176 0x28844f0879314ea))) (q (q (w 0x27e402c80ff059e 0x22e0078a3280b3 0x1664e380cd00b2 0x2cfc1ef841b107d) (w 0x116c41a88371556 0x3fe0cb8494819b 0x4f202cc05914d5 0xc4c31f413d82ba)) (q (w 0x84676f82a6832f 0x12a10cc0c50095 0x59c3fa421f8d22 0x18d4653908482cf) (w 0x1fd4543804910f2 0xd2c11a40498ca6 0x88e22d801a8443 0x162116c78d00b1)))) (q (q (q (w 0x28c17b423f8f0a 0x664715424f961a 0x54c1c38065014a 0x4dc58481591cf6) (w 0x4de11c822b05be 0x48a0cccca50875 0x24c60d85c30786 0x189c1df8629091a)) (q (w 0x2dc156818d0ca2 0x182400286070166 0x24e195843e800b 0x116c0948af508f9) (w 0x2ce2c48a7713be 0x357c22d80cd2035 0x48e50f89cf1446 0x12a059cfdf0166))) (q (q (w 0x116c094901b1fb2 0x285451b8a53149e 0x147447a418d93aa 0x33f41c38c1b0206) (w 0x40e4af89d70e76 0x40e460883990931 0x118c4af810309ee 0x105c0494103a036)) (q (w 0xe1c4ee889b06fe 0x1b64373873b1942 0x29462e409385be 0x86c16784cd02a6) (w 0x7f408180931612 0x2a5c59083df07b6 0x1a64442887f10f6 0x274c4f189df0ca6)))))))) (q (q (q (q (q (q (w 0x2bd2081c9d712be 0x290453b82570252 0x3a04782806883fb 0x2a9c0c18bfa8473) (w 0x1411c890a8307 0x298c4c681830c0a 0x212002c1cd0252 0x266c0548a87131a)) (q (w 0x16002804b0726 0x8bc0e580b7046d 0xa8c5b740b78392 0x8e447e851d016e) (w 0x2de3028a3912e6 0x408c34a84ef0979 0x2dc02583930a8a 0x2ca455186990386))) (q (q (w 0x20d441e8a870042 0x28e4522845b2036 0x40c0fe800512e6 0x2de0918a12800b) (w 0x2cc05b80050049 0x2cfc6604005831a 0x56402688790bfa 0x194c08c80250d32)) (q (w 0x26bc4e489b9039a 0x8fc00289bb1c7a 0x273a002c22d00b2 0x105c80e40b39b96) (w 0x40e3c28a6c816f 0x381c08c8b290085 0x116c3298a690b12 0x286c4ed81cd0206)))) (q (q (q (w 0x28f41168059000a 0x321c11b4043800a 0x21e401088851586 0x2edc6d085568207) (w 0x10c0028a4a8233 0x10c00289c08087 0x10e29482e8800b 0x3142091c2e31e59)) (q (w 0x2b8c29a8e2710ce 0xb7c1a081af12c2 0x336c5ce41298b92 0x2a8c34c85130c0a) (w 0xbdc43188850ada 0x84c094804b0726 0x277c4af89d700b2 0x8c40bb82108253))) (q (q (w 0x12c1a080f702a6 0x278c09480a51ea6 0x273c02c822b0f0a 0x4a6002822d0166) (w 0x418404984cd20b1 0xbdc45540939612 0x24c02583931b52 0x1912049c95f13ae)) (q (w 0x6bc04182290c9a 0x8c40e2833f0db2 0x12c16f8b0920c2 0x278c04980a51ea6) (w 0x4a44ee82cf0f0a 0x277c4e780590456 0x94002822d0166 0x24e110892c8107))))) (q (q (q (q (w 0xc9408b40b39b26 0x3dbc10541178c9a 0x1db40cc41299b26 0x336c11a87f51052) (w 0x41404a90a3036e 0x8ac08b81290322 0x3b422d86e50de2 0x2ec0a9804a822f)) (q (w 0x45e3648117014a 0x14d45c38c830c91 0x18c08b834f093a 0x381c0e08412822f) (w 0x38aa0c1c64d064a 0xd043b4813102aa 0x93c45541558dce 0xe4c34a873b14c6))) (q (q (w 0xb7c0aa418d8176 0x45c2c4818d0096 0x54a08bc0590db2 0xd04584884f017e) (w 0x2a1c3ac83228333 0x5641fd8c930ede 0x186426c83490daa 0x736378864d064a)) (q (w 0x2ec48381291c06 0x213c0cc804b0672 0x16140318a5b14ee 0x1bc4115821d0b12) (w 0x66409b41fd8246 0x3ec27581cc8333 0x2ec48381291c06 0x14d40cc804b0672)))) (q (q (q (w 0x18c52d8a77109e 0x16409186f10456 0x6bc05287ba81f7 0xb7c584821b02a6) (w 0x175c42a836e8253 0x1a6427685410a42 0x184811856d1546 0x93c24e8863110a)) (q (w 0x63410986b90b92 0x4a402580bb0726 0x45c09181fd01f6 0x8b404180590c5a) (w 0x3ee00286f1047e 0x153c32280a50389 0x24b41c381e1064a 0x116c0888e2702b2))) (q (q (w 0x296c076884f1a1e 0xb7c3728063130a 0x218c3fe85fc81db 0x162462e856f0c0a) (w 0x8c40e28faa8223 0x3b40c18111014a 0xd0483084cd035e 0x16437282cf05be)) (q (w 0x193419280b281db 0x2ce52d89850456 0x8ac6c98f6f0125 0x3452049ca5b130a) (w 0x18e03180952146 0x802088c1af0dad 0x644031411782b6 0x16437280b30126)))))) (w 0x3ec076804b0176 0x14041822d047e 0x127 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491103),(2,554663031657942712200563261471),(3,472924145463132199),(4,1277980),(7,1761313),(9,8523377664980147126407),(10,98967590600851),(11,118207567044679),(12,14698537099),(13,19647258394225192422604814),(14,5111746643765315411758915523313695),(15,968374537145335943),(16,3383631),(18,214),(19,14564114590),(22,833264898855452814),(23,1884385),(24,109962371203209),(25,33),(26,986407080079646867),(30,41875550224953371713215537228148113440),(32,136903090692231),(33,9187537015030876397771),(34,29319698112943136232964110),(35,986388934446801043),(36,710642567847198789508945674266),(37,1425454),(38,1777846),(40,954876934013198478),(41,102815948431406),(42,1035951072483721249),(43,9335038892432046751883),(44,136352328269855),(45,1121499123834839191),(46,1058448728111824942),(49,594281042403707557257950609520),(50,1080969475833340048),(51,986388384489627782),(52,616566683083258070679520747666),(54,74962256293718160636829742),(56,2292172281940586796185709946601503),(57,6125535305539773151177804836323362),(58,32155801483842282775756505656489489113211845492768),(60,9187320822454533054599),(61,1121523314097201198),(65,314458129597480921433731694519472900800543),(66,8356632560472732714593212921298976),(68,8265123232001669980187),(69,2031649),(70,1581239),(71,6490995052982603582574829605486622),(73,174372402254892498743405725108564940058804552053555231),(74,1080984316354281584),(75,9297924710858509262909),(76,127008760848519),(77,113809185431598),(81,166029410197518),(83,279798327561762288056119066655),(84,309514329630138468605683433504),(85,8670960626971927199878),(86,2292152469458943388017051666980881),(91,1121514516997644435),(99,581901642010858274051438387350),(102,794795287732159825144460042271),(103,8855495621701285437579),(104,1288112508703596558),(107,932332544376094855),(108,136351992635535),(111,1058472918306521134),(113,9298240006267967332491),(114,1121516168412782793),(116,1040445326933696657),(117,127008023109721),(118,103678840581158121735500735273639266418864114240446792701061627935),(119,23879015370789649801011222),(120,1085494517078286505),(121,127008090284239),(122,1121523315238363340),(123,1040432130981806222),(124,4868308172533060726889425626587168),(125,21468381339296794840288854782381086473088076611615),(126,1080969473349263407),(127,37783211994006760236449824),(128,309519165923789312967666040849),(129,874050957662197947152369704974),(130,581898317464849825274986209434),(131,871582331471090706600543387680),(132,1135043460573380701),(133,747788327911460495553596801038),(134,4685689749835030899639020742246426),(136,69823804979456082401747110),(137,1022603762376443580140264611857),(138,1058472921126330575),(139,93545240256104787066131085538681011548407996528836618),(140,8670793972343089799310),(141,37782916774043986778521632),(143,9150666051479267647654),(144,4766938251352914051496491885002783),(145,1044962121572868231),(146,8855419042361449373723),(147,1008911880251703329),(152,69822329100303203287777414),(155,21925111760863207541325354037438901565505881243679),(156,874005314993922238866702680079),(157,37783211921949166198521888),(158,14942015839136175546378),(159,34155991763778151293124625),(160,614090803705735658469252849806),(162,1135036313881665675),(163,69823804979453880693768326),(164,118210050777247),(165,72543186786529536023511152),(166,66497856869814173953056908),(167,7017961338679986557122570189225990),(169,71032915320556843022278798),(170,338961119060071463825556807539481858400422),(171,8265006138415519318049),(176,131952066846832),(177,8670811987840037240971),(179,1292601820317581372),(180,8523413695980551921847),(181,15503917263),(182,1121523313090437255),(183,1117024664487207119),(194,11142342363015744405542),(195,202317723639856),(196,842273746773524627),(197,747804641510285463041551196166),(198,41872974037025772237857548261373771807),(199,106390084321065885076029457),(200,8117553798961519894667),(201,75264229494205337832972438),(202,824246703410593939),(203,639573273856057387),(205,264946674421302465400494309390),(206,127008761307302),(207,1044962121573064870),(208,75263897236610637752328288),(209,1117012564824776731),(210,1058448728715944075),(211,995411529884213394),(214,114856623742925006692909116),(215,7933050320630373081254),(216,3874266661626332119080),(217,4594123668698086373045265703370791723213258777),(218,14228750536),(220,15089589791726120427526),(221,309519165923789313519502458912),(223,86446239720617418101612558),(224,1135012671697158205),(225,12987070831176561827872),(229,15089589791725851959306),(231,16107970672),(238,8276094665860160089348510792810521),(249,66499000662538279307149450),(250,3772981326741708165829318463864974),(251,127005874454574),(252,3925101312742167678799194081404364583195639833),(253,596753294007457792766359249038),(257,8892389116448727556303),(258,119311441690777),(259,532377691032703401500782886926),(260,2292159902540046377447467346436130),(261,343044505901186507170323757452610307833870),(263,11142914320168420458531),(265,542281209981927381692559122446),(266,864793943463813184),(267,581901642010853752857947226247),(268,79724190687278),(270,1080987069696835665),(271,932345739991900206),(273,309504657042845805769784557582),(278,132504037572639),(280,1040432130981970062),(284,75264487681061776205996185),(285,64986662715332832934453383),(286,85222285762590),(287,139101107339295),(293,864778000343957537),(294,136904701649103),(295,1072086299564922611997035716622),(296,309514329630138468605683499040),(299,309514329630138465305336471566),(301,1062978719373975691),(302,614089292400855664595276783768),(305,1117015867454496920),(307,8523377664983972364434),(312,1040451924875534483),(313,264949393471234821048244518918),(317,55918980662457585532928014),(320,1117005966949605391),(322,64685206127272410331078795),(324,139103053766856),(326,131957033476273),(328,9149841794328953159704),(332,304927564827138246954231443308949397389448),(338,91819019944070),(339,94018043199622),(341,124804368777350),(343,1044962120432017454),(345,1040432131384664214),(346,1040455771018895529),(347,3481903),(348,37782326473739374294351901),(351,95117554827398),(352,99515601338502),(354,1121499123834781831),(355,824246153520488512),(357,136904701305001),(358,6457139642003507781767),(359,1917155),(361,161630893957126),(363,10994750418568285085706),(364,1121499123834757255),(370,6774919089568719059797132448415758),(371,932332544376094859),(372,136903762043084),(373,1040453024387555530),(375,19647110820264355939172366),(377,1823976541990764550),(378,940939013525975996096715374748),(379,8782530966035846037480816169443342),(381,8043645209524696244251),(387,1841990940500246534),(389,1058448728984494237),(390,8523364149783822516369),(391,12322933991431280402446),(392,911158025053197449290488053794),(395,307039356319764441765379637276),(396,1254486696048898162694),(400,279801350429790208583092281358),(402,121510733349021),(403,10994736881380184383498),(412,1121523864993980569),(413,1121523315909517519),(414,1053937981860438154),(416,968376186748395655),(418,981902930159788167),(420,1121523315238314134),(422,1040432131183132718),(423,1040455773166428295),(425,309519165923712737481087778833),(426,279807093454649707523289243680),(429,1058470170803470504),(432,76171182131349388753494155),(433,6899915544067912818842),(435,98968060395688),(436,98967590600871),(444,105565397712942),(462,8670902060383414247575),(463,76171182131347190535807111),(464,1085496714558021798),(465,986391134678106271),(467,1085466478256726191),(468,1139531116342476954),(470,74961665925842512922214550),(471,8892389092256384262289),(472,1040449725651321031),(473,8892371075658583056529),(475,8080597252170094690443),(476,7896138809287613046923),(483,16644497472),(486,1139534415481356442),(487,116010692018355),(488,7708211984171665776226566818062434),(491,1040449725382910154),(493,114859759342597481028821024),(494,117269494144196338226946082),(495,3416445),(496,1040455772629491847),(498,71031291813405979613388946),(500,1382800026556064457905028199057750219362140188),(501,75264192533156596718952598),(505,8523364152535823220878),(506,8855364976076176875535),(507,69823804979453883109982376),(508,8523382168583801094294),(512,1121499123901980838),(514,5030631863352923613366808732680338),(524,132505379938511),(526,842273747646120104),(531,1121498023584948377),(532,6899906535768945041562),(533,66196621651694782652825747),(534,995413729243398294),(535,343044507442738779007729504566237886537760),(540,8523238036351483216022),(543,98967590625448),(545,8633913987295756763182),(546,14942272545964605792262),(547,8523364149783822516363),(565,986399382491603098),(566,8377382952218088548518203918508046),(567,1855536378965327904),(569,1139513522210095258),(573,5050901892951276789328367901163670),(574,309514329630048393312789061646),(577,716157013214765191),(579,9334894775043940892811),(580,9150666051479267893455),(583,7362824205291480153206371719323709),(585,224305204486150),(589,1035930179346112573),(590,9298240006262598221958),(591,986407080079843475),(593,76169411036712043753324678),(594,69823804974949733793915039),(595,824246153520504977),(596,8670956116774760267930),(597,7600770207383070752783),(598,968374535870193809),(599,76170591772482038731997334),(601,18136064199188913963876374),(605,864771402066083904),(606,15053106169082507141192),(615,309514329630174497402702397472),(619,131957033328807),(632,1058448728716075162),(633,1013410532143898771),(634,76473192153242926384005267),(638,8670987648569691291822),(640,75264155635160452833616006),(641,193),(645,279805884528870633537433624608),(652,2535581007247792759326507889188896),(653,827009236169709322316370542671),(654,15052993577442018426905),(656,12175328519691929477130),(668,70730241085243671794827402),(669,8634062628076712738963),(673,29319808829428677921341469),(674,1022662088029581465168818470943),(677,34154552733070276633559054),(678,15053052125886106181711),(679,19647258394216945615552526),(682,129207784546474),(685,129206643695786),(688,8080516178031825715357),(689,9334894775043940933771),(693,7600882812768327278739),(699,98967926169768),(715,6899906535768945041547),(719,1085494517682487497),(725,127008425763018),(730,1008923428546789520),(732,623994324019910590635405590667),(733,932325396946477086),(736,1010265462141132823407404638240),(741,9298240005718076661856),(743,968376736504135827),(746,1058466322848104590),(748,1013410532143874201),(750,1932159145617358880),(751,14020088509750865256508),(752,91280983714334314741415950),(758,1058466322848489614),(759,93468018221102),(760,71032915271017248731816070),(776,1072086299564918101250582765585),(784,1121499123834855559),(785,7674777888649368551563),(786,932347937941610635),(788,16617317561419300461217300369379508230),(792,1058472370967634059),(795,8855365002463449587776),(796,1121498574078992553),(797,581897712522198554209873543315),(812,707150362641645626),(815,968389380887666823),(818,846779546498138282),(819,9150409306712719835270),(820,1040449724912812182),(821,1058469622188712090),(824,8855477611153751400601),(826,1139539913039519898),(836,12987016787981636993041),(838,279803768724034196522601160718),(842,309519165813032273038830600224),(846,19647110820264355939139598),(851,122105197422654854925770786),(854,87421711687819),(856,1884387),(859,986376289995858059),(862,65893393987035604224016527),(884,123709622509772),(885,8855486620552029077654),(892,4381532845129687884114512713998474),(909,102816485294234),(911,103916131229846),(912,1139539912234213546),(917,623994626214584615929455706284),(918,1135039063399170220),(920,842273747780182166),(921,1139531115805499549),(935,1085496717980688557),(943,8486470650642897944723),(944,8486488680436113793171),(959,1080990919330308294),(979,824241204979908742),(982,15089887040847405711394),(983,927821796849270862),(989,542281209391555010140188172302),(993,1008886590141939808),(994,3318029),(999,277331515939561726010775109666),(1002,100067639132328),(1003,3318037),(1006,1103511113872875695),(1007,3318039),(1012,3318043),(1014,3416349),(1015,14508844018487257410486286),(1017,34155991687194967395319822),(1021,3514655),(1024,932341340804694166),(1026,3186983),(1027,3186987),(1028,1058449279075868826),(1032,3350823),(1033,3318105),(1034,1121523315976298665),(1039,932347939015483531),(1041,932345738851205255),(1045,1059731987518848873676346228762),(1047,65893947393870761792094364),(1059,711649014735487006),(1061,126453636219014),(1063,1080944184179867760),(1064,279803768576604364068803043350),(1067,279803768724232379098615513114),(1069,8523238035801190350995),(1074,136349240868998),(1076,1053922586415644778),(1079,309519165923793816569373777949),(1080,3514715),(1082,1044962121035997319),(1086,102816485187731),(1088,3023201),(1089,788217356501565579),(1091,10588940058399664103456),(1092,819743103783223449),(1099,1044962121572802695),(1110,3383667),(1111,74961924184764791938760842),(1112,8486470661088258408595),(1113,8633918497494601515146),(1114,1058449279075737739),(1116,1058442130840871051),(1117,34156139261156903793066016),(1122,1117015867520688157),(1123,7932942225441410826304),(1137,76473192009125538680750227),(1138,309519165923789306921090285597),(1143,1945599024791339022),(1159,15938495839775165251601),(1160,23879015370781403396653070),(1166,968361340858089606),(1167,1950152650922614810),(1168,64986219916900675764797586),(1179,119861331779730),(1196,842273197621723275),(1198,842260551761551505),(1202,8043496567099238236206),(1204,70730683825120790760251596),(1212,8523224525001234464906),(1216,123617277192009961460531234),(1219,1022417731398590602),(1221,1044962122311327951),(1230,2072758),(1236,1040449725315375251),(1238,120960977551507),(1347,3383583),(1349,19647258394225192691089440),(1350,12987485171139580911648),(1352,6420237140058287759494),(1355,3547457),(1358,9150593986187708997784),(1360,3383599),(1362,1035947773545144347),(1365,3383611),(1366,1080990364070584401),(1370,824246703410520199),(1371,1085463728604979342),(1377,3547423),(1379,1058448728514674830),(1380,309519165923712734181814820878),(1381,11806425149669892284448),(1382,8855419025868775497821),(1383,2482463),(1384,8855301932278463569979),(1386,127558852329543),(1389,66195625441946408410243206),(1390,1040440377856114857),(1391,11142315338119512449038),(1392,1008911880251637793),(1395,1040455770481967273),(1396,968374535870169230),(1403,309520072839559989372977274906),(1404,932333094467485841),(1406,100065357152390),(1407,14508844000472858901004302),(1409,9298086840439994327101),(1412,1044962122311065775),(1414,3547439),(1415,117657543196806),(1418,309520072249192106574746091552),(1424,3481969),(1425,986391134678147211),(1428,3514721),(1429,2892097),(1431,29319845686888028321480733),(1432,1135030266030686301),(1435,29319845722916825407553568),(1436,1135033560404074557),(1437,1058460275534192779),(1438,129206173802669),(1439,3383643),(1447,1080966727188471920),(1448,1121524412870746278),(1450,19647110820272602746191886),(1451,34156139369243293977493518),(1452,8634058125027579117706),(1455,8634062630277010899082),(1458,76170480961397262013268129),(1459,114363102224523),(1462,102816753819802),(1465,8523382168583599734931),(1466,11142315338119445266446),(1467,19647258394225192691040270),(1470,8265127720761850642528),(1473,37782916774041237999403034),(1474,37783101309046414865981457),(1477,343044507239979073989135416893476788502544),(1479,129207784038539),(1480,96218408665131),(1482,990912328974688403),(1484,1040455773166362759),(1485,1121523315976560841),(1487,1080943079768596527),(1490,8486470663288824971398),(1495,12322780866295170981919),(1501,534855082268526168386226962446),(1506,1013429223841546390),(1507,1116998273120706712),(1510,1008911880251736097),(1512,8486326530506415587462),(1514,1013397337668722827),(1516,1058466322915647686),(1518,106390084321065885076414496),(1519,64986515114354246910296094),(1521,120410617782426),(1522,15235342503),(1525,127007620407462),(1528,11806479192865420607517),(1533,29319698112917294823981070),(1540,1040449725517127830),(1542,1067476819429982364),(1545,1843382),(1549,123616834470152191827386402),(1550,1085494518957400233),(1553,1040428282691272873),(1557,118761685926023),(1558,842268247806033966),(1563,1058442131310518411),(1567,11806479192865622130720),(1568,103366643761299),(1569,100617193595030),(1570,116010826260627),(1571,927841589400035343),(1581,614085967264501865862003212471),(1582,34155733468823776454246414),(1584,1974486),(1589,5111736740245000817941400785379360),(1590,1058460275534569670),(1595,34155991763778153507848224),(1597,4612208486017445355549),(1598,7932924197847889428614),(1599,34156139369260888915304480),(1601,9298240006267967611082),(1605,792729753094414482),(1608,10551947455322220896270),(1609,10551893420373096783894),(1611,11806479192865622065184),(1615,1974454),(1616,13577366650333239771216),(1617,562999986770894877),(1626,7637758287067730985106),(1629,14020088509751939129436),(1631,1085494518957662409),(1635,1121523315976626377),(1640,37783211944482009621430304),(1641,1058466873409265803),(1642,1058466873409495179),(1644,594281947732747471301391278111),(1645,1040450275608289415),(1647,127008761258150),(1650,1040450275608019079),(1652,842273197286178962),(1654,1058449279075721355),(1655,1491040),(1656,7637780809464249835658),(1658,127558852821063),(1660,3579078221848289452046),(1661,13577366650333038387277),(1667,8855301933380122583070),(1669,1040450275608092807),(1671,837770147146154130),(1673,37782916796570231252451357),(1675,1040433780786192519),(1676,1585386372356243488),(1677,1360178899908419598),(1679,972895730300936330),(1683,9298023808193931870364),(1684,9298023808193931911324),(1685,842273747645841542),(1686,98416425255046),(1688,74961665934849711506137249),(1691,788210208669253766),(1694,8265069173412978876431),(1697,1135039063399309484),(1698,968376734960574611),(1700,824252750724522122),(1701,1040455773166624934),(1703,74962256293718160435437736),(1706,69520097640890996886749318),(1707,981902929555538066),(1709,11031603344631304355874),(1711,9298140911124588765262),(1712,128107534688406),(1713,1040432681274703918),(1714,76171182131347188388020378),(1715,69520097640890996886749327),(1717,8855364983772758269967),(1719,100615985488010),(1723,824246153319137418),(1730,7464550728467797728579036809797680),(1731,13577312602188029493265),(1732,279803768576604378913216659487),(1733,8080538682834816122944),(1735,1013412731167154326),(1736,7600896314770914394139),(1740,12322934001327489499150),(1741,8855365002462174257199),(1742,7600923336362504347663),(1743,788217906391597191),(1745,950361788238839958),(1746,56826413423925238221193362),(1747,842269349062525062),(1748,111225787599529898595065903),(1753,842260551761551502),(1757,102816753819818),(1760,127008760971335),(1761,824250002012627091),(1762,6862977020473640075402),(1768,69521278376644494559953030),(1770,1139513521673158810),(1771,12322906976431257542726),(1772,12322906976431257542670),(1775,968374537145409671),(1776,75264155684704447117074579),(1777,7932924197847889485967),(1779,986391685037899935),(1781,119861197004935),(1783,127008760971369),(1784,56826413423925238221193367),(1787,8855491084563197567006),(1789,1040455770549117063),(1793,1058466873409249419),(1795,12987016787981905813536),(1798,990912328639144093),(1800,131957033476281),(1801,23878683284360327426474001),(1802,9298167939323516395550),(1805,828762946549137542),(1806,7600923328665922953231),(1810,279806791223248854758038175773),(1811,96768768655499),(1817,279807093454708262015361998880),(1819,8634058125027780444298),(1822,1080977172481187921),(1827,37783211921949165929889821),(1831,968376736571383955),(1833,11843372707404541820988),(1834,309519165923789306371401580573),(1835,824246703410618515),(1840,788217906391654539),(1844,6752296548333794738314),(1845,15100788766),(1849,57128054056024804384047118),(1850,136351522848936),(1855,7600770212331275804806),(1858,124806650757288),(1865,990912328102273181),(1867,6899906541816393212043),(1868,34155991763780352463994912),(1870,13577312604387052888081),(1871,1085496716705276043),(1872,9298240006267967332527),(1874,13577312604387119996975),(1878,101167351849095),(1885,824246152782233734),(1889,968375087236694151),(1890,8523364137141049614495),(1893,986388934379659398),(1898,8855419025868774957083),(1903,1058470171944280203),(1907,1135043456008986717),(1908,126455918198952),(1910,279803768724178316658479456278),(1911,1139539913039011979),(1912,11806425149670160719904),(1913,1585388571379499040),(1915,197919140020263),(1917,23878056036510077672480790),(1922,118761685672083),(1924,2072790),(1928,309517351944682983435171766286),(1929,1072111387911702669827462397966),(1930,792357796324418850233786949664),(1935,8080601748622762098766),(1937,111234162421339913628229664),(1941,1085468127255675049),(1946,940910601039015841510602686524),(1951,1080962878159519856),(1955,69521019991610430659412102),(1957,10551803340134145040398),(1959,1117021362930966571),(1960,9298023790046486437952),(1963,8855491099955487432747),(1964,41875550224941885146564326238527291406),(1972,871585959134110393705056444448),(1974,9298086840441269624910),(1975,9298239962829606887517),(1976,1117005960439914511),(1977,7637740263871517638790),(1981,9298240005716868702286),(1985,8670987646369057202315),(1987,986403780672282771),(1995,7932924208843878195342),(1998,990912328303599755),(2001,13577312604388730609711),(2002,777488611213829415970521333810),(2006,571993284664942018605995933830),(2010,70730683838633239379574991),(2014,118761685377159),(2016,74962256293718157952106630),(2022,954879131560116373),(2027,29319845682389375690997777),(2030,1035907086716248113),(2031,8855419053355559501905),(2032,109412398870107956041179215),(2033,856720401243413320762238025787),(2035,8855364983771751915550),(2036,309519165923766780676683456544),(2040,7600900817820719300686),(2041,15827815375333176762400),(2046,64986515114354248252702858),(2053,581900130816564151434351984796),(2061,96722588789153246367678496),(2065,12322785372643577421855),(2084,96718677764131256539545629),(2085,129204025663563),(2089,990912328102273183),(2093,6899911046515867697290),(2094,309519165923762285324668370958),(2095,1121496924475957398),(2108,34155991687204313848209440),(2111,1058466323049865370),(2114,12987070831177367224352),(2115,458071970269077539887304269856),(2120,12987016787981637378080),(2121,1040445325121503367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2519971 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c04985890319 0x20c00286d901da 0x24e07d823f045a 0xe246498a870365) (w 0x1845bb8117071a 0x29dc031890708b6 0x2ec4c28a5b1eae 0x218c67a902280c7)) (q (w 0xe4c0c686b9049e 0xce405d80630b12 0x24c1678b090096 0x1402c823f01f6) (w 0x18e012822d0106 0x10e24f80431359 0x24e3bc874d1f49 0x3642059c64d064a))) (q (q (w 0x142a076c1b7020a 0x1de402584bd0b26 0x3dc18383190c52 0x564011874d0786) (w 0x8cc21d80a500d6 0x2cc0768235087a 0x8ac36c86e519f6 0x2aac543896b142e)) (q (w 0x2c8441b83df106a 0x288c22d901b1076 0xfec3b740238f0a 0x13641a487590daa) (w 0x193405987790c32 0x24a035c7851446 0x10c24e8e031eda 0xf7c011812300d6)))) (q (q (q (w 0x406c41a88371556 0x8ac3c28a2308b6 0x1d741044023943e 0x1ddc6508d850cba) (w 0xf7c59086d91e6a 0x12c41b883b1612 0x116c28c87112036 0xb3c50e87851446)) (q (w 0x25ac50f8a170046 0x1641168063004a 0xeda011c083000a 0x1864081406383c2) (w 0x162432683251c0e 0x1d7420680fe80d7 0x12f40348c1b120a 0x19340c884eb0c32))) (q (q (w 0x23940dd88bb1252 0x1e14536845b0e22 0xd044258edf14ce 0x1d844ed86b100b2) (w 0x16244bf8a55000a 0x1a6116802314d2 0x381c0e485410a41 0x8d456f8d9910b2)) (q (w 0x2a840108545110a 0xe4c042824f150e 0x25fc034804b0176 0x276c3168a6914aa) (w 0x940028023045a 0x127a011c0231436 0x2fc3e181310ed6 0x554368813702a6))))) (q (q (q (q (w 0x1a61a082df00b2 0x328439b8c1b0a99 0x1ddc36c875b0eba 0x293416785cb1612) (w 0x2854523897700d2 0x20ec590883707be 0x1e14529845b2036 0x293c4ea8059000a)) (q (w 0x2932034c023045a 0x5640db892308f6 0x324c11a8f4b15be 0x1a40258d3d0726) (w 0x406c41a8a871542 0x293c3c28a5308b6 0x1402c822b045a 0x940118a1513aa))) (q (q (w 0x212011c0231496 0xa9a034c39b0226 0xe1419a87031f0e 0x30ac2fd80a517ca) (w 0x20e16782130bfa 0xaac12d8c370e59 0x24e0da86e5112e 0x1c2c44281bd123d)) (q (w 0x69c2af8e07122a 0x12ca059c9b50c9a 0x56401d80c51722 0xee0db80c700ce) (w 0x7cc689870f04b5 0x2cc324803b122a 0x17242e280930a52 0x272422d822b0106)))) (q (q (q (w 0x271471e8069119e 0x26bc4da895b009a 0x1974003403b859e 0x6c38b8e0709ee) (w 0xe4c1aa810300e2 0x20e22d80bb031a 0x17c19285b30531 0x4b40b2864717c6)) (q (w 0x172410985fd014a 0x17e1158edf093a 0x64432385c915f9 0x17c00e832500ce) (w 0xec66388151732 0x1a446780830096 0x1344e489c51c7a 0x144da89af12b6))) (q (q (w 0x164011823f045a 0x1601189c1004a 0x31ec32d874d0571 0x1a6c8428fde803b) (w 0x194c42b89c48077 0x17e2df89c90f1a 0x17f430085c50761 0x1a6155814680cf)) (q (w 0x20e079860f07e5 0x1a2049c04d02d5 0x19a059c01916e6 0x1b6456a40bf840a) (w 0xdcc6c3830f05a2 0x278c0c789de818b 0x2702063c9d311a2 0x39404140ed8126)))))) (q (q (q (q (q (w 0x3ee1558fc081cb 0x12a082c2d50095 0xcac0254113866a 0x4a6199804a822f) (w 0x12a09bc2dd0095 0x354025414785c2 0x3861b580e081ab 0x2a4206ec36b01b9)) (q (w 0xdfc025415386d6 0x5961c1804a82b7 0x12a0b5c36b0679 0xcc40254183870a) (w 0x63e16f804a831b 0x12a064c0c90095 0xdac073419986f6 0x34e069804a81cf))) (q (q (w 0x12a06dc0db0095 0x207c02541a7874a 0x716142804a8367 0x12a0e4c8b90095) (w 0xdac6aa40f181e2 0x7861b58bd0839b 0x12a0f9cd370095 0xdac6b341fd92b2)) (q (w 0x826611804a8403 0x12a108cdc50095 0x2b1c025421b9916 0x8a66ef804a8443) (w 0x12a115ce270095 0x39a4025422d9002 0x8ce678804a845f 0x12a118c2310095)))) (q (q (q (w 0x3b1402542539612 0x9665ef804a84ab 0x1d7a12dcd4f0095 0xdac7a3425f86d6) (w 0x9961b584fc84c3 0x12a134cf2b0095 0xdac7d6426b86c2 0x5160a2804a84db)) (q (w 0x22ca137c8150095 0x2e64025427786d6 0xa1644b804a84fb 0x22c2143cffd0095) (w 0x416c025428b86d6 0xa4e805804a851f 0x12a14ac8090095 0xdac471429789e2))) (q (q (w 0xa7e5a7804a8533 0x12a151c36b0a75 0x2c8c02542a9a126 0xab61dc804a8557) (w 0x13d215cc36b0c45 0xe7402542bb86d6 0xb0e65a804a857b 0x12a164c3a70095)) (q (w 0x1f7402542d595ce 0xb7e1b583f685bb 0x12a170cdfb0095 0x2adc02542fd894a) (w 0xc062f8804a85ff 0x12a182ce610095 0x216c02543099d42 0x36606c804a861f))))) (q (q (q (q (w 0x1be218ac3a10095 0xdac2f0431986d6 0xc8e6d3804a8637 0x12a192c9210095) (w 0x684025432987c2 0xcae7b9804a8343 0x12a0a4c1490095 0xb3402543319106)) (q (w 0xcce1b5842a859b 0x12a19ac36b0ad5 0x33c025433d8c76 0x7d60fa804a819f) (w 0x12a016c02d0095 0xacc025433f9b3e 0x5560aa804a8567 0x12a08cc1190095))) (q (q (w 0x3dc02543438c72 0x4c6098804a81ef 0x26da025c3410095 0x2bc6ec434181e6) (w 0x328c00e434b8b1a 0xe7c64180aa803b 0xa340b243518a5e 0x342c0a380d5050a)) (q (w 0x33e13880cf01f6 0x35641e8b291ed1 0x24ea142c0a501c9 0x140c4e589d5000a) (w 0xd5e36385fa851b 0xa321acc1e70459 0xc420abc50302ae 0x3ca1afc71108c6)))) (q (q (q (w 0x1940fa43618c3a 0xcac09b821f0422 0x914281827503a6 0x254a0e9c22d01b6) (w 0x74a0fac50300b2 0xaf407b41d38662 0x29ac0fa80db138e 0xb3c03689c68423)) (q (w 0x17ba10fca6b0422 0x540528c97022e 0x194c05b847d019a 0x253451e884b08b6) (w 0x944ed89f314da 0x1043c283430a06 0x1e1413586b106a2 0x8b652589c1043e))) (q (q (w 0x108c20b81190539 0x9140e9826b0466 0x36c4e082bd0f0a 0x46610f8503045a) (w 0x2382116c785043d 0x15e4028857f06a6 0x127c30782e90a46 0x146020801903e6)) (q (w 0x194c5c181970235 0x1c440288a3d154a 0x27cc4ed8a6d08b6 0x2ab41a940518a06) (w 0x2534028809b11c2 0x276c4f98a6d1496 0x8b45338a69145a 0x270408c821f0a06))))))) (q (q (q (q (q (q (w 0x8bc1ac81f280a3 0x2208cc0db0032 0x29b451e81d3003a 0x464516817d13b6) (w 0x270402080510f0a 0x33464b4051843e 0x4660498050819b 0x4c208dc2cf0339)) (q (w 0x5940898577082e 0x44e0c783430462 0x1a40cf81770325 0x63c02083011a96) (w 0x10408980d3004a 0x46c10f80510232 0x1460288119031e 0x34e07a84bf0105))) (q (q (w 0x13a2028c03300a1 0x1b208ccb591c6e 0x1e3c10f406d859e 0x46e64f805180a2) (w 0x1440b2c78d14d5 0x8ac3a281c48327 0x110c06d81f4832f 0x94c6a58cdf032e)) (q (w 0x63c0288211059e 0x1443c6811b0326 0x78409981cc80a3 0x239a06dc17d15d2) (w 0x32c3028f13121e 0x504079817d014a 0x29d4519839314a2 0x14428189c713f2)))) (q (q (q (w 0x29aa08dc1f514d6 0x1b346d141338126 0x167c0f384a920fe 0x6429789870cce) (w 0x29ac68b805104ca 0x1c7c0a6419383ea 0xa745e384330142 0x90463681a9095e)) (q (w 0x311409a841905b6 0x111c18682671b46 0x3cc0be8c090bc6 0x29ac3c3850309ba) (w 0x4cc519819303ea 0x34c40ca40a18236 0x99c62285c7026a 0x122465f81690c06))) (q (q (w 0x28cc26e80f302fa 0x271c53580a1059e 0x1e4c0b740a183ea 0x2860198a6b0142) (w 0x28208dc50313e5 0x9842fe41338f0a 0x29b432980cc829b 0x9945348393147a)) (q (w 0x253452580510d62 0x3364ed811b0266 0x3041278885018d 0x277c1c989d7014a) (w 0x31e02885031396 0xa242f680e901b9 0x3a600c852f0156 0x1494390850102a5))))) (q (q (q (q (w 0x9407480f501ca 0x284076804100a2 0x16ac05540e9819a 0x28407680410a5e) (w 0x15fc12b40ab819a 0x39426e80a518da 0x27ec4f589e901ea 0x140c4e5893d13da)) (q (w 0x2ac07480cd0142 0x31c28080dc82a7 0x9407a80e50a4a 0x104028893b13aa) (w 0x3a406680a101da 0x8940e040c78156 0x99c0ac854f08a6 0x37414d801100fa))) (q (q (w 0x31b428082eb0aba 0x137405280f50a4a 0xe4c012836101ca 0x3b402080510a06) (w 0x2ac07480cd0142 0xa1401240e582a6 0x29dc520845b08fa 0x33405080e5149e)) (q (w 0x31c0a980ab01d2 0x250c07584ce81cb 0x251c4a289550726 0x54c06380e512a2) (w 0x33402880e90156 0x282055c0a10f1e 0xcc05540c78f1e 0x29a46358a668157)))) (q (q (q (w 0x4cc05580510236 0x3965948106819b 0xb4411a8acf16e9 0x5a46a580a505f6) (w 0x14416789e901a6 0x140c4fa89cb0142 0x3a606680ab01da 0x252075c3d906bd)) (q (w 0x27c11341078032 0x1a5c22980dd0c9a 0x406c07a80110256 0x302409281bf0112) (w 0x6dc0ac80b304ce 0x2ca441a8235046e 0x42c4108aa10ff6 0x20c30282d1014a))) (q (q (w 0x2e6c01280f31a96 0x1440508041059e 0x3b405580cd01d2 0x22621787c28107) (w 0x15fc3878fb50f05 0x2a2c63b8b5708a6 0x1b643028765014a 0x3cc069816905a2)) (q (w 0xb3c4a18d4b1316 0x146418e89550726 0x24f44a88947129e 0x334041893b1292) (w 0x2ac07680a10a06 0x1e3401980c700a2 0x221434d40838142 0x3c147898aad0c0a)))))) (q (q (q (q (q (w 0x7340f080a50196 0x27cc1c9817d01b6 0x140c5348a2d1496 0x2704020808300a2) (w 0x2ae049809f8142 0xc6c5aa80e51041 0x31140b082d10816 0x181405280fd1b46)) (q (w 0x2cc1868c091aae 0x1374079817d01a6 0x27c0288503004a 0x28405580410106) (w 0x2ae0be8c08813f 0x2ac1678de11889 0x2843c6809e8167 0x18540be814c813f))) (q (q (w 0x1444e08041145a 0x93404f80830142 0x14601980a1013e 0x26ea041c78503e9) (w 0x140c4d88939000a 0x37c4f9400580a2 0xaba04fc0050a06 0x842b784cd02aa)) (q (w 0x406c0898835014a 0x250c4a6804b031e 0x251c4aa858908b6 0xa34011894112a2) (w 0x7d404180510a06 0x8fa041c09f000a 0x1ac701409f8a06 0x3d444438f4a80d7)))) (q (q (q (w 0x27dc24e806b0012 0x2462035c9ed127a 0x2fec0db81bd042e 0x17240358cdb0c0a) (w 0x27ac3dd89e913e6 0x16404f89fb04ae 0x279c4f686371b3a 0x55c0028503127a)) (q (w 0x211a035c0510106 0x1e144a9409f9c06 0x14403580a18046 0x2432063c0050a06) (w 0x19343318043013e 0x1b6459481231c0e 0x1a544a6883d128a 0x25544a18c970152))) (q (q (w 0x16241c98953018e 0x8c4a08951128e 0x140c0ab800500d6 0xde2021c0510106) (w 0x8fc49e406b8a06 0x66c4f540838a06 0x140c02889e705f6 0x1d7422e8166813f)) (q (w 0x31e0e587ad046e 0x181428e81030385 0x1c60388c7e8197 0x23dc03080c70195) (w 0x127c11c8cdb0112 0xe3c1c580710c0a 0x20c4fd87111592 0x36744f489f3013e))))) (q (q (q (q (w 0x27d431b805900d6 0x27dc49e89e713da 0x14281896313de 0x1660288043051a) (w 0x1ae2fe8d2d04b1 0x140c02880a100b1 0x4440354083800a 0x1db44a1818f0096)) (q (w 0x63c1298d630456 0x116c45d8387129a 0x254c04189551bee 0x25042c4828d059e) (w 0x1640118951128e 0x1428180510086 0x254c3c2895480d7 0x251c4a7806b0a32))) (q (q (w 0x164011894912a2 0x10c2818005051a 0xde44d8400580a2 0x317451040238a06) (w 0x180c0b08605099a 0x368c68780a50bfa 0x29ac0be818f01ee 0x144e3802500a2)) (q (w 0x16600180048087 0x28f40a2803518f9 0x5f41f5840b04a2 0xd63c28a6d0d62) (w 0x6dc2058c450649 0x2ca454b882b187e 0xd43029091110a 0x286c4ed8a6d08b6)))) (q (q (q (w 0x1445d286eb1b46 0x10c3c283430046 0x164002817d0096 0x288c0548964806b) (w 0x56c62e8387139e 0x180c08b8605099a 0x2941b382710bfa 0xd341598d0f1b46)) (q (w 0x14401a818f0226 0x10c3c283430046 0x164002817d0096 0x3240898a1a806b) (w 0x14401a8589043a 0x1640258043000a 0x3f740424035804a 0x375c4948021095a))) (q (q (w 0x112035ce2512fe 0x2ba4052806b002e 0x28f46e88517026a 0xc9200bc17d174a) (w 0x1160be87611d96 0x286c533801713b5 0x4d457480c9043a 0x2e946d180451ba2)) (q (w 0x12c02880350046 0x5e02c800502fa 0x94c088876d0bf9 0x5f400b818f04aa) (w 0xb3c0218059000a 0x374200bc025006a 0x5f4687818f008a 0x94011c0510096)))))))) (q (q (q (q (q (q (q (w 0x1402c801702c2 0x8c0d08a50802f 0x1400b80251376 0x21947778ae8802f) (w 0x3e0a01ac2711d96 0x343c4328d570d9a 0x10e68b803502fa 0xcd449788c5165d)) (q (w 0x278402880350086 0x5c28187991a2e 0x102201ac00500b2 0xb440528d0f1f2e) (w 0xd47a7818506e2 0x26241c980851542 0x27e4535858913c2 0x14400b85031442))) (q (q (w 0xd602c800502fa 0xb44469864d0d19 0x343c6f180a519a6 0x362c1388ae90976) (w 0x10e68b817d0a06 0x343c07e8e1d1a35 0x221419a82c7161a 0x194c00e8e071232)) (q (w 0x140c02889e71396 0x2e1416388d2808b 0x27ac02189f5007a 0x27cc3c289fb008a) (w 0x140c4e589e70c6e 0x140be8051002e 0x4e201ec03500b2 0x7641b990910936)))) (q (q (q (w 0x355c0db8aa10c0a 0x2ba404282d10c02 0x276c4bf8d0f007e 0xa2c0e682011436) (w 0xfe1c9817d00a2 0x19242e480811239 0x3bca021c2890752 0x12746f18cd3043a)) (q (w 0x1167658ae904e2 0x175c2a48773062d 0x1a6439c832103fe 0x3d6414e801b0d36) (w 0x343c6f182d1043a 0x61c120862d0a06 0x1146c286d90672 0x29478988ab110a))) (q (q (w 0xd247658ae90086 0x1401f8d1702fa 0x164028803d0726 0x3b2c1998035002e) (w 0x14401e803f1a2e 0x11602c8005002e 0x23ba025ca8d0a35 0x3f8c4e7406b9e26)) (q (w 0x2ca42fe8e070b7e 0x20d441e8605167e 0x2cc40e08ef1166e 0x20e1c980510a06) (w 0x294346806b1abd 0xb440ea84cd15d2 0x24746ab821d1716 0x20c19a84ad1a1e))))) (q (q (q (q (w 0xfc68b80450f0a 0x5f401a803d0726 0x16402880170a06 0x3c4a01ac025000a) (w 0x5f40528de301fa 0xfe01a8a74807b 0x29da022c03514d1 0x378c02180fd0446)) (q (w 0x27dc7658ae9014a 0x20e0b089df0a06 0x1dc41585dd021d 0x2ba45688acd036e) (w 0xe1c5cf8de3095a 0x1de0be816113ee 0x287c10e83f500d5 0x21c4304814e810b))) (q (q (w 0x6c41585430172 0x2b444968acd036e 0x2146f184ad15d2 0xce4483803100ee) (w 0x29046ab84cd09ae 0x345c1a4884f0106 0x5f468782d1008a 0x27dc52d8985002e)) (q (w 0x140b089df0a06 0xfc01a8051143e 0x10b2018c02500b2 0xb446d1864717c6) (w 0x10c529845b0036 0x27545be8ae9014a 0x26ec0be850313da 0x2374057806a806b)))) (q (q (q (w 0x293c1c98a15043a 0x743c28a52807f 0x10e51b8a511246 0x12b46ab84cd007d) (w 0xd2401a8043066a 0x5f45288a4b1a2e 0x144dd805113aa 0x293c28189ed0726)) (q (w 0x1601280170062 0x5e0f580bd048d 0xc6535878f0009 0xc143338179067d) (w 0x199a01ac27909e6 0xa0c02386b7156a 0x11640d1810c807f 0x278449780cf02fa))) (q (q (w 0xc40fb806d1466 0x271c00281f5006a 0x10e28189f8806b 0xfe01f84ad05e9) (w 0xfc47382810189 0x8459f83df1642 0x20dc41d8aa11556 0x271c53c8c97106a)) (q (w 0x28cc0288a210726 0x14021878913c2 0x29d40fa80350062 0x1601980050f1e) (w 0xc625386ad0ccd 0xd60fa878d0009 0x271a01fc1c303b9 0xd406482ff031e)))))) (q (q (q (q (q (w 0x6a42194045800a 0x2fac1d684e4808f 0x307438087470b6a 0x9a407886e3083e) (w 0xd346d180150592 0x4c433381730566 0x1402883150392 0x1660c780351a2e)) (q (w 0x17f415980471b85 0x5f40118255035e 0xb3c60e86d705fa 0x1144e3818f00b2) (w 0x29ac01a80510a06 0x5c63e4023800a 0x345c519817d04e2 0x11601a89c714d6))) (q (q (w 0xb44138817d1a1d 0x116c1c8801b1466 0x278453c88e70502 0x143c3804300a2) (w 0x8c0228035138e 0x1e1c53c404594d6 0x2784521892f003a 0xc4022801d800a)) (q (w 0xd453589c71a2e 0xe442c5806a8063 0x13340354047815e 0xe442c583351aae) (w 0x239c00e828102fa 0x1440218a331442 0xd44e380450046 0x143c98a510062)))) (q (q (q (w 0x16002878d0116 0x1ac4184401d886a 0x8e0028a6b0f0a 0x12018c3c50009) (w 0x11c400240358792 0x11619780048087 0x12028c3370009 0x7c400240598252)) (q (w 0x1b60f7800480d7 0x1203bc1e30009 0x7a4002408383da 0x2260ef8004810b) (w 0x12045c1d70009 0x76c002409f83ca 0x2a622580048143 0x1205cc44f0009))) (q (q (w 0x11e400240c5889a 0x3262288004818f 0xc9a065c4490009 0x740e840cd803a) (w 0x14e0298004819f 0x1206dc18d0009 0xcb400240dd8796 0x39623a800481bf)) (q (w 0x12074c01d0cb1 0x335400240ed8366 0x3de676800481e3 0x12085cc410009) (w 0x7f4002410d9aca 0x4466f38004821f 0x12089cdb30009 0x369400241179be2))))) (q (q (q (q (w 0x49611080048237 0x12094ce0d0009 0x3514002412b8312 0x4ce5b680048263) (w 0x1209ccdbb0009 0x10a40024145883a 0x53e4178004829b 0x120a9c6310009)) (q (w 0x11cc00241558872 0x59e43e800482af 0x120c2ce970009 0x30b400241879e3e) (w 0x6361d780048313 0x120c9c25f0009 0x393c0024197890e 0x6764ae80048337))) (q (q (w 0x120cfcf9d0009 0x9dc00241a19fe2 0x6be74980048347 0x120d9c5cf0009) (w 0x199400241bd851e 0x7061498004837f 0x120e2c2950009 0xa5c00241a5834a)) (q (w 0x7362b080048393 0x120e8d0530009 0xa6400241d38476 0x75e2b1800483ab) (w 0x120ecc29f0009 0xa8c002405d80ba 0x58e0b1800483b7 0x120eec5970009)))) (q (q (q (w 0x2e5400241df916a 0x78e155800483c3 0x120f2c2d90009 0x16c00241e78802) (w 0x7a61b1800480b7 0x120f5cce90009 0x1cc400241ed8e9e 0x7c615d800483df)) (q (w 0x120f9c6bd0009 0xc2400241f585ba 0x7fe5a8800483fb 0x12100c8c70009) (w 0xf440024211861e 0x87e38d8004843b 0x1206cc0d90009 0x2b6c00242218746))) (q (q (w 0x89618c80048447 0xfa2115c3230009 0x7416b422d803a 0x5260a48004803b) (w 0x12117c6250009 0x85400242339b1e 0x8e63108004842b 0x1211dcd2b0009)) (q (w 0xb14002407980f2 0x9161f28004847f 0x12126c7330009 0xc2c00242519baa) (w 0x95e19e800484ab 0x12071c0e30009 0x4140f3400580ae 0x2dc51640578842))))))) (q (q (q (q (q (q (w 0x14c03c822b087e 0x1e64e08a6b00ae 0x2a4064806d0945 0x64020823b0f0a) (w 0x41602b81cd011a 0x1b451682291095 0x270403c80c903c6 0x114c72a8a6c83c7)) (q (w 0x2382114c0b904a2 0x4dc166840b015a 0x8a4035823b037a 0x299c4f9894d1252) (w 0x78c02d81451436 0x7340ec808d0046 0x29ac03c810500ae 0x23402a8a4b1382))) (q (q (w 0x7a40cd40239382 0x59401140558366 0x22405082c08047 0x1e143c681fc80f3) (w 0x36c15680c8815b 0x26c0c48119028a 0x125a082c04100ae 0x6141c38b391ca6)) (q (w 0x2dc70d822b01da 0x1e145368041082e 0x622076c08d13e6 0xe6c080409b8136) (w 0x3b4774809b11c2 0x28f453689f30ca6 0x15c0468a2d14ce 0x7643c286b1015a)))) (q (q (q (w 0x3c0828ae08137 0x105c0f3400f811a 0x15c0298199087e 0x3c3c6809a81db) (w 0x270453586b1015a 0x18ca007ca4b0046 0x21e47f08b3f0ea2 0x194c0dd8e07091e)) (q (w 0x28f453689f30a2e 0x7643c28a1b14ce 0x2b40078023011a 0x1e344e08a6b0d62) (w 0x3e0198a4b14d6 0x3e00781491459 0x73402180e5087d 0x8ac2e48b5e8047))) (q (q (w 0xbc007404380b2 0xbe329846e801f 0x53c1618be50af9 0x704054810b03e6) (w 0xd7403e85b88137 0x3c154821b093a 0x69c73f805c8153 0x4d4301405d8412)) (q (w 0x9f44db40ad825a 0x47c15a8d62820b 0x492085c18f04b6 0x63c08582cf01b2) (w 0x28ca085c00f138e 0xb3c60e8145050e 0x63c02c805301b6 0x42e00789c70216))))) (q (q (q (q (w 0x271c08580d90461 0x347c4db40d9801e 0x3c06d877f0dae 0x26da085c059059e) (w 0x42e007810b09ba 0x42c06d8043136d 0x26d40dd89ba8087 0x2cc44e289c31392)) (q (w 0x314229810b0086 0xd40ab878f02ce 0xb3c137843f0456 0x14c00780d900b2) (w 0x26ec3298e98806b 0x27144e489b9136a 0x1d2457b4043870e 0xb3c082800e81b7))) (q (q (w 0xcc01a410b80b2 0x41411540358216 0xd402c82cf00da 0x1b640214105801e) (w 0x51c19482e10da2 0x10e02c82cf0f0a 0x42e4db80270bf9 0x10c115812d026a)) (q (w 0x3c01a878f020a 0x2640d5404381b2 0x1e4213804f02a2 0x9245e6812715c2) (w 0xd43c8878f0086 0x14c167826f087e 0xd606c800f00b2 0x4bc1e783f9136d)))) (q (q (q (w 0x3c10f81eb0192 0x19c40c04043806a 0x404464404f84ce 0x341c4a3894f128a) (w 0x3ca029c95112aa 0x9e4db800f004e 0x9540f5825706cd 0x3943ea40598392)) (q (w 0xf3c08540998236 0x5407280cb022e 0x16416782d50132 0x9c0218035001e) (w 0x2f9430189b680b3 0xf3c6968d2902b6 0x7f40e481c5021e 0xd406c87850f22))) (q (q (w 0x2940c4409980b2 0x24544da8cd91e22 0x1f544e189c91372 0xb3c16a80e59272) (w 0x3643c280590132 0x9c0218035001e 0x26da013c035043e 0x6fc021c0a91352)) (q (w 0xd400780d90f0a 0x1e442454059804e 0x1b403581bf057e 0x13a03bc78500ee) (w 0x1dc027c9b71352 0x3c06c8059059e 0xb0202cc027006a 0x26a04cc06d00d6)))))) (q (q (q (q (q (w 0x3c06c87850086 0x16404c8079006a 0xb3c0274043804e 0x3c02c80990086) (w 0x26403b4043804e 0x2f9405689b6809f 0x3a141ae815b0436 0x1e140fe81bf00ba)) (q (w 0xd40138043001e 0x3704488405981b2 0x211c43484ab0a2e 0x22407481a1054a) (w 0x3940db800f0142 0x1e1402c82cf05aa 0x9c0278043001e 0xd5a02cc0d9006a))) (q (q (w 0x26ec4db876f00be 0x1e3c02689b9136a 0x1e140fe81f50272 0x36c437405d836e) (w 0x26e448a89b50cb6 0x24e44e289c31392 0x13c02c807900ba 0x1e1401381b70086)) (q (w 0x9e01a800f01b2 0xef4032835d037d 0x86401c807b0f22 0x10e0a3818302b6) (w 0xd40218033004d 0x3643c6800f01b2 0x7140a68d28804f 0x94a01ac08d0392)))) (q (q (q (w 0x56c01a82cf03fe 0xb4076878500ae 0x3640c781e7082e 0x250a01ac027001e) (w 0x29417788471bd6 0x10c3c781268087 0x7dc04681cd0142 0xe1c211840b00ae)) (q (w 0x1f40db80ed02b6 0x79c20b802d006a 0x3c013818f01b2 0xe40ff82ae8087) (w 0xbbc11e8211108e 0x6dc03e80430496 0x102c0fb808d006a 0x56c1c380a50846))) (q (q (w 0x79c20b802d01da 0x3c013818f01b2 0x3c0a48024801f 0xd1c6ad801c801f) (w 0xa841078962803b 0xb60698488804f 0x20d436c8aa108d9 0xd61c98acb20f2)) (q (w 0x10e29a80510e15 0xc42027c675017d 0xac4066401d803a 0xbcc407881705a6) (w 0x29c2a582ef00de 0x9cc1ba40578726 0x176090825c80b3 0xb7a02fc59918d9))))) (q (q (q (q (w 0x1966a5898b0606 0x144c32681af1229 0x218c6cc8e070cc6 0x2a1c648406f910a) (w 0x19340cf4077906a 0x19c0818afd0d32 0x5644db85c919ca 0x84c0378ac31926)) (q (w 0x3c4da804d1c7a 0x119445d4067938a 0x19c677406f8726 0x38f40818bdc80cf) (w 0x26e44db8c131376 0x272402689c500ce 0x3c6238c9f136a 0xd044ce89391382))) (q (q (w 0x3c2026c9c1009a 0x40c07d8e070c9a 0x84c2e4858919b6 0x6e4275849280cf) (w 0x13c01380090c56 0x144c0db8b0d049a 0x36245fd88850056 0x17d4428909118ba)) (q (w 0x84c2e280670c0a 0x1e14046800f0b12 0x10140914027804a 0x8ec171817f19b6) (w 0x2ec013404f81ba 0x29d45108a51001e 0x22ba013c04d0f0a 0x66c063860501ee)))) (q (q (q (w 0x33e4205892f045a 0x262452f8a43006a 0x23405d858913f2 0x3c51087850ee2) (w 0x1343c28a510f0a 0x943c28a75004e 0x2e41b28d42804f 0x3c403580510086)) (q (w 0xb8c0ff81228087 0x1274036833280cf 0x10c012800f00ce 0x13404680270f32) (w 0x66c49b820680db 0x40c776876b02b2 0x27ec4f58bdd0ca6 0x1e62c480bb011a))) (q (q (w 0x7744108b311fe5 0xb4416d824506e6 0x102c0cd81e7093a 0x162403c8393006a) (w 0x1e64033800f0176 0x4d40864079811a 0x18042fe80450d9a 0x2dc82f876b002a)) (q (w 0x8ec0bb812b0336 0x2c0a00ac067093a 0x1dea033c45301ee 0x2cfc1ef86332096) (w 0x2c5441a88370e96 0x284c6af80671de2 0x1e451189e71b36 0x1e6400a8051001e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc8244067811a 0x294c69e8a3713da 0x24036800f00ce 0x5402882cb03ba) (w 0x134013808d0f32 0x27dc76a820a8013 0x77459880091ad6 0x1bc4007801500a2)) (q (w 0x9c3cc82cb00da 0x26012804d011a 0x7e24e82e3003d 0x4cc16d804506d1) (w 0x9e20184090192 0x134004878f078d 0x4ac13d819a80cf 0x3dc42a5406d82ee))) (q (q (w 0x73c0cd82d10816 0x7a03bc1770256 0x7e3c78789009e 0x118423182ed0039) (w 0x153c77d87ef0d3a 0x2ec1c982f71156 0x4740148056803b 0xe4c05d82ef16aa)) (q (w 0x774232892e809f 0x101c16882db0036 0x740ac804f0816 0xe4c53c898914be) (w 0x2ec02880610de2 0x1dc00f8a2114ea 0x1e3c3c4800f00ce 0x26012804d0012)))) (q (q (q (w 0x25140478b2b17b9 0x2554028804303ba 0x3c3c282cb002a 0x254c4a8804d011a) (w 0x39ac0048941128e 0x2600489430012 0xba429b86411855 0xd6c022810d0aaa)) (q (w 0x12740f28239047e 0x64c358878501c6 0x29ac026800f0012 0x260048a2d0012) (w 0x7c40028cdb0975 0x376484889eb0c0a 0x2344fa8863110a 0x3b0c70886d4800b))) (q (q (w 0x12ec17184e319b6 0x8d40db81d5032e 0x1604680051586 0x27cc00282cb13f1) (w 0x36744f6863713d2 0x6c2002c08d13ce 0x175c38982f909ee 0x1a6c34c8ea50e76)) (q (w 0x162444288ab006a 0x29c452f8a51049e 0x7651083930176 0x134002878514d6) (w 0x29d2002c009001e 0x12ea002c0050f0a 0x7840d781cd010e 0x2f743268f5113d6))))) (q (q (q (q (w 0x181466d81031c0e 0x27b431b871100e2 0x2344fd896313ea 0x2a341f5401f8176) (w 0x20840ac86d91652 0xb441b98aff0fe6 0x162401a840b03ce 0x152a01ac3930176)) (q (w 0x10e1c9801b01d6 0x223c205898101fd 0x3bdc17881e70eb6 0x160c02182d1000e) (w 0x22ac7528fa30b0e 0x172c5268a53049e 0xe4c01a8977148e 0x9405d82cb003e))) (q (q (w 0x1d6c32e8774803f 0x3c8c021858f000e 0x22ac4608d851d4a 0x77201ac24f110a) (w 0x19347b68649010e 0x61c10e87490eea 0x287451181db0f5e 0x1d2c0e38634809f)) (q (w 0x357c28e8cbb060e 0x48c0278a130076 0x1b642c7833911f2 0x22ac4608d851d4a) (w 0xb2c43988851132 0x3dec01a80b50162 0x366c50e8a17142a 0x25ac511808d13ce)))) (q (q (q (w 0xb8c0ee87ae8077 0x1cc0f3819b0626 0x118458184630816 0x2a5c586901b1596) (w 0x25ac50b82cb0076 0x2346cd89e71446 0x13400f8a11001e 0x7e0028009001e)) (q (w 0x29b452587110069 0x2ec533897f14aa 0x7c4f98a1b0726 0x24007804d011a) (w 0x744fc401f800a 0x13400f8a6b011a 0x79a00ec009001e 0x180421183390d96))) (q (q (w 0x170428e8605120e 0x3f3200fca4f14b6 0x171404a822702da 0x4a40c88023013a) (w 0x3cfc3bc864d1ede 0x7c3d683d30eba 0x8d40ac81b70692 0x125441a8a87046e)) (q (w 0x3f4165898514b6 0x2344fb838d0712 0x22140e188c1001e 0x241a011ca77149e) (w 0x170428e801f02e2 0x7e52781c314b6 0x8c3ae85df1481 0x230400f89810f5a)))))) (q (q (q (q (q (w 0x29dc4c28a5b110a 0x27dc1c68389149e 0xdd2011c00f011a 0x33c189800105a6) (w 0x111201ac62d039a 0xd452082e50056 0x1fa440288790042 0x47435383dd003e)) (q (w 0x8dc11a84611302 0x2b0c5f884951e2a 0x296c0118a97161a 0x293c53b8a1f130a) (w 0x2344fb838d0596 0x1b2c3004023801e 0xd630e833902e2 0x2214561813d046d))) (q (q (w 0x241c20681f90d4e 0xb8c4278061006a 0x8c20581e70336 0x296c0078389071a) (w 0x27dc53b8a1f130a 0x241a011ca4f011a 0x102c20781e7006a 0x20d424b84991302)) (q (w 0x93c442801f0a8a 0x261452d800f0046 0x2344fb8a77143e 0x35ac5188a7514d2) (w 0x3c0268005003a 0x34478940058012 0x26043bb401d9586 0xbc4003888f0eb6)))) (q (q (q (w 0x3e8c2c385831dee 0x1e3888da90086 0xf1c00fc78f0009 0x1c53c4023809a) (w 0x29c44c48a5f0f12 0x2ec00e88ab1182 0x1340118a210726 0x7c0028009001e)) (q (w 0x1ca002c005039e 0x2c340e68acb0626 0x1184231890d152e 0xd5403788ab1c2a) (w 0x25543888da91c66 0x3f9c4a982cb0f0a 0x25044a48933128e 0x24f41c98009129e))) (q (q (w 0x144a8804d011a 0x144a9878f001e 0x1e34002c005129a 0x2604080e6800f) (w 0xe340fc89810929 0x20d443c803f0712 0xb4c18f8374803f 0x8e0ae88110396)) (q (w 0xf7440282d300b1 0x118424a403b871a 0x221454b803b081a 0x5741c68023007e) (w 0x2a1c11a8c93023a 0x7c55080bb003e 0xbcc402818a8047 0x28c1c686a707ba))))) (q (q (q (q (w 0xf6c1488bf08077 0x63401fcee7125e 0xecc0b881ef1cea 0xe3400f88e71212) (w 0x27e451983890722 0x29e452f8989011a 0x20d43fa83df0f0e 0xbb403a404f950e)) (q (w 0xdcc02bc3d908c6 0x21e40278499092e 0x1fe454382b7106a 0x297c4c4808d13f2) (w 0xdd2027c78714f2 0x201c0008029019a 0xe2408e83dd0076 0x3c410b88648053))) (q (q (w 0x29443268ee70212 0x101c36681ec8077 0x1814205860102aa 0x1d742308cd10276) (w 0x1dd43ad860a80b3 0x1a6434b87cf0b0a 0xf7c594801f0386 0x204c40e88211542)) (q (w 0xe241c686a70052 0x144c22981ac803f 0x13340288baf0172 0x181466d86010f4e) (w 0x218c44288c10d2e 0xec02c801f003a 0x5640db802701ba 0x1bc40278c93046a)))) (q (q (q (w 0x28cc00780bb0e5e 0x297c4c4808d13f2 0x7e3c38a7914a2 0x144c28b846b1485) (w 0x24bc30084cd01de 0xa442e08bf10c0a 0x20d452f89890f5a 0x2ec11b8a8710f2)) (q (w 0x7ec00486488053 0x39d43268ee70212 0x294401483d307b6 0x20d43fa83df14f2) (w 0x3c05d8237150e 0x1ac3d340099212 0x6dc0248a4303b6 0x239c48481710012))) (q (q (w 0xe241c8838d0046 0x297c4c4808d13f2 0x29c43c38a7914a2 0xb3c1a78cbf183a) (w 0x1c5198005003e 0x3c05d8237009a 0x153c02b869c8013 0x2a1c43c80091df6)) (q (w 0x27e400780bb046e 0x294452f8989011a 0x143c3800714f2 0x198c0674009809a) (w 0x50c10640298ca6 0x24441b875b0fda 0x14fc04b8bf11c8e 0x18b405f81cd019e))))))) (q (q (q (q (q (q (w 0x1814017403b836e 0x145c5d78bbb0042 0x37c21f402f8176 0x76c01d886503de) (w 0xac014802f1486 0x1f7c3f4815f0002 0x1a9c14887c50fae 0xe240ac82cf069e)) (q (w 0x8c484838d0722 0x29c452f898914f2 0x2192000c11d001e 0x78432481cd010e) (w 0x29443268ee70212 0x1d5c37a8bae8053 0xb442df84cd06ea 0x22b420385fd0c02))) (q (q (w 0xf543028b0d0042 0x334446088b70816 0x118401487790276 0x2ec0db80010eba) (w 0x29c453c8a51001e 0x60ac82cf069e 0x2fc4328063007d 0x290c1ef883503b6)) (q (w 0x8d402487f5150e 0xe3401189090002 0x262400780bb0712 0x29c453c8a5114be) (w 0x60ac82cf069e 0x11945bb86f30ef5 0x290c289846b125e 0x1804266802f175e)))) (q (q (q (w 0x294401486970c0a 0x2304442886314f2 0x290a010c0bb003a 0x6dc03582350092) (w 0x403688650042 0x32fc1a7800902b2 0x7c1678a71183a 0x28cc4fc8a5114f2)) (q (w 0x143c38007011a 0x1e4c00780bb009a 0x29ac0038a21000a 0x1c4a94001800e) (w 0x1fc2ad40018002 0x34c07a80150572 0x43c2800f09ba 0x1272002c04d0f1a))) (q (q (w 0x14358819301c6 0x3c3c2878d004a 0x1e02680010082 0x4fc25d80c111a5) (w 0x181470886d90336 0x34c4c589ed13ee 0x27cc19d878d01e6 0x104046800f13d2)) (q (w 0x99c0ac8afe8013 0x5a46a5806d05a2 0x37bc7d14015801e 0x25bc021871105a2) (w 0x22ac00a8a35145e 0x240078393003a 0x52a00fc785059e 0x5470880fd0336))))) (q (q (q (q (w 0x28c407980d31316 0x104046800f003e 0x9200ac2cf0012 0x1c00a80a501a6) (w 0x563c6804d0002 0x15fc75288810d31 0x2ce404480b916ce 0x292c3298fe908a6)) (q (w 0x1e1453687110f1e 0x299c167800914d2 0x212c00c8a3d000e 0x134020800f0326) (w 0x1e3400a8a2d0002 0x1a2406088e6800f 0x18141a28865110a 0x3cc02e806d003a))) (q (q (w 0x27e452883930282 0x3c53a816f1466 0x1340038001011a 0x2940a08a328013) (w 0x402680070012 0x5611d81a28013 0x28ca00ec00f0032 0x400482cf0912)) (q (w 0x260038a6b000e 0x2944521908514f1 0x26a40998432803f 0x8ec0348add0336) (w 0x221430888e71d3e 0x17c3028205003e 0x297c26e80f30406 0x3c51989f91312)))) (q (q (q (w 0x863c98787011a 0x941a2874317b1 0x8601084e110ea 0x131431985bf18b5) (w 0x169c1eb89690a26 0x21e43088b3f11ce 0x1e1c00f8109110a 0x297c4c4808d13f2)) (q (w 0x18141678cbf09ba 0x1e4c5218a3301e6 0x841678a3302d2 0x24003804d001e) (w 0x1e0038a6b0002 0x250c003800512a5 0x16003894d000e 0x14c3b6819b0b75))) (q (q (w 0x262c01686150f0a 0x234079848902d2 0x13400282cf000e 0x600389430002) (w 0x4003878d12a5 0x79a000c007129a 0xcc00040058846 0x1e15381ea8003)) (q (w 0x261108e730189 0x91a001c0030001 0x3c070800702ea 0x58200fc00102c6) (w 0x5f4789803d0726 0xd40024021814a 0x140a6829c800b 0x9b463e80bd00fe)))))) (q (q (q (q (q (w 0x1601282cb15d2 0x102c2a5820113d1 0x35dc20182d1014a 0x3740b081730256) (w 0x1b52002c0050022 0xb8c6bb803903fe 0x400780050016 0x346428d40058006)) (q (w 0x2ba401e8863110a 0x292c2c4819302fa 0x286c5168a6913e6 0xc000800f000a) (w 0x289c07c8a10800b 0x25e4205801313d2 0x46b787a7001e 0x292c84381d28047))) (q (q (w 0x286c5168a6913e6 0x2cc46b787a70046 0x214041808b013e 0x3c3c28003000a) (w 0x29400440058002 0x270404980048013 0x64c01380b28047 0x5f41738c7d0476)) (q (w 0x40128041001e 0x3aea014c023000a 0x1040148085013e 0xcc00080050046) (w 0x6740708112800b 0x144e340238022 0xae00289f88053 0x221452885890095)))) (q (q (q (w 0x2ba40108a2110c6 0x3c016ca3302fa 0xa401580050002 0x22017c00514ea) (w 0x41c11d85d50726 0x260078019003a 0xb3c49b80dd004d 0x2ac24480f302fa)) (q (w 0xbc0048a6b1466 0xa400280010056 0x114c18981108013 0x2a5c5868ef106e2) (w 0x85406b802c8033 0x2453a8179048e 0xa40028001001e 0x27c0098a6a8013))) (q (q (w 0x219451981790106 0xa400ec085013e 0xcc00280010012 0x1a004c78d000b) (w 0x271a003c00102c6 0x2cf45b240298012 0xc4111853519a6 0x904138802710ca)) (q (w 0x54c432402b82fa 0xae007802b0326 0x98c0da866914d5 0x197c7de85c50352) (w 0x9040158ead006e 0x1e340be8ae90f0e 0x28cc01480050002 0x1252015c0050f1a))))) (q (q (q (q (w 0x114c203840b01aa 0x378c5c781df0d9a 0x9c06e823b1aae 0x1e1c0be8ae90402) (w 0x28cc000878d14d6 0xac01480050f1a 0xe46ab8a32804f 0x9c0068179048e)) (q (w 0x14000878d0056 0x143c68a510052 0xae3c38004804f 0x1bcc78988c10ef5) (w 0x29c47eb83911c26 0x294451088e714f2 0x744229864d0f1a 0x5c05280810446))) (q (q (w 0x5f45748201123a 0x1caa00bc02503b6 0x10cc5e38d611886 0x1e341318a9d0c56) (w 0x17140188ead0352 0x68c1238241044a 0x5e42418b5f0a72 0x76c01580170016)) (q (w 0xa40028001001e 0x5f46e84017804e 0x288402388e68057 0x355c6f184cd14a2) (w 0x32a016c20102fa 0x30740b583690e3e 0x64c0d9819b178e 0xb400880dd0046)))) (q (q (q (w 0x3c0be8ae90012 0x9c00b82cf0002 0x28ca011c0050052 0x3182004c0230012) (w 0x5e412380391aae 0xa400b8009001a 0x2e2004c0050002 0x1cfc385401782d6)) (q (w 0x21940288b3b0a66 0x8e000878d02e6 0x32402280551465 0xb9c013c8650476) (w 0x14000878d0046 0x40be8c608047 0x52016c029000a 0x3c011802d05ce))) (q (q (w 0x208c00480290002 0x2600080090052 0x5ec04f80830025 0x1e344328a6b004a) (w 0x2404f8085000a 0x1628180330002 0x2702004c0c30485 0xa0c098401380ca)) (q (w 0x140008007003e 0x87c606870a800f 0x38402881df0102 0x2ba40be82410506) (w 0x14000800f000e 0x32200fc9b7002b 0x2f54120823b1a92 0x8e00280010506)))))))) (q (q (q (q (q (w 0x322014c7890009 0x28ca016c23b054e 0x204123802f80b6 0x77c69383650e16) (w 0xa40168051034a 0x91a00ac0150002 0x440b9802981c2 0x3c00f8023002a)) (q (w 0x1c4db40158002 0xb401781a4800f 0x8cc003817d1cae 0x14000801504f2) (w 0x561418af8800f 0x26dc00281151381 0x1aa459d401f800e 0x7c3c78027045e))) (q (q (w 0x1e0028001000e 0xa200fc78f0009 0x4c40ba80238506 0xd2c52140278022) (w 0x239c5108a7514e2 0x1e1c165802110c6 0x8040eb83cd0056 0x5f43d380811bc6)) (q (w 0x3a72014cae9004e 0x28844738a750e22 0x844558a7114f2 0x101c5e381448043) (w 0x29ac1688c1d0812 0x24bc1c884650036 0x1e3c01088e714f2 0x8cc0528de30052)))) (q (q (q (w 0x5f45748201004e 0xc587801b859e 0x3c0008005000e 0x22ac00c8a248043) (w 0x2bc2c68e9d20ba 0x28bc51a88d90e22 0x3f44f48a111462 0x28cc00780010f1a)) (q (w 0x6c0108bd51e12 0x400280070006 0x5cc0114019801e 0xc00c8011032a) (w 0xe0028001001e 0x1c1678013001d 0x892003c9b70006 0x5f457482e7178a))) (q (q (w 0x40028015001e 0xe0018007004a 0x91c4e386151f79 0xc002800102f6) (w 0x261418008800f 0x1ba2003c007136d 0x3c1128d570cd6 0x28cc0008247000a)) (q (w 0xe4004800d0016 0x1c3c78179048e 0x2600080050006 0x1e245e38d27002d) (w 0x8cc0058ec30812 0x28cc0bc8247006e 0xc003878f0012 0xe0028001001e))))) (q (w 0xc2ec827f1111 0x140c01980050002 0x7c00e89c68007 0x10006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h95 h97 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3030 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2519971 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z676,Z4083,Z676,Z676⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,Z811,Z1545,Z2374⟩,⟨⟨Z391,Z3932,Z391,Z391⟩,(R u82 Z999 82),(R u98 Z1827 98),Z2733⟩,⟨⟨Z559,(R Z4006 u51 51),Z559,Z559⟩,(R (R Z1179 u95 95) u119 119),Z2013,Z3222⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z719,(R Z4112 u60 60),Z719,Z719⟩,Z1429,Z2265⟩,⟨⟨(R Z296 u66 66),Z3826,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 (R u1 Z836 1) 18),(R u128 Z1648 128),(R u128 Z2475 128)⟩,⟨⟨(R u1 Z424 1),Z3951,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1043,Z1877,Z2787⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1212,Z2044,Z3321⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨(R (R Z773 u95 95) u111 111),Z4129,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1478,Z2320⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,(R u82 Z903 82),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z481 u2 2),Z3969,(R Z481 u2 2),(R Z481 u2 2)⟩,(R u18 Z1077 18),(R u34 Z1910 34),(R u128 Z2900 128)⟩,⟨⟨Z626,(R (R Z4044 u27 27) u51 51),Z626,Z626⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z3373⟩⟩,⟨⟨⟨Z194,Z3686,Z194,Z194⟩,⟨Z789,(R Z4150 u60 60),Z789,Z789⟩,Z1513,Z2343⟩,⟨⟨Z349,(R Z3912 u51 51),Z349,Z349⟩,Z962,Z1791,Z2679⟩,⟨⟨Z539,Z3986,Z539,Z539⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R u128 Z3108 128)⟩,⟨⟨Z653,(R Z4063 u60 60),Z653,Z653⟩,(R u18 Z1306 18),Z2140,Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3496,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z694,Z4093,Z694,Z694⟩,(R (R Z1393 u95 95) u123 123),Z2241⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,Z815,Z1550,Z2379⟩,⟨⟨Z399,(R Z3938 u60 60),Z399,Z399⟩,(R u82 Z1009 82),(R u98 Z1837 98),(R Z2749 u119 119)⟩,⟨⟨Z573,(R Z4013 u60 60),Z573,Z573⟩,Z1184,Z2019,(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z723,(R Z4116 u43 43),Z723,Z723⟩,Z1437,Z2271⟩,⟨⟨Z307,Z3831,Z307,Z307⟩,(R u82 (R u65 Z864 65) 82),(R Z1653 u95 95),(R u128 Z2481 128)⟩,⟨⟨(R u65 Z440 65),(R Z3955 u51 51),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1051,Z1886,Z2801⟩,⟨⟨Z610,Z4030,Z610,Z610⟩,Z1216,Z2052,Z3325⟩⟩,⟨⟨⟨Z148,Z3637,Z148,Z148⟩,⟨Z777,Z4134,Z777,Z777⟩,(R Z1494 u95 95),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,(R u82 Z910 82),(R u98 Z1742 98),Z2624⟩,⟨⟨Z488,Z3973,Z488,Z488⟩,(R u18 Z1087 18),(R u34 Z1922 34),(R u59 (R u57 Z2914 57) 59)⟩,⟨⟨Z632,(R Z4049 u27 27),Z632,Z632⟩,Z1267,Z2103,Z3395⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3730,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z793,(R Z4154 u51 51),Z793,Z793⟩,Z1527,Z2356⟩,⟨⟨Z353,Z3917,Z353,Z353⟩,Z967,(R Z1796 u97 97),Z2693⟩,⟨⟨Z544,Z3991,Z544,Z544⟩,Z1126,Z1971,(R u128 Z3115 128)⟩,⟨⟨Z658,(R Z4068 u43 43),Z658,Z658⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z703,(R Z4103 u43 43),Z703,Z703⟩,(R (R Z1418 u27 27) u60 60),Z2253⟩,⟨⟨(R Z270 u2 2),Z3801,(R Z270 u2 2),(R Z270 u2 2)⟩,Z819,(R Z1627 u31 31),Z2450⟩,⟨⟨Z403,Z3942,Z403,Z403⟩,Z1021,Z1850,Z2755⟩,⟨⟨Z586,(R Z4017 u27 27),Z586,Z586⟩,Z1190,Z2026,(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z746 u47 47),(R Z4120 u43 43),(R Z746 u47 47),(R Z746 u47 47)⟩,Z1442,Z2294⟩,⟨⟨Z314,Z3861,Z314,Z314⟩,(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u97 97) u121 121)⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1063,Z1893,Z2872⟩,⟨⟨Z615,(R Z4035 u27 27),Z615,Z615⟩,Z1225,Z2057,Z3335⟩⟩,⟨⟨⟨Z173,Z3651,Z173,Z173⟩,⟨Z781,(R Z4139 u60 60),Z781,Z781⟩,(R (R Z1499 u95 95) u125 125),Z2331⟩,⟨⟨Z341,Z3902,Z341,Z341⟩,Z917,(R (R Z1770 u43 43) u51 51),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z497,Z3977,Z497,Z497⟩,(R u18 Z1094 18),(R u98 Z1932 98),(R u59 (R u57 Z2926 57) 59)⟩,⟨⟨Z643,(R Z4054 u43 43),Z643,Z643⟩,(R Z1286 u121 121),(R u34 Z2119 34),Z3412⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3739,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z797,(R Z4160 u60 60),Z797,Z797⟩,Z1532,Z2361⟩,⟨⟨Z366,Z3922,Z366,Z366⟩,(R u18 Z974 18),(R u34 Z1803 34),Z2700⟩,⟨⟨Z548,(R Z3996 u43 43),Z548,Z548⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),Z3177⟩,⟨⟨Z664,Z4072,Z664,Z664⟩,(R u82 Z1331 82),(R u98 Z2163 98),Z3458⟩⟩⟩,⟨⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z715,Z4107,Z715,Z715⟩,Z1425,Z2257⟩,⟨⟨Z277,Z3809,Z277,Z277⟩,Z826,(R (R Z1631 u31 31) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3946,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1032,Z1867,Z2768⟩,⟨⟨Z594,Z4022,Z594,Z594⟩,Z1200,Z2040,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z751,Z4125,Z751,Z751⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z319,Z3874,Z319,Z319⟩,(R u18 Z898 18),(R u34 Z1723 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z455,(R Z3964 u27 27),Z455,Z455⟩,Z1070,(R Z1901 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z619,(R Z4040 u27 27),Z619,Z619⟩,Z1232,Z2061,Z3351⟩⟩,⟨⟨⟨Z185,Z3670,Z185,Z185⟩,⟨Z785,Z4144,Z785,Z785⟩,Z1503,Z2337⟩,⟨⟨Z345,(R Z3907 u43 43),Z345,Z345⟩,Z951,Z1780,Z2647⟩,⟨⟨Z512,Z3982,Z512,Z512⟩,(R u82 Z1108 82),(R u98 Z1942 98),Z2965⟩,⟨⟨Z648,Z4058,Z648,Z648⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3420⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z807,(R Z4167 u60 60),Z807,Z807⟩,Z1536,Z2365⟩,⟨⟨Z384,Z3928,Z384,Z384⟩,(R u18 Z985 18),(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,Z1161,(R (R Z2008 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z668,(R Z4077 u60 60),Z668,Z668⟩,Z1370,Z2211,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z680,Z4085,Z680,Z680⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2222 u111 111) u123 123)⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,Z812,Z1546,Z2375⟩,⟨⟨Z392,Z3933,Z392,Z392⟩,(R u82 Z1000 82),(R u98 Z1828 98),Z2745⟩,⟨⟨Z560,Z4008,Z560,Z560⟩,(R (R Z1180 u95 95) u119 119),Z2014,(R Z3228 u125 125)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3543,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z720,Z4113,Z720,Z720⟩,Z1430,Z2267⟩,⟨⟨(R Z298 u66 66),Z3827,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R u128 Z1650 128),(R u128 Z2477 128)⟩,⟨⟨Z429,Z3952,Z429,Z429⟩,Z1044,Z1880,Z2789⟩,⟨⟨Z601,Z4027,Z601,Z601⟩,Z1213,Z2045,Z3322⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R (R Z774 u95 95) u111 111),(R Z4131 u60 60),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1479,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u82 Z906 82),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z483 u2 2),(R Z3970 u43 43),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1081 18),(R u34 Z1912 34),(R u128 Z2902 128)⟩,⟨⟨Z628,(R Z4045 u27 27),Z628,Z628⟩,(R u57 Z1254 57),(R u57 Z2083 57),Z3375⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z790,Z4151,Z790,Z790⟩,Z1515,Z2345⟩,⟨⟨Z350,Z3913,Z350,Z350⟩,Z963,Z1792,Z2680⟩,⟨⟨Z541,Z3987,Z541,Z541⟩,(R u82 Z1119 82),(R u98 Z1950 98),(R u128 Z3109 128)⟩,⟨⟨Z654,Z4064,Z654,Z654⟩,(R u18 Z1308 18),(R u98 Z2145 98),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z695,Z4095,Z695,Z695⟩,Z1394,(R (R Z2247 u43 43) u60 60)⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,Z816,Z1552,Z2380⟩,⟨⟨Z400,Z3939,Z400,Z400⟩,(R u82 Z1010 82),(R u98 Z1838 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z574,(R Z4014 u60 60),Z574,Z574⟩,Z1186,Z2020,(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z724,(R Z4117 u43 43),Z724,Z724⟩,Z1439,Z2275⟩,⟨⟨Z308,Z3832,Z308,Z308⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),(R Z2483 u111 111)⟩,⟨⟨(R u65 Z441 65),Z3956,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1053,Z1887,Z2804⟩,⟨⟨Z612,(R Z4032 u60 60),Z612,Z612⟩,Z1218,Z2053,Z3327⟩⟩,⟨⟨⟨Z150,Z3639,Z150,Z150⟩,⟨Z778,(R Z4135 u51 51),Z778,Z778⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z335,Z3899,Z335,Z335⟩,(R u82 Z912 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2630⟩,⟨⟨Z489,Z3974,Z489,Z489⟩,(R u18 Z1088 18),(R u34 Z1923 34),(R u59 (R u57 Z2915 57) 59)⟩,⟨⟨Z633,Z4050,Z633,Z633⟩,Z1273,(R (R Z2114 u97 97) u121 121),Z3397⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z794,(R (R Z4156 u51 51) u60 60),Z794,Z794⟩,Z1528,Z2357⟩,⟨⟨Z356,Z3918,Z356,Z356⟩,Z969,Z1799,Z2696⟩,⟨⟨Z545,Z3993,Z545,Z545⟩,Z1129,(R (R Z1979 u47 47) u55 55),(R u128 Z3116 128)⟩,⟨⟨Z659,Z4069,Z659,Z659⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z706,Z4104,Z706,Z706⟩,Z1421,Z2254⟩,⟨⟨(R Z272 u2 2),Z3803,(R Z272 u2 2),(R Z272 u2 2)⟩,Z820,(R (R Z1628 u31 31) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z404,Z3943,Z404,Z404⟩,Z1023,Z1852,Z2756⟩,⟨⟨Z587,Z4018,Z587,Z587⟩,Z1191,Z2028,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z4122 u43 43) u60 60),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1446,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,(R u18 Z891 18),(R u34 Z1714 34),(R (R Z2539 u97 97) u121 121)⟩,⟨⟨(R u65 Z449 65),Z3961,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1064,Z1894,Z2875⟩,⟨⟨Z616,(R Z4036 u27 27),Z616,Z616⟩,Z1227,Z2058,Z3337⟩⟩,⟨⟨⟨Z174,Z3654,Z174,Z174⟩,⟨Z782,Z4140,Z782,Z782⟩,Z1500,Z2332⟩,⟨⟨Z342,Z3903,Z342,Z342⟩,(R (R Z941 u27 27) u51 51),Z1777,(R Z2644 u123 123)⟩,⟨⟨Z498,(R Z3979 u60 60),Z498,Z498⟩,(R u18 Z1095 18),(R u98 Z1936 98),(R u59 (R u57 Z2927 57) 59)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,Z1288,(R u34 Z2125 34),Z3415⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3741,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z804,Z4161,Z804,Z804⟩,Z1533,Z2362⟩,⟨⟨Z377,(R Z3923 u27 27),Z377,Z377⟩,(R u18 Z981 18),(R u34 Z1810 34),Z2710⟩,⟨⟨Z550,Z3997,Z550,Z550⟩,(R (R Z1154 u31 31) u55 55),Z1997,Z3197⟩,⟨⟨Z665,(R Z4073 u51 51),Z665,Z665⟩,(R u82 Z1332 82),Z2198,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z716,(R Z4108 u51 51),Z716,Z716⟩,Z1426,Z2258⟩,⟨⟨Z282,Z3813,Z282,Z282⟩,Z828,(R Z1632 u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R u1 Z415 1),Z3947,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1037,Z1868,Z2776⟩,⟨⟨Z595,(R Z4023 u43 43),Z595,Z595⟩,Z1202,Z2041,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z752,Z4126,Z752,Z752⟩,(R (R Z1470 u31 31) u61 61),Z2307⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1724 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,Z1071,(R Z1903 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z620,(R Z4041 u27 27),Z620,Z620⟩,Z1233,Z2062,Z3352⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3680,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z786,Z4145,Z786,Z786⟩,Z1504,Z2339⟩,⟨⟨Z346,Z3908,Z346,Z346⟩,Z952,Z1781,Z2666⟩,⟨⟨Z513,(R Z3983 u27 27),Z513,Z513⟩,(R u82 Z1109 82),(R u98 Z1943 98),(R u57 Z2971 57)⟩,⟨⟨Z650,(R Z4059 u51 51),Z650,Z650⟩,(R u18 Z1302 18),(R u34 Z2132 34),Z3424⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,Z808,Z1538,Z2368⟩,⟨⟨Z385,(R Z3929 u43 43),Z385,Z385⟩,(R u18 Z986 18),(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,Z1167,(R (R Z2009 u111 111) u119 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z669,Z4078,Z669,Z669⟩,Z1375,(R (R Z2217 u111 111) u123 123),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z688,Z4088,Z688,Z688⟩,(R Z1391 u123 123),Z2223⟩,⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,Z813,Z1548,Z2376⟩,⟨⟨Z395,(R Z3934 u51 51),Z395,Z395⟩,(R u82 Z1007 82),(R u98 Z1829 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z564,Z4009,Z564,Z564⟩,(R (R Z1181 u95 95) u119 119),Z2016,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z721,(R Z4114 u43 43),Z721,Z721⟩,Z1432,Z2268⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,(R u82 (R u65 Z859 65) 82),(R u128 Z1651 128),(R u128 Z2478 128)⟩,⟨⟨(R u65 Z434 65),Z3953,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1046,Z1881,Z2795⟩,⟨⟨Z604,(R Z4028 u51 51),Z604,Z604⟩,Z1214,Z2046,Z3323⟩⟩,⟨⟨⟨Z146,Z3633,Z146,Z146⟩,⟨(R (R Z775 u95 95) u111 111),Z4132,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1481,(R Z2324 u111 111)⟩,⟨⟨Z332,Z3895,Z332,Z332⟩,(R u82 Z907 82),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R Z484 u2 2),Z3971,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1082 18),(R u34 Z1917 34),Z2904⟩,⟨⟨Z630,(R Z4046 u27 27),Z630,Z630⟩,Z1262,Z2091,Z3378⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3710,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z791,Z4152,Z791,Z791⟩,Z1516,Z2351⟩,⟨⟨Z351,Z3914,Z351,Z351⟩,Z964,(R Z1794 u97 97),Z2681⟩,⟨⟨Z542,Z3988,Z542,Z542⟩,(R u82 Z1120 82),Z1955,Z3111⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z697,(R Z4099 u60 60),Z697,Z697⟩,Z1406,Z2250⟩,⟨⟨Z261,Z3799,Z261,Z261⟩,Z817,Z1606,Z2381⟩,⟨⟨Z401,Z3940,Z401,Z401⟩,(R u82 Z1011 82),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,Z1187,Z2021,(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z726,(R (R Z4118 u43 43) u51 51),Z726,Z726⟩,Z1440,Z2276⟩,⟨⟨Z309,Z3833,Z309,Z309⟩,(R u18 Z886 18),(R u34 (R u1 Z1666 1) 34),Z2488⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1057,Z1888,Z2805⟩,⟨⟨Z613,Z4033,Z613,Z613⟩,Z1222,Z2055,Z3328⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3641,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z779,Z4136,Z779,Z779⟩,(R (R Z1496 u95 95) u125 125),Z2329⟩,⟨⟨Z336,Z3900,Z336,Z336⟩,(R u82 Z914 82),Z1746,Z2636⟩,⟨⟨Z491,(R Z3975 u51 51),Z491,Z491⟩,(R u18 Z1089 18),(R u34 Z1924 34),(R u59 (R u57 Z2916 57) 59)⟩,⟨⟨Z634,Z4051,Z634,Z634⟩,Z1282,(R (R Z2115 u97 97) u121 121),Z3399⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z795,(R Z4157 u51 51),Z795,Z795⟩,Z1529,Z2358⟩,⟨⟨Z364,Z3919,Z364,Z364⟩,(R u18 Z972 18),(R u34 Z1801 34),Z2697⟩,⟨⟨Z546,Z3994,Z546,Z546⟩,Z1132,(R (R Z1982 u47 47) u55 55),Z3117⟩,⟨⟨Z660,Z4070,Z660,Z660⟩,(R u82 Z1325 82),(R u98 Z2160 98),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z713,Z4105,Z713,Z713⟩,Z1423,Z2255⟩,⟨⟨Z275,Z3806,Z275,Z275⟩,Z821,(R (R Z1629 u31 31) u64 64),(R Z2457 u47 47)⟩,⟨⟨Z405,(R Z3944 u27 27),Z405,Z405⟩,Z1025,Z1854,Z2757⟩,⟨⟨Z590,Z4019,Z590,Z590⟩,Z1192,Z2031,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z4123 u43 43),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1447,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z317,Z3868,Z317,Z317⟩,(R u18 Z894 18),(R u34 Z1715 34),Z2541⟩,⟨⟨(R u65 Z450 65),Z3962,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1065,Z1898,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z617,(R Z4038 u27 27),Z617,Z617⟩,Z1230,Z2059,Z3339⟩⟩,⟨⟨⟨Z176,Z3661,Z176,Z176⟩,⟨Z783,(R Z4141 u51 51),Z783,Z783⟩,Z1501,Z2333⟩,⟨⟨Z343,Z3904,Z343,Z343⟩,Z948,Z1778,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R Z509 u66 66),Z3980,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R u59 (R u57 Z2928 57) 59)⟩,⟨⟨Z646,Z4056,Z646,Z646⟩,(R u18 Z1290 18),(R u34 Z2126 34),Z3417⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z805,(R Z4163 u60 60),Z805,Z805⟩,Z1534,Z2363⟩,⟨⟨Z378,Z3924,Z378,Z378⟩,(R u18 Z983 18),(R u34 Z1811 34),Z2719⟩,⟨⟨Z551,Z3998,Z551,Z551⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z666,Z4074,Z666,Z666⟩,Z1337,Z2200,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3538,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z717,Z4109,Z717,Z717⟩,Z1427,Z2259⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,Z829,(R u128 Z1645 128),(R Z2461 u64 64)⟩,⟨⟨(R u1 Z417 1),Z3949,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1038,Z1874,Z2778⟩,⟨⟨Z596,Z4024,Z596,Z596⟩,Z1210,Z2042,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z761,(R Z4127 u51 51),Z761,Z761⟩,(R (R Z1471 u31 31) u61 61),Z2309⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z462,Z3966,Z462,Z462⟩,Z1072,(R Z1904 u97 97),Z2898⟩,⟨⟨Z621,(R Z4042 u27 27),Z621,Z621⟩,Z1234,Z2063,Z3359⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3682,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z787,Z4146,Z787,Z787⟩,Z1507,Z2341⟩,⟨⟨Z347,Z3909,Z347,Z347⟩,Z960,Z1789,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z517,(R Z3984 u27 27),Z517,Z517⟩,(R u82 Z1113 82),(R u98 Z1944 98),(R u57 Z2972 57)⟩,⟨⟨Z651,Z4060,Z651,Z651⟩,(R u18 Z1303 18),(R u34 Z2135 34),Z3427⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,Z809,Z1540,Z2370⟩,⟨⟨Z386,Z3930,Z386,Z386⟩,(R u82 Z997 82),Z1824,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,(R Z1176 u95 95),(R (R Z2010 u111 111) u119 119),(R u128 Z3217 128)⟩,⟨⟨Z670,Z4079,Z670,Z670⟩,Z1381,(R (R Z2219 u111 111) u123 123),Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z689,(R Z4091 u51 51),Z689,Z689⟩,(R (R Z1392 u95 95) u123 123),Z2236⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,Z814,Z1549,Z2378⟩,⟨⟨Z398,Z3936,Z398,Z398⟩,(R u82 Z1008 82),(R u98 Z1836 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,Z1182,Z2017,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z722,(R Z4115 u43 43),Z722,Z722⟩,Z1436,Z2269⟩,⟨⟨Z304,Z3830,Z304,Z304⟩,(R u82 (R u65 Z862 65) 82),(R u128 Z1652 128),(R u128 Z2480 128)⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1048,Z1882,Z2800⟩,⟨⟨Z607,Z4029,Z607,Z607⟩,Z1215,Z2047,Z3324⟩⟩,⟨⟨⟨Z147,Z3635,Z147,Z147⟩,⟨(R (R Z776 u95 95) u111 111),Z4133,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1490,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z333,Z3896,Z333,Z333⟩,(R u82 Z909 82),(R u98 Z1740 98),Z2623⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,(R u18 Z1083 18),(R u34 Z1918 34),(R Z2908 u119 119)⟩,⟨⟨Z631,(R (R Z4048 u27 27) u60 60),Z631,Z631⟩,Z1264,Z2094,Z3380⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3726,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z792,(R Z4153 u51 51),Z792,Z792⟩,Z1525,Z2354⟩,⟨⟨Z352,(R Z3916 u60 60),Z352,Z352⟩,Z966,(R Z1795 u97 97),Z2682⟩,⟨⟨Z543,Z3989,Z543,Z543⟩,(R u82 Z1121 82),Z1958,(R u128 Z3114 128)⟩,⟨⟨Z657,Z4067,Z657,Z657⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z702,Z4101,Z702,Z702⟩,Z1411,Z2252⟩,⟨⟨Z262,Z3800,Z262,Z262⟩,Z818,Z1620,Z2435⟩,⟨⟨Z402,Z3941,Z402,Z402⟩,(R u82 Z1012 82),(R u98 Z1841 98),Z2753⟩,⟨⟨Z581,Z4016,Z581,Z581⟩,Z1189,Z2025,(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z745 u31 31),(R Z4119 u43 43),(R Z745 u31 31),(R Z745 u31 31)⟩,Z1441,Z2285⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,(R u18 Z887 18),(R u34 (R u1 Z1668 1) 34),(R Z2511 u51 51)⟩,⟨⟨(R u65 Z446 65),(R Z3959 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1058,Z1892,Z2859⟩,⟨⟨Z614,(R Z4034 u27 27),Z614,Z614⟩,Z1224,Z2056,Z3331⟩⟩,⟨⟨⟨Z172,Z3642,Z172,Z172⟩,⟨Z780,Z4137,Z780,Z780⟩,(R (R Z1497 u95 95) u125 125),Z2330⟩,⟨⟨Z340,(R Z3901 u27 27),Z340,Z340⟩,(R u82 (R Z916 u66 66) 82),Z1753,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z492,Z3976,Z492,Z492⟩,(R u18 Z1093 18),Z1925,(R u57 Z2922 57)⟩,⟨⟨Z640,Z4053,Z640,Z640⟩,(R Z1285 u121 121),Z2117,Z3405⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3738,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z796,Z4158,Z796,Z796⟩,Z1530,Z2359⟩,⟨⟨Z365,Z3921,Z365,Z365⟩,(R u18 Z973 18),(R u34 Z1802 34),Z2699⟩,⟨⟨Z547,(R Z3995 u43 43),Z547,Z547⟩,(R (R Z1151 u31 31) u55 55),(R (R Z1983 u47 47) u55 55),(R Z3121 u123 123)⟩,⟨⟨Z663,Z4071,Z663,Z663⟩,(R u82 Z1328 82),(R u98 Z2161 98),Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3524,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z714,Z4106,Z714,Z714⟩,Z1424,Z2256⟩,⟨⟨Z276,Z3808,Z276,Z276⟩,Z822,(R (R Z1630 u31 31) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z406,Z3945,Z406,Z406⟩,Z1027,Z1866,Z2767⟩,⟨⟨Z593,Z4020,Z593,Z593⟩,Z1197,Z2039,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z749 u31 31) u47 47),Z4124,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1455,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z318,Z3873,Z318,Z318⟩,(R u18 Z896 18),(R u34 Z1716 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R u65 Z452 65),Z3963,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1069,(R Z1900 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z618,(R (R Z4039 u27 27) u43 43),Z618,Z618⟩,Z1231,Z2060,Z3341⟩⟩,⟨⟨⟨Z184,Z3665,Z184,Z184⟩,⟨Z784,(R Z4142 u51 51),Z784,Z784⟩,Z1502,Z2335⟩,⟨⟨Z344,Z3906,Z344,Z344⟩,Z950,Z1779,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z510 u66 66),Z3981,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1107 82),(R u98 Z1938 98),(R (R u57 Z2937 57) u61 61)⟩,⟨⟨Z647,Z4057,Z647,Z647⟩,(R u18 Z1296 18),(R u34 Z2128 34),Z3418⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z806,Z4164,Z806,Z806⟩,Z1535,Z2364⟩,⟨⟨Z383,Z3925,Z383,Z383⟩,(R u18 Z984 18),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,Z1158,(R Z2006 u111 111),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z667,Z4075,Z667,Z667⟩,Z1369,Z2205,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3540,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z718,Z4110,Z718,Z718⟩,Z1428,Z2262⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,(R u18 (R u1 Z833 1) 18),(R u128 Z1647 128),(R u128 Z2473 128)⟩,⟨⟨(R u1 Z420 1),(R Z3950 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1039,Z1875,Z2783⟩,⟨⟨Z597,Z4025,Z597,Z597⟩,Z1211,Z2043,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z772 u111 111),Z4128,(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R Z1473 u31 31) u61 61),Z2311⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,(R u82 Z902 82),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R Z480 u2 2),Z3967,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1074,Z1905,(R u128 Z2899 128)⟩,⟨⟨Z622,(R Z4043 u27 27),Z622,Z622⟩,Z1235,Z2064,Z3372⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3684,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z788,(R Z4149 u60 60),Z788,Z788⟩,Z1510,Z2342⟩,⟨⟨Z348,Z3911,Z348,Z348⟩,Z961,Z1790,Z2678⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z3985,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u82 Z1114 82),(R u98 Z1948 98),(R Z3016 u121 121)⟩,⟨⟨Z652,Z4061,Z652,Z652⟩,(R u18 Z1305 18),(R u34 Z2137 34),Z3428⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,Z810,Z1542,Z2371⟩,⟨⟨Z387,Z3931,Z387,Z387⟩,(R u82 Z998 82),(R u98 Z1826 98),Z2732⟩,⟨⟨Z558,(R Z4005 u51 51),Z558,Z558⟩,(R (R Z1177 u95 95) u119 119),Z2011,(R u128 Z3219 128)⟩,⟨⟨Z671,(R Z4081 u43 43),Z671,Z671⟩,(R Z1388 u95 95),(R Z2220 u123 123),Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
