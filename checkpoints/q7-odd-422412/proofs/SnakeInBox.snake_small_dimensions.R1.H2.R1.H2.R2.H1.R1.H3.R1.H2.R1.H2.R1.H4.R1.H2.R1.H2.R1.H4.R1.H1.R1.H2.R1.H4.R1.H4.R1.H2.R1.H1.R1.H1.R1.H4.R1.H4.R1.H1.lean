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
private def s2575636 : Store4 := (node (node (node (node (node (lf 155655) (lf 15637749927) (lf 123709085573325) (lf 3211591)) (node (lf 1812111379) (lf 132503030800529) (lf 136904298930391) (lf 133050571571216)) (node (lf 17044376608787) (lf 136901614182553) (lf 16175177933) (lf 15033172003)) (node (lf 106113677910173) (lf 1026937276964864194) (lf 16376496316) (lf 13825065027))) (node (node (lf 581639) (lf 837764100167843978) (lf 8855378520966094717072) (lf 3539287)) (node (lf 14161436819) (lf 3825639475) (lf 14161633435) (lf 10201415704)) (node (lf 10671579275) (lf 846779546229620890) (lf 7852679267) (lf 117659421818926)) (node (lf 123708011454617) (lf 7047028807) (lf 3326229) (lf 16644595832))) (node (node (lf 1138699) (lf 3288719399) (lf 7852466261) (lf 3285391)) (node (lf 30238650327047) (lf 1499191) (lf 123709555343520) (lf 133051376877596)) (node (lf 846763051944411276) (lf 106115557138589) (lf 16443662517) (lf 12214640694)) (node (lf 10773348927599370633250) (lf 13758980235) (lf 3309863) (lf 136353804124246))) (node (node (lf 5301854225) (lf 62126769446953) (lf 14430134423) (lf 3187075)) (node (lf 7896026202252887867526) (lf 66524279136297) (lf 1908841) (lf 10604068894)) (node (lf 53328528793625) (lf 106115489988768) (lf 2039929) (lf 12483117114)) (node (lf 96218610196615) (lf 114363102478534) (lf 3277117) (lf 131956831289446)))) (node (node (node (lf 1335431) (lf 12416524425) (lf 132505178595529) (lf 3359055)) (node (lf 3422773267) (lf 8855301943827497287824) (lf 136903762043033) (lf 10939990040)) (node (lf 87421711769747) (lf 9150449853405433495704) (lf 1974385) (lf 1335402)) (node (lf 123705863954585) (lf 56630687948871) (lf 3162371) (lf 15033172035))) (node (node (lf 11208302727) (lf 11879686315) (lf 12470512450370236071954) (lf 3440993)) (node (lf 99516339626131) (lf 4094074901) (lf 14094516378) (lf 86871887822876)) (node (lf 6862900449933387776138) (lf 35738222026781) (lf 7718199347) (lf 126455514972206)) (node (lf 8265006124671624773784) (lf 7047028745) (lf 3244315) (lf 126457662455886))) (node (node (lf 13624254603) (lf 96768768688294) (lf 14564368595) (lf 3506545)) (node (lf 87421443301523) (lf 1396146124410372118) (lf 827491) (lf 95668115193886)) (node (lf 87971601793174) (lf 12953559197) (lf 9150688575524852891828) (lf 131953610063926)) (node (lf 1417385) (lf 6241755211) (lf 3457327) (lf 15033253984))) (node (node (lf 3154370567) (lf 132503030849709) (lf 53332287348809) (lf 83572547584016)) (node (lf 84122774184073) (lf 66524816023577) (lf 66527500754985) (lf 11677319203)) (node (lf 18143888220177) (lf 614467) (lf 1693419987324829752) (lf 12885450816)) (node (lf 127005875364007) (lf 13893189830) (lf 3440961) (lf 16241279082)))) (node (node (node (lf 1597579) (lf 1400875) (lf 132505178595473) (lf 3211601)) (node (lf 10403094675) (lf 102816619602099) (lf 136904298930377) (lf 105563317338136)) (node (lf 102814874558611) (lf 3959840795) (lf 1657386792259289136) (lf 16643981347)) (node (lf 88521223381137) (lf 118211393167559) (lf 3285391) (lf 15435874371))) (node (node (lf 13356032135) (lf 12685025453) (lf 16309215443) (lf 3539297)) (node (lf 1237015) (lf 12148170901) (lf 1567303803253391388) (lf 102265050841116)) (node (lf 85835946946058649289785356) (lf 106115557187765) (lf 16309182643) (lf 136351119769646)) (node (lf 352291) (lf 14564335817) (lf 3473695) (lf 136353267253326))) (node (node (lf 24740957888523) (lf 1450033) (lf 14564368533) (lf 3309941)) (node (lf 118208171548823) (lf 12282388647) (lf 1908965) (lf 10603749406)) (node (lf 10671571094) (lf 1441187618913452064) (lf 2039991) (lf 12482797626)) (node (lf 1876141) (lf 15906480331) (lf 3277107) (lf 868453))) (node (node (lf 5436219409) (lf 106114751783057) (lf 66526426882073) (lf 100065222246416)) (node (lf 119309428007061) (lf 106115288719513) (lf 132506789159081) (lf 12482723875)) (node (lf 53328528777233) (lf 1663171) (lf 16712016057) (lf 123158187999296)) (node (lf 8486322021408760414342) (lf 62128917192783) (lf 3547567) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 132506252353737) (lf 3359063)) (node (lf 12013723795) (lf 133603213598867) (lf 9150593986187843240136) (lf 117657945423896)) (node (lf 12550643867) (lf 102816351084699) (lf 132506990739632) (lf 105564793733166)) (node (lf 123705863938193) (lf 127007486173319) (lf 3449251) (lf 16107044931))) (node (node (lf 92919001325703) (lf 15906349229) (lf 1744981) (lf 3506535)) (node (lf 47832447000599) (lf 16443187381) (lf 1585320401054597152) (lf 123155772080156)) (node (lf 6936696433977169445004) (lf 12685107381) (lf 66528306159669) (lf 13087719478)) (node (lf 1400995) (lf 8560262142083443769480) (lf 3260709) (lf 126458199326806))) (node (node (lf 918828891648401546) (lf 62126769446959) (lf 1540279456911474710) (lf 3424633)) (node (lf 118208171532435) (lf 35737953558581) (lf 1612345848116297798) (lf 123155906297886)) (node (lf 35736342749213) (lf 106115288670369) (lf 1892567) (lf 123157785346106)) (node (lf 56628540203047) (lf 15906480269) (lf 3424567) (lf 16242221170))) (node (node (lf 936845489248239752) (lf 132504104607917) (lf 123709622509781) (lf 113259361976336)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 7315742763) (lf 1597603)) (node (lf 53330676293657) (lf 1679561) (lf 942139) (lf 12885770304)) (node (lf 7046832169) (lf 62128917192777) (lf 3260741) (lf 7046832169))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416589993) (lf 132505178595533) (lf 3293511)) (node (lf 3422724115) (lf 132504104607889) (lf 123709622509721) (lf 136349106503696)) (node (lf 17044376608779) (lf 9150449853405433594024) (lf 16175177901) (lf 15033720928)) (node (lf 123705863954589) (lf 1630279) (lf 1999036) (lf 13826023502))) (node (node (lf 4764917767) (lf 837765199679471754) (lf 1728595) (lf 3244381)) (node (lf 29139004497941) (lf 4094074931) (lf 1720522) (lf 131951596797976)) (node (lf 12550660251) (lf 102816283967642) (lf 7852679251) (lf 123156980039726)) (node (lf 123708011454609) (lf 4899528713) (lf 3424537) (lf 117661569302606))) (node (node (lf 221195) (lf 1360113478899417126) (lf 7852499029) (lf 3441009)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 846764701413179532) (lf 12953559221) (lf 16712114389) (lf 15369420854)) (node (lf 1384611) (lf 13893197963) (lf 3326247) (lf 15033213024))) (node (node (lf 5301985297) (lf 62126769446929) (lf 972895731106496662) (lf 3219847)) (node (lf 1253401) (lf 66524279136281) (lf 66528037642343) (lf 131951999451166)) (node (lf 35736342749201) (lf 106115221553312) (lf 1693419988130267224) (lf 131953878499386)) (node (lf 127005338443943) (lf 114363102478534) (lf 3350935) (lf 133056342933606)))) (node (node (node (lf 1597575) (lf 15637881001) (lf 114912858284177) (lf 3440975)) (node (lf 5570256915) (lf 8855301943827363070096) (lf 136904298930389) (lf 95667712540696)) (node (lf 87421711769739) (lf 1531963) (lf 1657386792527921232) (lf 16107044899)) (node (lf 106113677910161) (lf 47834057990151) (lf 3187075) (lf 15033983072))) (node (node (lf 13355786375) (lf 12684992683) (lf 14430150867) (lf 3473761)) (node (lf 99516339658901) (lf 7852236853) (lf 14094516378) (lf 10940022812)) (node (lf 1286173) (lf 35738221977629) (lf 16443662547) (lf 11677810734)) (node (lf 8265006124671624773776) (lf 14027399367) (lf 3391773) (lf 13825294414))) (node (node (lf 11476885643) (lf 11812593834) (lf 16443416787) (lf 3539313)) (node (lf 100615582834835) (lf 101717107957927) (lf 860261) (lf 100066161770526)) (node (lf 87971601793174) (lf 12684992669) (lf 2040051) (lf 133053121708086)) (node (lf 1482921) (lf 6241787981) (lf 3506479) (lf 131956428636256))) (node (node (lf 5301854215) (lf 106114751783081) (lf 66526963769431) (lf 85771570872336)) (node (lf 101715094462613) (lf 106115288719541) (lf 108807751456828358694338600) (lf 11678277678)) (node (lf 35736342732825) (lf 680003) (lf 16712114409) (lf 13087801408)) (node (lf 127005338427527) (lf 1712209) (lf 3473729) (lf 16643981418)))) (node (node (node (lf 1335443) (lf 58827026571307) (lf 132506252353741) (lf 3162451)) (node (lf 12013707411) (lf 133603213615283) (lf 123709622395033) (lf 10201096216)) (node (lf 10537361555) (lf 103916399648939) (lf 132507057856721) (lf 16644333688)) (node (lf 106113677893785) (lf 127007486189767) (lf 3293443) (lf 15436636262))) (node (node (lf 891803995751907463) (lf 11879686285) (lf 14430134419) (lf 3342691)) (node (lf 17044108140563) (lf 16443154611) (lf 1843297) (lf 105563585773596)) (node (lf 103914386186389) (lf 106115557187757) (lf 1099011914909499570) (lf 102266795671606)) (node (lf 417827) (lf 15638077641) (lf 3490079) (lf 123159664394326))) (node (node (lf 86321394720907) (lf 35737416622125) (lf 16443416725) (lf 3342709)) (node (lf 100615582834823) (lf 12282388631) (lf 1941733) (lf 13087522846)) (node (lf 1318945) (lf 1441187618913386528) (lf 1990887) (lf 13087752250)) (node (lf 1876149) (lf 13758980237) (lf 3309875) (lf 1876074))) (node (node (lf 97316510998665) (lf 132504104607919) (lf 66526963769429) (lf 102264245534736)) (node (lf 6789122479188201341064) (lf 136902151184567) (lf 136904835670185) (lf 12483584058)) (node (lf 53330676293661) (lf 1728707) (lf 136905641238745) (lf 12885729344)) (node (lf 1384489) (lf 53331750412305) (lf 3178821) (lf 1384489)))) (node (node (node (lf 73735) (lf 102816082649227) (lf 123709085524113) (lf 3424599)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 9150593986187843240088) (lf 123155503644696)) (node (lf 102815008776339) (lf 103366643826858) (lf 132506990543024) (lf 11677491246)) (node (lf 123708011454621) (lf 8486466154191170060422) (lf 3482023) (lf 16241279043))) (node (node (lf 110511187370119) (lf 15906218125) (lf 6241820755) (lf 3539303)) (node (lf 30238650327059) (lf 12685058197) (lf 15101264080) (lf 15369207836)) (node (lf 720662262378037388) (lf 103916399599773) (lf 13724904574675183108148) (lf 113261912113206)) (node (lf 1466531) (lf 1663051) (lf 3309861) (lf 14362165334))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 1540279456911376406) (lf 3449251)) (node (lf 100615985488007) (lf 35737953558569) (lf 1612345848116297766) (lf 10604027934)) (node (lf 53328528793629) (lf 869298094524989600) (lf 1892535) (lf 12483076154)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 3473719) (lf 16643981413))) (node (node (lf 936845490254913676) (lf 132503030833297) (lf 136903762043093) (lf 117657408552976)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 7181459499) (lf 13825064995)) (node (lf 53330676293649) (lf 1745097) (lf 876603) (lf 131954281152576)) (node (lf 7046897705) (lf 53331750363153) (lf 3293509) (lf 7046897705))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 114912858316945) (lf 3342663)) (node (lf 3422740499) (lf 8855234388183685070992) (lf 136903762043081) (lf 85772107743256)) (node (lf 32437673631771) (lf 9150449853405433594008) (lf 15906480301) (lf 15436374118)) (node (lf 88521357598865) (lf 47834058006599) (lf 1933500) (lf 14362001475))) (node (node (lf 4765048839) (lf 4094042157) (lf 63227757764691) (lf 3318163)) (node (lf 46731190542357) (lf 7852171315) (lf 1720474) (lf 133051108442136)) (node (lf 12550627475) (lf 1548349) (lf 7852679219) (lf 11677769774)) (node (lf 7084274890716363292816) (lf 7047094345) (lf 3490073) (lf 123159127523406))) (node (node (lf 614411) (lf 97318524510375) (lf 6241820693) (lf 3457393)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 1035953273856082082) (lf 10603487262)) (node (lf 1302559) (lf 106115557073053) (lf 16712114357) (lf 126456051843126)) (node (lf 1417379) (lf 927853687049044106) (lf 3359023) (lf 15369764960))) (node (node (lf 3154370571) (lf 106114751783085) (lf 1777753) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 66524816023605) (lf 62129454243913) (lf 133051511095326)) (node (lf 53328528793617) (lf 1597507) (lf 1693419988130267192) (lf 133053390143546)) (node (lf 100616656707719) (lf 13960339658) (lf 3375425) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 15637749897) (lf 132506252353743) (lf 3457359)) (node (lf 5570453523) (lf 1466419) (lf 123709622493337) (lf 100065759117336)) (node (lf 102815008792731) (lf 4094124083) (lf 1657386792527921200) (lf 16241279011)) (node (lf 123705863954577) (lf 98530627489893313900199942) (lf 3195139) (lf 1876035))) (node (node (lf 11208417415) (lf 11611234445) (lf 16309199059) (lf 3490145)) (node (lf 954862087250813074) (lf 12416622771) (lf 53332555767837) (lf 95667980976156)) (node (lf 33537051025429) (lf 35738221912093) (lf 16443662515) (lf 131953073193006)) (node (lf 8265006124671490523280) (lf 14564270279) (lf 3359007) (lf 131955220676686))) (node (node (lf 13624369291) (lf 11812593830) (lf 14295916693) (lf 3195253)) (node (lf 87421443301511) (lf 12416639155) (lf 958565) (lf 102265185058846)) (node (lf 10738720922) (lf 7084401006900703232156) (lf 2040039) (lf 136351656640566)) (node (lf 1876137) (lf 7315628109) (lf 3522863) (lf 133055940280416))) (node (node (lf 5301985311) (lf 97318524493969) (lf 53332287348761) (lf 86871082516496)) (node (lf 101715631349911) (lf 101717107974297) (lf 136905372803273) (lf 12214255651)) (node (lf 53328528777241) (lf 811075) (lf 16712114393) (lf 113262583201856)) (node (lf 127005875298439) (lf 53331750412365) (lf 3506497) (lf 133057014022256)))) (node (node (node (lf 1597587) (lf 58827026554891) (lf 123709085556881) (lf 3277139)) (node (lf 14161191059) (lf 102816619585683) (lf 136904298930329) (lf 13087473688)) (node (lf 102814874558603) (lf 103916399648923) (lf 132507057660081) (lf 100067235512366)) (node (lf 123705863938201) (lf 113812943986823) (lf 3326211) (lf 868419))) (node (node (lf 84122371432583) (lf 15906250925) (lf 16309182611) (lf 3359079)) (node (lf 30238650343447) (lf 12685090997) (lf 1585320401323098144) (lf 13087506460)) (node (lf 103914386186381) (lf 106115557187741) (lf 2007157) (lf 105565330604086)) (node (lf 811043) (lf 14027399305) (lf 3522847) (lf 14362124374))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 1761367) (lf 3252619)) (node (lf 118207768879239) (lf 828762948696850582) (lf 2007269) (lf 113260301500446)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 1990871) (lf 113262180548666)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3326259) (lf 16107044965))) (node (node (lf 114910844559501) (lf 132503030849681) (lf 66526963769417) (lf 105562780467216)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 9150634525732254580904) (lf 12885426211)) (node (lf 35736342700049) (lf 1859779) (lf 1121530463204868280) (lf 15369502784)) (node (lf 3288670247) (lf 62127843434513) (lf 3195205) (lf 3288670247)))) (node (node (node (lf 188423) (lf 837765199746654370) (lf 132505178546321) (lf 3473751)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 9150562459341049888920) (lf 15369175064)) (node (lf 10671579283) (lf 103366643826842) (lf 132506722107568) (lf 13087653934)) (node (lf 106113677861009) (lf 1646665) (lf 3514795) (lf 16241942642))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 7852433491) (lf 3309929)) (node (lf 47830836371475) (lf 16443220149) (lf 15101264032) (lf 10469851164)) (node (lf 846764701413228692) (lf 12685107373) (lf 16712114419) (lf 117659958689846)) (node (lf 1859747) (lf 12175328511995280900106) (lf 3326245) (lf 131955757547606))) (node (node (lf 2080514055) (lf 62126769446957) (lf 1540278906820018198) (lf 3506553)) (node (lf 118208171532423) (lf 35737953558553) (lf 1612345848116068390) (lf 15369224222)) (node (lf 18144022437905) (lf 106115490054320) (lf 1761463) (lf 15369453626)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 3506487) (lf 16644874360))) (node (node (lf 936845490254913672) (lf 106114751733905) (lf 119311441764505) (lf 123154966773776)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 1941613) (lf 14362001443)) (node (lf 88521357631641) (lf 1876169) (lf 16443613373) (lf 133053792796736)) (node (lf 11879653543) (lf 62128917192721) (lf 3342661) (lf 11879653543))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 123709085573321) (lf 3162443)) (node (lf 5570224147) (lf 8855301943827497320592) (lf 119311441666201) (lf 86871619387416)) (node (lf 10404224881745549475850) (lf 9150418326558640242840) (lf 1080994217999302828) (lf 868387)) (node (lf 106113677910169) (lf 56630687899719) (lf 16376496316) (lf 14362894422))) (node (node (lf 10134560903) (lf 7315267629) (lf 63227757748243) (lf 3375457)) (node (lf 10182981059645284720658) (lf 7852204085) (lf 1654938) (lf 136349643374616)) (node (lf 12550627467) (lf 35738222026805) (lf 7718330451) (lf 15369355310)) (node (lf 8264866511433774596240) (lf 7047159881) (lf 3522841) (lf 13825253454))) (node (node (lf 10403029131) (lf 96768768688294) (lf 7852433429) (lf 3482023)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 8929260084949279064226) (lf 10940039198)) (node (lf 1288047087694594070) (lf 12953559213) (lf 16443416757) (lf 12214681654)) (node (lf 1482915) (lf 1679437) (lf 3440943) (lf 126458870415456))) (node (node (lf 5301854219) (lf 97318524526737) (lf 66526426882133) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 66524816023593) (lf 66527500755017) (lf 136350046027806)) (node (lf 53330676293663) (lf 581699) (lf 1693419988130136120) (lf 136351925076026)) (node (lf 100617059360903) (lf 13960339654) (lf 3408193) (lf 16107044970)))) (node (node (node (lf 1335435) (lf 8560118009301034123400) (lf 123709085573265) (lf 3539279)) (node (lf 10134659219) (lf 92487031319405306755432466) (lf 136903762026649) (lf 102264782405656)) (node (lf 10671595675) (lf 4094124059) (lf 1657386792527724592) (lf 16241680498)) (node (lf 123708011454623) (lf 98531217785703672605851654) (lf 3227907) (lf 1876163))) (node (node (lf 13355901063) (lf 15906218155) (lf 14295916691) (lf 3514795)) (node (lf 954862087519248530) (lf 12685058227) (lf 53332555702301) (lf 100066027552796)) (node (lf 51131384569877) (lf 11658617006051033448476) (lf 134706483585203) (lf 133052584837166)) (node (lf 319523) (lf 13490512009) (lf 3440927) (lf 133054732320846))) (node (node (lf 13624500363) (lf 11745444006) (lf 16443449557) (lf 3277173)) (node (lf 100615985504407) (lf 100617327796375) (lf 1876195) (lf 105563719991326)) (node (lf 10738720918) (lf 1581121) (lf 2040023) (lf 105565599039546)) (node (lf 1482925) (lf 14027432139) (lf 3162419) (lf 136354475212896))) (node (node (lf 1187857) (lf 132503030849705) (lf 66526426882121) (lf 95667175669776)) (node (lf 101715094446217) (lf 106115288719529) (lf 136905372803241) (lf 12215148598)) (node (lf 35736342732817) (lf 1630403) (lf 16712114361) (lf 117660629778496)) (node (lf 8486322024707362447522) (lf 53331750412361) (lf 3522881) (lf 136355548954736)))) (node (node (node (lf 873787397950750854) (lf 102816082665643) (lf 132505178579089) (lf 3342675)) (node (lf 10403111059) (lf 133603213631667) (lf 136903761928345) (lf 113259898847256)) (node (lf 10537361547) (lf 103916399583387) (lf 132506990739664) (lf 102266258800686)) (node (lf 106113677893777) (lf 118211393151111) (lf 3350935) (lf 1597546))) (node (node (lf 92918464454791) (lf 12684992653) (lf 8929188018558074372242) (lf 3457383)) (node (lf 47830836387863) (lf 12416622741) (lf 1585320401323032608) (lf 117658213859356)) (node (lf 103914386137229) (lf 12953559227) (lf 66528306159701) (lf 12214362166)) (node (lf 1368227) (lf 15638143177) (lf 3178789) (lf 15369683030))) (node (node (lf 918820095555379338) (lf 35737416622097) (lf 1540279456911474758) (lf 3375481)) (node (lf 100615985488019) (lf 1515577) (lf 57731273252903) (lf 117658348077086)) (node (lf 18144022470673) (lf 106115557171377) (lf 1990839) (lf 117660227125306)) (node (lf 1368103) (lf 14027432077) (lf 3359031) (lf 16241279077))) (node (node (lf 792721505079361672) (lf 106114751766673) (lf 66526963769369) (lf 9664225296)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 7315742819) (lf 12886237248)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 942187) (lf 126456722931776)) (node (lf 3288670217) (lf 53331750395921) (lf 3227973) (lf 3288670217)))) (node (node (node (lf 319495) (lf 783720904639398026) (lf 132506252353681) (lf 3490135)) (node (lf 14161240211) (lf 1482805) (lf 9150593986187843141784) (lf 126454038577176)) (node (lf 102815008776331) (lf 103366643761306) (lf 1990771) (lf 113261375242286)) (node (lf 123705863905425) (lf 5436416071) (lf 3547567) (lf 16643981379))) (node (node (lf 110512261243017) (lf 1433647) (lf 6241853525) (lf 3244397)) (node (lf 47832446984211) (lf 16443154581) (lf 15101198496) (lf 131951865233436)) (node (lf 846764701413228684) (lf 12685107357) (lf 16443662549) (lf 123157516910646)) (node (lf 434217) (lf 13893214411) (lf 3211559) (lf 133055269191766))) (node (node (lf 3154370577) (lf 35737416572945) (lf 14564384979) (lf 3539321)) (node (lf 118209782210711) (lf 66524816023607) (lf 1612345298024710182) (lf 126454441230366)) (node (lf 35736342749209) (lf 106115490054304) (lf 1117025763931635894) (lf 126456320278586)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 3522871) (lf 15435907174))) (node (node (lf 7674638256168252833928) (lf 132504104607913) (lf 123709622509769) (lf 9664544784)) (node (lf 1269787) (lf 136902151184537) (lf 13429720636300764741676) (lf 14362632278)) (node (lf 88521357631633) (lf 1745101) (lf 1999084) (lf 136352327729216)) (node (lf 12416524455) (lf 101553901283135817486237712) (lf 3162439) (lf 12416524455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fce33e825b0e45 0x1fd612d82630e31 0x1fd433782590ce9 0x1fde1f883de8feb) (w 0x1fe61b3836d09b1 0x1fee0d781b509b5 0x14423fec3b10701 0x199c31a47ff8fea)) (q (w 0x16b633385ac8c6b 0x1f3a400c1470bca 0x1792401c7c709c6 0x167c2f748058cce) (w 0x1962403c3550bdf 0x202e2f488098cb6 0x203e1aa880d8aca 0x190e32c865b0c85))) (q (q (w 0x16d42b3859f0cbd 0x204e24383809023 0x195a2e2c6670b89 0x196c31448158b5a) (w 0x206625c88178cb2 0x59c25c481b8ace 0x207e2718562903b 0x195a410c5ad0c4d)) (q (w 0x19642b348238cce 0x18d432b46598b32 0x1b8c1fe866c904b 0x17ec31285ba904f) (w 0x18da414c3770382 0x208c2eb46378b36 0x1ff61e787fc9047 0x102c1c0482b87ce)))) (q (q (q (w 0x167c2da4405880a 0x17dc32a863e8b6b 0x90a27fc37709fe 0xfac1f3463f83b2) (w 0x20be12c8354905b 0xfa2418c0cd029d 0x138c3ff482b9056 0x59c0b1867c8fff)) (q (w 0x6ec14c80169067 0x173e33085ce8533 0xb0a06fc0df02a1 0x190c286483585be) (w 0x63c0a748378ad2 0x12fc22487fc9073 0x20ee25384a5097a 0x5a41ec2f703a9))) (q (q (w 0x3f241fc7870dfe 0x18bc316484185ae 0x1832422c5ed1087 0x9fc1b1460d8c8e) (w 0x16662cc85d88c8f 0x17663b586f7002d 0x1bde381878b002d 0x1bce3a986f3002d)) (q (w 0x12341c08401097d 0xd82381c4bd0926 0x1d4e1a38585046a 0x129a3c5c2fb1079) (w 0x11f4409483d877e 0x17262cd85c888fb 0x4a2409c4010701 0x128a423c011002a))))) (q (q (q (q (w 0x175a424c37106e6 0x208c16345d78cce 0x213640585669097 0xb1c427c5d70bc9) (w 0xb1c2ce85dc90a3 0x13542bf48538b66 0x128c3fe885589a6 0x196c30d4857897e)) (q (w 0x116c42cc5af0c37 0x2176333861890b7 0x16642d7485f8cae 0x1ce4377801690c3) (w 0xbc406780f28ddf 0x167e2cf85cc8e73 0xd822e6c61b0c15 0x218e1a3860b84ca))) (q (q (w 0x1dbc39e82df0f81 0x1cf4235874c90cb 0x217431348678e7e 0x16762ce85b290d3) (w 0x1f3a2d9c8050c31 0x186639f877105be 0x1742402c11f0299 0x16462dc828f0b22)) (q (w 0x1bfe3db86ff03a9 0xc6a435c5f306ed 0x1602436c1b90376 0x1e2c437c4d309aa) (w 0x165c2de478b90da 0x86c12745978382 0x21b61e184a68b7b 0x52a438c09b0949)))) (q (q (q (w 0x21d608d88738192 0xccc1ae82290635 0x21e6422835290ef 0xd7243dc12302a1) (w 0x7a4126487d84e6 0x189c333860883d3 0x199e31b861c8c13 0xd1c43fc27906c1)) (q (w 0xe6e1b7839a9103 0xaec0488133015d 0x1ce425e814b08a2 0xbc40d0835f019e) (w 0x1ce61e184a28577 0x1bae375871d002d 0x92a441c2b1015d 0xecc27a48858436))) (q (q (w 0x9321d9c51b0a32 0xa4418d488784d6 0xedc28e48898662 0x166c32243b78762) (w 0x1c8423587309117 0xc240e58304911b 0x7240e78306860b 0x223e12b83548613)) (q (w 0xc0a448c17d0295 0x542449c1c9039e 0xe5c019489581a2 0x22662158380912f) (w 0x1efa44dc1090295 0xc7244ec7b90aa6 0x53244fc2ad056a 0x80c37f48a18246)))))) (q (q (q (q (q (w 0x229633085889147 0x229e0e080030b6e 0x159210ac213042a 0x11dc2b348a989c2) (w 0x22b622880ae9157 0x22be2a5854f0f7d 0x22bc3f885550f81 0x1cf42ab87be9163)) (q (w 0x15742aa874a9167 0x162400148b39166 0xeac1cd45898b16 0x43c0c0814c8757) (w 0xccc114835c8b17 0x15a245ac223043e 0xf9245bc2c71046 0xd421d5c3e90756))) (q (q (w 0xb7c35348b9864a 0x6dc0f748bb85ba 0x1c5416f871883df 0x22fe09184a4917b) (w 0xe02460c3bf07d1 0xb8c2b348c38812 0x22ae17188aa918b 0xd52463c0b102a1)) (q (w 0x138c2b448c985be 0x166e2cd85ea9197 0x225a466c5350afd 0x191244bc1fd040a) (w 0x19161aa859b8b36 0x233e29a83250b05 0x1b3a468c09b02a1 0x156c26348d385be)))) (q (q (q (w 0x113c2a444c78aae 0x235e42782c491ab 0x13f446648d986a2 0x237609284a491b7) (w 0x237e2c282bd0afd 0x238611782350495 0x238e11582310495 0x92a470c8e10b0a)) (q (w 0x61c34c48e583fa 0x239e160886505c6 0x15fa474c42d0945 0xe041ea84a30a56) (w 0x112c21b48e991d2 0x23b6177835c91d7 0xf9a477c27d00ed 0x145428348f18812))) (q (q (w 0x23d6136824c91e7 0xc8a47bc4fd0b09 0xdcc25548f98246 0x198430944ab86e2) (w 0x181a47dc5f30c27 0x103425d46078cc2 0x22e645c831c91fb 0x92a47fc3370b05)) (q (w 0xb8c3bf428b8516 0x138c42585649203 0x4740a8484b85c6 0x146c10384f49207) (w 0x11fc1c044f58a2e 0x12441c0490588f2 0x241e23885668923 0xa1e14481c9050d))))) (q (q (q (q (w 0x1592144c28d0645 0xeb41f349098a6a 0x204e20388129217 0x1a2634a8689002d) (w 0x1a561b182b506c1 0xddc00188a50be5 0x70e0e180168be7 0xd841af8203060d)) (q (w 0x243620c8380914b 0x12f2487c1210299 0x24461bc837f093a 0x244e0a680971071) (w 0xd7a48ac2970645 0x12f248bc3630462 0x15fa48cc4bf0762 0x6340a6491b889e))) (q (q (w 0x131626784c4923b 0x12e243cc8790969 0x18bc324491f87fa 0x24860c488748c93) (w 0xd52491c46d0969 0x17c3384925909e 0x702494c715124f 0xa9429285918b22)) (q (w 0x51c42c84589257 0x27418a812890b3 0x24b605b81468253 0xf12497c2390afd) (w 0x24c625284a3009a 0x24ce159852f0a91 0xc7249ac84d06a1 0x21a425c49378246)))) (q (q (q (w 0xd7a49cc45b10d3 0x12341c0493b8326 0x138428e493d8926 0xba41aa856904a2) (w 0x12462458490927f 0xc6a486c4131219 0x12e24a0c2b3057a 0x20642b448219042)) (q (w 0x93a40cc4e308ee 0x6140a748e591ca 0x18b6324862c9287 0x139627283f90a15) (w 0x532324c10d0299 0x251e0bf8945821e 0xf7a0a4c1850291 0xb12304c4b90c12))) (q (q (w 0x20840a3486190c2 0x25261f8850a9043 0x216e062885b028d 0xd8a4a5c3ef0971) (w 0x56c356494d84fa 0x25461a4835e929f 0xdda49dc3351275 0x253c0a345fd8bfa)) (q (w 0x1c624a7c0ff0232 0x18bc30f495385d2 0x255603086c88c3f 0x255e0cf81890cde) (w 0x1b244acc1530299 0x177e2f885de92b7 0xd8a49fc93f0e31 0x257613f851d0416))))))) (q (q (q (q (q (q (w 0xd724afc1a106bd 0xfc4287496184fe 0x25960c486c892c7 0x51a4b3c3d10945) (w 0xf5425d4969818a 0x1844b2868a92d7 0x17ec312865092cb 0x13624b6c3770a76)) (q (w 0x17dc1bb496f89c6 0xb8c0d0868a8bef 0x15fa4b8c715117a 0x2dc34549738a7a) (w 0x17ec1bb497588b6 0x89e11384fe8bf7 0x13fe21488fb06ed 0x53a47dc0c50589))) (q (q (w 0x202c1a84977819e 0x14fc2bf49798ad2 0x12ec4ab849c92f7 0x1fda4abc71f097e) (w 0xb741aa47f78712 0x24e049888292fb 0x1522262c1bd0989 0x6ec14e454989aa)) (q (w 0x8760dc821c853b 0x87a110c1b90441 0xdcc21b421f8372 0x7c60db81f0886f) (w 0x88a14dc1bb0535 0x134c28342238372 0xf161b883c48a0f 0x23aa3fec3710ff9)))) (q (q (q (w 0x135446a488386e6 0x6f60de84c691ab 0x14ea263c4d51265 0xda41de453b899a) (w 0xef626584ea86d3 0x76a147c1b3051d 0xdac21441db835e 0x7760d781dc8853)) (q (w 0xe321c7c367071d 0x6d4261438d86ce 0x130e26988f2836b 0x1f02275c3370f15) (w 0x6e445a478b91ce 0x239e266892a916b 0xa10ac1b10429 0x165400145938b26))) (q (q (w 0x16362c680028b2b 0x702001c58f0005 0x16e40e0458f8b6e 0x7062dd81c08b6f) (w 0xdda2dcc5f506ed 0x19942d543778bf2 0x168e32d85a28b57 0x169a2d2c62f0b49)) (q (w 0x19842ff45a78be2 0x17c6331864c8b77 0x16e22c6c6630b19 0x195400145b98cc6) (w 0x17d632a85f68007 0xdda2dbc6410b6d 0x189430143778c82 0x164e31285928bef))))) (q (q (q (q (w 0x16822fcc6250bf5 0x178c2e145a18bc6 0x17562f185d48b87 0x5a2cac5e30b29) (w 0x71c00b41b7836e 0x6e60dc8016838f 0x5a0ddc1bb002d 0x1b1c00b41c5838a)) (q (w 0x17ee38280168bc7 0x5a2ffc70f002d 0x1c4c00b46038d56 0x5e38480168c4b) (w 0x752004c00903a9 0x4c0ea400f801e 0x75637c81d48027 0x6d6264836d0369))) (q (q (w 0x6f2264c3750989 0x112c26341bd86ea 0x7563c781d4898f 0x178a261c3d50985) (w 0x1e4c2fd45e38da6 0x17fe3ce85fe8bf7 0x1892301c6b50c05 0x1e5c00b46258f42)) (q (w 0x18be0d988e6802f 0x138c28584fd0afd 0x3c00481ba8c83 0x139c27488288c9b) (w 0x13a6025821e89cf 0xc8c18e822b043d 0x1956006809f0457 0x174a32dc5ef06a5)))) (q (q (q (w 0x217c22c45d38b26 0x15ec38b46618ace 0xb7447f87188cc7 0x116431085df058a) (w 0xa3414b87150172 0x1aae1df83e48ccb 0x11c42d788090ad1 0x684364868b125a)) (q (w 0x1912363c153031e 0x1b1c38c87ff0fea 0x1916271815312e2 0xa3432585df0589) (w 0x14cc32080b905c6 0x12f4246844f0d16 0x1034207872d0c8a 0x1c74262872907d6))) (q (q (w 0x155439085570e2a 0x1906216854b0e62 0x138c0c7893f0e59 0x195c49685690d92) (w 0x16642eb859d0bd2 0x2e414682c50bba 0x1234227868b0a66 0x12ec0a9897108ca)) (q (w 0x13143948641097e 0x152c39885550e42 0x10b425280ff1262 0x1c5438e87270702) (w 0x140427a46418aae 0x1c741e788e889eb 0x1aac4ab46458e4e 0x152c320837f0c8a)))))) (q (q (q (q (q (w 0x141a320c5530aaa 0x19162bf85830472 0xd82363c10b0299 0x33c41c46f9868a) (w 0x10540cc84be8e0b 0x1c3e12883528e13 0x1c4e1aa880b0ad1 0x3c00980090dd5)) (q (w 0xbec17b82790f1f 0x1e4e393835f06c2 0x12923ffc3370b09 0x2dc42c480b8846) (w 0x198605c86609053 0x160a42fc39b07cd 0x2e422c48e78896 0x23ae058814e91d3))) (q (q (w 0x18f2330c2e30cc1 0x233c2b3463d8bf2 0x24ae32b88f386a2 0x24ce310885d0bde) (w 0x1caa49fc18f12a9 0x19044abc72f0aee 0x16bc291865892e3 0x116232cc92d1052)) (q (w 0x12841f2497f9266 0x260e2a186449303 0x15fa4c2c0ff0949 0x166c28849878a86) (w 0xaf42a4459b86aa 0x1e3a4c4c57f0b0a 0xd8c17d878f8e4e 0x17bc307498b8686)))) (q (q (q (w 0x246c4c4498d86a2 0xd2414183609237 0x5b438c866f0d5a 0x263e0a9817902ee) (w 0x264617d82f70f1d 0x116a4c9c25106a9 0x14ea00ec38b003a 0xa9e2b18569054e)) (q (w 0xe2e2fe80670b29 0xf261e583c907bd 0x115c22d80870851 0xa0c4c58792810f) (w 0x5cc0b887190cde 0x1e4e4c7868b02a6 0x1e3a4c5c3d10789 0xd7c1b1834304fa))) (q (q (w 0x1c64337878f8ea6 0x263e0a9817302e2 0x12c62fa86230961 0x1161ef804506d1) (w 0x263c38c89910d15 0x89a1b4c17302da 0x138c2858511079a 0xd4442284b4844f)) (q (w 0x17d602085888a17 0x23fa311c2b30a91 0xcf410f498f8a6a 0x16d40a349958646) (w 0x266618a8582932f 0x15fc2c2852f1329 0x26561e284a107a2 0xc724cdc337063d))))) (q (q (q (q (w 0xf124cec5830a5e 0x154c4ab499f809e 0x1c5c2bd872a9343 0x155c42d87149347) (w 0x48c35686c902b6 0xe2425280ff0232 0x255c4d089a30e52 0xc724d1c721111a)) (q (w 0x1e4c1a849a58232 0xcdc3568719117a 0xc7c192833d067e 0x1cb44ca804f122a) (w 0xf6c25383bb0fee 0x187430686210bde 0x12b41f7838a8f27 0x2f425a84b90792))) (q (q (w 0x1b2400c894f02b6 0x46409186eb0d5a 0x15ec38b8793024e 0x1ba438d87250e56) (w 0x183431085b5086a 0x115c30d86290c3a 0x1cc439483890846 0x268444689a312ae)) (q (w 0xabc14e438b8e42 0xfbe191831f0793 0xe2c306c55512ad 0x1ba608a831e8717) (w 0x1c96253809f086d 0x25d23c9c90d097d 0x115a48ac4650926 0x108c22b494f8712)))) (q (q (q (w 0x1956050865492eb 0x11e425e4995886e 0x10644b849a38f26 0x24644b849a78976) (w 0x1c8a4d4c38b0e46 0x25924d5c38b12e2 0x192c2f7835505d2 0x1cc438c87f50a1e)) (q (w 0x19bc0a9838b0e46 0xf14253493f927e 0x10dc006809f12cb 0xf6c38e89ad9262) (w 0x26be4d5837b06f2 0x26a44c484fd127d 0x269c39683eb06f6 0x11fc25d841b0cde))) (q (q (w 0xe2c39189ab135e 0x3f404780ae927f 0x233c1a8408f81f6 0x108c297866481fb) (w 0x129c4cf83228ccb 0x233a4cfc123119f 0x267c364882901fe 0x1c5c49884230cca)) (q (w 0x1c84345872b0af6 0x269c232847f0926 0x19041bc83db0e3a 0x54c1c58723127e) (w 0x11c433248cf9352 0x24c40c4899f0d16 0x255438e864106f2 0x19bc395857b0e2e)))))))) (q (q (q (q (q (q (q (w 0x1cc41ed84bb0836 0xe2c391893f0c82 0x155439046659352 0x143a332c93f0cca) (w 0x2024445856711b6 0xba41aa85e90bd6 0x19bc38c87f507ea 0xfd60a9818d031e)) (q (w 0x19bc2b481a312a5 0x245442e80610cae 0xfd436484e30712 0x26a4467872d08ca) (w 0x1a2c23f87210e62 0x24fc32086650926 0x1ca21c5c38b0e46 0xe2e49f838b0aa6))) (q (q (w 0x229a1fac5970ca5 0x181c435447f80ce 0x18f41de4045808a 0x124e0bf814c877b) (w 0x181e356810f12b5 0x1c6231ec5010afd 0xda61b481730ea6 0x11ee242847b0701)) (q (w 0x123e24b848f0701 0x108c24bc98512d1 0x199639284a28c83 0x160a392c1130949) (w 0x1e2394c5450672 0x27414e472d80b6 0x25c23fac31b063e 0x211425c48cf86f6)))) (q (q (q (w 0x245605a8146908b 0x160249fc123063d 0x152c4ab49538a06 0xccc1ae438b8716) (w 0x5b430386c892ab 0xefc332460782c2 0x23a623688e892b7 0x256a4c1c9830701)) (q (w 0x261c1c0495b86fe 0xbc01580f8930b 0x18b4287402b8736 0x115c011838e8737) (w 0x131c2c3402388b2 0x205e40b84b4933f 0x165a3c7c19d0f1d 0xd544d3c25d04c2))) (q (q (w 0x26ae19b831a9353 0xd7a3c7c9910f1d 0xbcc1af4991832e 0x26be1e8851685e7) (w 0xf94461c4031185 0x20ae1d6882a9363 0x26ce1bc837f0931 0x12924dac2af0535)) (q (w 0x10b42c18533062a 0x100c35549b78a7e 0x19424dcc9b70702 0x18b425c49bb8bf2) (w 0x26fe23584b8937b 0x116c25c83831059 0x197442e8843105b 0x10bc252465d8cae))))) (q (q (q (q (w 0x1c9621a87249383 0x26221ccc39907cd 0xe024e1c37f0a02 0xdfc28349c587aa) (w 0x27261ea86aa938f 0x14cc04e83151369 0xe541f349b5894a 0x129c1e186eb1397)) (q (w 0x10b421a89810702 0x1c9c38e8557136a 0x160c1c5871f1392 0x26e433146eb8afe) (w 0x272428386eb0812 0x1c9c2bf85830472 0x1c74262838b0e3e 0x198e4d089570e56))) (q (q (w 0x26aa32ec0c50cb9 0x159c16b88bd116a 0x1c5c09186c90cba 0x1c5439c84a50af6) (w 0x1c8c2ab852b0a5a 0x1c84395838b0e3e 0x14f439885350c1a 0x144232ec9570cc6)) (q (w 0x18b61fe891f0c5a 0x183432e854b1119 0x1b22306c72312ae 0x5ec0b287190b16) (w 0x1d4c3c7465d8cde 0x251c36481670e32 0x54c1b4466382a6 0x181c331868a86d3)))) (q (q (q (w 0x1c8c30683690d5a 0x1c8c1b486ad0cba 0x242c4b843698c1a 0x183606b814a8c0f) (w 0x233c40986070975 0x1c7c1b4871d0e4e 0x14d42c143698716 0x181e058887a8717)) (q (w 0x10da32ec5410b05 0xf3c33246638142 0x1a2e20084908cdf 0x14042bf85730a2d) (w 0xff41cd891e8ae7 0x3c607881428737 0xe040568487086d 0x121e1e98058815b))) (q (q (w 0x1ab6016809b036d 0x6d2364c0dd02a1 0xc7a0dac52109ee 0xba43a645218436) (w 0x1c5625083e88dd7 0x142a38bc06d0e75 0x19c2285c47705d2 0x3c377471980c2)) (q (w 0xc7a38ec7430026 0x2438e471f8232 0x1c8e49e81a48e3b 0x93a393c0c902a1) (w 0x160a0f8c8e503e2 0x27c25142af855e 0x60c0a6409f894e 0x11242524183821a)))))) (q (q (q (q (q (w 0x1314299855e8e57 0xfd61fa853a898b 0x126e24d837b093d 0x1292153c9bb054d) (w 0x127e08c833f133a 0x12fa38ec7430e39 0xbec1b14731881e 0xd0417b835e8f1f)) (q (w 0x1be613b86f8911b 0x1c4a45ac34106bd 0x1372389c25909c6 0x20962718569104a) (w 0x8c445ec2350b09 0x242e0c58362919f 0x255e18f809d0635 0x4ec09e823700b1))) (q (q (w 0x14ac22585488277 0xa94328853a846f 0x26060b886a892e3 0xa724d0c39707c5) (w 0x9a41d949b58566 0x36448149b98392 0x214642883549207 0xfba04cc0990375)) (q (w 0x6dc12749bb8436 0xdc41f449cd8372 0xb7442849cf86de 0xb24108828890a3) (w 0x9644be42898486 0x255613c895492fb 0x27462f285d70585 0x129a468c11d11a1)))) (q (q (q (w 0x3407049d3821e 0x8d428349d5800a 0x27660ec87c693af 0x1292478c39511e1) (w 0x12924edc381085a 0x14142c248e791ce 0x277e276851693bb 0x2786031806d0cd9)) (q (w 0x278436a805f0cf1 0x27664ec873e93c3 0x19d24f1c0c508b1 0x27963b886cf02ca) (w 0x1b54367898d0fed 0x1fde36b86e30dbe 0x26363b6806d0d9d 0x136622b852709b1))) (q (q (w 0x149e34082710ef9 0x1f6400780090bfd 0x27a627e87fe93cf 0x27ae13582650011) (w 0x27b6135826513cd 0x27be13582650c99 0x1d7400780090de5 0x21ce08e887293e3)) (q (w 0x240dc81b70491 0x92a124c1d5001e 0x4c4f849f3862e 0x27d608f831e93e3) (w 0x1762124c0130491 0x86c00489f78026 0x27da4fcc775042e 0x27de3ba8009001e))))) (q (q (q (q (w 0x27ee064811b02a1 0x159a4fec2690499 0x47c2ec4817902e 0x238c18f49ff8236) (w 0x3b6076815091c7 0x28063bb83890edd 0x1fd2501c2b50635 0x140c4dc4a05867a)) (q (w 0x238e10b88e29373 0x80c503c1ff0499 0xab61568a029413 0x2062501c189029d) (w 0x99c3264a0b87fa 0x6e2133c7d30cfe 0x48c25586c91206 0xa7419146c98436))) (q (q (w 0x283629e85809207 0xe407d88ad01e5 0xcc41af40fb819a 0x283e15c8582915b) (w 0x932508c3390635 0x154c2624a1383c2 0x285617e8362898b 0x285e1988a0f06bd)) (q (w 0xe6e23b81770735 0x9b450cc1e1048d 0x105420d83809437 0x287e016824c943b) (w 0x1432510c3f1096d 0x288e12c850d89c6 0x173622b85cd07bd 0xd7238fc33f0e3d)))) (q (q (q (w 0xce42c04a25866e 0x15dc3724a278a8a 0x1b82514c6e10a96 0x243425d4a2b8aee) (w 0x28ae51586e4945b 0x1b92517c27f1449 0x144c2bf4a318af2 0x28d620e83809467)) (q (w 0x1292403c251100d 0x11c43304a378232 0x28e6132824a8cc3 0x28ee3b384710d1d) (w 0x28f6346855d0d31 0x28fe3a684710d19 0x290623584710d35 0x2904353846d0f9d))) (q (q (w 0x1ecc23b86989483 0x1e8a521ca410f82 0x1a82522c69708da 0x1f32523c7c908da) (w 0x162524c6a508da 0x50c2c2804707b2 0x107c4f04a4b827a 0x8041264a4d881a)) (q (w 0x55448a4201840e 0xc7c10d8098922b 0xe141de4099863a 0x1b621dec4cb06ce) (w 0x20ce419866d02f6 0x12e2527c04900b5 0x151c1c04a5187e2 0x2956087813e94a7))))))) (q (q (q (q (q (q (w 0x130a0dec4cf0379 0xdcc35644c3846a 0x121e0248486899f 0x2232356c83313c9) (w 0x4c32648338326 0x223629289708c9b 0x250a4b8c40913bd 0x7444dc49df819a)) (q (w 0x279642489309373 0xef207dc1cb01f5 0x132c27343bd8712 0x99e3cb826689cf) (w 0x19324d6c8491359 0x344dd464d83aa 0x3ee00380fa9377 0x141a285c1790a15))) (q (q (w 0x14b43114a57845e 0x1d763ae89f08c47 0xd0405481090279 0x27c6184835c8153) (w 0x92452cc2eb06b9 0x1344269851894b7 0x297e084860c94bb 0x1aca530c04f0755)) (q (w 0x33c0a54a6382da 0x25460c0895094cb 0x22d21abc3570b01 0x36c4e648b58302) (w 0x138c3f840d781ae 0x4c4e64a678fc6 0x7544f58a69801e 0x18924f5c26504d6)))) (q (q (q (w 0x1f74004800f0026 0x26be1e789ae94d7 0x29b6208840d034d 0xc721ecc3d900b5) (w 0x73c4448a6f89d2 0x9fc4764a718662 0x29ce281858491db 0xc6a02bc0570479)) (q (w 0x193211ec2470596 0x9141ae42cb8522 0x1782122c3311112 0x28418e45e18b6e) (w 0xbf4135835c9113 0x29de51f873c94eb 0x29e608181010b29 0xb5253dc119094d))) (q (q (w 0x271c2a44a7d83ca 0x22f44e3c5830b0a 0x2a060ef824c94ff 0x1b52541c40d0a39) (w 0x68425e4a858712 0x11c405c88b6950f 0xce418e48b785c6 0x3c00986889513)) (q (w 0x1a7634e80090d3a 0x5a497c92f0b05 0x1f4c009800f0012 0x4c00481b89517) (w 0x1ea40ec873a951b 0x1d542bd87aa951f 0x1d742bd8a8a9523 0x279c2bb8a8a9527))))) (q (q (q (q (w 0x135429e85450026 0xd7413c89610b06 0x2a562bc875c92c3 0x2a5e1a18337068e) (w 0x2a662bd85790fd1 0x2a643b085770ec9 0x152c3b2c3370ec3 0x15ec3ae496192c2)) (q (w 0x279c0dc8a970636 0x4c0048a8b03aa 0x134c281800f0c9a 0x152c4b082fd05f2) (w 0x2a5c1ab8518952f 0xd5e4b085710ade 0x1eba02bc22300ad 0x1a62111c68100c6))) (q (q (w 0x1bda2b8c0c5016a 0x258600780130012 0x2a5e0b8816d0cd1 0x50c09e804700b1) (w 0x1a3405b873c808f 0x1f144b040598ae2 0x1f161a1835e8ae3 0x1f924b0c01313cd)) (q (w 0x1b924f3c74d03b2 0x1b9a54cc68100be 0x147254dc68300be 0x3141634a9d8822) (w 0x2a860c58360953f 0xd4a551c2110485 0x3340a84aa584b2 0xb740af8350954f)))) (q (q (q (w 0x17562ea86529553 0x25f2555c27106c1 0xd8246bc2dd11ae 0x92c1b4497d84ee) (w 0x2abe0c7814c955b 0x2ac633d805f0dad 0x42c41f4ab38e42 0x11d44a54ab5829a)) (q (w 0x2ade088883e9297 0x51a55cc1110639 0x10d446e4abb8162 0x2afe1e183e4957b) (w 0x2b0613782690dfd 0x12f2415c82b0701 0x1adc561c709127a 0x58c0ac87b30cf6))) (q (q (w 0x1e1c3db815302ce 0x226a562c15f0d32 0xd1437f489b8192 0x2b2617d86fe958f) (w 0x20cc1b08363068a 0x78c1264acb8326 0x2b3620086aa83c7 0x20cc13582650dfd)) (q (w 0xd045634acb9596 0x22d617c88b4958f 0x1622567c54b10c9 0x197437f4ad18182) (w 0x23de47b850e95a7 0x1eea56ac5eb1116 0x24f256bc7570af6 0x13bc2ba4ad987aa)))))) (q (q (q (q (q (w 0x54c4a24adb8602 0x12fc2468a1c95bb 0x14f42c14adf897a 0x257e17b895e95c3) (w 0x1efa3c7c1870f1d 0x20244544ae38a96 0x2b961418a9c9153 0xd7a568c0bb15a1)) (q (w 0x150c4614ae785f2 0x193e327853a95d3 0x164a575caa10cf5 0x160a576c06900ca) (w 0x16436b4aef8a7e 0x1cc60d1873095e3 0x19ea579c4650975 0x2b6448d4af580c6))) (q (q (w 0x1e8a56cc4bf097a 0x54c4bb4af595ea 0x105e20b8a3492ef 0x22ca51aca1f107d) (w 0x14ea57bc7570af2 0x11062b285690882 0x2ad220ec41d0a39 0x220c2bf4a5f94be)) (q (w 0x2bee225893095f3 0x1aba56fc19f15bd 0x174c1474afd85be 0x232612b88c88ba7) (w 0x1ba257fc05f06d1 0x16a408346e98436 0x49c19140038006 0x16a61f58078820f)))) (q (q (q (w 0x2c061b3836b08b9 0x174e0d980890ba5 0x2c0e16d825f06a9 0xeec42e89750951) (w 0x2c1625c86090c4e 0x2c1e062886112d1 0xda2197c5e1065d 0x21744f145e180da)) (q (w 0x2c2e03687b09613 0x2362586c05f0d05 0x1472587c2dd0172 0x10442778b118502) (w 0x1c5e38b86ca9627 0x1a3645d86eb0d19 0x1bae45d89010d21 0x115402c80b90d0d))) (q (q (w 0x7540078a8c9177 0x2a3602f86809203 0x2c5601e830101f1 0xb9c172832d0381) (w 0x2c5e12c882f06a6 0x255a58cc2a50ba5 0x255e14e800d043e 0x2c6e3d585770f5d)) (q (w 0x2c6a537ca6f0635 0x1f644b04b1d80da 0x29ca58fc57712c3 0xb7c3384b21867a) (w 0x13c4c54b238d06 0x1f9c2bb87ec9317 0x2c9e0368a2a964b 0x1e2594c25912c5))))) (q (q (q (q (w 0x15dc3e94b2b806a 0x17fc2bb80168fa7 0x24422980ae965b 0x2cbe22980928123) (w 0x2cc625784ad0bf9 0x133626684cb0ac5 0xd54599c84f153d 0x45455b4b3582ce)) (q (w 0x3c1658a88956f 0x2cde05e8aec801f 0x2ae23d4c5530f51 0x32c2f14ab9852a) (w 0x1b0e57e86c29673 0x2bf639d82df0f61 0x17ca59dc10b0291 0x56c3594425884a))) (q (q (w 0x1de42bb877c967b 0x2d061148900967f 0x21bc4e3827f0c99 0x15dc3dd4b43866e) (w 0x29ca5a3c7bf168b 0x15dc3e64b49868e 0x17c33f4b4b8f92 0xd1c1a18a92969b)) (q (w 0x1d9c2bd87ea969f 0x1b842bd86cc96a3 0x56c0b2866a96a7 0x2d5e3268a6e96ab) (w 0x1cce399857b0e8d 0x1f245acc57b0eb1 0x72c0e7828496b7 0x2d544c0866c96bb)))) (q (q (q (w 0x2d560ab86b89303 0xd725afc33312f9 0x5843484b6184f2 0x5e43434b6382ce) (w 0x43444f4b6582ce 0xd7414181a696cf 0x138c3d44b6986be 0x2dae51886cc8f53)) (q (w 0x26aa5b6c2771541 0x5dc33d4b6f9202 0x5dc3354b718d32 0x2db254bca970d0a) (w 0x42144b6d868e 0x191e17786468003 0x1db25b9c10d063d 0xd044b04b7580da))) (q (q (w 0x2de60cb891696ef 0x1d8a4c8c3491321 0xd723b1c7e70af6 0x155c3b048bd917a) (w 0x4641758b6896f7 0xb2c18d831d1202 0x2d2619b886f1692 0x21bc1658a71138d)) (q (w 0x295c18d4b69866e 0x22f42c282cd0a0a 0x8fc5a4855116d2 0x155c19b80e30966) (w 0x15ec3ef48bd96f6 0x239c3314b498ebe 0x198e08c8a37063a 0x28941af827d034e))))))))) (q (q (q (q (q (q (q (q (w 0xbbc5bd83370aae 0x38c2598455117a 0x239e0cb86f8917b 0x2d82538c29114e1) (w 0x14d44a94b61868e 0x28be1778a2e92a7 0x2bda54aca9512c1 0x4f257bc2c10aba)) (q (w 0x15745a3413d832e 0x22f45b4c557032f 0x1b342ab8a30917b 0xa1611a82848d9b) (w 0x18b2518c03d11dd 0x113407c4b7d84b6 0x26ac538890096ff 0xcdc43789550596))) (q (q (w 0x2e0414285849703 0x2dec19b8a25047e 0x155c2a88a7e9703 0x28945c081cb04fe) (w 0x1a725c0cb7b066e 0x67413b827d14e2 0x8fc512835f1702 0x1a765bd8337117a)) (q (w 0x1a842ab85770d49 0xbc645e869d05e2 0xeaa34eca470f75 0xd1443f404d809a) (w 0xf6611d83d88757 0x22ea048c2bf0121 0xad4507487f8582 0x226e0be889a9177)))) (q (q (q (w 0x1b1a45ec337169d 0x29741d9417f82fe 0x283e0c88ac28767 0xa9a331c33f0cc5) (w 0x63c48942a7899a 0x2a60c080a89227 0x912523c53f0c89 0xdfc4b2424585d6)) (q (w 0x5424b2c4a5086e 0xbc419b831d05a6 0x87c5a1831a94bb 0xcdc5388585046a) (w 0xbc40918a5c9587 0x2976117890085e3 0x29fa5a7c64d16dd 0x138c3164b5d96ba))) (q (q (w 0x1d825c0c25b16df 0x270c52942f185e2 0x87a529c1d30b06 0xbac3e24b838452) (w 0xbc62ab82f08f8b 0x28925c2c5790eb1 0x28bc2b84b8785de 0x28be19b8a7314e2)) (q (w 0x20dc16b8b5d1449 0x1f3c19b858509fa 0x1fcc3d981871482 0x63c3e588030316) (w 0x63c3e68b850ab6 0x1fcc5178b848fe7 0xbc40c7823f0f9a 0x2a1436f47f38aae))))) (q (q (q (q (w 0x28be1788b4a906f 0x29741178b43170d 0x1614437899b063a 0xb344d54a41866e) (w 0x28944f28a6d14ae 0x220c561896b0976 0x4942c1812711aa 0xcdc2c281a10336)) (q (w 0x28bc11f8a711482 0x1a3a3f9c7610fe6 0x1ec2347c6a10af6 0x155c3f94a2f8712) (w 0x275c3ff47f38aa2 0xbac45649d792b6 0x244421084be85d7 0x28ee51d8756915b))) (q (q (w 0x290625f87fd0cc9 0x1e4a536c34106b5 0x1f32538c4bd091a 0x246a542c2f1170a) (w 0x2a1425f84bd0986 0x1fcc1af833706c6 0x12f446a8582950b 0x1f1453f83609587)) (q (w 0xd1c54a4b438fe6 0x2a141778b43066e 0x15c2542c7f30f8a 0x191c44082f11586) (w 0x1fcc54287650f8a 0x2c043c242f18aa2 0x1eec23886a08ae3 0xbc62ab82f08c8f)))) (q (q (q (w 0x190e2868643103d 0x1d623b2c0d305a9 0x1a7a3abc75708d6 0x1b623e2c7b908e2) (w 0x1fce4c0867d16aa 0x182a178c2f106d1 0x18433f460b868a 0x260621884a29103)) (q (w 0x2a1635281550d81 0x8f2178c55d05e1 0x2964177858514ba 0x259c2c2423d944a) (w 0x25c44189d7135a 0x2a24122854705aa 0x9ac53f85830596 0xcdc437835904ca))) (q (q (w 0xcdc437823d05e2 0xbac53f423d85e2 0xcdc2ae823d06c2 0x9cc4dc8a5a847b) (w 0x155c11e424591da 0xcdc43782f1048a 0x15ec3e4423d8ec2 0x15e42ab8960848b)) (q (w 0x11ac3e542eb8eba 0x24e2178c7ef0f7a 0x1d541acc38907e2 0xd643e447558eb2) (w 0xd663aa857b0f56 0x191a3aac7570ecd 0x1d5e51d8b510af6 0xd8a11ec5570479)))))) (q (q (q (q (q (w 0xd1c4be475984d6 0x8f62ad823c868f 0xd6a3aec165123d 0x2d94367476784fa) (w 0x46c30648ed96c6 0x25f60bc86889273 0x54c0a6811f13fe 0x54c476893911da)) (q (w 0x275e02783e49273 0x3a4ffc18510e9 0x27e251dc31f067a 0x176252cc3231512) (w 0x296e19f86e91572 0x2cfa083c21b020d 0x4941154a7f8aae 0x2b0e0068ab9852a))) (q (q (w 0x3a580c2950455 0x271a007ca3b0432 0xa4414b81bb0432 0xcfc18f831d052a) (w 0x29fe11e8a7e9477 0x1a825a1c4fd0b0d 0xba45aac6a50aee 0x15dc3ef4b5d8e26)) (q (w 0x155c5ae8b858fc6 0x23725aeca7f06d2 0x20f41c04b878136 0x11dc51e4b898722) (w 0x28f61608b5d08d6 0x5e447686490d09 0x8f451e815302e6 0xe24304464994fe)))) (q (q (q (w 0xf0c5a38b1b07e2 0x288a304c4a70776 0x182246dc81f11b6 0x129a304c5570aba) (w 0x18245c24a3d809e 0xa540dc46098aae 0x17ea5aec31f063a 0x222c25288db0caa)) (q (w 0xd4c2f485eb1012 0x18242558b5d064a 0x17ee1b48a7f04b2 0x155c5964609824e) (w 0x17ec304812511b7 0x18263e987d88bf7 0x17ee2fd846b16d1 0x299435486d31475))) (q (q (w 0x59c0b981530c92 0x1aa2324ca7f0bf6 0x2ce23e9c11f022a 0x4343014a3b819e) (w 0x4442f1411b8236 0x19243e9811b0d52 0x29fc2fd817302ce 0x46e2ab8b248223)) (q (w 0x15ec3bc41118222 0x26f428845fb8e9e 0xfc44368a908c07 0x1f4e2358af68c93) (w 0x70c0e281c705d5 0x4460888b7a838f 0x1a242f18a3b0295 0x18343928b6a85d7))))) (q (q (q (q (w 0x15e42ab877c8c1b 0x5b434846898e9e 0x42c0a786b3019e 0x2cf4367472582a6) (w 0x71e42481c6937b 0x1bc1368b1f04cd 0xcf416781ad048e 0x264191833f0672)) (q (w 0x34008821b0aae 0xf0c1ac8b488023 0x290c0088ad7094e 0x37c0a680b1019e) (w 0x444259823d02a2 0x266472800e8023 0x86c19182970c12 0x129c1e18358819f))) (q (q (w 0x6d428640df8966 0x18cc0ed825d09b6 0xb9c172858f0b7e 0x15a42c4858d0b2a) (w 0x1fe43fd84cd103e 0x18a431a888b1012 0x6d627186270c56 0x6d20edc6490971)) (q (w 0x10406f80c3017a 0x8fc1608af703b6 0x30e2ab87e28083 0x1b34020875f0af2) (w 0x4406787d30d12 0x2dea008c111047a 0xc8a008c011024e 0x10625581bb0372)))) (q (q (q (w 0xb5c4bc40cf838e 0x11ac14a8b8705aa 0x182448081df167e 0xc9419e8557168e) (w 0xa545ae83231512 0x138c5bd80df802a 0x1f7c2bb80c2836b 0x8f4067855d036a)) (q (w 0x2dea061c0110222 0x4406188db024a 0x5cc0b386a88023 0x59c17540c3937a) (w 0x30c19f8a5b0dd2 0x54c49c897701c6 0x71e19f8b5c836b 0x42c0b981790d09))) (q (q (w 0x178a0edc9770e4a 0x25f2133c5d902ce 0x76c08e85d912ee 0x1b320edc153029a) (w 0x340da868902ce 0x18340b38688836b 0x6d40678015038e 0x99a00ac0c302a6)) (q (w 0x54067c1170226 0x8f400881db0186 0x1faa008c11b0222 0x442ab87f10aee) (w 0x5601e80788023 0xe02065c0cb05a9 0x9bc540411189ea 0x46e2908b5c8227))))))) (q (q (q (q (q (q (w 0x12ac5ae8a3d063d 0x6ee0dd822a836b 0x5634080150d49 0xe0446184f10a39) (w 0x99e21588c2838f 0x3e214bc2b3055d 0x1db2157c3ad075e 0xa5402042cf9402)) (q (w 0x11ac0cb42eb8456 0x1c1c3ca84e6832f 0x90400a857709ba 0xba41a9825104a6) (w 0x24cc2f7863705ca 0xfcc1f686210c3a 0x10e4582845707d6 0x108c5a384370712))) (q (q (w 0x65c58d8b3f0aba 0x3c18f8325170a 0x195402780490786 0x12941b4823d05d6) (w 0x563b08855094e 0x14720cbc113001d 0x4c46184e104de 0x1041e280df085e)) (q (w 0x129425389c3032e 0x1d84304811b0672 0x15744dc84ab047a 0x2a4a008c011002a) (w 0x4200ac1c50386 0x49c59640118aae 0x463b08011024a 0x10600b857b0de5)))) (q (q (q (w 0x6d2008c5570021 0x37e0ed80c3067e 0x37c3a785790ef9 0x2daa08dc23d0022) (w 0x76c06f811b02ce 0x33c2ab823d0022 0x4411e81db0186 0x33e21384248023)) (q (w 0x12ea06fc411157d 0x36c0a8411b880e 0x7161df83e2832f 0x5420edc15f0d2d) (w 0xf0425342418242 0xd66441864485d7 0x128a1d7c127094d 0xdc41f044258782))) (q (q (w 0x4744e0436f86de 0xdfc1e8866486e3 0x1344269851687c3 0xbae09082ea884f) (w 0xeba169c2d30645 0x10cc46e44398782 0x109621289e489a3 0x120448283d51235)) (q (w 0x139e1e183ae89bb 0x204a27ac87f15e1 0xc8a290c401148e 0x3444a145798d92) (w 0xdfc21689e48bc7 0x18764ea81508c1b 0x12f2319c8d1086d 0x86c0f846378312))))) (q (q (q (q (w 0x19261ea897283e3 0x2472344c4071305 0x1bac39a46cd823e 0x1bae0308b228dd3) (w 0x19ae0b181590cd5 0x1c963e481670ef1 0x1b3a3a7c34115cd 0x1d7e359869102aa)) (q (w 0x20023e9c15f0d09 0x19d23efcaa9016a 0x9fc50a47e380c2 0x1f4e0ac87d28ff3) (w 0x1d623fdc26b1429 0x56436c475985f6 0x30e06187710d72 0x1aa2400c853028d))) (q (q (w 0x1d7c3e9868702d6 0xa4c10b864c8ebf 0x87a3e9c31f063a 0x1da029c05300aa) (w 0x9bc50948538412 0x23460048a6890ff 0x1d2246dc2511545 0x14323f0c7e103b2)) (q (w 0x5bc33644f789ee 0x1c64365450d8d52 0x1436335850c923b 0x2582335c2230e5d) (w 0xeae3fc83ab0e9e 0x1b2a3a7c06d0e5d 0x12aa27ac05909ea 0x14f447f47f9908e)))) (q (q (q (w 0x37406c85fe908f 0x3660c086c7029e 0x1a0206ec0610a4d 0x2b541aa418184c6) (w 0x111404085f28a4f 0x18c42f7888e888b 0x51a2f9c4b90d02 0x20605980e50102)) (q (w 0x17fa059c3bf1341 0x2cec4ef814b0212 0x5cc360817b0d02 0x59c37281790d4a) (w 0x5fc2ff493982a6 0x1a0449c80c9019a 0x5ec37286a50d82 0x24e60b3817902e6))) (q (q (w 0x25ce06680c90bfd 0xd0409a88ef12c1 0x243c4b94135868a 0x2b74360816d0d4a) (w 0x9f44b048ef82a6 0x3ac055807716f2 0xbdc4b040e981d2 0x25e6074814292ef)) (q (w 0x9f44b082f71321 0x25da4bec6c100aa 0x25f41ad897785f6 0x9c09a897900aa) (w 0x1df404b81170bfe 0x25e36086810d4a 0x25e602a897706c5 0x258405583410279)))))) (q (q (q (q (q (w 0x1b0402a897904fa 0xd04518896080ab 0x1540748139068a 0x1a9434080970d82) (w 0x1b940b0816502b6 0x24e43be815311de 0x2ac4a6896080ab 0x2dda04bc6f912ee)) (q (w 0x25c0798139007a 0x258204bc6f912ee 0x2ac09b80e98ece 0x29b44b0413792ee) (w 0x4dc079803d00e6 0x1b0437c8977012e 0x1b940b2815b0d02 0x24e43be81530296))) (q (q (w 0x20cc4b0407380aa 0x25e4bb80f3007a 0x25c09980ab01d1 0x1a0436088e712ee) (w 0x1df40a9816502b6 0x1ce03980551272 0x1cc04bc14f0dc9 0x25a039c05502a6)) (q (w 0x15403986a502c2 0x162c372405582a6 0x12fc03a814280e7 0x1ebc555874e80eb) (w 0x54c02a87cd0e62 0x4d41048960812f 0x25e0a980970682 0x287422883490279)))) (q (q (q (w 0x1e740a984bd097e 0x25c02a87cd0fb2 0x1244039823d0612 0x1f343848153097a) (w 0x26443ec879d00aa 0x15425f87cc80e7 0xd044f5409782a6 0x11440708047143e)) (q (w 0x244c41c86c701ae 0x11e30584011026 0x182c45a87fb12c1 0xec402388ac8157) (w 0x1f340a980ab01b2 0x1a040ae86e500aa 0x25c28486a500e6 0x1b92023c7d90f3a))) (q (q (w 0x1a04352815d01b2 0x43c09d40ab80e6 0x127406bc4510d8e 0x1543e681531222) (w 0xec4352815d0dca 0x2ac0398681012e 0x1f3434582228157 0x1f643ce809700aa)) (q (w 0x2ac03980470e5e 0x1e4c48880d6808f 0xeac3ce87d91346 0x1543e680470fda) (w 0x1cc340815d0dca 0x54c25e81530d4a 0x214a023c0550f9a 0x9f4487836300b6))))) (q (q (q (q (w 0x160c1a18337152a 0x287420a84bd089e 0x1f340a9879d0fb2 0x5a43408b6d00aa) (w 0x2a1437286a50d82 0x1f340a984bf008e 0x1f6456c404780aa 0x1543e681530f3a)) (q (w 0x1ce02382ff008e 0x19aa04bc153122e 0xd0c4b089ed04fa 0xd8c3ce87d90e06) (w 0x1f3404b897706be 0x54c02380c900aa 0x25e02a87cd1072 0x2ae25f84010445))) (q (q (w 0x1a0413e834312c1 0x25c37286c102ae 0x1cc1b1835f0462 0x2ac397409782a6) (w 0x2584543826b127a 0x8c404b8a0f1066 0x1f64039836306be 0x1543e681530f3a)) (q (w 0x54c4874047808e 0x1cc4b9814e80e7 0x283c360407382a6 0x1f6403986e502b2) (w 0x1df402a87cd0f3a 0x25643724073808e 0x1df4039868102c6 0x20c42ff4097808e)))) (q (q (q (w 0x1b0404b81090216 0x58c372815302de 0x11c3be80730d02 0x112408784a480e7) (w 0x1b0425e84bf143a 0x5d40b586e50d02 0x1df403986a502be 0x54c02a87cd008e)) (q (w 0x22ca023c79d0fb2 0x28dc3b04055816a 0x1b2421b40978892 0x1c7c18e821f0142) (w 0x43404b833f094a 0xc7c11785848157 0x2ae08680ab0676 0x1e743ec80950159))) (q (q (w 0x3261f88844815b 0x10da055c0ab0ec1 0xcfc51b81191112 0x36604b876101af) (w 0x20242f280fd120d 0x3a617485af0b5a 0x241424083d11235 0x129207ec79d0fb2)) (q (w 0x11c0a380ff08be 0x20242f288f28213 0x24aa085c5af0b5a 0x154084410d8bca) (w 0x119402382e90216 0x1fc422a80ab0dca 0x246c1e8847d0d4a 0x15606c879d0fb2)))))))) (q (q (q (q (q (q (q (w 0x39c00d80430889 0x16d42d3814701ca 0x206c40b865f0796 0x14d417180b50ace) (w 0xd2411e85830e96 0xe7435280550efa 0x246c1e8838108fa 0x1f5c3ce87d90fe2)) (q (w 0x1194023870d0f36 0x1f3405586e5012e 0x1d8202ac0d901fa 0x11ec1e88585067e) (w 0x3643ce87d900aa 0x128c22f866480ab 0x2b202ac09700aa 0x13c0a083210562))) (q (q (w 0x28dc53d84490092 0x1d8408a833f0872 0x12ec3e6405580aa 0x2d0a04bc3eb07e2) (w 0x222c1a98b29064a 0x12e4318862b0bde 0xa3a055c3f104b2 0x1912056c53b0baa)) (q (w 0x366227837f0a12 0x22fc07f892d0dc9 0xba40858761094a 0x1efc3f886a5008e) (w 0x1f64482848b091a 0x11241bf84650f3a 0x1b943ef88b281fb 0x1d8425288bf01fe)))) (q (q (q (w 0x38c0bc849b08aa 0x113c2c183250892 0x4262b080fd0f9a 0x12d42ca83a51661) (w 0x2f403285690972 0x17b40a388091086 0x2f61a8810b0bd2 0xb7c3a580d314f9)) (q (w 0x17fc00c80bd05ae 0x258439c80ff062a 0x23744f284a50d82 0x1f5c3b080550672) (w 0x1124232870d0f36 0x160c192857f0472 0x3f403987cd089e 0x424352847d0f7e))) (q (q (w 0x1563ce87d906fe 0x15437288bf0ec1 0x2c4c54c40558892 0xce44b089e5117e) (w 0x15fc11c84490ec2 0x113c06c87ed0b06 0x15602a87f106fe 0x1f644b082cb1421)) (q (w 0x2f609184a680e7 0xc8a06cc2d1049d 0x154c3bb40fd859a 0x45615a85828213) (w 0xf62099c21b036d 0x1261f280790092 0x4d610f800514c1 0x147209bc2ad0fe9))))) (q (q (q (q (w 0x13bc2ba84ef0406 0x4ee27a81468273 0xeba09ec87b09e9 0x13120a0c21f009e) (w 0x1ba20dbc533037a 0x287425f41bd8d1a 0x2162156c18d0447 0x259c253842301fe)) (q (w 0x2bc07a42b187a2 0xb3628089e48597 0xb46006804f1205 0xad419dca070491) (w 0x144c28a85830aea 0x26141b485430a06 0x104c20c8a4d121a 0xd0625d884910aa))) (q (q (w 0x15d20a0c1410439 0x15d208ac545022a 0x2c7c545421d9466 0xeae3fa8760868b) (w 0x26121b8c3710701 0x1ca43b0441992e2 0x150c09c84270012 0x152c1c0885f0a06)) (q (w 0x109c2a786ab0832 0x15f409c8344888b 0x4d41d541398a06 0x4e4596801304de) (w 0x153c2a58427157e 0x45428e85030aa2 0x106422284ed11e2 0xdbc213854d0d56)))) (q (q (q (w 0x45626a8ae88027 0x11b45aa83010689 0xd442f68843103a 0x2d2c16b8b3f168e) (w 0x24bc514854b0a9e 0x104420686ad07d6 0x160c10e82b5064a 0x4e600989cf022a)) (q (w 0xd162c189cf0229 0xdc41e488f90ec1 0x152c1a288550806 0x140c11f854f026a) (w 0x15444e781150afe 0x145419d436f8812 0xad42b7857f0a06 0x4564e78115043a))) (q (q (w 0xd1408a836f06d1 0x1534009813910aa 0x456166857e8027 0x2c6a09cc3250b09) (w 0x214215ac0130a96 0x51a19dc0b502be 0xd160ac806515a2 0xd4a1b7c15f0fbd)) (q (w 0x2dc22c437184c6 0xcf44ee43ab88e2 0x100e208851a8793 0x1a62206c557159d) (w 0x5a43b787b312be 0x1b5a20cc16f02e2 0x20fa213c6b70306 0x5fe4ef817f13fe)))))) (q (q (q (q (q (w 0x24844ef86cd107d 0x2b5a222c7b30dae 0x122e0a984519142 0x1b5c0aa80750d6d) (w 0x1a6434a82b70916 0x2b5c198835f05ee 0x2d9c36b407582a6 0x1ecc0b681610d6e)) (q (w 0xd7c17b869900ea 0x1d656b81530662 0x1ecc0aa8aaf0dad 0xd8419a86b702da) (w 0x9f41b182fb0d32 0x2b5c5af80750dfe 0x16c03b42b782a6 0x1b5c48882b7023e))) (q (q (w 0x1a640b681550f66 0xcd417d82090d6e 0x9f450a836106c6 0x2b5c5af80750dfe) (w 0x111434c407582a6 0x2b5c0b5817302b2 0x2b5a03bc0750ede 0x1dc35b811f8306)) (q (w 0x55456286d682ab 0x1b5a0aac0750ede 0x5e40b3869902fe 0x1dc35b81550f66) (w 0x1d603a8ad70ede 0x1b5c0a9889b1569 0x19ec0b886b702ca 0x20c403a87b316e2)))) (q (q (q (w 0x1ecc5b881650dae 0x1de03a867b02a6 0x24ea0aac1531061 0xf5c56b833501e2) (w 0x1edc3c3893d097e 0x2aca078c07702a6 0x1b5c0b1876f1596 0x55603a867b02aa)) (q (w 0x1adc0ab88310dad 0x1d433d815302aa 0x1adc08f86d682ab 0x55434c816902ba) (w 0x47e03b80750cf6 0x1a640b48a5f0d6d 0x1dc03a867b0576 0xbbc1b18205023e))) (q (q (w 0x3c4543415582a6 0x55c0ae86b70d32 0x1d433d81550dae 0x1c1434c40f180ee) (w 0x1adc0ab81690dae 0x1d433d80f1158e 0xbcc11e40f180ee 0x1b5a078c15301e2)) (q (w 0x5a40ae86b716e6 0xbfc17c86991682 0x2b5c03a867b0f6e 0x54c1b0835f0406) (w 0x21d44fa883e82ab 0x5fe56b811f02a6 0x55c35b8ab7063d 0x22945a0817f0dae))))) (q (q (q (q (w 0x47c03a867b0f6e 0xd7c10180f115ae 0x5560aa815306c2 0x1b5c0a580a901c1) (w 0x1a6435b815d156e 0xd7c0aa82f70832 0x47c03a867b02a6 0x20fa054c0f115ae)) (q (w 0x1a6443a80f1900a 0x1adc0ab81690dae 0x54c56b80a9066a 0x2a608f80750cf6) (w 0x1dbc0b78163084d 0x19ec03b80a915ae 0xbc1dc407580ea 0xdec1d882ca80ef))) (q (q (w 0x47e30e821e8153 0x1bfa0aac2171471 0x24520b4c3310666 0x1cf436b84f510c2) (w 0x284c4e6417f8d32 0x82612c833a8307 0x21420b4c16906bd 0x96403a86990c0e)) (q (w 0x6144ef80f0856f 0x139c41f40f193f6 0x1e8c0918151019a 0x27ec078867b00c6) (w 0x1c8439e81d9056e 0x177c14442b795ae 0x27a428742898b3e 0x96c1fe82890c96)))) (q (q (q (w 0x534058818b0cf6 0x5a2144c12302a2 0xa243b7416984fa 0x1cf40ec8ad7056e) (w 0x13941c642898e42 0x1eec27d84f909be 0xb1c05d858d0c02 0x175c31a888b0486)) (q (w 0x20bc2f285eb0b8a 0x76403a87850dfa 0x964036806900ca 0x21945a28ae2856f) (w 0x1b5c39e876f056e 0xd8a15dc7210512 0x2d14458416982d2 0x5a40ce869905c6))) (q (q (w 0x289446d899a8597 0xb1c07f85db0b92 0x67427a82cb1002 0x1b5c55882bb02d2) (w 0x76403a8ad70512 0x5a2144c7210e7a 0x48c55741698346 0x5a639081691562)) (q (w 0x2c40c488510d31 0x48c03a8151029a 0xaee3b782591562 0x53c34c80b110a1) (w 0x3c603a818d01e2 0x12543e088650e25 0x103c0cf84c108ca 0x1b410487a30d32))))))) (q (q (q (q (q (q (w 0x96415d80f10dae 0xa243d981690ede 0x1cf40ec807515ae 0x48c41d40f18e42) (w 0x1ee42a98b46829f 0x13f41cd40f181e2 0xa720b4c7c10b0a 0x76415d418d8142)) (q (w 0x1cf45a385530f72 0x82656b8721069e 0x48c0a680ed0359 0x1ecc1fe8527067e) (w 0x2b5c33d8ab30412 0x3c416b8259069e 0xc12076c0750e42 0x1ee422881850a9a))) (q (q (w 0x82607680f1069e 0xb0c108828d11f1 0x1cf410481d90486 0x17942eb85c504b2) (w 0x1c8407882d7105e 0x1c0a104cad700ea 0x1b427a87a3033e 0x1cf43c381d9058e)) (q (w 0x20bc2f285d70f6e 0x1d439080f105ae 0x84610486d701da 0x1e1c2a68adf0609) (w 0x1ee4078834f0f6e 0x1cf2076c0ed0422 0x1c8407882d7056e 0x1b5c07687b3113a)))) (q (q (q (w 0x2d7a076cb450412 0x82655884eb033a 0x266c41e8a570ffd 0x1b440087a301fe) (w 0x1ee40ec820909ea 0x142439e80750aa6 0x1dbc07882d70e42 0x2d1c0a28ad701da)) (q (w 0x8460c388a08413 0x1b5c56b80ed0ede 0x282c33d42898412 0x1d40c7818b0f66) (w 0x229415c88fe8317 0xb5c2a987b90316 0x1f0434c8ad7066e 0x94412d8aea856f))) (q (q (w 0x63c0b487b284b7 0xcdc55083610cf6 0x2d04091889e82d3 0xadc09b81690406) (w 0xa2434c80f10f6e 0xcdc10486d704b6 0x1c84076876f15ae 0x8d4506813682d3)) (q (w 0x28345a341378452 0x24fa114cad7066e 0xbe437f8229045e 0x82436b816905fa) (w 0x2b5c076876f066e 0x5fc35b40ed81e2 0x5a617b8ac881e3 0x17bc1a882a30b21))))) (q (q (q (q (w 0x97431785650cbe 0x13dc26d417f84c2 0x17942f586351116 0x1f04271817f06aa) (w 0x1bf43da80850a96 0x160a042c7bf00ea 0x1eea0bfc4e31212 0xb0c16387b9010a)) (q (w 0x5fc45840858616 0x179432b8351064a 0x1ee403a80850bae 0x1cf43df8553081a) (w 0x2165a2876f15ae 0x1edc53a81230fa5 0x1a643c5818a82ff 0x5fc45087c1030e))) (q (q (w 0x218c50b88a282ff 0x2b4a0c5c35f06c2 0x554275420984ca 0xd72104c20906ba) (w 0x69c104826b05f6 0x12cc0bf806f0316 0x290c465406f8256 0x1f4c32b82fd0f82)) (q (w 0x200416380ff0bae 0x1b5c0ce82d709ea 0x9c45508aab06ba 0x1ee43db873d00ea) (w 0x2b5c07687bf0aa6 0x4ae2598085168a 0xd743e082d71031 0x5fe03a826b14ea)))) (q (q (q (w 0x1a640bf81190fa5 0xff403786b71596 0x1edc39e812b0cf6 0x3b43df85530f72) (w 0xcdc0428b4515ae 0x2b5a037c08515ae 0x212a095c085066e 0x1ee447f87c10a6a)) (q (w 0x68427a86990aa6 0x21403787b3031e 0x2b5c39e8b450f7e 0x2d1456b87bf108e) (w 0x3b4095818b010a 0x197a037c08515ae 0x5a42b284f5132e 0x2404135835d05ae))) (q (q (w 0x1f0429a854109c6 0x1edc03a854b0b06 0x85c2a987b90dae 0x2160768ad70636) (w 0x27414989ef048d 0x1edc3c380850632 0x1bc0eb8ad701da 0x2b5a042cb4701fe)) (q (w 0x1f4a042c0850246 0x1bc0eb87b7110e 0x21656b80ed010a 0xacc4e38a751201) (w 0x2d1a095c2170b06 0x21656b8337010a 0x1bc0eb824d01d9 0x1dbc03a835504a2)))))) (q (q (q (q (q (w 0x25243d9406f810a 0x15fc32284fd12d6 0x272432240ed8a12 0x3b43d181698afe) (w 0x15942b4853508ca 0x17a42f588091116 0x1ee4271850900de 0x15dc4588b470aa6)) (q (w 0x1eec0428b47159e 0x2160ca8a7080df 0x145c12884e1101d 0x22a42f440ed8a36) (w 0x87c025811e82ff 0x2ac457287a28317 0x1c840c586d700da 0xcdc1ae820b05f6))) (q (q (w 0x1bc3de827f15ae 0x9fc503835c8317 0x24fc07841a7866e 0xa3418f80ff0e3e) (w 0x62c56b83370636 0xd7416b82fb034e 0x2b5c19b86ff04fe 0xeca078c06f0f7a)) (q (w 0x72428182790aa6 0x1bc3de8357168e 0x69e2a088fe8317 0x2b5c5a3818b01e2) (w 0xed40d580a881e3 0x62e4ce84a88153 0x48c0928a350151 0xf14521818b0232)))) (q (q (q (w 0xfac46184171036 0x13c4516851d0f66 0x1d42808381076e 0x14fc29a87c10f6e) (w 0x1504560824b0436 0x150437f85850f0e 0x2b5c5a388650b06 0x152c03787bd01e2)) (q (w 0xf1405e40a9968e 0x19ec03086d7110a 0x147446184170f46 0x13244db838109e2) (w 0x1edc3c3863d0aa6 0x1ef45a383391582 0xd420c5cad700de 0x1f04432851902fe))) (q (q (w 0x62c29a853d0afa 0xc9419c86ff1582 0x1ef403a8ad70152 0x3c43b78b4700de) (w 0x230c20b8af48153 0x1e1c2be80ed02ff 0x3b629a87b700ea 0x14b44f281350635)) (q (w 0x161428085530a56 0x14fc3e0886501da 0x2d1c03787bd0a7a 0x1c84078876f15ae) (w 0x80c07c40ed8152 0x11941f5803f0a3a 0x142c25a84b70d32 0x14720c5c4f100ea))))) (q (q (q (q (w 0xfc07c820302fe 0x22342b384651486 0x62c25784ad0bf2 0x1e143c387b50f66) (w 0x210c2f488090f6e 0x1d41a885610bda 0x4f20bfc4f1073a 0x2c40bf8a2d127a)) (q (w 0x20d41638381015e 0x1ee426481d9136e 0x1cf43c38553157a 0x2d1c03787bd0f6e) (w 0x17942eb86b715ae 0x3c43b7807506a2 0xc9419f87210c7a 0x2b5c03787bd0b06))) (q (q (w 0x2b3c5a3851f1162 0x3c45a386ff01da 0x13a418d40758152 0x1d414983391512) (w 0x2c840548ad7168e 0x1be56b806f0f7a 0x161419c833d0491 0x2a62a9811080eb)) (q (w 0x3b63a688cb0e89 0x115c21e8523010d 0x80c5a040f18c2e 0x23fa09ec36106be) (w 0x154c3a2417f8a5a 0xaa4453418b8712 0x3940fb801b044a 0x7de07383550102)))) (q (q (q (w 0x8261fb83fb10d5 0x20ba0fbc1f706a1 0x1d2c3be87f105be 0x85e5b187708417) (w 0x1292114c49f0cc5 0x154411e42478a56 0x96e29685808493 0x9e60e485030765)) (q (w 0x1612121c2590485 0xe9c2fe42898476 0x144440e843f079a 0x1f341f884b70a1e) (w 0x2ec340859515be 0x51c030806700d6 0x1a942d6888b1086 0xdbc2f285eb0bda))) (q (q (w 0x1f5c3cd870d06a6 0xaa6023879d0fb2 0x129215bcb8907cd 0x116215dc1250caa) (w 0xec07c42cb90d2 0x26c04a80f885df 0x123c180854f086e 0xbce1bd8379007e)) (q (w 0x20d217cc195097d 0x144217ec2df124a 0x72c039430594ce 0x14a43304331839e) (w 0xb7416343338a4a 0xd121c6c0b5066b 0xe6e034886b14f2 0x193203fc19d00fd)))))))))) (q (q (q (q (w 0x18458d426984d2 0x1b640af8216874f 0x33a10bc8ed0d36 0xf4c5274385870a) (w 0x1e4116821e8767 0xede2d68aba845b 0x11b41dcc0b908b5 0x136002804c879b)) (q (w 0x1a820edc1db0da9 0x5640b586e114ca 0x2d3451543d382a6 0x124408d89ac87af) (w 0x25045ab411b8702 0x160c13b8b8304fa 0xd454643f7866e 0x203441743fb81f2))) (q (q (w 0x1a9406983fa87fb 0x11c1fe82d705d2 0x93c18b89c687f7 0xfec1b481e711c2) (w 0x237445f85ff1456 0x114c225844f094a 0x191453385350a8e 0x2cfc4ad84e70fda)) (q (w 0x11542a887f10492 0x2582127c7610ab6 0x17fa089c5470226 0xaf418e812511e2) (w 0x1e742a486230702 0x139c4ad811307f7 0x279422589ac8227 0x26e408983fd9386)))) (q (q (w 0x1d84304855b0aba 0x103608589148227 0xb7c1778b5508ee 0x2cfc2ff8a2b0d82) (w 0x1b2407f81190f9a 0xe04516887d0096 0xae44a082bf063a 0x118422f8433057a)) (w 0xff411b84c70896 0x1e7430489c313ca 0x1d2c3f88761008e 0x4b8226))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,163425615864559321056148537350),(4,1026919682631073927),(7,8412557571358463312011),(8,9150620989088540336225),(9,1121528812863611072),(10,7158174469095842463878),(11,80273610948714),(14,1540279456911450119),(17,846849518089030855946956030024),(21,569517707961641409315949715604),(32,102264380407942),(34,55497419007051623021921723318199173186),(35,16241279009),(36,71636529590043332133920904),(37,74962440810706741312741490),(38,1035945575932190859),(41,783720353943920781),(42,8929201529900201680943),(43,39216363952735839507381492535377657994),(44,963870386016215063),(55,14362787926),(57,73146911993221933660700786),(58,8707890126322098626728),(59,70125667467947568205463687),(63,62871263855890825760309384),(64,708186330525489717430808944659),(66,8892357587951122882713),(67,103375628089503363965288518),(71,534854176828936409132123234440),(72,134700644655253),(73,116560246309013),(75,8929196971874681757775),(76,68915671624572380816556171),(79,1654931),(84,614091710621447785877566193858),(85,604148894904734397926891446304),(86,35365286459710967164330002),(89,968388282987159687),(94,13557522591),(97,1008911880251736097),(100,11843318655411645177888),(101,6789226075724599992467),(103,19109680895795185690677187267669344262),(107,1089988771796443293),(108,100617327861930),(110,73146543022279770505740319),(111,132505043869835),(116,10588976081697312604185),(118,931005871429744064899861381174),(120,15054083459546891345990),(125,55616823422433217888854151),(126,842274847426166938),(131,102816284008587),(132,133603548512320),(133,10588976082247068614688),(134,15200662100674456518688),(136,614091105752709608941368705218),(138,134156593545422),(141,616567287988934787154520408258),(143,529893349359176874090021732504),(148,6973675491067398676618),(149,4908937404218454233153047532789931),(153,58639802121817036587942022),(154,8486466158037782855851),(155,75262569089057228275982509),(156,1933373),(157,708166386717913395039578611738),(158,8412584595705812050080),(160,11678351531),(164,716157013416132753),(167,8412728714192892461215),(170,106115422871725),(180,16376529103),(191,133603616317619),(192,8928872712701510950961),(193,7158129430352333258890),(197,8965937322789081505846),(198,1089987120515678387),(203,100615985512583),(211,133603616317621),(218,846779546565034118),(219,74962403921707350382624946),(220,873792345753075846),(221,58639802117304089702383750),(222,1116998272919207993),(224,14905419600110310195234),(225,873791246241448070),(226,114363102503110),(227,596756015529623170903258300585),(234,107214464712872),(237,7600770210677578539041),(238,10847144907794660253702),(241,127005405601961),(244,127005875372207),(247,1035927981531660455),(248,8486344547104015343750),(251,239478555724302879372056982676053456799775627191435274),(256,15637799081),(260,117269494288329120636485649),(261,6490985164575116540406651842584608),(264,106115422740633),(266,2170465435547780508135207559380998),(267,1008911880251703329),(270,9187577559522083479736),(271,95669055742090),(272,102266125508746),(273,8412728724088966873233),(275,500915750973232424705161973518060919259202),(276,14362828957),(277,842270998531358858),(278,62870636657595015985447048),(283,136355885244596),(286,16644579511),(288,10671538315),(289,11142342363015744405542),(290,15033172027),(291,16443662490),(292,1581239),(295,73148867483220978019745879),(301,133606502006963),(307,72846193315468951720419522),(308,72846193157825370428661928),(316,1117025214175510701),(322,8855504605810728960144),(323,1080969475564880016),(324,12617883789),(325,72542633514826559149899920),(327,11289920815357093109778),(331,1482931),(332,8965991420966902775942),(333,837769598330101906),(334,1089971177462849682),(339,7626485626920758319577906935300162),(340,40211459346986849007548800413204733978),(342,8412728724088966865041),(343,7416487435122425118868),(344,71636418373601597629653014),(346,1121528812863488078),(347,68916704772863042170405018),(349,12550783123),(357,29319698144469983294652438),(358,132507057668302),(359,8486466157489234174016),(360,73147502307052189104947339),(361,842273747041992855),(373,13758619787),(375,65289410679054060817121415),(376,9150666047630171045977),(377,616567287988871729611703394457),(380,123709018054809),(382,36572404367797585294180384),(386,911198831244116011604052148272),(388,1116994424628682904),(407,247606446115881701997610811420),(408,8929066405423203303538),(409,4464630027627306311705),(410,11437274089914821189654),(413,2398324453952576544793),(416,1121528813467664542),(418,64639512227615910957281337215088304154),(419,106114483224721),(427,16712081601),(428,8929305113247897714834),(436,1425454),(439,2398346975798534291481),(440,11806425149670160597009),(443,14794739153262386675778),(450,156546505898354162084869479295900759179270),(453,1540213),(454,11437274089914821238809),(455,12027736546106405347334),(460,127007553347719),(461,37362824746961500929663473338896701426850865602589),(467,133054731640849),(469,12618117929806504124441),(471,13557522571),(473,111611974221965),(475,1860069661379649562),(476,12617969311017995788313),(478,297137346941367964621597106216),(482,113263389532298),(484,13758849197),(486,12618009843414642122777),(489,6752201943598789566493),(491,1089957980906799151),(492,130302598029450),(496,133056813514957),(503,8929066404872709161106),(506,289712427268365146958739079202),(507,68915893003516763620647050),(509,337600820501881748903509155429672750760050),(510,9150688575525725323470),(513,1085497266461343889),(514,8412670175645416308881),(518,20106358449241106022527410030688550937),(523,8892357580805304238225),(526,1085495067035435153),(530,14094549131),(532,1522279351851835410),(539,1089988771796639890),(540,13758849163),(544,113652751966364216383176756),(573,9187505488733838868674),(574,8412692696941886718105),(575,16616952421093939738079907717625036806),(579,111611974123661),(583,9187505488733100589209),(584,9187505493132019597506),(585,87421711761553),(587,10552483413916058386463),(591,16308986013),(597,1597594),(600,30226576963107594317611036),(609,15906513073),(611,136355885244595),(612,1884387),(614,206716307021912),(615,116009685147786),(616,14429937811),(620,886468435529128895567408848966),(622,73148424815411904225353922),(627,13893066891),(634,963870386419859479),(639,282280555201983913344918634514),(643,131957301805228),(646,711654512695713825),(656,73451099005688527074222274),(659,56823682846371937645887520),(669,1675403390463148084),(676,1117027414004367540),(696,188030850195478),(697,1121528812930728141),(700,7932942222693705703578),(708,14351864145614343323654),(710,14499438098204019736582),(711,14315123789751604543522),(713,14942159955973048975366),(714,15089733908562725388294),(715,15089887040847405711394),(716,3449143),(717,34155991687204313848217632),(718,3514655),(720,3350805),(721,3449113),(722,3514649),(723,3547417),(724,792713258406576209),(725,3416349),(726,3383583),(729,2810177),(730,3547423),(731,14794739135668052885538),(732,14499591248083033849922),(733,3187015),(734,102816082608267),(737,3350823),(738,3383599),(740,3481903),(742,26599578134329822517215302),(743,3186995),(745,282270278373146871828672757766),(747,3383607),(748,864771402066083904),(751,3547447),(752,11677589535),(753,118208171548817),(759,3547457),(760,3219829),(761,40212067821756279651060850093109665824),(762,14352192925980401221638),(763,3318087),(764,14942313105852063088706),(765,12886425664),(766,15052993570294320398402),(767,1089951383434608754),(769,34155991763778153507848224),(771,12550660119),(772,1982693),(774,16309199054),(777,3187027),(780,9150593972441799458873),(781,3449175),(783,3514711),(785,136355885252787),(786,1116972981198831736),(790,34155991763778151360233489),(791,4316799350066922192914),(793,1089988771796639903),(794,3383655),(795,123709554942105),(798,16376537293),(799,11142297321521979711530),(800,10551929468962868559903),(801,36574286196933771584536624),(802,16376529100),(803,963853891262038105),(804,136905506824397),(806,1026919683100868776),(807,1801504180029521972),(810,116011027513491),(812,2454456314850465775970684909076505),(813,1950094376806252576),(814,16308994229),(816,4464634531228745654297),(817,133055269789853),(818,133055269994698),(819,2941271),(823,1089988771796623565),(836,616566683526024977090818441410),(839,12483493912),(846,1008923974476578905),(853,13960339661),(854,1008911880251637793),(865,9150404801458388541468),(868,968376735967305887),(885,74960116079511620521762847),(887,819735405792378934),(889,837749804301860922),(891,1008886590141939808),(897,8412728721340187803801),(903,1441249191900184608),(905,299615645461891771489036132384),(906,116012369887387),(907,927841589400092719),(908,819734302320672799),(910,819754099772031030),(911,12550750365),(913,37887561959358563428460754992710779024),(914,1008911876761067551),(915,87421510426771),(916,16711639221),(917,14564368538),(918,515044718053547159299254468744),(921,12483739702),(924,14094557323),(937,12953428128),(938,9150593984536695742522),(939,1117010367815549017),(940,869290946692645017),(942,12987016787981636984849),(943,864778000343957537),(944,1982650),(945,16107651184),(946,6789226075724599992455),(967,869291496448450713),(980,8966045427874118049870),(994,8486466127797655748697),(1008,8855473083357954695207),(1009,864770298594459679),(1017,1008893188419747873),(1018,8929070911221921120426),(1019,2676402519162269579412255576103265678586544158),(1020,107214867251356),(1022,1026940026280878283),(1023,15839273147),(1024,16926990787607296603275286),(1025,9150621011627119288416),(1027,1950155949793017888),(1028,3449209),(1029,1261651),(1032,1292599621294161976),(1033,8412728724089973891266),(1034,3088671),(1035,36574286124867380446691360),(1037,36574286124865180886564896),(1038,12986944725439260139551),(1039,13872496542763753201752),(1040,29319698112917294823981078),(1041,3088695),(1042,36574175471422335722389542),(1043,8855148803293056737310),(1044,26599578134303431016529945),(1045,8412692695292820684994),(1046,871613158451873708387380494358),(1047,11806425149669892284448),(1050,11437526296992653131814),(1051,8486430102296889712670),(1053,1026944423119028378),(1054,13893214362),(1056,7969714099905478328377),(1057,3514721),(1060,195),(1062,1445722008624758840),(1063,2629943),(1066,229),(1067,8302012230850764619936),(1068,26599578134303431016529942),(1069,26599578080272879938953242),(1070,3383639),(1075,9150593984536427307062),(1077,14315123807345938333762),(1078,13892796555),(1079,1876156),(1080,10336002195),(1081,87971601784979),(1083,869297544769192109),(1084,29319845722916825407553568),(1085,12550660246),(1086,1085473625686343855),(1087,132502896582791),(1088,79171951386655),(1089,1103514963975757970),(1093,3481969),(1094,222109201236019),(1095,11806208971939372072977),(1096,716158662750707862),(1097,1116998273120780461),(1098,118208171557017),(1099,7933032294136094572679),(1100,8412683687543608770754),(1104,12550668447),(1106,74960522106096258303393944),(1107,2028404384168011861222355525255174),(1109,13872496542762679066649),(1111,16711041110),(1113,7651115062),(1115,4464580488031405129753),(1116,96720965453179301778620448),(1117,1515701),(1118,12953559208),(1119,14094393503),(1120,13893214406),(1121,8892357580805304344770),(1122,13872496542762075086873),(1123,10671570967),(1124,96718529974000387191210001),(1126,1933429),(1127,1450157),(1128,8412589094907057373352),(1129,7084261359569871495198),(1130,1117027414004408500),(1131,279794095952431733781381193750),(1132,19647258430258388293386262),(1134,14094393491),(1135,1933493),(1136,1433773),(1137,102816082665626),(1138,11745444009),(1140,12618009843415447429145),(1141,10738720791),(1144,132505044328583),(1146,96218610188433),(1147,1657428024549310512),(1149,11437373169657520209951),(1150,132506252411087),(1151,16376144059),(1154,8412728726839155589314),(1155,13872496542762007986201),(1157,869295894964723857),(1158,8892357587952331268290),(1159,10738720907),(1160,9150598488137598763160),(1162,10551785325185745502233),(1164,15101141152),(1166,819742003264348214),(1167,12987016787981636993041),(1169,12986944727638752886809),(1171,819734300642893855),(1172,819750799357165599),(1174,10551929440923711389721),(1175,1999021),(1176,115462547013826),(1177,12655011418502538395680),(1178,36574286084320138514333728),(1179,103366643826847),(1182,8412728726838417309849),(1183,103366643761311),(1184,134702725243050),(1185,87421443293329),(1186,10738720925),(1187,10671595665),(1189,12987052816778052313120),(1191,12618036865563303231567),(1192,106115221414045),(1193,132503769030773),(1194,1085473625619234989),(1195,599219805427547978290001461420),(1197,133055269953741),(1198,1085481872358973600),(1200,1089970077414260850),(1201,13577312604388260962352),(1202,8929188015255713890442),(1203,15906521293),(1204,10551929453568162258970),(1205,130307229155533),(1206,289712427268365160154757873716),(1207,13208413754460270772294),(1210,1540347076943732806),(1213,16309387477),(1215,299608089085196348100224221206),(1216,16309215434),(1217,9187559537975943037122),(1218,9187541523577433555138),(1219,16712040661),(1220,136355684122836),(1221,130305953980587),(1222,927847086958313519),(1223,12953542773),(1225,1441249191900151840),(1226,8929188018558074314926),(1228,134152969412763),(1229,106115422830746),(1231,1117022464121471155),(1234,103366643826845),(1235,123616834470152191827386402),(1236,8296297843674519892463142905856032),(1237,106115422896298),(1238,1089988771796598988),(1239,132506722083019),(1240,8892357580805170086082),(1241,1117015867454570701),(1242,1103514961828012178),(1243,133605831123131),(1244,1117025214175502509),(1245,8929066404873044705419),(1247,12987052816778589241376),(1249,136355684163789),(1250,8744783628215627874498),(1251,9150675063623774535852),(1253,114363102470279),(1256,1445686270402904102),(1257,13557293213),(1258,963870386017198219),(1259,114363102224523),(1260,8486511180284925698087),(1261,8966144552701491953818),(1263,87421443252359),(1264,113260302041135),(1265,12617969311018801094687),(1266,14094549196),(1267,9150620988537844391975),(1272,74960522106096258035064984),(1273,851283145722814619),(1275,864790096045736000),(1276,58035339234529919429312576),(1277,102815008759955),(1278,132502896615590),(1281,123705729687702),(1282,8929066404873380405418),(1283,101716638163113),(1284,12416573609),(1289,96768768680071),(1292,792729753094529159),(1293,788223404620783751),(1294,8412728724089973784721),(1296,12987016787981905813536),(1297,111225640025577860217970735),(1298,106115422945456),(1299,136905036882101),(1300,16711401502),(1301,16241639454),(1302,8892357587952599728322),(1303,9150512868060786516039),(1307,14094393501),(1310,11476877451),(1311,9150404799260976144438),(1312,73148424815411904158269600),(1313,1117015867252736089),(1314,7896134288640320413774),(1316,8929233021562488823895),(1317,6936750478822166659216),(1320,12987016787981637378080),(1321,74962330125716158634492085),(1322,846764701547470988),(1323,131957301805227),(1324,58035339225522719973130304),(1326,1067478468093370536),(1329,7084252339176946802713),(1331,9150675058121249792105),(1333,1116991675178483832),(1335,846779546229653676),(1337,16174776493),(1338,1121502422705234089),(1339,9150548930945954291766),(1340,123615100178952994481725446),(1341,13557522589),(1344,100617126535337),(1345,1085495068646301872),(1348,102816485359770),(1349,98967590600810),(1350,1089950282311655455),(1351,8486430115490425069607),(1352,13825949774),(1353,102266662387880),(1355,702645114417979425),(1357,1116979578671136815),(1358,1085495067438088337),(1359,11437373169657520111647),(1362,11806425149670160719904),(1363,87421510426759),(1364,11806208974138932191257),(1365,869298093920878737),(1366,11812552750),(1372,842273747310370954),(1374,16308986003),(1375,13960339595),(1377,102816619544723),(1382,15101190349),(1387,14362820694),(1388,74962330067183107373793433),(1389,9187577559522083152025),(1390,10671595553),(1391,1026944423118971025),(1392,16712097980),(1398,14942159963120948469778),(1399,16309199036),(1401,15101198425),(1404,1090000866558763154),(1405,1103499020520227010),(1406,9150512902143969075257),(1407,11677196305),(1408,6899906537967028691082),(1409,11806208971389213605905),(1411,26296202859679909463449626),(1412,15237406969485557424159),(1413,1117005965338992671),(1414,1116971880478531615),(1415,26296534923593984359268377),(1416,1085495067505139857),(1418,75263602025642968384438417),(1419,67132504457827065467285634022837059613),(1420,289712426013869455805281026054),(1421,16242032718),(1422,133054731771935),(1424,16174768301),(1427,133051510808623),(1429,7674638252319962136711),(1430,133050705985670),(1431,134702188167317),(1432,123314123386407213708361757),(1433,11843201539279130247199),(1434,240186664156269352916145717279),(1435,122406949266713445612642327),(1439,16241918016),(1443,16242098262),(1444,15436562534),(1447,8412584595156056244392),(1448,16644522104),(1449,12483543070),(1450,16241590296),(1452,123157785436256),(1453,15033909344),(1456,132504104665261),(1458,711652310518341665),(1463,299615645461932316529529192465),(1466,927847080649941023),(1468,869295894763380881),(1470,34155991763778151293124625),(1471,65289853522526062416937096),(1472,299615645461932316529462083601),(1473,97318457401482),(1474,16242229350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575636,get4 s2575636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c1fd89d71281 0x2342089c79d0a92 0x1ce42ff88e110fe 0x44c2a3844b11ba) (w 0x1824025879d1386 0x26bc4d6404b8ec2 0x150c15a83db0cca 0x153c1ab856d0ad6)) (q (w 0x281c10e404b8096 0x153c08a89ad0892 0x13bc137851d0c7a 0xad44f9872a8227) (w 0x147408983db1186 0x24bc4b0826f09de 0xd5c3ce87290b06 0x87602587610c12))) (q (q (w 0x15e215ec26f03c5 0x21fc2ff42bf8246 0xaf42af43fb9376 0x9bc4f983fb09a2) (w 0x2584137821d1502 0x1d840258583067a 0xb7c0858968843b 0x12c2c142bd88d6)) (q (w 0x12e3b0821d0672 0x8764b28123164d 0x1c00287611636 0x2cbc4cc84a487f7) (w 0xe0402a80f9089a 0x34c16a820f09e2 0x10663ce82f50072 0x1a0420880490805)))) (q (q (q (w 0x15a432f85ef111e 0x17ca213c4e1041a 0x147454e87cd07d6 0x2d5417484271506) (w 0x1cc1fd895b0832 0x9e459f82290282 0x18242ad823d0aba 0x15843b0804b06d2)) (q (w 0x7940a0807287f7 0x15842ad83fb04f2 0x10621fdc7610096 0x1a9403989c303ca) (w 0x2cfc11484710282 0x8f42ae88b304f2 0xda430483fb0ab6 0x1fc43b082c10096))) (q (q (w 0x2b7c54642298aa2 0x12c1b4879d0c12 0x3fc58081c287f7 0x3a458d892d09ce) (w 0x28ac1fd8b5500da 0x1d8402583690f3a 0x48c169887a81d3 0x1f340a0807301d2)) (q (w 0x444598279167e 0x11c114855b047a 0x1d8416085510fe2 0xa5c14e40e98096) (w 0xfee027822b0453 0x48c05e865507de 0x19541fd4419917e 0x87a1fdc4a5094e))))) (q (q (q (q (w 0xfec093831714e6 0x10ce0e78a04884f 0x160c53782b30fe9 0x12c07484270866) (w 0x83402444278ec2 0x1a042088403153a 0xcfc4b08b1d00be 0x28ac2138339067a)) (q (w 0x12c1b487610832 0x12c2f0404981d2 0xe4c2a68a5281d3 0x1d2c19d81d9170a) (w 0x2cfc4b083390662 0x9ec14083e71706 0x1a0420880df0506 0x1d840748b1b00be))) (q (q (w 0x12412883690f3a 0x76459a40e98096 0xe4c1c88b85168e 0x1e743f88a5305be) (w 0x1d8419c804b06d2 0x83424782b4841b 0x25841df83310e96 0xf9c1f28b83167e)) (q (w 0xa0c13d82810f9a 0x1a0456f841101be 0x1824036805f1636 0x9441b4879d0ec2) (w 0x3a4352804b0092 0x123c244895a81bf 0xd5c3048b1b056a 0x12ec07c81ac81d3)))) (q (q (q (w 0x130c14082050296 0x15fc03980fd05a6 0x5043318b3f00aa 0x19544ca844d1106) (w 0x22fc467855d0492 0x1b9409183690832 0x12c024876101be 0x12e4828a2c8093)) (q (w 0x2792039c1270bfd 0xf9a06fc9c31132 0x2c6c3408395080a 0x1e74304806d00be) (w 0x15f418d40fd86f6 0x19144c489b514ae 0x141a102c37b06f2 0x812106ca570866))) (q (q (w 0x1d840248007115e 0x23944b0427b8582 0x1614252833d062e 0x3f41b4820d144e) (w 0x1d8402483790582 0x1c13d8455086e 0x1d84160820506f6 0xc1207ec0070092)) (q (w 0xf9c2ad825107d6 0x288a102c1e7049a 0x7b41218b8509f2 0x1243f687e903ae) (w 0x19120f6c5c91116 0x1a9406982d50c46 0xdec1bc82d705d2 0xec019427b8fe2)))))) (q (q (q (q (q (w 0x24b40a386a50162 0x9ec41785e50b5a 0x51a140c0490fda 0x17ac2d88b17166e) (w 0x1e6c386828103da 0x1fc402487ed0fae 0x934403864a83db 0xda40f3820504f6)) (q (w 0xe5436080ff03da 0x2cfc4d680d7094a 0x2d1c21b8551047a 0x1c02380490fda) (w 0x3f43a5837b06f2 0x3f43a5855d0ec2 0x3f6091819681af 0x8ac10f81cf0539))) (q (q (w 0x12920cbc007000a 0xfbc0cb86c90c66 0x35c372812301fa 0x35e003876106f6) (w 0x3f60038af90949 0x16b42f2813906a1 0x3fc0918a2b12d2 0x1ffc59f82df01fa)) (q (w 0x1244c1820d0fe2 0x1e7430480d7008e 0x3f63b08b470e96 0xcf418b8a1b12c1) (w 0x289c0f6c5850273 0x28ac03086811312 0x10dc58d8965117e 0x3f41bf895b07c2)))) (q (q (q (w 0x3f600380050ec2 0x10dc58d88bf164d 0x1c3b0837f12b6 0x65e0cb83ee840b) (w 0x65a11ec0070246 0x8343ff4197800e 0x25a42d685e50416 0x8f4515819701fe)) (q (w 0x3f41b482051306 0x1243f68761168e 0x1e7430480d7008e 0xedc23140fd8e96) (w 0x82c1cb80550bca 0x10ac3ff89e5167e 0x1fb41c08983041a 0x182406b80470092))) (q (q (w 0x28ac1b480fd0f3a 0x2ca02ac761047a 0x17c58d8681080a 0xdfc3ce860900da) (w 0xda407e80550167 0x3fc3b0823d1456 0x10ac059838080ab 0x8f45158055094a)) (q (w 0x182406b876106d2 0x152202ac0fd0f3a 0xdfc4da8a890a9e 0x129c1e8857f000e) (w 0x11fa0cbc76101fa 0x51c130825d0176 0x197c2f785b506aa 0x160c53385350aca))))) (q (q (q (q (w 0x1ca43f882df0ab2 0x1e6c386829f0672 0x11c02487ed0fae 0x3fc07e874b0032) (w 0x2cfc3b081231456 0x60415442059636 0x3fc2c183250272 0x1d2c02487ed0a92)) (q (w 0x48c515837f00aa 0x81458d8b3f0ec2 0x4e607e854f032e 0x28920c0c3971181) (w 0x153c2a482b901ba 0x2c6c09c834f11fe 0x65c0918a2b0302 0x15407e876106fe))) (q (q (w 0x944509807481bb 0xf9c53383eb0b36 0x2cfc1cb855905be 0x10ac3f887ff13ca) (w 0x3741c08983041a 0x1d843a580fd00aa 0x35c02380490fda 0x2d1a02ac79d0c12)) (q (w 0xe0403ac55d049e 0x3763ce86090092 0x35c06e818112b5 0x157402a40dd80aa) (w 0x1a0446f81ec81fb 0xf840918a2b00c2 0x1c00280fd12ca 0x3f606e8b1b0ec2)))) (q (q (q (w 0xe044f2842b06b1 0x182406b80070092 0x37607e80dd0f3a 0x1458d855d0439) (w 0xda43b08055000e 0x2cc51540fd81ba 0x3f44ad883d0246 0x2ce06e83690ec2)) (q (w 0x2cc1c0807501f9 0x1e7430480d700aa 0x2ae42ff40558092 0x10e411b864480eb) (w 0x3c0e58049094a 0x8fc03a8609024e 0xc8a007c76100aa 0x10e40278645098e))) (q (q (w 0x1d609384a5094e 0x1ca007c551001d 0x27444174073824a 0x35e11f82ba8167) (w 0x37602a85ff0ec2 0xc8207ec4391305 0xeba09cc33d0432 0x1cc2838a2705a2)) (q (w 0x3f41bc800f00aa 0x1d843ce804901ba 0xa7409c40fd8c12 0x37400680fd039e) (w 0x3c3b0805500e6 0x3e3b0804900ea 0x3c2ff82bb0ec1 0x262007c23f00aa))))))) (q (q (q (q (q (q (w 0x1cc30489bb0436 0x1d84007836900aa 0x17bc1b886808133 0xf7c524860f162a) (w 0x25c25d83890b9a 0xf3c2a6856d170a 0x1243f68b1b078a 0x25404d8423008e)) (q (w 0x13445a384a70776 0xc7419e8961064a 0x284544842f0a92 0x1cc04c85ff094a) (w 0x2aa2023c76100aa 0x1f345aa88e90b66 0xe0408d8a2b05e6 0x1d2c023883d02a2))) (q (q (w 0x1e7430485490aa2 0x2d1c04d842f0846 0x2a244b0832509a2 0x1294050831d067a) (w 0x15403980990bfe 0xf842bf40478ec2 0x134402480470c8a 0x15404c85ff0ec2)) (q (w 0x4ac18e4047967e 0xda402383371336 0x182402a8073001e 0x112007c0490ec2) (w 0x10fc2578469077a 0xfc451084b90a22 0x11632586310c1e 0x13f44c3866f1359)))) (q (q (q (w 0x11e25d83eb0a1e 0x116c22c81030709 0x2d5400e80b7125a 0x11942488495078e) (w 0x16b402287c9008e 0xcfc1a986bd0bca 0x1f443b08609064a 0x15dc3cb87950e0e)) (q (w 0x18841ed8455001e 0x46a00ec5610c96 0x23da022c58507c2 0x150c02287c907e2) (w 0x18243f3801d0b06 0x115400785770f2e 0x150c4d6401d8c96 0x11542c285830a02))) (q (q (w 0x2c4433f404787b6 0x145a024c3eb07e6 0x15f44d68665079e 0x119434e8adb0a86) (w 0x12425c405589de 0x15dc259804700aa 0x18c41ed8455001e 0x12441a0404789de)) (q (w 0x15dc3cb86090826 0x15cc2484049801e 0x11c3e480490976 0x182454581f3003a) (w 0x51400785770f2e 0x160c2a18044803b 0x140c4b187e6808b 0x1143e4858509fa))))) (q (q (q (q (w 0x1e5c3b08609067a 0x192c22a800f0aee 0x11c394801c808f 0x11ac25a401d8ec2) (w 0xfc41fe87e6808f 0xff41f085068093 0xf6c22a85830b0a 0x15241bf8afa80ab)) (q (w 0xf6c00785770f2e 0x2202039c7610672 0x24c422484bb083e 0x15fc1f089ad0c8a) (w 0x115400785770f2e 0x33c22b409787b6 0xfb4033806b07ba 0x1f244a5846b0972))) (q (q (w 0x1c1c3e88073012e 0x1fac31886210f2a 0x19e0078577003a 0x15241e4844b13c9) (w 0x19c2c18055039e 0x761ed8761003a 0x1444271855b1709 0x9340f3801080ab)) (q (w 0x18433f827503d2 0x1b41b480550fce 0x15dc3f582df0e8e 0x742f78355001e) (w 0x136202ac62b1116 0x14745c284e10712 0x1f9c33f827503d2 0x1541f583f107e6)))) (q (q (q (w 0xda4313885d0c6a 0xb7c3a3846b00da 0xd5400785770fd6 0x160a02ac01d0bde) (w 0x11ac02a84b90092 0xd4c19283db08aa 0x15dc00e85ef0fd6 0x2b7c4404049801e)) (q (w 0xba435080490f92 0x15dc3cb86090fd6 0x742f78355001e 0x24d42918828803b) (w 0x191c07f8a2b05d2 0x34c16980db16aa 0x1d8419b8b3f064a 0x3c2bb85510fd6))) (q (q (w 0x2dfa024c55d168e 0xe541c084a50892 0x15641e80390066 0xeac32385231269) (w 0xba41a885e510ba 0x544515805516aa 0x12416a831512ca 0xcdc59f83250c12)) (q (w 0x5045a385510fd6 0x1e5c0e181e50aba 0x15dc19e8a8b1586 0x1263b08339001e) (w 0xf4c0ac81231455 0xcfc35e8337167e 0x1563b0800f0aee 0x12ec12b841f0cfd)))))) (q (q (q (q (q (w 0x26b45158449003a 0x1f240a88075094a 0x4416983c11636 0x1409383af09ce) (w 0x2d1c0a080550092 0x2cfc19e855d0ab6 0x15dc2a887eb066e 0x463b08369001e)) (q (w 0x2c6a00ec42b0949 0x181c5154049964e 0x148c033c3ab08b2 0x1d845a38647120e) (w 0x15745aa800f0aee 0x17942f4885d1012 0xbd45aa816b06a2 0x2cfc192801105ae))) (q (q (w 0xce419e8a8b066e 0x1fac3b0833f0d7a 0x4600785770aa2 0x362039c2950195) (w 0x70c06982d50626 0x16f40ef82f500e6 0x2a2c00881df0f2e 0xce40078577067a)) (q (w 0x217403340118ec2 0x24d41a885230bca 0x445aa864705d2 0xc9402a855d168e) (w 0x1fac3b08337167e 0x4600785770aa2 0x1eac15a895b0d11 0x2e1202ac4bb0f2e)))) (q (q (q (w 0x1a7402a83890a9a 0x116422e87eb08ca 0x2c3c05c85290666 0x21740718609168e) (w 0x1d1c16e83510bca 0xcfc35e816b0022 0x2cfc192800f0aee 0x153c033c761066e)) (q (w 0x1f2451687e680e7 0x22ac0ee846509c6 0x14942df89350aca 0x236400f801d0b1a) (w 0x2d407f81030202 0xafc515838d06de 0x1cc3f584d1053a 0x1c1c304823f00ce))) (q (q (w 0x2a2c0f987970f2a 0x17942eb8339067a 0xb741a885e91012 0x1af40b580110e8e) (w 0xc940078577067e 0x19e3b08337167e 0x287420a842b13c9 0x12ec20c81a5081e)) (q (w 0x191c23b87c9097a 0x19c07187970c12 0x1d8419f83370022 0x1d6232800f0aee) (w 0x107c20d84151305 0x12f425d8419034a 0x25c2a7869c812f 0x182423280750fd6))))) (q (q (q (q (w 0x4403380e30f2e 0x15dc3b0833f066e 0x10645154075801e 0x24d429288d9016a) (w 0x19c03a80730fd6 0x2cfc19282dd02d6 0x1d8419f86bd066e 0x3c2bb80110e8e)) (q (w 0x195416881ba80cf 0x48c11e88bf017a 0x7642ac8b8480e7 0x175c062883500de) (w 0xd4429285e511b2 0x1af41928159126a 0x443a382df067e 0xcdc59f800f0aee))) (q (q (w 0x1cc51540758ec2 0xce43cb836900ea 0x1d8400785770022 0x149446388d880eb) (w 0xb7c0918325126a 0x3c2bb80110e8e 0x25e3b08337167e 0x54c0b98ad90f91)) (q (w 0x27cc00e40998f2e 0x25ac26185070096 0xcf4241857f0976 0x29c02881308097) (w 0x16842cb8a790b2a 0x207425a83a51662 0x15a4037804b0f92 0x210c06080bb018a)))) (q (q (q (w 0x28ac46c85ab1012 0x14dc2f385e90bda 0x25c29a85250a72 0x1d404c893506a2) (w 0x1f4430487eb05be 0xc943cb87950e0e 0xcfc35e8337167e 0xce419e8a8b03e6)) (q (w 0x1a8400887470ec2 0x12e007857700ce 0x2c6c252838912e9 0x2614205807880a3) (w 0x1444ad850700b6 0x27cc33f89bb007a 0x21741a9825104c6 0x1e5c31886270bde))) (q (q (w 0xcdc59f833f064a 0x4419c833d1516 0x1a84025854f168e 0x1f9c304876100ce) (w 0x1cb2028c00f0aee 0x256c136803d09ce 0x29441f5867f0f56 0x1f9c02884b9123e)) (q (w 0x5cc19c833d1516 0xcdc59f833f0d7a 0x15dc03386a10a9e 0x15345c28761001e) (w 0x15f408940518096 0x9bc074851907b6 0x2a2c3cb805109de 0x1a843b08339067a)))))))) (q (q (q (q (q (q (q (w 0x12c007857700ce 0x48c42d8a2a80a3 0x2e141f7838901fe 0x2d1c0a0854d0576) (w 0x1d1c3cb80e90a9e 0x5cc19e804b0022 0xcdc59f833f0d7a 0x19c35080510ec2)) (q (w 0x2cc203ac00f0aee 0x12e451583f90736 0x12bc2d6884300e6 0x21e42f285ed095a) (w 0x1d43f38259154a 0x1f440b9805106d2 0xc943cb87950e0e 0x1af419b8b3f0672))) (q (q (w 0x443a38761067e 0x152028c00f0aee 0x624515854f00c2 0x125456f84bd0cfe) (w 0x182402580510f92 0x1a843b083370f2e 0x12e007857700ce 0x15643f5846b168d)) (q (w 0x12c00785770a9a 0x1524461864480a3 0x20f42af801d056e 0x261417984a4803b) (w 0x14400e82b50a0e 0x1eac4728317107a 0x2a2c19b87970c12 0x1a840088339067a)))) (q (q (q (w 0x1194007857700ce 0x2c5200ec7610096 0x26ec21b84cf012a 0x15d42a189f3094a) (w 0xc0401e826d041e 0xcf4545854f0402 0x19c35080110672 0x19fc3b0804b08ca)) (q (w 0x3c2bb801d00c2 0xfc41138a2080a3 0x1f9c20e80de80ab 0x222c421820100aa) (w 0xd4403785eb0bda 0xb7c235847508e6 0x18245c280510fd6 0xc943cb87950fa2))) (q (q (w 0x443a38337167e 0x19fc13683db0096 0xcf4545801d00c2 0x1d8419c800f0aee) (w 0x18433f826d03c6 0x15dc19e8a8b003a 0x763b08339001e 0x19144c182370949)) (q (w 0x23942008407062e 0x19fc03087ab11fa 0x743e484bb15be 0xcf454587970c12) (w 0x15dc03386a10672 0x1d840258465001e 0x27ec06681c2803b 0x28ac09189bb02a2))))) (q (q (q (q (w 0xcf45458797003a 0x19c35080110672 0x763b0800f0aee 0x5bc3e48adf0cfd) (w 0x14635e879702e6 0x1e5c56f807307ad 0x14400e83690022 0x2cfc19c80670d42)) (q (w 0x15dc3b0833f066e 0x225202ac609001e 0xda402f8a2b0246 0x1f24235806f003a) (w 0x12c028801100aa 0x15dc19f80670d42 0xcdc59f8609001e 0x3440a440758ec2))) (q (q (w 0xfec1f740958246 0x144008801d0576 0xcdc59f8609067e 0x15dc03386a10ec2) (w 0x16a425b4097801e 0xf1c257889700b6 0x1b4058886b0f56 0x49c0a38345002e)) (q (w 0x1c1c3e880ff024a 0x443a386bd0f2a 0x2cfc028801d06d2 0xf4304833f066e) (w 0x1d8419c833d1516 0x3c2bb80670d42 0x19fc04a8a2b012e 0x17b42d6884300ea)))) (q (q (q (w 0x11cc1a8806f0bca 0xc9416f846b08ea 0x1543e480110e8e 0x19c350804b00a2) (w 0x1d8419f8337167e 0x16e304800f0aee 0x16c03ac54f0fd5 0xc8a04ac00f0aee)) (q (w 0x24e0578093024a 0xdfc2a18adb1305 0x10640d5409786f6 0x2661808b1501ee) (w 0xe04039895b0091 0x1fac04a809706d2 0x2cfc028801d00b6 0x19c350804b08ca))) (q (q (w 0xce419e8a8b0022 0x15dc3cb8337067e 0x1263048761001e 0xf0c20280771659) (w 0x19944d688dd0356 0xbcc01f808f00e6 0x264024837909e6 0x2540a080970126)) (q (w 0x15402d87eb0602 0x14400e80110f2e 0x19c350804b08ca 0x2cfc19c833d1516) (w 0x15dc3b0833f066e 0x241a008c609001e 0x196200ec5af1012 0x15dc5aa864705d2)))))) (q (q (q (q (q (w 0x48c51580ff001e 0x1d9201fcb470ec2 0x15443f5803f05da 0x73c53781e70aba) (w 0xc740938125002e 0x3c2bb87610022 0x79417a82d48093 0x29742c2404b81a6)) (q (w 0x49400b831b0096 0x1faa025c31d024e 0xc742a8855d007e 0x15dc00880490096) (w 0x1263048761001e 0x12e072812f06a1 0x15443f540519246 0x16e43f89c680ab))) (q (q (w 0xc7c52e822f043e 0xa442c280050c12 0xfa033c0110ec2 0x15dc3f580670aba) (w 0x1ce2a88049001e 0x6aa033c55100cd 0x235407c80f7006a 0xb5c2a88583165e)) (q (w 0x124148834f0022 0x1d84331807301a6 0xfac595867e80ef 0xd5425c825100e2) (w 0x159a038c5e90c52 0x25640480938716 0x1fac2c283d900e2 0x14008800f0aee)))) (q (q (q (w 0x15dc3e480770aa2 0x1d843318073001e 0x98c3214071828a 0x23f42ad87e7170a) (w 0x23543f5867f1262 0xf8427e8535098e 0x16142c1804515be 0x15dc3cb860900e2)) (q (w 0x1241488011001e 0x2bfa038c0730ec2 0x12ec33f84c30496 0x1e5c304858515be) (w 0x1cc008800f0aee 0x1243b080670632 0x152039c07108ca 0x1c403987c908d6))) (q (q (w 0x15745a3800f0aee 0x12403381231456 0x49c0da40558ec2 0x12414a8055002e) (w 0x4400785770ec2 0x20ec08c86bc8093 0x2284515872502b2 0x92459f804902a6)) (q (w 0x15dc3cb87610c12 0x13745204049801e 0x15625e84bf089e 0x2d540de840d0fd5) (w 0x1194241848100cf 0x3fc1a780490e8e 0x15dc08c86bd02b2 0x1d840918a2b001e))))) (q (q (q (q (w 0x103c215893080e3 0xe5c4984073943a 0x28b4106407788c6 0x69406a80770856) (w 0x1c44b584bb00e6 0x464091834f0092 0x16140928127002e 0x442c180550ec2)) (q (w 0x182400785770f2e 0x23f413187e680ab 0x2b7c49e83550cfe 0x16b401f82df0bca) (w 0xf844b487eb1262 0x1545a380451106 0x1243a387970c12 0x1af40ac812501fe))) (q (q (w 0x28ac00785770232 0x160c3b085850246 0x8343b0403f8022 0x1a7416e8050808b) (w 0x189c02280e916aa 0x16b41ed85a30bca 0x25a44f287eb0b5e 0x220c1f082bd018a)) (q (w 0x1243a38797168e 0x1af40ac812501fe 0x16140918a2b0232 0x1f2400885830ec2) (w 0x1160078577007e 0x118a009c47b0025 0x138406a851d04ce 0x182445585650d42)))) (q (q (q (w 0x15dc02487470f2e 0x118a028c397001e 0x3fc0a380b10e2a 0x17944c9805080ab) (w 0x1542d785ad1012 0x28ac08c86bd02b2 0x442c185350246 0x5c1cb803f0f92)) (q (w 0x1143b08125024e 0x15dc024874705be 0x24545aa4051801e 0x144232847d0216) (w 0x182400987eb05be 0xd3c02487470f2e 0x46435e815901fe 0x48c515800f0aee))) (q (q (w 0x19a009c0450ec2 0x1824232848508fa 0xd3c02487470f2e 0x46435e815901fe) (w 0x48c515800f0aee 0xbba028c0450ec2 0x22ac15c86a101aa 0x15629a87eb0a92)) (q (w 0x51c35080b105dd 0xae432f85b5122a 0x1442a7854900aa 0x4c166842b0702) (w 0x1243a387970c12 0x494093801701fe 0x48c51586bd02b2 0x442c180910b0a))))))) (q (q (q (q (q (q (w 0xfc3e487610232 0x834022800f0aee 0x1d8400885850092 0x1e401a81a88027) (w 0xb7c03a405180f6 0x19fc02882510a4e 0x60458d83f100c2 0x4c1ea85010fce)) (q (w 0xf6401f87c9008a 0x1243a380110b0a 0x4940938017069e 0x15dc08c86bd02b2) (w 0x1d840918a2b001e 0xc7405082288027 0x443b08013094a 0x63425240138092))) (q (q (w 0x29d402d403f863a 0x4940938017043e 0x1fd41178a5d007e 0xe9c33f403f8ffe) (w 0x28ac00b83e10302 0x48c093820d04e2 0x29bc43e8a25024a 0x73c15982b9063a)) (q (w 0x18243ff88ff007e 0x4c3bc80490022 0x3e3b0800f0aee 0x1b62008c4d314b9) (w 0x9143aa40138fee 0xfe2b08ad708d6 0x4b437887510005 0x39418780430036)))) (q (q (q (w 0x169c1a8808101ce 0x116431085ef0b6a 0xe05b815f10b2 0x2d6200dc3430cb9) (w 0x1162fd872502ce 0x126339857b0cfd 0x12202ac5030ec5 0xfc165405b80be)) (q (w 0x122033cad716b6 0x204c50e8a9100c2 0x1ce2ab800e80e3 0x1c642a884900e1) (w 0x14fc2168479036d 0x70a03ac849001e 0x17ec45e807781f6 0x2d2203dc2d705be))) (q (q (w 0x115c1c480978aa6 0x159c32b885d0133 0xbac087853500f6 0x2d4c03785850afe) (w 0x27c211891107aa 0xe040388a911302 0x1d440987fd10ae 0x1cc399800f16a2)) (q (w 0x20ec25e84651232 0x1242038c8551092 0x212442a80710c92 0x3a038c00f097a) (w 0x15540db40758a96 0x26e007853f085a 0x1a3c5a9878f1179 0x5ec0bb81650bf6))))) (q (q (q (q (w 0x160c32284170092 0x29e26183d510aa 0x3c204852b13c9 0x1a3a05ac3d50702) (w 0x17ec4498179011e 0x2de0a98a550ea6 0x279432b84231611 0x12416b84050ace)) (q (w 0x2d4c022816506b6 0x2d4283823b016e 0x29c29a85410afa 0xed42aa806f08d6) (w 0xf5426183810762 0x2d6c3998153001e 0x23a053c85516a2 0xd24347808f85f6))) (q (q (w 0x54c0228161117a 0x108c4f240b596b6 0x1a3c54b8661080a 0x54c45e8349011e) (w 0x23e1c083b50762 0x108c22c80b11285 0x195c202885d13ca 0x5ec2b3868f0092)) (q (w 0x23c2fd82df02f2 0x1bc23580b516a6 0xe041d883b50aaa 0x21545ad8733001e) (w 0x15fc29a858511be 0xf445e8302811f 0x116405880f501ee 0x1ec2b3865710ba)))) (q (q (q (w 0x1a3c4e98121015e 0x1ee5a887330cc2 0x11405a803d1179 0x11ac0a9807b16a6) (w 0x1ccc330868f16b6 0x48403b403d96a2 0x2d4c45e834905f6 0x1240bd81650bf6)) (q (w 0x108c330868f007a 0x27c253806f0932 0xde41e789810946 0x16142bf8535011e) (w 0x54c00780a711be 0xf65a88b5b0e66 0x1064ef890f0081 0x1cc03a809b0079))) (q (q (w 0x1af201ec15300e2 0x10203bc6b10af6 0x5b4347804190e6 0x56c5a981710092) (w 0x212401e407b82a6 0x9f417d835a807b 0x1fc0778142811f 0x2a4c13b823b16f2)) (q (w 0x16142c18541011e 0x2d4a03fc00f0692 0x54c03f8045128e 0x11603d80770966) (w 0x43c52580eb0295 0x2d4c1a489510ea6 0x1240bd81650bf6 0x1ec03b8153008a)))))) (q (q (q (q (q (w 0x2b8415c88a4808b 0x2d4c1a489510b06 0x1a3c0bc81610bf6 0x3c03d8077008a) (w 0x12fc5ad404582a6 0x54c039803d008a 0x11619f89a4807b 0x54c19b88a10185)) (q (w 0x2aac1a38a6e80f7 0x1ec45087f30186 0x1fe0a984bf008a 0x30c55583f706c1) (w 0xc7409381230fe6 0xf2047c86f02a6 0x55c33a407f80fe 0x27e28686b30d9e))) (q (q (w 0x21540a7875f15be 0x54c19b807b1092 0x14fc4e2407b808a 0x24642c185851092) (w 0x11403d886f011e 0xf403f8153001e 0x1ee39c8424807b 0x4da03fc1d511a1)) (q (w 0x5ac025408f8462 0x29e0b382bc8097 0xe3a05ac55500dd 0xb2426b81dd00da) (w 0x18542dd8429011a 0x2cc41bb886b0b86 0xe8425a84af0876 0x159c00f8b18816f)))) (q (q (q (w 0x7e0218a9f11f6 0x42205dc553001d 0x9bc2b4877b09c6 0x195c1a889f90efe) (w 0x1164310885d0bde 0x15fc26184ba817b 0x93405e84651486 0x2a2422a803d001e)) (q (w 0x1cc0de83250646 0x6dc211831d066e 0x2c422a800f048e 0x152c0a8802d0016) (w 0x1cc22a80e1001e 0xb60a8887102a2 0xa9422380830159 0xb8c46280e5058a))) (q (q (w 0x177c2d384710172 0x2b642e86570c42 0x47a016c1230059 0x48c49b8323067a) (w 0xb622a8073005a 0x8aa05ec5530f8d 0x3060918323147a 0x86c55387270371)) (q (w 0x48c25583230182 0x43c448402d805a 0x3e423280928183 0x24e0668007015e) (w 0x274c09f8493090d 0x724049810f02fa 0x32e060834c8127 0xd542f488090126))))) (q (q (q (q (w 0x3341a782510406 0x32a049c1c916a2 0x32e0e480cd069e 0x12fc24c83ad0065) (w 0x33e07d81ff019a 0x33c03883b10931 0x2c04d80cd01ea 0x232404a85e8819f)) (q (w 0xfc0248a1906d2 0x2bc0678189030a 0x88404980cb0182 0x1c002803d0392) (w 0xb7c005809b019a 0x24e039873316a2 0x210c02b891f00a9 0x232407c85ed1366))) (q (q (w 0x2d6c01f8049015e 0x140c4818502fa 0x8fc5a880cd000e 0x2bc1448a5480ab) (w 0x334003805501e6 0x15e466856680ab 0x17a407c880908ca 0xd2c11c8351015e)) (q (w 0x20943b14095864a 0x2a445a489b90712 0xcc1f381d703d6 0x3e424c82af0762) (w 0x30450180af007e 0x2d44066800708aa 0xa1c4a985668183 0x3cc07c818508ca)))) (q (q (q (w 0x2bc0be8a548197 0xd542f488090196 0xda402a82510466 0xc0c54980950182) (w 0xd3c22a803d0126 0x2c04d80cd000e 0xb43998b5105be 0x202402b405580e6)) (q (w 0x18dc01f40578bd2 0x27f43b1409388ca 0x23241aa836904c6 0x7441c0850500ae) (w 0xd401c80491526 0xf402a80290076 0x1ccc16f800b0136 0xb45a8809300e6))) (q (q (w 0x15c1a8402988aa 0x3c2a08587064a 0xee0c484be8073 0x2ac5a483991521) (w 0x250c14540558e26 0xec5ad805506d2 0x18f43b1803907aa 0x2c1a7803d0702)) (q (w 0x1cc39982df019a 0x3c2a081d30396 0xe600281cf0442 0x115404989330131) (w 0x141c4788a91001e 0x223202ac379039e 0x15446f40578bf2 0x15040db84230072))))))))) (q (q (q (q (q (q (q (w 0x26c16f80930052 0x115401e800f16a2 0x2c01680730e66 0x16da014c00f0a96) (w 0xa3c2f785d11606 0xcb4194865f0eb6 0x1dc48389350656 0x6bc046810f0a6a)) (q (w 0xb1c16284a5036e 0x11642eb80490846 0x2154499810d055a 0x2e401e800f0a3e) (w 0x1cc399868f05ba 0x1d5c005809b16a2 0x1154014802d00ea 0x12c08780768073))) (q (q (w 0x108c2f785a7094a 0x241c33088170cbe 0xb12025c2dd0172 0x17bc2ef8351061a) (w 0x108c22c8621015a 0x2d6c0258535036e 0x1d45a887570072 0xa434780b905ba)) (q (w 0xf4007851f0016 0x1cc016873308aa 0x7043a885f88017 0xa8c1e58443074a) (w 0x15a40d781f5061a 0xb1425a84cd0ace 0x177c3138657058e 0x19c22c862110ba)))) (q (q (q (w 0x89423584b308aa 0xe62fa858e8053 0x5a025c6f10de6 0x12c2bd87070072) (w 0x97c4a18048802f 0x1dc08b88908073 0x12e193832b0de6 0x1563e8857b0eb5)) (q (w 0x17bc1a8802906a9 0x11ac16f84590c42 0x19e2bd87508053 0x110c4b640938f2a) (w 0x12d425c839f0796 0x202442184570ace 0x17942f485ed10ba 0xe400b409588d6))) (q (q (w 0x2541a88355044a 0x24c02a800f0a3e 0x15a426b8096802f 0x217440482c308ae) (w 0x17942f482a50bae 0x5c0258351126a 0x2e405f80c70d1e 0x108c21a80290162)) (q (w 0x5e23582df001e 0xe60db83750a65 0x47403b83290de5 0x24d403d84a5021e) (w 0x11ac00b80390a6a 0x2c22a803d001e 0xb43998b5105be 0x47400a401780e6))))) (q (q (q (q (w 0xe4252807b0a82 0xea00ac849001e 0x25fa01dc18900e2 0xec34787570172) (w 0x5c5ad80150846 0x115401e8b5105be 0x2c01680730e66 0x15a005c00f0a96)) (q (w 0x15a41628443074a 0x1d45a882e30cc2 0x195c25a84b90796 0x188442e85df0c4e) (w 0x24c02a803d11d2 0x1cc01687330172 0x20c27f401588da 0x39416283cd0746))) (q (q (w 0x169c2ef885d01ce 0xf2c21d865f0cae 0x14d440d88170ace 0x147c5a8803905c6) (w 0x15422a803d001e 0x1cc39980b90126 0x152c00bc42308da 0x56016800f002a)) (q (w 0xee17d82f71525 0x9fc1b48b810ec5 0xd7c1b188bd0eb2 0x12c3a9803a8097) (w 0x2d4423585531692 0x61c020804900ea 0xf400780150d1e 0x56016800b0bf6)))) (q (q (q (w 0x63c01dc071097d 0x2c2fd801516b6 0x202c4f1400b805a 0x3fc313885d002b) (w 0x2d4423588210972 0x31401e83eb00ea 0x1cc399800b16a6 0x1d8a016c03b16b6)) (q (w 0x9f413f804916de 0xd7c1b188bd04a2 0x76427188b68083 0xda434787630097) (w 0x2d2450482fb12ba 0x3c2a58b510aa6 0x18b41a3804880af 0x1d8c45d84e31526))) (q (q (w 0x2d242a58b510082 0xd84128800f0aa6 0x16c1b44071917a 0xd8403882730506) (w 0x11ac0208057117a 0x154c2a58b4916a2 0x177c47d4041801e 0x20a431080ad0622)) (q (w 0x3c28f801713c6 0x2d4c0398733007a 0x5e17185610016 0xec5ad802d0081) (w 0xf4039873316a6 0x6c09e402d8016 0xb419b89ab10de 0x11ac40b401b801e)))))) (q (q (q (q (q (w 0x9ac5038a24805b 0x1ffc117801114de 0x23fc2a083371356 0x405b4011801e) (w 0x824309856703f6 0x116c25a84b9095a 0x186c313856313c6 0x16bc2d688090b32)) (q (w 0x64c0248077092e 0x154007851f033a 0x623580c50126 0x11ac03980170e65) (w 0x5e008807516a2 0x17425685890411 0x1bc431384b50972 0x414081810110ba))) (q (q (w 0x106062885908b2 0x108c01c85350001 0x64c02480770082 0x11ac00b868f033a) (w 0x6c22a803d001e 0x24c02a80730e66 0x1d45a8800b16a6 0x14d400e40018022)) (q (w 0xf40078039092e 0xb8c0058b5308aa 0x45ad81a10d1e 0x1ccc03a8b510036) (w 0x2b200bc0730022 0x108c42c8459020a 0x1a3c3ab8077002e 0x45ad81a10336)))) (q (q (q (w 0x2d4c062807516a2 0x1cc00d80110e66 0x115401e800f0a3e 0x11c400140018016) (w 0x204c0308a908007 0x1244bf84650976 0x2154001868f033e 0x10b40148b5b0076)) (q (w 0xf400783730846 0xb7c0058b53018a 0x42fd80730e66 0xf3c40989e48007) (w 0x6543fc84a30976 0x119401f87570076 0xe429f84d50016 0x3c2b084550006))) (q (q (w 0x6bc15188a68023 0x7d404580430042 0xb144f1845b044a 0x21741aa8969058e) (w 0x195c2f785b50bbe 0x4449a85670cbe 0xb7c00180390a6a 0x115401e800f0ac2)) (q (w 0x42fd809300aa 0x1ccc0058b53018a 0x152c5a8400380e6 0x2c2a001c00f0006) (w 0x1a0a008c369026a 0x71a00bc06111ea 0x6e0b4863d04de 0x7840fe81330495))))) (q (q (q (q (w 0xdcc00d87b1002e 0x3c21684350fba 0x160c19e833914d6 0x11741f48a2e802f) (w 0xdc07c861b005e 0x189435385af05ae 0x12841b789691002 0xc8c34180ff024e)) (q (w 0xda400881d900be 0xce453580af002e 0x1f942c18325067a 0x115401e8553093e) (w 0x43bf84230006 0x1d3400586e7018a 0x1d4216843500e6 0x3c295800f08ca))) (q (q (w 0x1f742028b0c8023 0xf0c1ca8624802f 0x20f425383e70702 0x1f7403687b1002e) (w 0xc943878a12802f 0x2a2418e862514d6 0x5c1b4810711c6 0x216431080ff0bde)) (q (w 0x3144f18435085a 0x3c373874d0efe 0x4005803d00e6 0x4421183730006) (w 0x17bc07f88b88023 0x278c062862110b2 0x3c2a58010802f 0x290c42083548023)))) (q (q (q (w 0x6ac341882104c6 0xec41da87cf0fde 0xfac40988c3080a 0x1e843bf86e70fba) (w 0xefc1c0839507ce 0x3fc3d087dd0946 0x761bc89e48037 0xcf418b8a1b14d5)) (q (w 0x1842c283690d06 0x741c0896700da 0x16b42f2801b0f62 0x49404889690c4a) (w 0x91c24f80ff024e 0xe406285410a7e 0x1f74373874d0f42 0x1cc00780110a96))) (q (q (w 0x40058455007a 0xd4c4fb40118006 0xda44f9825104da 0x1614192833d00da) (w 0x51c2d685e512ce 0xd4c3f1401b81fe 0x1b41b489f304a2 0x51c2d685e50036)) (q (w 0x259c2c2832501fe 0x19c450d85e08037 0x31438e86ef00c2 0x161419e83170036) (w 0x49c1ed89e512ce 0x401e8073024a 0x115401c82470a82 0xc00780110ac2))))))) (q (q (q (q (q (q (w 0x24d457980128037 0xf3c2c28111064a 0x128c1bc89670776 0x1b4c36782df13ca) (w 0x1cc2a9801b0d96 0xf6c000800b007a 0xe429f84d50a6a 0x3c008856108aa)) (q (w 0x6e46986ca8027 0x217400ec18b08ad 0x1dc456f87e28053 0x1dd4238846b0d22) (w 0x177c32b801e805f 0x116442c862110ba 0x3c28f8769005e 0x772017c0c50616))) (q (q (w 0x2a7c22e85c10712 0x175c42e8593037e 0x17940d980890ba6 0xc74192835111b2) (w 0x25a4021806b01fe 0xde062830b00da 0x17c42dc84cb0881 0xf1c03681dd0b7e)) (q (w 0xc94151886f0702 0xd44012838903ea 0x2a7c47d845d06aa 0x20242cc861b0bca) (w 0x31401b85af0b5a 0x9600b846f08ce 0x1e240308adf0ced 0x11ac012878d0d26)))) (q (q (q (w 0x147c017801708e2 0x440018001007a 0x4c216842306e6 0x2b7c48e4025801e) (w 0x1d0c22a8867147e 0xbc4998456805f 0x2b7c38c402f8ac2 0xba01dc867147e)) (q (w 0x1cc01287350316 0x44000800b007a 0x3c009842306e6 0x3c499801c804b) (w 0x4c2118011007a 0xec00080730e6a 0x442b0845500e6 0x941be801306e6))) (q (q (w 0x3c2958644803b 0xbe01283790026 0xda01dc3890179 0x1e2422e86210b6a) (w 0xbc51687710076 0xc000803d0a3e 0x4c216842306e6 0x314012837d001e)) (q (w 0x442358465003a 0x7c00b8768804b 0x188442e85df0cae 0x31401289e310b2) (w 0xf4007851f003a 0x44001830b0002 0x20da00ec0130846 0x43442e84570aa6))))) (q (q (q (q (w 0x7e367842307b6 0x166c27185530dbd 0x1b8c33683eb04c6 0x1b645168adf0976) (w 0x1194238846b0d0e 0x7436e86cf003e 0x44000800b007a 0x3c009842d06e6)) (q (w 0x7e2b086ea803b 0x1bbc28d83d900a1 0x1b41b4810704ea 0x10b421a8373082e) (w 0xa431340258e86 0x114012874914a2 0x6c00f8adf0e7e 0xf400184230016))) (q (q (w 0x15840de8743001e 0xb7c00983730002 0x219c0398011003a 0xb7c3a1801f15be) (w 0x6f4009837308aa 0x4400e801b0ac2 0x7e039800b0002 0x41c52c82750305)) (q (w 0x1b452883690ef6 0x216442e80ff0c4e 0x2b7c3b8846b13c6 0x1cd43f180c50eea) (w 0x740de801b003e 0x4c1b98423086a 0x2c01e8073001e 0x442b080030002)))) (q (q (q (w 0x23f429084ba8027 0x1a4441e893c803b 0x278c42c80ad01fe 0x1194062876b0eea) (w 0xefc3918856803f 0x108c01c84a30a7e 0x147c022801d003e 0x2c22a803d001e)) (q (w 0x442b080030616 0x1dac3ba80730e6a 0x7e00080130eda 0x159c2b182e1016d) (w 0x16b440485990c4e 0x25a442d80190b5e 0x14d435980ff0bb2 0xe451b84a500f6))) (q (q (w 0x115401e851f0846 0x3143b987690ac2 0x4423580730e6a 0x3c0008003157a) (w 0x23c441e89da804b 0x1d741e1877b0bb2 0x217407f8627094e 0x2af401289e310b2)) (q (w 0x1dd4001803d001e 0x1cc39a80c50ed6 0x11ac33a80130eda 0x44000801f0ee2) (w 0x6f42328810803f 0x3fc56f801d12d2 0xe425287710a6a 0xf40078423004a)))))) (q (q (q (q (q (w 0x1cd4008856108aa 0x1db43b5877500e6 0x9600f80010026 0xf0c20589cb0bb1) (w 0x3fc41e84a713b6 0x1dac3ba803d10b2 0x7c0398735018a 0x4c3b68003157a)) (q (w 0x7e012800f0002 0x1194235801d0ee1 0x1dd43b5876d003e 0x4c0088001001e) (w 0x166c2a98802803f 0xfac202867d04c6 0x3c47882f11396 0x11ac0008619007a))) (q (q (w 0x1154008856100e6 0x276c21683c30dee 0x7c41e84a5094e 0x119400e8003157a) (w 0x44235800f1092 0xa626b838e804b 0xa3c014808d08b9 0x17dc32985cf0882)) (q (w 0x7d40e085970b1e 0xd441aa82a3065a 0x64404861b0bca 0x1bdc35c85af0b5a) (w 0x4644b48b071002 0x31401280ff024e 0x1f0c38088670c32 0xf428f8073003a)))) (q (q (q (w 0x1584185800108aa 0x11ac232801f0026 0x2af4424801108de 0x166a012c00f0006) (w 0x19e43d682630f52 0x2b7c30683eb121a 0x1e9434b8afd0976 0x11ac42a80250f06)) (q (w 0x1cc007846508e2 0x4c0088561007a 0x42c3204025803e 0x24d2014c0c512fe) (w 0x10c29a85d30546 0x108c47d80210072 0x24cc4bf85d708b6 0x3c28f80a7021a))) (q (q (w 0xc1858455007a 0x8606280110ac2 0x1cc39d8afd0051 0x4c0088561007a) (w 0x25a2014c025003e 0x14d407f8567102a 0x5c2118039094a 0xc22a803d001e)) (q (w 0x9400f80110ac2 0x2cc42f789a8802f 0xb432f832b07f2 0xb62b389351036) (w 0x165c32f832d0cb5 0xfe42fe82a7134e 0x11c25c83cb095a 0x207c29a8168805f))))) (q (q (q (w 0x138c01786291012 0xf4007851f0e8a 0x11436182e705ca 0x1bb439b85610006) (w 0xb7c03987490e82 0xa401285530022 0xe2017c01f001e 0x1154007853f085a)) (q (w 0xf9201bc0110ac2 0xb201dc57f07aa 0x9401e8749005e 0x1abc3a086ed0e6e) (w 0x29c01d8535008a 0x4400f883d01fe 0xa41df80730006 0x212401b83bf1362))) (w 0x1dc8550052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953469015),(1,12483706967),(4,1026919682631073927),(5,11946680407),(7,242),(8,11946360919),(9,11946090575),(10,12618266549144298905631),(11,801688566186303519),(13,7084369466306188484638),(14,8966144564247437893826),(15,97862373867551),(16,3610509096417196761499921757429791),(17,846849518089030855946956030024),(18,97862508273695),(20,113261643751455),(21,569517707961641409315949715604),(22,11053899729360715260880707850631421740472290508829),(23,8855238849446409609247),(27,14295646295),(28,9150684072474041794738),(29,923335786656096287),(30,1458209),(34,12550815901),(35,12987052816778924843040),(37,36574175471421784959868953),(38,1035945575932190859),(41,783720353943920781),(44,963870386016215063),(51,12483125315),(55,14362787926),(57,183),(58,249),(63,1026919682832433320),(64,708186330525489717430808944659),(66,8892357587951122882713),(67,103375628089503363965288518),(71,9187320823554715820205),(73,1523779),(79,864778000343892001),(84,614091710621447785877566193858),(86,849263441162063704976221536281),(89,279794095989347741577211330592),(90,16308944982),(93,231),(97,1008911880251736097),(100,11843318655411645177888),(107,12550561839),(118,931005871429744064899861381174),(120,15054083459546891345990),(133,10588976082247068614688),(134,15200662100674456518688),(136,614091105752709608941368705218),(138,134156593545422),(148,6973675491067398676618),(157,708166386717913395039578611738),(170,106115422871725),(191,133603616317619),(211,133603616317621),(221,58639802117304089702383750),(222,1116998272919207993),(226,114363102503110),(237,7600770210677578539041),(247,1035927981531660455),(248,8486344547104015343750),(251,239478555724302879372056982676053456799775627191435274),(264,106115422740633),(266,2170465435547780508135207559380998),(267,1008911880251703329),(271,95669055742090),(273,8412728724088966873233),(278,62870636657595015985447048),(288,10671538315),(289,11142342363015744405542),(292,1581239),(301,133606502006963),(308,72846193157825370428661928),(316,1117025214175510701),(322,8855504605810728960144),(331,1482931),(332,8965991420966902775942),(333,837769598330101906),(344,71636418373601597629653014),(359,8486466157489234174016),(380,123709018054809),(382,36572404367797585294180384),(388,1116994424628682904),(407,247606446115881701997610811420),(410,11437274089914821189654),(413,2398324453952576544793),(427,16712081601),(436,1425454),(443,14794739153262386675778),(473,111611974221965),(476,12617969311017995788313),(482,113263389532298),(486,12618009843414642122777),(506,289712427268365146958739079202),(523,8892357580805304238225),(600,30226576963107594317611036),(612,1884387),(634,963870386419859479),(669,1675403390463148084),(696,188030850195478),(715,15089887040847405711394),(716,3449143),(718,3514655),(721,3449113),(722,3514649),(726,3383583),(730,3547423),(732,14499591248083033849922),(733,3187015),(738,3383599),(745,282270278373146871828672757766),(747,3383607),(748,864771402066083904),(751,3547447),(753,118208171548817),(759,3547457),(764,14942313105852063088706),(766,15052993570294320398402),(769,34155991763778153507848224),(777,3187027),(780,9150593972441799458873),(781,3449175),(783,3514711),(791,4316799350066922192914),(795,123709554942105),(799,11142297321521979711530),(802,16376529100),(806,1026919683100868776),(807,1801504180029521972),(814,16308994229),(819,2941271),(853,13960339661),(854,1008911880251637793),(887,819735405792378934),(897,8412728721340187803801),(905,299615645461891771489036132384),(907,927841589400092719),(911,12550750365),(916,16711639221),(937,12953428128),(943,864778000343957537),(994,8486466127797655748697),(1008,8855473083357954695207),(1018,8929070911221921120426),(1023,15839273147),(1024,16926990787607296603275286),(1028,3449209),(1029,1261651),(1033,8412728724089973891266),(1037,36574286124865180886564896),(1041,3088695),(1043,8855148803293056737310),(1045,8412692695292820684994),(1046,871613158451873708387380494358),(1047,11806425149669892284448),(1050,11437526296992653131814),(1051,8486430102296889712670),(1054,13893214362),(1057,3514721),(1060,195),(1062,1445722008624758840),(1063,2629943),(1066,229),(1070,3383639),(1075,9150593984536427307062),(1077,14315123807345938333762),(1078,13892796555),(1079,1876156),(1083,869297544769192109),(1085,12550660246),(1094,222109201236019),(1104,12550668447),(1106,74960522106096258303393944),(1121,8892357580805304344770),(1122,13872496542762075086873),(1127,1450157),(1131,279794095952431733781381193750),(1132,19647258430258388293386262),(1138,11745444009),(1141,10738720791),(1144,132505044328583),(1149,11437373169657520209951),(1151,16376144059),(1157,869295894964723857),(1164,15101141152),(1171,819734300642893855),(1172,819750799357165599),(1177,12655011418502538395680),(1178,36574286084320138514333728),(1182,8412728726838417309849),(1183,103366643761311),(1186,10738720925),(1191,12618036865563303231567),(1194,1085473625619234989),(1195,599219805427547978290001461420),(1203,15906521293),(1204,10551929453568162258970),(1207,13208413754460270772294),(1213,16309387477),(1215,299608089085196348100224221206),(1221,130305953980587),(1222,927847086958313519),(1223,12953542773),(1229,106115422830746),(1231,1117022464121471155),(1235,123616834470152191827386402),(1242,1103514961828012178),(1243,133605831123131),(1247,12987052816778589241376),(1258,963870386017198219),(1260,8486511180284925698087),(1261,8966144552701491953818),(1264,113260302041135),(1265,12617969311018801094687),(1266,14094549196),(1267,9150620988537844391975),(1272,74960522106096258035064984),(1289,96768768680071),(1294,8412728724089973784721),(1298,106115422945456),(1300,16711401502),(1302,8892357587952599728322),(1313,1117015867252736089),(1314,7896134288640320413774),(1329,7084252339176946802713),(1335,846779546229653676),(1339,9150548930945954291766),(1340,123615100178952994481725446),(1341,13557522589),(1351,8486430115490425069607),(1357,1116979578671136815),(1362,11806425149670160719904),(1366,11812552750),(1374,16308986003),(1375,13960339595),(1382,15101190349),(1390,10671595553),(1391,1026944423118971025),(1392,16712097980),(1398,14942159963120948469778),(1399,16309199036),(1409,11806208971389213605905),(1411,26296202859679909463449626),(1415,26296534923593984359268377),(1424,16174768301),(1432,123314123386407213708361757),(1433,11843201539279130247199),(1447,8412584595156056244392),(1456,132504104665261),(1458,711652310518341665),(1466,927847080649941023),(1470,34155991763778151293124625),(1473,97318457401482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x230c55f88f10ddd 0xb201fc8551092 0x1d2401786450a6a 0x1bb43a086af007e) (w 0x4401e80730e6e 0x3c55e8025003e 0xec1c08003008a 0xa44248855006e)) (q (w 0x25fc1b58020805b 0xf401680c505be 0x86012801f0022 0x7c00882df002d) (w 0x3fc49e813a802f 0x212425184a5077e 0x1640e2893c805b 0x108c22b84590706))) (q (q (w 0x1154499810b005a 0x1aac49e402d9092 0x74409802d037a 0x8442a80170e7e) (w 0x3c01280291092 0x4005803d00e6 0x7c01b80110ac2 0xd444278834802f)) (q (w 0x8c19582a509ae 0x194421180870a76 0x12c401c85bb0c26 0xe9429a886b0bf2) (w 0x15a42b383cb0886 0x18c432f80470972 0xf4007851f0c42 0x1b2c009856108aa)))) (q (q (q (w 0x6c36d86d10d9e 0x1cc0058001002e 0xffa00fc01108d6 0x269c2cb86111606) (w 0x12b41e58b310b72 0xfe405486e28043 0x12e41f58021073a 0x1b4c36e8561008e)) (q (w 0x11ac36d86d10d8a 0x135c31788348043 0xe8422c8023017e 0xe430280f10846) (w 0x159c0fc85350b2e 0x18a442e88090ad2 0x3c19580210c4e 0x1584001830b08aa))) (q (q (w 0x1b6c36286cb006e 0x8942ef846b0026 0x7c2f7835106aa 0x4400b801b0d9e) (w 0xf4039800b0002 0x1b74566882a8003 0x436c801d0da6 0x1b4c36a80450d52)) (q (w 0x4c01b80170dba 0x6001800b001e 0xe0078073016a 0x2e19b886f169d) (w 0x30a008c2970c99 0x145a009c153027e 0x9a200bc51b040e 0x175c086401b84de))))) (q (q (q (q (w 0x1a7a00fc83505be 0x253c22c87450172 0xcdc19f875e8043 0x9653b80ec8047) (w 0x1daa014c28d0005 0x1db2016c6b502b2 0xa4c001402f83b6 0x5cc3484037801e)) (q (w 0x1ae201cc6850d36 0x2c1c36c403b82d6 0x2e0c116403d8e7e 0x25ec4618016807f) (w 0x23941b44017839a 0x12612c86028083 0x1aea002c00503e1 0x1463ba86dd02b2))) (q (q (w 0xb1a02ac0c9105d 0x11c41dc405785c6 0x186c313882c80b3 0x3a02dc5af0b5a) (w 0x2b745b2405d8aaa 0xe61a780390d36 0x9340ff81a70015 0x17e19b835d02aa)) (q (w 0x9ac132865d0015 0x2e007833700be 0xd7c1b0808f1149 0x17e0e783370492) (w 0x1ffc570828513e1 0x1860e483370492 0x3c005805f0346 0x1ae0d0875280bf)))) (q (q (q (w 0x17c1ab830912a9 0x24a202fc24900d6 0x206c5908827160e 0x1bc014803d08d6) (w 0x54c108805f0016 0x92416b8753033a 0x266c11787fe807b 0x2a6c4c7803d01fe)) (q (w 0x844005836905fe 0x96a01ec753033a 0xf443b8a25046a 0x18201ec00f066e) (w 0x2c5128b6104ee 0xc1a02fc00f007a 0x17c0e481cf0a96 0xf6124800f007a))) (q (q (w 0xf419b800b14dd 0x26d4006821e80bf 0x23fc39487f500be 0x2c19b82490a96) (w 0x2e43a4405f807a 0x5fc53740618d46 0x2c19b82490abe 0x51a02fc05f007a)) (q (w 0x4202dc0ff00b6 0xf4537886f0396 0x29bc4ab83370016 0x2c19b82490aa6) (w 0x1b7a005c05f007a 0x28425240118176 0xc14b829b013a 0x17e141890a807b)))))) (q (q (q (q (q (w 0xc035c299001d 0x30a003c00d000e 0x88a006c153097a 0x27c02881530da6) (w 0x1d7c061800d091a 0x1c4016822280e3 0x1440a9800d091a 0x36061875f013e)) (q (w 0x19a2016c0390d21 0x1a1a01cc66d02be 0xe601c817502c6 0x3a028c431001d) (w 0x14c40074071885a 0x1ee297800e80ef 0x3a041c9b7001d 0x74007408793b6))) (q (q (w 0x22628f800e803b 0x3a045caef001d 0x144252400f802e 0xf542c240178246) (w 0x9e2028c33f05f2 0x140c2c282310176 0x5e401d408d80ea 0xec53187708077)) (q (w 0x29143d2402d805a 0x23e42a83808077 0x24f2048c8550e05 0x2154004409590aa) (w 0x25e42a864c8013 0x2872043c855010d 0x2154516409990aa 0x27642a88c28137)))) (q (q (q (w 0x44204fc85515bd 0x215420b40a190aa 0x1fe42a807e814f 0x72042c8550109) (w 0x215400d401d90aa 0x15e05c80568037 0x2a63c280c50ae1 0x178c0c288eb0ae1)) (q (w 0xb7402f87688157 0x1b4433b80ab0d26 0x187c16b806d00c6 0x1c6c0ec84df0c72) (w 0x2ec3c8836706da 0x234509800880bf 0xc01b806b0036 0x2ec160800506ca))) (q (q (w 0xb7c3b440058126 0x147403a827f0f3e 0x140404e808f09e2 0x17c3c0800f0106) (w 0xa3404682c3012e 0x18ec2ef8003006e 0x1c6c03381d909be 0x1e443ca84c9000a)) (q (w 0xdb41b283670176 0x2603b84a4800b 0x1e22005c05d0015 0x11ac36886930c6e) (w 0x115c054805908ca 0x199c3c2836b06ce 0xd9c03a879f12de 0x1e44002879906da))))) (q (q (q (q (w 0x1cda002c0bb00ba 0x1082002c00500e6 0x24402884bf010a 0x1b3a007c919013e) (w 0xe4348867502ba 0xe641185668037 0x852028c1d900ad 0x14258405f800a)) (q (w 0x19e002837680c7 0x29e203bc0050bf9 0x145764085800a 0x24e00285d28123) (w 0xf8a002c00503ed 0x17402640318062 0xba026c0bb10da 0x202c22c402f80da))) (q (q (w 0xd5204bc5e510ba 0x19c32740a9909a 0x29405183a90796 0x12e425a88c50ad2) (w 0x210c32b80e501ce 0xb142ee85d70b4a 0xb8c0018089051a 0x1794002406788ee)) (q (w 0x1a42002c5a50b3a 0x90c38540a380b2 0x26425f40a5835e 0xf4432240998332) (w 0x1292055c07b0afe 0xc9405ac58300f6 0xf6039803c816f 0xb2416382a10125)))) (q (q (q (w 0x10e02181d900d2 0x1a62da85df028e 0x14631085df00a1 0x7ba010c4230041) (w 0x8fc10f4093847e 0x2fe11f81ba817b 0xda2029c23f00a5 0x8fc01f407f80fe)) (q (w 0x28e16780a2807f 0x544060c18513a9 0x84c129863e8187 0x326185803c818f) (w 0x267a005c00b0079 0x29ec02284a51316 0x11601e8119067e 0xf2035c06b0079))) (q (q (w 0x46401e40cb824e 0x33e091803c819b 0xf2068c3190079 0xc7c01e40d3862a) (w 0x36619f803c81ab 0xf206dc3130079 0x24fc01e40838106 0x37e38f803c81bb)) (q (w 0xf2070c0c9065d 0x228401e40bf817e 0x35e06b803c81c7 0xf2056c0c90159) (w 0x8c01e4037806e 0x1e003803c8047 0xf2072c87b0079 0x3c01e4017802e))))))) (q (q (q (q (q (q (w 0xf60648042801f 0x1fa021c0c900d1 0x36c05a40418082 0x2ab2034c00301a2) (w 0x1a401b8041119e 0x16605680588083 0x2792034c0710949 0x160c2c2807b12ce)) (q (w 0x1ee06580cd0252 0x1dfa012c0250e91 0x2754120407f8146 0x2d619280d48147) (w 0x102064cb3306a1 0x29437a40cb931a 0x1c5c02040a58362 0x11c4171803881a3))) (q (q (w 0x1b4020403980ae 0x11602280de80af 0x1040a680c3017d 0x544060814c817f) (w 0x2a3c19a86968183 0x1b9c05683cc8187 0x1a1c36c86cb106e 0x8c045809881ab)) (q (w 0x1cea00dc00d0036 0x1fa011c69705ba 0x146348877700a2 0x12014c02911ad) (w 0x30c2ee85d700ca 0x1a5c39d80230076 0x13d402b87a70df6 0x85c02080bb00ba)))) (q (q (q (w 0x2ec06a40058196 0x1402e806f1452 0x2362002c089042e 0x4146807b016e) (w 0x32c02b873b0046 0xbc02e84f500de 0x20dc02c40238082 0x1bc51486e70176)) (q (w 0x1b2c343808900ba 0x1cc00280230036 0x54c4a2802c800b 0x1dfc05d80508047) (w 0x10402e806f00ea 0xa2016c0730e6a 0x1a6c39f80298172 0x1a5c014873a805f))) (q (q (w 0x1afa014c02f00aa 0x1fbc3ea804500ce 0x1d243e586a300c2 0x1bc0118a430052) (w 0x10403a81bd00ba 0x2f2014c02d000a 0x129c19280dd009e 0xa340678041161e)) (q (w 0x76400f402f8002 0x10401786a70d3e 0x1bc0468001051a 0x17401180bb1486) (w 0x14016802900ea 0x21740108114805f 0xd4449a85e50a6a 0x394013803e8043))))) (q (q (q (q (w 0x6b406080bf014e 0x8419280e301ba 0x2ec26480450106 0x35c017873b0e9a) (w 0x6f4014802d019e 0x10403a8a4300de 0x86002805d0046 0x129403780ab0001)) (q (w 0x140678017094e 0xde405183c48047 0x5c253809b093a 0x1d401180cf00d2) (w 0x160398021000a 0x1dec3bb804b0efd 0x223200bc6910e6a 0x116421e80810122))) (q (q (w 0x1f1405486df0d3e 0xb1416389e703b2 0x20242d180a5004a 0x16b42e285d710ba) (w 0x96441785e50bd2 0x1bc0de801709ea 0x10f415583f48043 0xe4129825513c6)) (q (w 0xcec0648471015a 0x1f5438587ef0fc2 0x8437187490d46 0x2ec03a81bd002e) (w 0x1cc02e806f0082 0x23c403540178112 0x274050804d0002 0x132400b806f0106)))) (q (q (q (w 0x17400280730176 0x6c10b400580ea 0x33c0044005800a 0x17403780010013) (w 0x60058073000a 0x16642ce803d12d1 0x22402085c70b96 0x2144b44005818a)) (q (w 0x177403180770b3a 0x6421d83870796 0x116c02389bf0592 0x18c414685d913c6) (w 0xc003804d0c42 0x2dd423581d90086 0x1dcc3b8877f0eee 0x31404480410dea))) (q (q (w 0x6e235801e802f 0x1b454787b10f4a 0x7e0208003051a 0x2a94070810100bd) (w 0x1794063824312d2 0x17742eb80050b3a 0x2cc16482db05b2 0x1c443f587ef13ce)) (q (w 0x31402087db0fca 0x52002c003051a 0x2c1c2ee80ff0c3e 0x1416f846b11f6) (w 0x282002c003051a 0x56041809d11e2 0xc0358019000a 0x1f2a002c04d0992)))))) (q (q (q (q (w 0x20f4059808711e2 0xc07f828d00d6 0x144ec86191002 0x31400b801f009a) (w 0x2ec020805d00de 0x5e068800580ea 0x10404b80b51549 0x6441d9401980b6)) (q (w 0x7f40e4807900fa 0xd402080930062 0x37c057401f8002 0x403884990056) (w 0xefc041808e8043 0xcc1ca80210946 0xfc00f80190162 0xb5c1f58671006a))) (q (q (w 0x138c389804916fa 0x1cfc26480010082 0x219c03787450e9a 0x1ac003803700ba) (w 0x1d22003c04d0006 0xc0358007002a 0x1d439a80bb0992 0x1600b804d000a)) (q (w 0x76402e801b00dd 0xc14680bb0dbe 0x1b9c36786cb0082 0x1cc03a80050db2) (w 0x4c02980de800b 0x3402080d9019a 0x1612002c0050d5a 0x25441e82b101a6)))) (q (q (w 0x3144f0801d08ca 0x404f80030082 0x249c002805d00de 0x14000809f0082) (w 0xbf40ec8010800f 0x19b403a82570dce 0x1c36786cb013e 0x40208003051a)) (w 0x3c0064007800a 0x14000800702a6 0x2c001800900e6 0x1092)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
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
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2575636 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1000 82),Z2039,Z3644⟩,⟨(R u1 Z411 1),Z1227,Z2255,Z3915⟩,⟨Z619,Z1440,(R u126 Z2793 126),Z3999⟩,⟨Z806,(R u98 (R Z1745 u66 66) 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1074 u117 117),Z2060,Z3724⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u109 Z2320 109),(R Z3935 u117 117)⟩,⟨(R u109 Z659 109),(R Z1498 u125 125),(R u61 Z2917 61),Z4023⟩,⟨Z822,(R u34 Z1802 34),Z3420,Z4100⟩⟩,⟨⟨Z194,(R u7 Z1135 7),(R u34 Z2131 34),Z3823⟩,⟨Z529,Z1341,(R (R Z2486 u111 111) u128 128),Z3958⟩,⟨(R Z722 u110 110),Z1538,(R u126 Z2998 126),Z4042⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1887 109),Z3505,Z4122⟩⟩,⟨⟨(R u7 Z309 7),Z1200,(R u123 Z2212 123),Z3866⟩,⟨Z562,Z1403,Z2647,(R Z3976 u117 117)⟩,⟨Z784,(R (R Z1656 u95 95) u128 128),Z3071,(R Z4060 u117 117)⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),Z3602,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1010 82),Z2043,Z3680⟩,⟨(R u1 Z423 1),Z1233,Z2259,Z3921⟩,⟨Z645,Z1445,Z2859,(R Z4008 u117 117)⟩,⟨Z810,Z1763,Z3317,Z4085⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R Z2089 u45 45),Z3760⟩,⟨Z491,(R u18 Z1305 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3940⟩,⟨Z665,Z1503,(R u61 Z2931 61),Z4028⟩,⟨Z826,(R u34 Z1815 34),Z3445,Z4108⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3831⟩,⟨Z539,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨(R (R Z771 u71 71) u95 95),(R u126 Z1542 126),Z3015,Z4046⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3540,(R Z4136 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z1212,Z2228,Z3895⟩,⟨Z593,Z1413,Z2656,Z3981⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u64 64),Z4065⟩,⟨Z961,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3616,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1023,Z2047,Z3690⟩,⟨(R u65 Z437 65),Z1262,Z2266,Z3925⟩,⟨Z650,(R u61 Z1466 61),(R (R Z2884 u55 55) u64 64),Z4013⟩,⟨Z814,Z1777,Z3324,Z4091⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),(R u109 Z2102 109),Z3764⟩,⟨Z512,(R u82 Z1322 82),(R (R Z2354 u45 45) u62 62),Z3945⟩,⟨Z692,Z1527,(R u123 Z2954 123),Z4032⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z3464,Z4112⟩⟩,⟨⟨Z255,Z1182,(R u98 Z2158 98),Z3848⟩,⟨Z545,(R u123 Z1382 123),(R u98 (R u82 Z2583 82) 98),Z3967⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R u127 (R u123 Z3051 123) 127),Z4051⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3559,(R Z4143 u117 117)⟩⟩,⟨⟨(R u7 Z363 7),Z1216,Z2233,Z3901⟩,⟨Z607,Z1426,Z2692,Z3985⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),(R u123 Z3106 123),Z4070⟩,⟨Z967,Z2019,Z3620,Z4165⟩⟩⟩,⟨⟨⟨Z88,Z1057,Z2054,Z3716⟩,⟨(R u65 Z446 65),Z1280,Z2270,Z3929⟩,⟨(R u109 Z654 109),Z1490,(R (R Z2907 u119 119) u128 128),Z4019⟩,⟨Z818,Z1791,Z3333,Z4095⟩⟩,⟨⟨Z175,(R u82 Z1120 82),Z2117,Z3791⟩,⟨Z522,(R u82 Z1329 82),(R (R Z2460 u47 47) u64 64),Z3952⟩,⟨Z718,(R u126 Z1533 126),Z2969,Z4037⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z3493,Z4118⟩⟩,⟨⟨(R Z296 u66 66),Z1191,(R (R Z2193 u47 47) u59 59),Z3860⟩,⟨Z551,Z1395,(R (R Z2615 u55 55) u59 59),Z3972⟩,⟨Z780,Z1649,(R u127 (R u123 Z3061 123) 127),Z4056⟩,⟨Z935,(R u98 Z1950 98),Z3575,Z4148⟩⟩,⟨⟨(R Z402 u71 71),Z1223,Z2250,Z3906⟩,⟨Z615,Z1433,(R u61 Z2709 61),Z3992⟩,⟨Z796,(R u98 Z1735 98),(R u63 (R u61 Z3137 61) 63),(R Z4074 u117 117)⟩,⟨(R u18 Z983 18),Z2028,Z3637,(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1007 82),Z2040,Z3649⟩,⟨(R u1 Z414 1),Z1228,Z2256,Z3916⟩,⟨Z620,Z1442,(R u126 Z2794 126),Z4000⟩,⟨Z807,Z1746,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4080⟩⟩,⟨⟨(R u1 Z103 1),(R Z1075 u117 117),Z2064,Z3745⟩,⟨Z471,(R u18 Z1293 18),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3936⟩,⟨(R u109 Z660 109),(R (R Z1499 u95 95) u125 125),(R u61 Z2918 61),Z4025⟩,⟨Z823,(R u34 Z1803 34),Z3434,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3828⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),Z2513,Z3959⟩,⟨(R Z723 u110 110),(R u126 Z1539 126),(R u126 Z3003 126),Z4043⟩,⟨(R u82 Z901 82),(R u109 Z1893 109),Z3506,Z4133⟩⟩,⟨⟨(R u7 Z310 7),Z1202,(R Z2218 u111 111),Z3868⟩,⟨Z565,Z1404,Z2652,Z3977⟩,⟨Z785,(R (R Z1657 u95 95) u128 128),(R (R Z3092 u59 59) u64 64),Z4061⟩,⟨Z950,(R (R Z2006 u71 71) u111 111),Z3613,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1011 82),Z2044,Z3683⟩,⟨(R u1 Z424 1),Z1234,Z2261,Z3922⟩,⟨Z646,Z1447,(R (R Z2880 u55 55) u64 64),Z4009⟩,⟨Z811,Z1764,Z3318,Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),(R u109 Z2091 109),Z3761⟩,⟨Z497,(R u18 Z1306 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3942⟩,⟨Z671,Z1512,(R u123 Z2941 123),(R Z4029 u117 117)⟩,⟨Z827,(R u98 Z1826 98),Z3452,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3832⟩,⟨Z541,Z1369,(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨(R (R Z773 u95 95) u111 111),(R u126 Z1546 126),(R u127 (R u123 Z3045 123) 127),Z4047⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3542,Z4137⟩⟩,⟨⟨(R u7 Z318 7),Z1213,Z2229,Z3896⟩,⟨Z594,Z1421,Z2671,Z3982⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R u123 Z3099 123),Z4066⟩,⟨Z962,Z2011,Z3617,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1027,Z2051,Z3697⟩,⟨(R u65 Z440 65),Z1268,Z2267,Z3926⟩,⟨(R u109 Z651 109),Z1478,Z2897,Z4014⟩,⟨Z815,Z1778,Z3325,Z4092⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1114 82),(R u109 Z2103 109),Z3774⟩,⟨Z513,(R u82 Z1323 82),Z2435,Z3946⟩,⟨Z703,Z1528,(R Z2963 u125 125),Z4034⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z3465,Z4115⟩⟩,⟨⟨Z275,Z1184,(R u98 Z2163 98),Z3849⟩,⟨Z546,(R u123 Z1383 123),(R u98 (R u82 Z2586 82) 98),Z3968⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R u127 (R u123 Z3055 123) 127),Z4052⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3560,(R Z4144 u117 117)⟩⟩,⟨⟨Z391,Z1217,Z2235,Z3902⟩,⟨Z612,Z1427,Z2693,Z3986⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z3111,Z4071⟩,⟨Z970,Z2020,Z3632,Z970⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1063,Z2055,Z3719⟩,⟨(R u65 Z447 65),Z1282,Z2272,Z3931⟩,⟨Z656,(R (R Z1495 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),Z4020⟩,⟨Z819,Z1796,Z3335,Z4097⟩⟩,⟨⟨Z176,(R u82 Z1121 82),(R u34 Z2122 34),Z3792⟩,⟨Z524,(R u82 Z1331 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3954⟩,⟨(R Z719 u110 110),Z1534,(R Z2990 u62 62),Z4038⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z3495,(R Z4119 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1192,(R (R Z2195 u47 47) u59 59),Z3861⟩,⟨Z555,Z1399,(R (R Z2616 u55 55) u59 59),Z3973⟩,⟨Z781,(R Z1653 u95 95),(R u127 (R u123 Z3062 123) 127),Z4057⟩,⟨Z938,Z1958,Z3577,Z4149⟩⟩,⟨⟨(R Z403 u71 71),Z1224,Z2252,Z3907⟩,⟨Z616,Z1437,(R u61 Z2718 61),Z3993⟩,⟨Z797,(R u98 Z1736 98),(R u63 (R u61 Z3139 61) 63),Z4075⟩,⟨(R u18 Z985 18),Z2029,Z3639,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),Z2041,Z3651⟩,⟨(R u1 Z420 1),Z1231,Z2257,Z3918⟩,⟨Z621,Z1443,(R u126 Z2799 126),Z4006⟩,⟨Z808,Z1751,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4081⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1087 18),Z2067,Z3756⟩,⟨Z472,(R u18 Z1297 18),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3937⟩,⟨(R u109 Z663 109),Z1500,(R u61 Z2919 61),Z4026⟩,⟨Z824,(R u34 Z1811 34),Z3437,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1156,(R u34 Z2135 34),Z3829⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),(R Z2537 u117 117),Z3961⟩,⟨Z724,Z1540,(R u126 Z3004 126),Z4044⟩,⟨(R u82 Z902 82),(R Z1901 u117 117),Z3536,Z4134⟩⟩,⟨⟨(R u7 Z314 7),Z1210,Z2223,Z3875⟩,⟨Z588,Z1407,Z2653,Z3978⟩,⟨Z786,Z1659,(R (R Z3093 u59 59) u64 64),Z4062⟩,⟨Z951,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3614,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),Z2045,Z3684⟩,⟨(R u1 Z426 1),Z1235,Z2262,Z3923⟩,⟨Z647,(R u61 Z1454 61),(R (R Z2881 u55 55) u64 64),Z4011⟩,⟨Z812,Z1768,Z3319,Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u109 Z2096 109),Z3762⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),Z2342,Z3943⟩,⟨Z677,Z1514,(R u123 Z2942 123),Z4030⟩,⟨Z829,(R u98 Z1827 98),Z3460,Z4110⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2152 98),Z3843⟩,⟨Z543,(R u123 Z1371 123),(R u34 (R u18 Z2561 18) 34),Z3965⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1547,(R u127 (R u123 Z3049 123) 127),Z4048⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3543,Z4138⟩⟩,⟨⟨(R u7 Z320 7),Z1214,Z2230,Z3897⟩,⟨Z597,Z1423,Z2690,Z3983⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R u123 Z3100 123),Z4067⟩,⟨Z963,Z2013,Z3618,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1039,Z2052,Z3703⟩,⟨(R u65 Z441 65),Z1273,Z2268,Z3927⟩,⟨Z652,Z1479,Z2901,Z4017⟩,⟨Z816,Z1779,Z3327,(R Z4093 u117 117)⟩⟩,⟨⟨Z172,(R u82 Z1115 82),(R u109 Z2109 109),Z3784⟩,⟨Z518,(R u82 Z1325 82),(R (R Z2458 u47 47) u64 64),Z3948⟩,⟨Z705,Z1529,Z2965,Z4035⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),Z3467,Z4116⟩⟩,⟨⟨Z287,Z1187,Z2170,Z3854⟩,⟨Z547,(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),Z3969⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R u127 (R u123 Z3056 123) 127),Z4053⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3561,Z4145⟩⟩,⟨⟨Z395,Z1218,Z2240,Z3903⟩,⟨Z613,Z1428,Z2697,Z3987⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),(R Z3123 u128 128),Z4072⟩,⟨(R u18 Z971 18),Z2021,Z3633,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1071 u117 117),Z2056,Z3721⟩,⟨(R u65 Z449 65),Z1285,Z2273,Z3933⟩,⟨(R u109 Z657 109),(R (R Z1496 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),Z4021⟩,⟨Z820,Z1799,Z3337,Z4098⟩⟩,⟨⟨Z184,Z1126,(R u34 Z2125 34),Z3799⟩,⟨Z525,(R u82 Z1332 82),(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3956 u117 117)⟩,⟨(R Z720 u110 110),(R u126 Z1535 126),(R u126 Z2992 126),Z4039⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1877 u45 45),Z3496,Z4120⟩⟩,⟨⟨(R u7 Z305 7),Z1197,(R (R Z2196 u47 47) u59 59),Z3863⟩,⟨Z556,Z1400,(R (R Z2619 u55 55) u59 59),Z3974⟩,⟨Z782,(R (R Z1654 u95 95) u128 128),(R u127 (R u123 Z3063 123) 127),Z4058⟩,⟨Z940,(R u7 Z1965 7),Z3578,Z4150⟩⟩,⟨⟨(R Z404 u71 71),Z1225,Z2253,Z3909⟩,⟨Z617,Z1438,Z2753,Z3995⟩,⟨Z804,(R u98 Z1737 98),(R u126 Z3221 126),Z4076⟩,⟨(R u82 Z997 82),Z2031,Z3641,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),Z2042,Z3661⟩,⟨(R u1 Z421 1),Z1232,Z2258,Z3919⟩,⟨(R Z643 u45 45),Z1444,(R Z2802 u117 117),(R Z4007 u117 117)⟩,⟨Z809,Z1754,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4082⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1089 18),Z2080,Z3758⟩,⟨(R Z483 u2 2),(R u18 Z1303 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3938⟩,⟨(R u109 Z664 109),Z1501,(R u61 Z2929 61),Z4027⟩,⟨Z825,(R u34 Z1813 34),Z3439,Z4106⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1176 u71 71) u95 95),(R u34 Z2137 34),Z3830⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),Z2538,Z3962⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1541 126),(R u126 Z3010 126),(R Z4045 u117 117)⟩,⟨(R u82 Z903 82),Z1905,Z3539,Z4135⟩⟩,⟨⟨(R u7 Z315 7),Z1211,Z2226,Z3881⟩,⟨Z590,Z1412,Z2655,Z3979⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u64 64),Z4063⟩,⟨Z960,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3615,(R Z4158 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1021,Z2046,Z3688⟩,⟨(R u65 Z434 65),Z1260,Z2265,Z3924⟩,⟨(R u109 Z648 109),(R u61 Z1457 61),(R (R Z2883 u55 55) u64 64),Z4012⟩,⟨Z813,Z1769,Z3321,Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u109 Z2097 109),Z3763⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),Z2344,Z3944⟩,⟨Z690,(R Z1525 u62 62),Z2948,Z4031⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z3463,Z4111⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3847⟩,⟨Z544,Z1381,(R u98 (R u82 Z2577 82) 98),Z3966⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1606,(R u127 (R u123 Z3050 123) 127),Z4050⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3553,Z4139⟩⟩,⟨⟨Z353,Z1215,Z2231,Z3900⟩,⟨Z605,Z1425,Z2691,Z3984⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),(R u123 Z3101 123),Z4068⟩,⟨Z965,Z2016,Z3619,Z4163⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1051,Z2053,Z3706⟩,⟨(R u65 Z443 65),Z1274,Z2269,Z3928⟩,⟨(R u109 Z653 109),Z1481,(R (R Z2906 u119 119) u128 128),Z4018⟩,⟨Z817,Z1790,Z3328,(R Z4094 u117 117)⟩⟩,⟨⟨Z173,(R u82 Z1119 82),Z2114,Z3789⟩,⟨Z519,(R u82 Z1328 82),(R (R Z2459 u47 47) u64 64),Z3950⟩,⟨Z714,(R u126 Z1530 126),Z2968,Z4036⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z3488,Z4117⟩⟩,⟨⟨(R Z295 u66 66),Z1190,(R (R Z2191 u47 47) u59 59),Z3858⟩,⟨Z550,Z1394,Z2604,Z3970⟩,⟨Z779,Z1643,(R u127 (R u123 Z3057 123) 127),Z4054⟩,⟨Z917,(R u98 Z1944 98),Z3572,Z4147⟩⟩,⟨⟨(R Z400 u71 71),Z1222,Z2242,Z3904⟩,⟨Z614,Z1432,(R u61 Z2705 61),Z3988⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3135 61) 63),Z4073⟩,⟨(R u18 Z982 18),Z2026,Z3635,(R u18 Z982 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1072 u117 117),Z2057,Z3722⟩,⟨(R u65 Z450 65),Z1288,Z2274,Z3934⟩,⟨Z658,(R (R Z1497 u95 95) u125 125),Z2912,Z4022⟩,⟨Z821,(R u34 Z1800 34),Z3339,Z4099⟩⟩,⟨⟨Z187,Z1129,(R u34 Z2128 34),Z3813⟩,⟨Z528,(R u82 Z1334 82),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3957⟩,⟨(R Z721 u110 110),(R u126 Z1536 126),(R u126 Z2997 126),Z4041⟩,⟨(R u18 Z891 18),(R u109 Z1880 109),Z3500,Z4121⟩⟩,⟨⟨(R u7 Z308 7),Z1199,(R u123 Z2199 123),Z3864⟩,⟨Z557,Z1401,(R (R Z2620 u55 55) u59 59),Z3975⟩,⟨Z783,(R (R Z1655 u95 95) u128 128),(R u123 Z3068 123),Z4059⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),Z3579,(R Z4153 u117 117)⟩⟩,⟨⟨Z405,Z1226,Z2254,(R Z3913 u117 117)⟩,⟨Z618,Z1439,(R Z2778 u62 62),Z3996⟩,⟨Z805,(R u98 Z1739 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4077⟩,⟨(R u82 Z998 82),Z2034,Z3642,(R u82 Z998 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
