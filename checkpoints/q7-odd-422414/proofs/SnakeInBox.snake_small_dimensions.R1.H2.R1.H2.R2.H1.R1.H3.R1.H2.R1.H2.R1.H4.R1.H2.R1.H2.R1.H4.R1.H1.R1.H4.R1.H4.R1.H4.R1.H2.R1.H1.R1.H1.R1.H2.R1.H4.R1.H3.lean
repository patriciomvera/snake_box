import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469457948) (lf 90119) (lf 90119)) (lf 53330676293663) (lf 1630403) (lf 129757540335786)) (node (node (lf 9887797121270329483274) (lf 117659421818926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1400875) (lf 14832738445) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 66526426882133) (lf 3375425)) (node (lf 828746454143238280) (lf 66524816023605) (lf 6510321753) (lf 3506547))) (node (node (node (lf 4764803079) (lf 100066161770526) (lf 4764803079) (lf 4764803079)) (lf 1368227) (lf 1630279) (lf 925805)) (node (node (lf 25840603750407) (lf 123157516910646) (lf 25840603750407) (lf 25840603750407)) (lf 11879686315) (lf 63227757764691) (lf 3178773)) (node (node (lf 30238650343447) (lf 16107044954) (lf 30238650343447) (lf 30238650343447)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3195211)) (node (lf 50031738740763) (lf 106115288703129) (lf 1876195) (lf 3441021))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 5973286983) (lf 1666395641519685682)) (node (node (lf 11745222791) (lf 15435874362) (lf 11745222791) (lf 11745222791)) (lf 3154468903) (lf 6241853525) (lf 3490079)) (node (node (lf 100615985504407) (lf 1876082) (lf 100615985504407) (lf 100615985504407)) (lf 16443154611) (lf 9150593986187843240136) (lf 3539291)) (node (lf 103914386186389) (lf 1548349) (lf 128108608643239) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 1876003) (lf 2885804043) (lf 2885804043)) (lf 3288670247) (lf 1679563) (lf 66528305946681)) (node (node (lf 1812111379) (lf 12885917760) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 48934106587159) (lf 3277107)) (node (lf 1253401) (lf 100617327796375) (lf 53332555816989) (lf 3178857)) (node (lf 1288046537603203086) (lf 35738222010417) (lf 136904835915977) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 35736342732817) (lf 630857) (lf 13429734148748914294828)) (node (node (lf 112710479093899) (lf 15369355310) (lf 112710479093899) (lf 112710479093899)) (lf 11745468587) (lf 13557612686) (lf 3260675)) (node (node (lf 99516071190675) (lf 123159664394326) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 53332287348761) (lf 3522881)) (node (lf 972878684850667656) (lf 66524279021593) (lf 15101296856) (lf 3252619))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 368681) (lf 14430052551) (lf 925745)) (node (node (lf 9731956875) (lf 131953610063926) (lf 9731956875) (lf 9731956875)) (lf 11879686285) (lf 63228026183699) (lf 3375385)) (node (node (lf 30238650327059) (lf 15033213024) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 136904298930391) (lf 3244369)) (node (lf 87421711769747) (lf 136902151184553) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 40134926082057) (lf 1335354) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 598025) (lf 66528306159701)) (node (node (lf 26939175854093) (lf 1015866) (lf 26939175854093) (lf 26939175854093)) (lf 97318524510351) (lf 7852433429) (lf 3227941)) (node (node (lf 118209782161559) (lf 1876092) (lf 118209782161559) (lf 118209782161559)) (lf 12685058197) (lf 9150593986187843141784) (lf 3408225)) (node (lf 121508719730837) (lf 68723839311931) (lf 127558852821158) (lf 9664610320))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 7046897705) (lf 630859) (lf 1693419987324829752)) (node (node (lf 3422773267) (lf 1597530) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 1540279456911376406) (lf 3408183)) (node (lf 84628054252196339615170568) (lf 101167352037526) (lf 68725987057749) (lf 3178861)) (node (lf 10671571086) (lf 1441187618644951072) (lf 8855486620552901755048) (lf 10201374744)))) (node (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (lf 53328528744465) (lf 1745091) (lf 132507057627309)) (node (node (lf 112711552966797) (lf 136351119769646) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 13557612686) (lf 3416479)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 66526963769429) (lf 3227973)) (node (lf 50029859676187) (lf 101717107974297) (lf 15101296856) (lf 3449251))) (node (node (node (lf 10134560903) (lf 10604027934) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 118210990497927) (lf 132506990739632)) (node (node (lf 96217938927759) (lf 12885426234) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 963886882651390098) (lf 3244315)) (node (node (lf 47830836371463) (lf 15033319520) (lf 47830836371463) (lf 47830836371463)) (lf 7852171315) (lf 136903762043033) (lf 3424599)) (node (lf 85772310036618) (lf 9150418326558640242840) (lf 7047274567) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 1335363) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360903) (lf 15638012103) (lf 68727597867093)) (node (node (lf 97316510998665) (lf 12885639232) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688270) (lf 14295916693) (lf 3309863)) (node (node (lf 100615985488007) (lf 15436054630) (lf 100615985488007) (lf 100615985488007)) (lf 31339772796951) (lf 1558296054712647754) (lf 3539297)) (node (lf 990895282651873428) (lf 68723839311925) (lf 1908841) (lf 86871619387416))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 15637749927) (lf 893005) (lf 136905573990584)) (node (node (lf 10403094675) (lf 1876163) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 118211661586583) (lf 3211577)) (node (lf 101715094462613) (lf 66524279136309) (lf 105181121531399715324264476) (lf 3162479)) (node (lf 18144022470673) (lf 12953551032) (lf 15906660555) (lf 10201481240)))) (node (node (node (node (lf 873787397950750854) (lf 10469998620) (lf 873787397950750854) (lf 873787397950750854)) (lf 319523) (lf 1745101) (lf 843823)) (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (lf 3288702989) (lf 6510157841) (lf 3547567)) (node (node (lf 1237015) (lf 15033172058) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 53332287234073) (lf 3162439)) (node (lf 32437673615379) (lf 136902151184567) (lf 827491) (lf 3219847))) (node (node (node (lf 11208351879) (lf 10604134430) (lf 11208351879) (lf 11208351879)) (lf 1876141) (lf 127008023044231) (lf 64329148424243)) (node (node (lf 10671480971) (lf 737338) (lf 10671480971) (lf 10671480971)) (lf 3288719403) (lf 5973385299) (lf 3522845)) (node (node (lf 87421443301523) (lf 15436914790) (lf 87421443301523) (lf 87421443301523)) (lf 7852236853) (lf 136904298930377) (lf 3359067)) (node (lf 51129505521691) (lf 1414163272303001642) (lf 6913024039) (lf 9664225296))) (node (node (node (lf 1138699) (lf 737315) (lf 1138699) (lf 1138699)) (lf 6715398561535624495238) (lf 15638012041) (lf 136905641074869)) (node (node (lf 96766755192968) (lf 126456722931776) (lf 96766755192968) (lf 96766755192968)) (lf 35737416622125) (lf 16443482325) (lf 3440943)) (node (node (lf 6715326495144419672198) (lf 16643981426) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146674501730326) (lf 1810525) (lf 3260771)) (node (lf 1302559) (lf 106115557073053) (lf 108807456308923179341512744) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 11677417518) (lf 13624369291) (lf 13624369291)) (lf 12416524425) (lf 14832738507) (lf 1711436585663037532)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 118761685827734) (lf 3473723)) (node (lf 101715094446217) (lf 31339772715033) (lf 123160135106716) (lf 3342703)) (node (lf 35736342749209) (lf 581699) (lf 1859787) (lf 10469269532))))) (node (node (node (node (node (lf 155659) (lf 105563585773596) (lf 155659) (lf 155659)) (lf 18143888220177) (lf 1663171) (lf 1941613)) (node (node (lf 86321394720907) (lf 11677679662) (lf 86321394720907) (lf 86321394720907)) (lf 32438747504683) (lf 1062970472097464460) (lf 3187075)) (node (node (lf 1220629) (lf 1015875) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 48934106603545) (lf 3408193)) (node (lf 972861642219094152) (lf 35737953443865) (lf 53332555800609) (lf 3539315))) (node (node (node (lf 1543626759) (lf 10603675678) (lf 1543626759) (lf 1543626759)) (lf 1400995) (lf 56630687899719) (lf 7584194609)) (node (node (lf 9961448974183116652550) (lf 12214640694) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12684992683) (lf 63228026200147) (lf 3227925)) (node (node (lf 47830836387863) (lf 933978) (lf 47830836387863) (lf 47830836387863)) (lf 100617462112403) (lf 136903762043093) (lf 3244363)) (node (lf 50031738707987) (lf 136902151184565) (lf 1908965) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 12214255651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540153895) (lf 7047028807) (lf 1666395090623021106)) (node (node (lf 11745353871) (lf 16107044922) (lf 11745353871) (lf 11745353871)) (lf 3154468879) (lf 7852466261) (lf 3522847)) (node (node (lf 118208171548823) (lf 16643981413) (lf 118208171548823) (lf 118208171548823)) (lf 12685090997) (lf 8265118743802991411352) (lf 3244381)) (node (lf 103914386186381) (lf 35738222026805) (lf 128108608413863) (lf 15369109520))) (node (node (node (lf 5033287691) (lf 15435874339) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 13758980235) (lf 1693419988130267224)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 1540279456911474758) (lf 3309875)) (node (lf 48929945346069) (lf 828762948696850582) (lf 68725718605909) (lf 3211625)) (node (lf 87421510402190) (lf 1441187618913452080) (lf 136904835915945) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 10469720092) (lf 1335431) (lf 1335431)) (lf 53328528777233) (lf 11953940565911115726914) (lf 16175177933)) (node (node (lf 95118293082253) (lf 126455514972206) (lf 95118293082253) (lf 95118293082253)) (lf 11611234443) (lf 13557612686) (lf 3293443)) (node (node (lf 117108257235091) (lf 14362124374) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 66526426882121) (lf 3547567)) (node (lf 972878684850651272) (lf 94298575369917379513745432) (lf 15101296856) (lf 3375481))) (node (node (node (lf 4764917767) (lf 117658348077086) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 15503794375) (lf 132507057856689)) (node (node (lf 87420906365063) (lf 12214747190) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 102157552558725185994768402) (lf 3424537)) (node (node (lf 47830836371475) (lf 15369764960) (lf 47830836371475) (lf 47830836371475)) (lf 3825639475) (lf 123709622509721) (lf 3162451)) (node (lf 87421711769739) (lf 136902151184537) (lf 7047274595) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 12885426211) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 7047159881) (lf 66528306159669)) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (lf 97318524477583) (lf 14564368595) (lf 3260709)) (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 16443220149) (lf 9150593986187708924056) (lf 3440993)) (node (lf 121508719730829) (lf 68723570860085) (lf 1044962122311188646) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 933923) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 6241755211) (lf 136904835801273)) (node (node (lf 5570256915) (lf 15033172035) (lf 5570256915) (lf 5570256915)) (lf 62126769446929) (lf 1540278906820018198) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 68725987057741) (lf 3244397)) (node (lf 10671538318) (lf 106115557171377) (lf 9150634525732254580904) (lf 15369175064)))) (node (node (node (node (lf 1597579) (lf 131951865233436) (lf 1597579) (lf 1597579)) (lf 53330676293657) (lf 1679561) (lf 1080994217999302828)) (node (node (lf 918828891648401546) (lf 11677958190) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 7584096333) (lf 3449251)) (node (node (lf 117110136316053) (lf 14362230870) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827363070096) (lf 53332287332377) (lf 3260741)) (node (lf 32437539397651) (lf 136901614297269) (lf 1859683) (lf 3506553))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 15503909063) (lf 16175169712)) (node (node (lf 10671497359) (lf 548922) (lf 10671497359) (lf 10671497359)) (lf 8707709976289488486540) (lf 116562394103954) (lf 3375389)) (node (node (lf 47832447049751) (lf 136354475212896) (lf 47832447049751) (lf 47832447049751)) (lf 4094107701) (lf 136904298930389) (lf 3490135)) (node (lf 86871821664394) (lf 9150449853405299277976) (lf 7047274535) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 1597603) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 13490512009) (lf 68727597867061)) (node (node (lf 792713258540826760) (lf 123158187999296) (lf 792713258540826760) (lf 792713258540826760)) (lf 96768768655502) (lf 14832836821) (lf 3244331)) (node (node (lf 118208171532423) (lf 16107061360) (lf 118208171532423) (lf 118208171532423)) (lf 31339772698647) (lf 1558296054712647706) (lf 3162467)) (node (lf 990895282651873420) (lf 68723839311917) (lf 66528037642343) (lf 10200834072))) (node (node (node (lf 11476787339) (lf 1015843) (lf 11476787339) (lf 11476787339)) (lf 12416589993) (lf 630797) (lf 136904768684216)) (node (node (lf 12013707411) (lf 15435874371) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 118761685926086) (lf 3359035)) (node (lf 101715094462601) (lf 35737953558569) (lf 123709890928797) (lf 3211631)) (node (lf 35736342749213) (lf 12953551024) (lf 1941707) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 10603487262) (lf 1105927) (lf 1105927)) (lf 352291) (lf 1876173) (lf 201218144911406)) (node (node (lf 17043571204103) (lf 13087719478) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 7584096273) (lf 3383707)) (node (node (lf 17044108140563) (lf 827482) (lf 17044108140563) (lf 17044108140563)) (lf 63225610002451) (lf 66526963769369) (lf 3211591)) (node (lf 50029859659795) (lf 101717107875993) (lf 860261) (lf 3375485))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 1876149) (lf 8486466154191170060422) (lf 63228563054643)) (node (node (lf 11745222795) (lf 15033172026) (lf 11745222795) (lf 11745222795)) (lf 26941189316623) (lf 6241820755) (lf 3359007)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 123709622395033) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 1414163272303001626) (lf 6912794663) (lf 13087408144))) (node (node (node (lf 1006739467) (lf 1335386) (lf 1006739467) (lf 1006739467)) (lf 8486285992611741450374) (lf 1044953874296258696) (lf 136355885383860)) (node (node (lf 96766755176584) (lf 131954281152576) (lf 96766755176584) (lf 96766755176584)) (lf 35737416622121) (lf 14832803989) (lf 3457327)) (node (node (lf 7895918115861830975622) (lf 1015922) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 53332555817045) (lf 3309923)) (node (lf 1288047087694594070) (lf 105565801316524) (lf 136905372803303) (lf 10201022488))) (node (node (node (lf 13624500363) (lf 105564793733166) (lf 13624500363) (lf 13624500363)) (lf 15637881001) (lf 15906480331) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 933955) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 118211594469526) (lf 3506491)) (node (lf 119307280490633) (lf 66524279136297) (lf 123160135041180) (lf 3359091)) (node (lf 53328528793625) (lf 614467) (lf 1859755) (lf 10940022812))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469531676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342732825) (lf 1728707) (lf 68727060930637)) (node (node (lf 95117487743115) (lf 123156980039726) (lf 95117487743115) (lf 95117487743115)) (lf 32438747488267) (lf 13624729743) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 1597564) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 53332287348809) (lf 3440961)) (node (lf 972878684850667668) (lf 66524816023593) (lf 6510288929) (lf 3309941))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (lf 1466531) (lf 56630687883271) (lf 925801)) (node (node (lf 87420906365067) (lf 15369420854) (lf 87420906365067) (lf 87420906365067)) (lf 15906218155) (lf 63228026216531) (lf 3277077)) (node (node (lf 47830433718279) (lf 16643981402) (lf 47830433718279) (lf 47830433718279)) (lf 819754100241744018) (lf 119311441764505) (lf 3342667)) (node (lf 50031738707979) (lf 136901614280857) (lf 1941733) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (lf 30239724199943) (lf 729161) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 933946) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3154436111) (lf 5973385237) (lf 3178789)) (node (node (lf 100615582834823) (lf 16644874360) (lf 100615582834823) (lf 100615582834823)) (lf 12416622741) (lf 9150593986187843240088) (lf 3318163)) (node (lf 103914386137229) (lf 35738222026797) (lf 127008828350631) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 15436374118) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 1663115) (lf 1693419988130267192)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 12617969311018801217558) (lf 3326259)) (node (lf 48932092846103) (lf 101167352135846) (lf 68725718605901) (lf 3309929)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 136905372803273) (lf 10201284632)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 53330676293661) (lf 1646787) (lf 16175177901)) (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 11745452171) (lf 1654926) (lf 3326211)) (node (node (lf 99516339626131) (lf 15369683030) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 48934106505241) (lf 3178821)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 1843420) (lf 3408249))) (node (node (node (lf 4765048839) (lf 10603937822) (lf 4765048839) (lf 4765048839)) (lf 1384611) (lf 13490512007) (lf 16175169768)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 12684992653) (lf 118211795902611) (lf 3490073)) (node (node (lf 47832446984211) (lf 126458870415456) (lf 47832446984211) (lf 47832446984211)) (lf 4094074931) (lf 136903762043081) (lf 3359063)) (node (lf 86871888846994) (lf 136901614182553) (lf 57731273482311) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 12886237248) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 7047028745) (lf 68727329415253)) (node (node (lf 97316511015053) (lf 13087801408) (lf 97316511015053) (lf 97316511015053)) (lf 792729753094504590) (lf 14832804051) (lf 3309861)) (node (node (lf 118208171532435) (lf 15435972710) (lf 118208171532435) (lf 118208171532435)) (lf 16443154581) (lf 51133398278171) (lf 3490145)) (node (lf 846763051944411276) (lf 68723570860077) (lf 127558852591782) (lf 9664692240))) (node (node (node (lf 10403029131) (lf 1335410) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 7315497035) (lf 136905574121688)) (node (node (lf 5570453523) (lf 15033983072) (lf 5570453523) (lf 5570453523)) (lf 91882494582086001678942224) (lf 119311441748119) (lf 3506487)) (node (lf 84628054252200188107194376) (lf 1515577) (lf 68725987057693) (lf 3309933)) (node (lf 87421510402190) (lf 106115490054320) (lf 9150666052578913616040) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 10469916700) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 1745097) (lf 925799)) (node (node (lf 918828892453707914) (lf 12214288438) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 6510190609) (lf 3482023)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 66526426865689) (lf 3293509)) (node (lf 32437539397643) (lf 106115288719529) (lf 13060754226330580041762) (lf 3539321))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 1876137) (lf 14430036103) (lf 16175136944)) (node (node (lf 11745239183) (lf 1597498) (lf 11745239183) (lf 11745239183)) (lf 1433647) (lf 117661905731730) (lf 3391773)) (node (node (lf 47832446984199) (lf 15033401440) (lf 47832446984199) (lf 47832446984199)) (lf 3825639445) (lf 123709622493337) (lf 3539287)) (node (lf 1286173) (lf 33539064487979) (lf 57731273252903) (lf 9664151568))) (node (node (node (lf 900812294115631238) (lf 14362001443) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338427527) (lf 15638143177) (lf 112434528969722038816768052)) (node (node (lf 79724123619464) (lf 12885729344) (lf 79724123619464) (lf 79724123619464)) (lf 96218677297294) (lf 16443449557) (lf 3309867)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3195235)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 66527500755017) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 1335420) (lf 13624270987) (lf 13624270987)) (lf 11879653513) (lf 7315628109) (lf 1121530463204868280)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 972895731106496662) (lf 3391803)) (node (lf 119307280507017) (lf 35737953558553) (lf 123709890863261) (lf 3244399)) (node (lf 53328528793629) (lf 12953518256) (lf 1941675) (lf 10201563160)))) (node (node (node (node (lf 1006706695) (lf 10940039198) (lf 1006706695) (lf 1006706695)) (lf 417827) (lf 1876181) (lf 1974385)) (node (node (lf 25840603766799) (lf 117659958689846) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 1513271052548505616) (lf 3244301)) (node (node (lf 30238247673875) (lf 1876058) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 66526426767385) (lf 3342663)) (node (lf 32437673615371) (lf 136901614297257) (lf 893029) (lf 3391869))) (node (node (node (lf 11208417415) (lf 10604216350) (lf 11208417415) (lf 11208417415)) (lf 1026919682631073954) (lf 1646665) (lf 1666395641519816786)) (node (node (lf 96217938911367) (lf 827450) (lf 96217938911367) (lf 96217938911367)) (lf 3288719399) (lf 7852433491) (lf 3408159)) (node (node (lf 118207768879251) (lf 16108003440) (lf 118207768879251) (lf 118207768879251)) (lf 12685058227) (lf 136904298930329) (lf 3440987)) (node (lf 85837127663781805736280076) (lf 1414163272302936090) (lf 13208337187768711561254) (lf 117657408552976))) (node (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (lf 8486322021408760414342) (lf 1663051) (lf 134705476960436)) (node (node (lf 1204243) (lf 12885835840) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 9003002018649834406036) (lf 3211569)) (node (node (lf 7896026202252887867526) (lf 16644014200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957911) (lf 53332555817037) (lf 3342691)) (node (lf 1288047087694594062) (lf 103915929829532) (lf 132506789404873) (lf 105563317338136))) (node (node (node (lf 15944059559947) (lf 11677491246) (lf 15944059559947) (lf 15944059559947)) (lf 15637749897) (lf 13758980237) (lf 1711436585662906428)) (node (node (lf 14161240211) (lf 1597554) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 1777753) (lf 3522875)) (node (lf 119309428007061) (lf 66524279136281) (lf 121510263619740) (lf 3391859)) (node (lf 35736342749201) (lf 680003) (lf 15235375275) (lf 95667980976156))))) (node (node (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (lf 53328528777241) (lf 1859779) (lf 68726792233005)) (node (node (lf 112709673787531) (lf 11677769774) (lf 112709673787531) (lf 112709673787531)) (lf 10994466657705893576714) (lf 1654982) (lf 3227907)) (node (node (lf 86321931657363) (lf 14362034262) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 66526963769431) (lf 3506497)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 1585320401323098144) (lf 3342709))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 1859747) (lf 12027736542807803314182) (lf 7584161841)) (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 12685025453) (lf 63227757748243) (lf 3211543)) (node (node (lf 47832447000599) (lf 1015898) (lf 47832447000599) (lf 47832447000599)) (lf 98968060313746) (lf 123709622509769) (lf 3211601)) (node (lf 85231410240267290920763402) (lf 106115288604825) (lf 2007269) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 475171) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 860233) (lf 68727597867123)) (node (node (lf 1187857) (lf 16643981370) (lf 1187857) (lf 1187857)) (lf 11142049619144025096206) (lf 6241820693) (lf 3195173)) (node (node (lf 118207768879239) (lf 1015909) (lf 118207768879239) (lf 118207768879239)) (lf 16443187381) (lf 9150562459341049888920) (lf 3375457)) (node (lf 121506572181645) (lf 35738222026781) (lf 127558852821190) (lf 131951059927056))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 7046832169) (lf 1679437) (lf 1693419988130136120)) (node (node (lf 3422740499) (lf 737347) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 1540279456911474710) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 101167352135830) (lf 68725718605853) (lf 3342697)) (node (lf 10671571094) (lf 1441187618913386528) (lf 136905372803241) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 15369207836) (lf 1204363) (lf 1204363)) (lf 35736342700049) (lf 1679555) (lf 15906480301)) (node (node (lf 112711552868493) (lf 11677876270) (lf 112711552868493) (lf 112711552868493)) (lf 783720904639398026) (lf 1622158) (lf 3350935)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 66526426882073) (lf 3195205)) (node (lf 32437673631771) (lf 106115288719541) (lf 1843416) (lf 3424633))) (node (node (node (lf 9597689991) (lf 123155906297886) (lf 9597689991) (lf 9597689991)) (lf 1482915) (lf 127008023060679) (lf 132506990739632)) (node (node (lf 9731956871) (lf 12214829110) (lf 9731956871) (lf 9731956871)) (lf 15906349229) (lf 117661972979906) (lf 3522841)) (node (node (lf 30238650327047) (lf 131956428636256) (lf 30238650327047) (lf 30238650327047)) (lf 3557187605) (lf 119311441666201) (lf 3408215)) (node (lf 86871888846986) (lf 9150449853405433594024) (lf 57731273482279) (lf 10939924496))) (node (node (node (lf 110511187370119) (lf 1597475) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 14564270279) (lf 68727329415221)) (node (node (lf 97316511015049) (lf 117660629778496) (lf 97316511015049) (lf 97316511015049)) (lf 96768768688294) (lf 16443416787) (lf 3326245)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 51133398212635) (lf 3514795)) (node (lf 990878240020267148) (lf 68723570860061) (lf 127008761233574) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 761933) (lf 136905574121656)) (node (node (lf 10134659219) (lf 1876035) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 119311441649815) (lf 3522871)) (node (lf 84122774184073) (lf 35737953558581) (lf 105180088500219139439820828) (lf 3342701)) (node (lf 18144022470681) (lf 106115490054320) (lf 1941731) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 1876169) (lf 925743)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 7584096329) (lf 3514795)) (node (node (lf 954862087519248530) (lf 14362312790) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878454323) (lf 66526963769417) (lf 3342661)) (node (lf 50031738724379) (lf 106115288719513) (lf 1035953273856082082) (lf 3187075))) (node (node (node (lf 10134610055) (lf 131951999451166) (lf 10134610055) (lf 10134610055)) (lf 1482925) (lf 15503777927) (lf 132506990739632)) (node (node (lf 96217938911371) (lf 14362001466) (lf 96217938911371) (lf 96217938911371)) (lf 26941189349415) (lf 1744981) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 15435874405) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 136903762026649) (lf 3211609)) (node (lf 33537319477275) (lf 33539064422427) (lf 6913024071) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 14362632278) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875298439) (lf 14564270217) (lf 112434676557187076642734132)) (node (node (lf 96766755192972) (lf 15369502784) (lf 96766755192972) (lf 96766755192972)) (lf 1450033) (lf 14564368533) (lf 3326251)) (node (node (lf 118209782145159) (lf 16107143280) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3228003)) (node (lf 990895282651824268) (lf 106115557138589) (lf 66527500754985) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 100067235512366) (lf 11476885643) (lf 11476885643)) (lf 15637815465) (lf 7315496973) (lf 68727329235005)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 118761685926038) (lf 3440955)) (node (lf 119309428007063) (lf 66524816023607) (lf 123160135106764) (lf 3285391)) (node (lf 18144022437905) (lf 1597507) (lf 15906463915) (lf 86871887822876)))) (node (node (node (node (lf 2617319431) (lf 95668115193886) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 1026937276964864194) (lf 7584194665)) (node (node (lf 25840603750411) (lf 12214550582) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 1728595) (lf 3244303)) (node (node (lf 17044108140551) (lf 15435874394) (lf 17044108140551) (lf 17044108140551)) (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 3162443)) (node (lf 50029859659787) (lf 136901614297241) (lf 958565) (lf 3416479))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 598087) (lf 1666395641519816754)) (node (node (lf 10671480967) (lf 1876026) (lf 10671480967) (lf 10671480967)) (lf 3288719375) (lf 5704933397) (lf 3440927)) (node (node (lf 87421443301511) (lf 933989) (lf 87421443301511) (lf 87421443301511)) (lf 12148170901) (lf 136903761928345) (lf 3490139)) (node (lf 86322065875085) (lf 1414162721943142426) (lf 128108608643271) (lf 9664413712))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 1486229663507824650) (lf 2039929)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 1761367) (lf 3162419)) (node (lf 7896026205551422750854) (lf 101717107859607) (lf 68725987057755) (lf 3359079)) (node (lf 1288047087694561294) (lf 1581121) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 13087653934) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123400) (lf 15906611405) (lf 1711436585126035516)) (node (node (lf 14161436819) (lf 16643981379) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 53332287348821) (lf 3350935)) (node (lf 119309428007049) (lf 35737953542169) (lf 1843297) (lf 3424627)) (node (lf 53328528793617) (lf 811075) (lf 1663147) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb8617082eb10f5 0xb843d882df0f6d 0x222c05a87c485c3 0x222a4afc6150c2e) (w 0x22324b0c94b0c2e 0x25864b086150c32 0x1aea3afc7a70ebd 0x259638089638f4e)) (q (w 0x1e4436c496783b6 0x25a6039848c8db3 0x1c024b5c51b0fd9 0x25941f3496d8f4e) (w 0x25c60d081da92df 0x1c224b9c0b50919 0x25ac49647098d32 0x1a5c383496b929e))) (q (q (w 0x1e3a4bac6c107d2 0x25e638289778f22 0x123a4bdc3e90cca 0x68445d497d806e) (w 0x2606297841e92ff 0x1e3c4c1c7910e95 0x174e2e98662930b 0x261e48f81a11181)) (q (w 0x1e2a4c4c9630e8d 0x25c246498b8f4e 0x1bce3d386f2931b 0x263e41b849b0f59) (w 0x8ac38a87450d99 0x1b9a4c9c40b1323 0x1084243498b9316 0x265e1b68366932b)))) (q (q (q (w 0x17b24ccc433090d 0x1d4247499b84e2 0x267e231841e933b 0x12324d0c6970f25) (w 0x118424649a380e2 0x1b0e34c86c2934b 0x1f2a4d3c0af091d 0xe424749a98936)) (q (w 0x24842b088129357 0x26be0d481e8935b 0x204a4d8c13312e1 0x108424749b3878e) (w 0x26de059848e936b 0xd9a4dcc0971369 0x51c27c49bb8232 0x26fe0d081dc937b))) (q (q (w 0x7f43e049c18402 0x10cc3e249c38402 0x1e5c36f49c58f7a 0x8ac18f86c50dbf) (w 0x27260aa81ec938f 0x17aa4e5c37706a9 0xf8a4e6c4510b86 0x4840ef49cf8792)) (q (w 0xcec19249d183f6 0x274e3798700864b 0x1a8a4eac6bf03bd 0x1e2438846a38f12) (w 0x17224ebc40b0e86 0x25940ef49d984a6 0xe8411e49db87ce 0x277e29d858e93bb))))) (q (q (q (q (w 0x27863ce879f0e91 0x79a4f1c14303d5 0x207c44089e58286 0x27a606181e893cf) (w 0x27ae47288570031 0x1e6a4f6c0c310ed 0xe6c0c049ef8d36 0x1d363a7874c93e3)) (q (w 0x14f433a49f38e0e 0x168c2d389450756 0x27d618483f48ceb 0xd644fbc6930dd5) (w 0x1aee4f786ba93f3 0x27ee3ce879f0e05 0x1e9c39c49fd87ce 0x1bea500c74713ff))) (q (q (w 0x1e7c37a4a038d2e 0x1cfa503c6bd140b 0x216c00c4a039406 0x27fc3cd485b91d2) (w 0x21d448280189413 0x233442680189417 0x217c4768018909b 0x22d4424801890bf)) (q (w 0x28360d481ab1093 0xfd4507c2a707b9 0xe9c4ee4a1187e2 0x2606292898093bb) (w 0x1b6a509c253059d 0x2e442f46958d2a 0x285606188848db7 0x6b60d7800f0359)))) (q (q (q (w 0x199a0d7c7a70dcd 0x25e433349a19342 0x28660d78700942f 0x1cc250dc6970dd9) (w 0x287e35f8a1d8f22 0x1e9c3964a2189d2 0x1afa512c78b1447 0x286c1ad4a2793ee)) (q (w 0x211400c4a298d82 0x5040c048459136 0x26843994a2b872e 0x28b617783f29343) (w 0x233c44e83771229 0x28c6129836a945f 0x228444e85071159 0x28d651187469467))) (q (q (w 0x1b0251bc79f0f39 0x25b439646978d2e 0x234c1bb89328d83 0x1e64363472d9142) (w 0x7a251cc22b0de2 0xbbc11e4a3b8172 0x28fe06182d0947b 0x215e48688570479)) (q (w 0x8f2520c70d0815 0x255a43ac94910ea 0x18642ec4a438c2e 0x1a3c3674a458c2e) (w 0xcd44c8468f8456 0x2dc0f443358816 0x264609c81e68d9f 0xf9a51ec2f51479)))))) (q (q (q (q (q (w 0x2e44264a4793e6 0x884112836a9493 0x293605b81ec9497 0x293e200840509f5) (w 0xfba528c0c303d9 0x28143744a5385fa 0xd6c52bc3bb14ab 0x296e3cf873a94b3)) (q (w 0x297e2a98a5d8e5e 0x29864a885db12ad 0x154a531c433091d 0x176c4874a65894a) (w 0x177c2e64a679222 0x1e444ea4a698496 0x1b6437549d58dd6 0x1bae1b686708db3))) (q (q (w 0x19cc1a582770479 0x1632535c2a70ce2 0x29b6061848d08f2 0xd92537c30307e5) (w 0x29ac538c221044a 0xfd432f853d0cea 0x45a33ac39707e2 0x29ae1a484db0392)) (q (w 0x123c24380750189 0x29d6200843a94e7 0x121c2018479083d 0xcf41b24a778b1a) (w 0x23d430a88f894f3 0x29f60778a6a94f7 0x29fe0c581890b16 0x29c41298a791479)))) (q (q (q (w 0x3c40e08116947b 0x29fc0f384d70692 0xe5c1f881411456 0x29e612982d494e3) (w 0x29fe1e483c71031 0x2a0640a83c71189 0x2a0e46884a511b9 0x2a1620084070b9d)) (q (w 0xbcc31982a5059d 0x2a1e4ba81de854b 0xe364a18a390719 0x28e6420887f0031) (w 0x292e5278a4b0031 0x18d208bc33f022d 0x183c3004a8985e6 0x18b2307c4610512))) (q (q (w 0x13da545c41f0c22 0x2a3e2928a8d895a 0xc9a12dc22104b5 0x63c4084a918682) (w 0x19ba549c8c1106a 0x18d254ac5a30b4e 0x141c4484a9788aa 0x159c48c4a999102)) (q (w 0x123a54dc80d126a 0x174431a4a9d886e 0x8c411b83b0953f 0x2a8e16e83e89543) (w 0x1dfa37ac6f50771 0x2a9637b877f8f22 0x1c043d3c7a70ef5 0x2aa63018632954f))))) (q (q (q (q (w 0x18d2555c6030c5d 0x10d42474aad84f6 0x8c411b83ae955f 0x2ace139830e9563) (w 0x248455ac49b0f7d 0x10042018486956f 0x2aee4fd83e49573 0x1e7c3744abd8cfa)) (q (w 0x1dea560c77d157f 0x9ec22d477b93de 0x27be1a183dc88b7 0x1e3c33e86930f41) (w 0x54c0a680188d27 0x2b0e01f848e8f1f 0xeea562ca370f19 0xd52563c3e513a6))) (q (q (w 0x1e5c34046d98db2 0x8ac00286c51593 0x2b362e886649597 0x199a567c6490ccd) (w 0x191c41d4ad18a36 0x1df63cf877c95a7 0x60256ac6030c59 0x115c02a4ad7819e)) (q (w 0x2b4e569883c95b3 0x1256dc5e70c69 0xd5a340c6830d02 0x18d2341c69b0dce) (w 0x10424746e785fa 0x2b7e323864095bb 0x2b861dc8a5506b5 0xb52571c98b0cd1)))) (q (q (q (w 0x1fca572c2210446 0xef2573c37506ee 0xf741f74ae993a6 0x8c4119830915d7) (w 0x1a6634c86fc95db 0x19f237ec6030cfd 0xdf45684aef8c8e 0x2bc6061848c95a3)) (q (w 0x165e11385a10b2d 0x7aa579c6f30f35 0xddc1f44af5817e 0x8fc14082d495ef) (w 0x2bee52a835495f3 0x209257ec49b106d 0xddc4804aff86ee 0xc643214b01919a))) (q (q (w 0x1dc03981e89607 0x2c1e24d87bc960b 0xd5a584c429090d 0x13d250cc3e51432) (w 0x2c2e00b8981027a 0xb4252aca550771 0xb42586c2a3054e 0xf412e4b0f84d6)) (q (w 0x2c4616882d504d6 0x34a589c3190775 0x17743164b15860e 0x2c6624d8952962f) (w 0x1cae38687970e55 0x28e258dc7970e3d 0x172a58ec0bf0186 0x115c06d4b1f8ba2))))))) (q (q (q (q (q (q (w 0x2c8e31a88369643 0xb8444682dd0f8d 0x2c9618a836685c3 0x107a593c37d11bd) (w 0x13ec27b84290a42 0x149c21484f89653 0x132c26685889657 0x2cac594841f165b)) (q (w 0x2cc62198490965f 0x13ea599c3cf1005 0x107a59ac03d0082 0x1a4437a4b3789a6) (w 0x2922348c6e90502 0x9dc2f546f5817e 0x107a524c62d0c66 0x13ea59cc5210a4e))) (q (q (w 0x14e420f4b3b886a 0x2afe55f873a967b 0x107a59fc2310765 0xd1c32e4b41899a) (w 0x1cba5a1c66d0ce6 0x143c3334b458f3e 0x17a25a4c647168f 0x2d2e336867104f6)) (q (w 0x12225a6c28d05a9 0x30c2484b4f8166 0xd9c136825a96a3 0x1f5400c4b5386d6) (w 0xd0c1f947d58fc2 0x1e6c33f4b5587ea 0x15c06a469b8d36 0x2d5e05280d7060e)))) (q (q (q (w 0x102c0028ac90e19 0x8b611680189593 0xfcc1f882730761 0x2d6e05281e896b3) (w 0x7a45aec0f503d5 0xfd415383f096bf 0x2d8e34c83ba96c3 0x2d9648381971011)) (q (w 0x15ea523ca470b0d 0x7aa2bcc5790832 0x26044de457b8172 0x19b413d8670937b) (w 0x13ec22784f696cf 0x2dae50f84e696d3 0x76c5b6c9890b0d 0x2dc609181da96df))) (q (q (w 0x1af25b9c32306cd 0xe240b54b758f3e 0x2afc1ab4045808a 0x2afe25283190aa6) (w 0x13da5bbca070779 0x27541ab4b798a52 0x2dee1ea83e493ab 0x1ce250bca1707c9)) (q (w 0x137234dc5510d36 0x18ba26ec4f109de 0x114c02b4b7d8612 0x2e0613c8b7f806a) (w 0x1cea5c1c5db0c69 0x15544b8873b96ea 0x1c7c22f4b758342 0x1c7e205870d0f2e))))) (q (q (q (q (w 0x2e1629d8535083d 0x19a45c3c2d7153d 0x2cf25c4c38707d2 0x63c0ed4b3d8a66) (w 0x1ea40f887ce9717 0x35c0178056971b 0x10cc27d4b8f81b6 0x2e4e2af85549723)) (q (w 0x29ca587cb0f05a9 0x268a5cac48f0072 0x28042c34b9780f2 0x1d3c3c04b998aa6) (w 0x1525cdc73f0c7a 0x1bfc3924b9d84f2 0x2e7e002845f0d1a 0x1cca5d0c0a503c5))) (q (q (w 0x289c1ab4a1b9436 0x161a5d1c1db144f 0x77a398c7311306 0x76a4c1c4e7143e) (w 0x2e960998a219442 0x81c40f81ab0ff9 0x177c2e44ba783f6 0xc1c1fa4ba9849e)) (q (w 0x2eb60fd87d69757 0x102a089c113030d 0x2d1427447178e2e 0x12c0c0479d8f3a) (w 0x2ebe05c848c968b 0xf945d8c9fb0cfd 0x19e25d9c3c90426 0x1d3c3994bb593c2)))) (q (q (q (w 0x27764ee83f48e67 0x13da377c70b0ddd 0x121a5dbc4f3007e 0x19c25dcc48d0076) (w 0xf3c1dd4bbb873e 0x2efe01f8490977b 0xd6a5e0c4fd0b11 0x2cc40f4bc38dde)) (q (w 0x2ee421d4bc58f62 0x13f42c3443b890e 0x2f262948b4a978f 0xd941b3803d04b5) (w 0x2f3609981da9797 0x1c325e7c47f0b11 0x1c3620587530f2e 0x1ec43eb830d13b9))) (q (q (w 0x8040ff81fb10f6 0x139a4eec8891082 0x3e41b34bd1943a 0x1724136867297a7) (w 0x93c2e44bd58bc6 0x1c46388840a97af 0x173a5ecc4370b9d 0x19b24cdc5c71336)) (q (w 0x2eb440f4bdb8bb6 0x643c7813d175b 0x10ea5eec87f1082 0x2f8620f8bdf88c2) (w 0xd9a5f1c2710bd1 0x6842aa4be5828a 0x13ec0a4854a97cf 0x1c542054be989e6)))))) (q (q (q (q (q (w 0x80410a8bc48e2b 0x6a40558018978b 0x1ec40d5878f03d6 0x8544f3881f0ffa) (w 0x21fc4208201041a 0x1cac205478f89be 0x21ec18687b08e57 0x1cfa420c20103fe)) (q (w 0x25b439c473f8e9e 0x25b609983568e73 0xf925f5ca4912c1 0x2fbe3348bed92f2) (w 0xfba420c8410c65 0x13f42c74bf18782 0x2fd6269858e97e7 0x17443314bf78b1a))) (q (q (w 0x2fee21984f297f3 0x18b25fecaf30cf9 0xe1c50b4bff8bb6 0x300e1cc86709803) (w 0x45a2cbc4070b2d 0x894193411781e6 0x9661108258864f 0x1972258c4050961)) (q (w 0x1014259465d8b4e 0xa3e111828e8967 0x12d2257c405095d 0x88412e44b5880a) (w 0x27362d189cc84bb 0x17a232dc5a70cb5 0x168c2f645e98b46 0x184e2d286128bdb)))) (q (q (q (w 0xc922f5c5a30bd5 0x8945484325844a 0xb861ef82e09523 0xa1a58ec0b91639) (w 0x166c2ec42878436 0x117e1fd845e8bb3 0x195232bc59f0cad 0x87419046558b3e)) (q (w 0xc7e10e831e8643 0x182218ec21d0639 0xff425546098b3a 0x91e10c82468957) (w 0x1652213c3f9084d 0x166c5224595843e 0x2a3e09e8a8e948b 0x2c425a6c0b71699))) (q (q (w 0x8744e34ae595ca 0x28f61f58a3c938f 0x2e7a1c6c86f0719 0x293c5944b1187f6) (w 0x2e7e2098a769653 0x2a2a597ca4f165d 0x1a2c0024a8b8472 0x1a3634680048d17)) (q (w 0x12342c6850009 0x1a2400246878d0e 0x1a26362822a800b 0x8aa362c6c70455) (w 0x1b2c11546c78d92 0x8ae366822a8d93 0x102a365c70f0815 0x1dd430d440b8e26))))) (q (q (q (q (w 0x1c3e3b9861a8d9b 0x186a389c7790c35 0x1e7c35a461b8ee2 0x1aae3c886aa8d6b) (w 0x1ada356c74f0d59 0x1c2c35746b78e9e 0x1ae638586b88d5f 0x1c62385c7970ea5)) (q (w 0x1e5c30d47198f2e 0x1d3e3cc87548c37 0x1a12390c7990e41 0x1e6436246858f32) (w 0x1b2e3cc86ca8d8b 0x1a1a3a9c7890ead 0x1e2436346878f12 0x1c463c487108d8f))) (q (q (w 0x123aac7770eb1 0x1ddc36440058eee 0x102e3bb840a8d93 0x1c52345c7450d15) (w 0x1bfc36b47158e8a 0x1b9637f86e48daf 0x62346c6ff0d19 0x8bc00c42218442)) (q (w 0x89e1138018845f 0x6210bc2170031 0x89400c42238446 0x1bfe4288018844b) (w 0x623a2c81d0031 0x21b400c475790ca 0x1dc643480188eb3 0x623b9c7fb0031)))) (q (q (q (w 0x1ebc00c477590e2 0x2e005823c8033 0x8f2008c0110479 0x214c11e4015802a) (w 0x16641ff8594847b 0x1dde13889cc8b2b 0x85a113c407044d 0xfdc37f4217909e)) (q (w 0x8f6478823c8dff 0x1d5a3a2c8290e89 0x23f43ac475791ea 0x1dc647c87708eb3) (w 0x1dd23b9c8070ee5 0x1eec00c47759202 0x1de620d8b9e8033 0x2ef23c4c4011515))) (q (q (w 0xd741924791832e 0x440058224864b 0x1e662ba858c8f2f 0xf923cfc5590b19) (w 0x11fc31947af878e 0x17542eb89928ff7 0x2407c8b52903b 0x214639d81dc909f)) (q (w 0x139a429c68b0dc5 0x1a3a432c667144a 0x1174246486987a6 0x19fc504855490db) (w 0x21c61e78567032e 0x7a4035c06b039d 0x52c11348f18356 0xf641f9499382a2)))))))) (q (q (q (q (q (q (q (w 0x2a2e24f8b90939b 0x4525cfcbb107cd 0x73c0e980ef0692 0x1a343ae411583ce) (w 0x19fc35d81dc977b 0xfa44bc86688d77 0x18b416b85d1180b 0x2c51c4c078c66)) (q (w 0x302e0088c09802a 0xfcc1d383a10606 0x6c2606c88907e2 0xc544cb4c0f8012) (w 0x180c16b8b9e9823 0x2e7e2ed862d0c6a 0x2f4635f850f17a1 0x28e25f8c36d17e1))) (q (q (w 0x19e2609c14f02ae 0x19e260ac63d0ef6 0x28242a94c178c06 0x154c52e84e69833) (w 0x306e252850f0246 0xfc2432c12710c9 0xea46054c1d86da 0x154a60fc8890746)) (q (w 0x306433e4c218e76 0x107a60cc3cf032e 0x2fd643f888917ea 0x19f43c886390aa5) (w 0x309630686329847 0x19f2613c3191745 0x191c2b383d513fa 0x2f42614c20913fb)))) (q (q (q (w 0x49c2734bd18246 0x30b601c82209857 0x16324ddc3151375 0xdf44324bf597ea) (w 0x1a4e349866690cb 0x260a617c6450c79 0x30c6287812303ee 0x30ce30487150ed9)) (q (w 0x30d636287630bb1 0x18f25decbbd0b29 0x30e62718c378b6e 0x7aa61dc0751471) (w 0x7dc5b84c3d8156 0x310656181ea987f 0x3062621c46d1621 0xf5c6044c198ace))) (q (q (w 0xfd41f883030612 0x4640f54c099112 0xfc41538310988b 0x127c27b4c4787ea) (w 0x312e32286709893 0x65c6114c4d86da 0x159c2a94c238ace 0x3fc4274c4f8322)) (q (w 0x19940b28662909f 0x314e3bf873c98a3 0xfc262acb9b0aa1 0x9d41884c57872e) (w 0xe5c1f883f5054e 0xec27d431194e2 0x302e4448c0a98b3 0x1f5a62dc14309ed))))) (q (q (q (q (w 0x84c1f24c5d8426 0x31863c787d698bf 0x13e427980f90965 0x1e3c606887a98c7) (w 0x19f414e86088f1f 0x1dac3044c0d8cf2 0x10bc2ee85c698cb 0x19e42e88ad498cf)) (q (w 0xc341f94ad58cc6 0x31861098c6098d3 0x13e2635c5950c7d 0xfa443d4c6d8286) (w 0x31c6186863498df 0x12aa639c3d71815 0x12ae31f863d01da 0xfd263ac3d70021))) (q (q (w 0x11f406a4c77861a 0x54c0a38bac98f3 0x27842c34bad97ba 0x161a63dc67d17bb) (w 0x303263ec3e513e6 0x12aa3b6c7150eda 0x14413f44ab8e56 0x1cae368824684ff)) (q (w 0x31fe2e784510b91 0xd9a640c43909f1 0x305c3164c8381f6 0x62453e818a982f) (w 0x10bc6314a7d87e2 0x25dc56a442f882a 0xeac63b4ad5946e 0x81c43d87b10fae)))) (q (q (q (w 0xa1a642c20d0416 0x1ec2643c6c70da6 0x2eb43eb80a50422 0x207c0f389e703d2) (w 0xe641f749e79102 0x171c02082589913 0xcec1934c8b8b92 0x95c646c36b06d2)) (q (w 0x53451c4c8f82a2 0x2ede5db84f71923 0x18b2649c5f10c59 0x179420f4c958c16) (w 0x14b4291841e992f 0x326e03b828e9933 0x320264ec5e10b8d 0x14dc20f4c8182ae))) (q (q (w 0xeac1fa4c9f8a7e 0x328e26c8b429943 0x2d0a652c5db17b6 0x19ca653c4150bca) (w 0xf241f24ca98756 0x32b61e483e69957 0x302c657c2730c69 0x1972658c62d0c1a)) (q (w 0x16546174cb38696 0x32d61ce8672985f 0x1440c44cb78bc6 0x317662e887a9973) (w 0x2fd265dc2a1061d 0x162265ec4150832 0x8cc32e4cbf8ab2 0x11742ab4cc18bd2)))))) (q (q (q (q (q (w 0x33162e083689987 0x207a663c3c9148d 0x19ac6624cc98342 0x21064208586998b) (w 0x2e7a5eacbd51915 0xf646394ccb8792 0x157c3cd8c1698e7 0x307c1d28c5c982f)) (q (w 0x11842434c5d9816 0x265622e8994999b 0x18041508073051d 0x165c4b0860b0c66) (w 0x333e2308999091a 0x3262611c3cf1845 0x3346444887f199e 0x207c669c0b303d1))) (q (q (w 0x1b2a66ac18d0342 0x109c33c871b0c9a 0x10fc30a86210926 0x335c420888c99af) (w 0x123c2f980b3103e 0x139c210802b090e 0x28743a4879b09c6 0x154c39e8a5b13fe)) (q (w 0x129443e888719aa 0x1174243484190f2 0x138c4ca855099ab 0x10ea4caca2313fe) (w 0x176c604841f08c6 0x21ec3fe888d0a6e 0x854105849b0fae 0x21fc42087b10422)))) (q (q (q (w 0x161c22a866b1112 0x220425289950e8e 0x220c4478cd109fa 0x107a231c8851126) (w 0x14fc29b862d0c16 0x84424d87d7111a 0x1ec2604c88910fe 0x161c60488419082)) (q (w 0x129427e89950e8e 0x220c4478cd11102 0x334621985c69813 0x2e9c0598bad03d5) (w 0x84440f89e70f62 0x302444949e783f6 0x10ea231c88508c6 0x26625d3c487089e))) (q (q (w 0x137c4f34bad88c2 0x1c74204842693cf 0x19c072868d1622 0x138c2a885530056) (w 0x1194243471d89ce 0x33660a68a8c9813 0x107c4df881f163a 0x121c2468429012e)) (q (w 0x207a66dc88910fe 0x15440d0849f176e 0x11742328bb79726 0x1d1c36189ff19b6) (w 0x302a66ec5870ea2 0x19c413b82a70696 0x21ec1d583f107ea 0x33744f38c610fae))))) (q (q (q (q (w 0x207a66ecccf10f2 0x1a41df4c919922 0x2c6c31c845f19bf 0x154c2348a410eda) (w 0x2c7258dc1a116ea 0x46458d881f029a 0x332258dc87d110e 0x127c2568553163a)) (q (w 0x28dc2228b1b09ee 0x336c35e8a0514b6 0x10a420f84b7091a 0x2c6e43f8889090e) (w 0x21ec3fe8c730f1d 0x279c6308c850fae 0x258430a85e71636 0x1e3e43c89991116))) (q (q (w 0x173c01b8c1304b1 0x10cc2f184f9091e 0x304e32c86709637 0x307e1818c1f1816) (w 0x307c43d8c611959 0xb5c5db87410e12 0x329c2f38633083e 0x17cc2328b1b12c2)) (q (w 0x21e43c7845d0bf2 0x224c447888910fe 0x1b1436e478f999e 0x25f427c42ed85da) (w 0x1e3c66e46dd886a 0x32c44b0478f9126 0x2d0c32c84cf17f6 0x22243c7866d0ce6)))) (q (q (q (w 0x25f6267841e8f1f 0x28e605780a91471 0x1e3e231878f1109 0x13fc03384690e3d) (w 0x26542a885530a0a 0x21f4443874713fe 0x8444204b1b894a 0x3052420c5090b0e)) (q (w 0x188424b87110c9a 0x1c843a9870f0b2a 0x11a4033845f0e46 0x21f444385510aa6) (w 0xdb41d58c6e8e43 0x18a433c86450ce2 0x1d3c61747238c42 0x16a4446870f17b6))) (q (q (w 0x139c0158cd68ea7 0x1d4c391858509c6 0x1c2450e877f0f36 0x1c843a0873d13fe) (w 0x221c58d88410fae 0x224c2d484a510fa 0x118c3c78881111e 0x309462e4721910a)) (q (w 0x21ec3388b67183e 0x123c62a8bc50c8a 0x161c27184210b6e 0x296c3a4873d143a) (w 0x1a3a391c4a50aa2 0xf941f483d305ce 0x12741b683ab10f6 0x191432787270ce2))))))) (q (q (q (q (q (q (w 0x221c3b687170d96 0x18ca393c83f10fa 0xe94605860d060a 0x19e4322867116ce) (w 0x1c9c24a84710f62 0x141428487d70b0a 0x12dc384879b0e46 0x154420f874113fe)) (q (w 0x329c21d845d08c2 0x1294444887f1126 0x222c30a8961111e 0x118c3c787211102) (w 0x14246154463910a 0x118e23188828b0b 0x266436e8c3b091d 0xd40c347218866))) (q (q (w 0x324201aca75007e 0x13ec08c803703be 0x1b0c4ff8551093e 0x279c2c387510e8e) (w 0x119404b89810fae 0x2664247845d08c2 0x13f4444887f0866 0x138c01584268e47)) (q (w 0x191c449472789ce 0x26543c586250cc6 0x1c8c4408753894a 0x118c448888509fa) (w 0x3e427c478f911e 0x1c865fd84330e42 0x1c844408a990ea5 0x118c44888850f1e)))) (q (q (q (w 0x187c33c4753911e 0x1c723c7c6470cc6 0x1d4c441471d894a 0x30323a9c961111a) (w 0x1dfc3d0867908da 0x1d3c2ca863d18aa 0x191c30d870f0ed2 0x1c8c390483f9126)) (q (w 0x2fe460b47219106 0x1d2456a874a8e47 0x1f5c4f388418b0e 0x222443f8ccf1302) (w 0x224c447864709fa 0x11c43b648879122 0x10a4631488b8cf2 0x2a3c58e4ad5882a))) (q (q (w 0x279c4ee87d7103e 0x12343d286c319b6 0x180c2f9860d0cf2 0x21fc6678a49083e) (w 0x224c32388791112 0x2b544478891110e 0x1c864418721110e 0x30e2391c78b0e45)) (q (w 0x191c3918a230f4e 0x20fc4498887894a 0x220454c84a50c3a 0x221444187530e42) (w 0x118e44784631122 0x18fa390c42b090d 0x53c5c84753964a 0x26164c28586907f))))) (q (q (q (q (w 0x1a3a4eec6cb0e35 0x198a172c2e505d2 0x18843128679158a 0x4cc0ef49e78c8e) (w 0x2c6e25289949533 0xfc2592c32b138d 0x1e1432a4b678732 0xeac1f847858e2a)) (q (w 0x2f1604b848e976f 0x26e627489b903bd 0x1e12605c479166d 0x123219cc3390986) (w 0xce433c44c388ca 0x11ec31643398cfe 0x2f7a3c2c5db1332 0x10642a04bdf8826))) (q (q (w 0x1e40f44c158826 0x19fa60fc491182f 0xc0c3194aab9556 0xabc1f94c2b8c22) (w 0x30e61818633185f 0x2d025bec5df16f9 0x27fc38e4b4188f2 0x30ee2c387471446)) (q (w 0x2c42428c8510aa5 0x188433f4c5d88d2 0x224c2af888298c3 0x26e2231c88508c6) (w 0x152442c6c31446 0x10dc24849b9819e 0xf2418c8a1898df 0x31ce12b8bd89433)))) (q (q (q (w 0x321612b84370b99 0x2fea648c4cb0965 0x32c621984f901f2 0x332607e80f51721) (w 0x333e2e384551335 0x19ca66bc7330f01 0x32721d6c5e3075a 0x9ac12c4c9d8856)) (q (w 0x3376216848e99b7 0x31b2670c4a509cd 0x792636c4331302 0x12942714ce38352) (w 0x48c5ba887899cb 0x1e3a673c881103e 0x223458d878b0f36 0x7e443d8c71111e))) (q (q (w 0x2cc22e881f19ce 0x2204441848f090e 0x115422788910fae 0x2cf45c28b390ab2) (w 0x1e642c684fd17ea 0x224c43f88890b1e 0x191c50b478f88c6 0x48c2528982911b)) (q (w 0x33ae2c6846299d3 0x2192676c14b03cd 0x732677c647094a 0x33bc4474cf187ae) (w 0x2c740d48ced10ee 0x220c2ac8ce7163b 0x1f5c44884fd1126 0x2cf459c8881170a)))))) (q (q (q (q (q (w 0x113c243845d091e 0x33ac2ba8bf50b1e 0x339e43f888908c6 0x339c0fb8b1d103d) (w 0x22443eb8881091e 0x2cf45c28b39089e 0x21fc444858f09fa 0x2fd43c787b11126)) (q (w 0x118c67588830aea 0x154452e84ea8f1f 0x14a42198bea8f63 0x21e243fc88908c6) (w 0x1cbc34c8a5b1846 0x2654672879b0e6a 0x108443f8881094a 0x15f4209877908fe))) (q (q (w 0x32f42c7858d09fa 0x224c441856708c6 0xef2231c78f0ffa 0x118c447478f9406) (w 0x18b42ed8be088c7 0x21fe0fb8ce890f3 0x18b2444c12113a9 0x2afa4cac41f08fe)) (q (w 0x176c2e34b1d824e 0x2fd61d4867297d7 0x19bc65ec4d50cb9 0x15b41058c7a99cf) (w 0x33be0a081ea99d7 0x24a679c0b303d5 0x65c2a94cf588fa 0xf407c822099ef)))) (q (q (q (w 0x33ee21a84f899f3 0x1eca67ec49b1141 0x157c6634cff8936 0x11cc2628334998f) (w 0x6f40dd82650532 0xcd60d488448533 0x27b2262c52b09f1 0xe1c4564d018c2e)) (q (w 0x34160a187d89a07 0x3412683c0770445 0x15fc4568a330a36 0x34261e7867e9a0b) (w 0xcd2685c28105a1 0x2ec465643358356 0x228467f88a89763 0x343e05d848c9a1b))) (q (q (w 0x344628d838718f9 0x344e0cc819d0d19 0x34561c083d107c9 0xf441f283370cf9) (w 0xb6416d86889a2f 0xf245748cac9a33 0x66c0cf868a9a37 0x15d42b9841e9a3b)) (q (w 0xf92690c5891a3f 0x8aa691c3c306fe 0x25ca692c2d905b6 0x444224d2788c2) (w 0x123a694c8a5002a 0x158c4ee4d2b9a02 0x288c38e87270aca 0x18f238ec4a513fe))))) (q (q (q (q (w 0x2d467f49dd8c8e 0x336a67fc61710ee 0x22a266dc0390596 0x173466d863519fe) (w 0x113c22a848f114e 0x121c2f9862c99ff 0x1854454844f08aa 0xe1c5434cff99fe)) (q (w 0x1ecc44b812303fa 0x27b405a82fd1042 0x172c453861910ee 0x18b416b8cdb0be2) (w 0x34b604b84870c6a 0x2d4455887f0f65 0x185c68088771042 0x25c44f8d2d1152))) (q (q (w 0x22b43ec889d091e 0x228459e853b0a4e 0x104c22a844f19fe 0x21fe27e88a51136) (w 0x210267fc3cf19d5 0x2e62420c6470abe 0x2c6944d018ac2 0xfd415783a71a53)) (q (w 0xc341f983d70c66 0x1f643d988970ffe 0x7ec0ff820103ea 0x221c38e4d2d914a) (w 0x225a38ec6470e46 0x84410987b318e2 0x1c7444e89810fb2 0x25dc33185d1088e)))) (q (q (q (w 0x157c42086790f42 0x210c44c88a51136 0x1c7632384fd1146 0x2282443cb1b0f35) (w 0x134c38e8d2f8b1a 0x180c305841f115e 0x22ac43f88a51136 0x15642af8d2e9a63)) (q (w 0x12408281689a67 0x1b1c08c8c230712 0xcb427d876d063a 0x18fc24f84a90946) (w 0x1b7c35185950c7a 0x30343b4876b0e16 0x2ce429584670fb2 0x210c44c88a51136))) (q (q (w 0x19e414e84fd1146 0x31b2024c6470cfa 0x208410887d9175a 0x21041868d2d0f66) (w 0x1241e488a1112e 0x1e9c51b8d330cfa 0x1e34357869913fe 0x16a433187950f16)) (q (w 0x18b43198a490ba2 0x226c32f8d310c8e 0x187443f84fd114a 0x12644a88af1156) (w 0x22b40b4cccd1931 0x126452889b0092 0x229c410861913d9 0x18b42c385db1a5a))))))))) (q (q (q (q (q (q (q (q (w 0x123c58d85f30e8e 0xcb6457855f090e 0x1a8e64a85db17bd 0x226c19688a1167a) (w 0x227445584fd114a 0x336c247432d8092 0x1e9c31e85930b9e 0x29242e886630f16)) (q (w 0x34c4323862d0c66 0x2274252832d115a 0x13f445288af0092 0xef2024c8ab10fe) (w 0x12444f432d831a 0x1da62af8c3a8093 0x14cc44e88a103fe 0x107c4cd87b30a46))) (q (q (w 0x11842fc80b51042 0x123c69588af113e 0x229c43b88ab090e 0x12445486150c2e) (w 0x210c44c88a51136 0x2772024c87f09fa 0x2b416945238b26 0x1db61e48aee8ed7)) (q (w 0xb42420c61710ed 0x2ec24849ed85e6 0x12c626584b0981b 0x31b6587825d05a9) (w 0x34ba687c4651a1d 0x26fc2a981ff0ab2 0x1cd439786c314b6 0x227c0d08ce5094a)))) (q (q (q (w 0x20843d988951156 0x130c04b80b90152 0x10cc44e842109fa 0x343c43b8619114e) (w 0x134c2c64d2b8092 0x126466987b29a5b 0x694234871f1042 0x154c2a8818d0342)) (q (w 0x12dc69688a10abe 0x296c25288a31132 0x108427e8ce50e5e 0x26444104d318092) (w 0x150c2a9818d0342 0x129443f857f0abe 0x2274672872f14b6 0x34ce024842109fa))) (q (q (w 0x107c69987991141 0x28dc61187ff1a62 0x1cd4397869914b6 0x10dc44e884519ca) (w 0x229444d88a70866 0x124210887f09fa 0x22ac44a88af1a56 0x14a45244049913e)) (q (w 0x2272695cbdf0c16 0x34ac20f8b391a62 0x22bc43f88a51136 0x16a444f88ab112a) (w 0x34ae02486151152 0x229452486030e39 0x227464c88ad10fe 0x229444d841f1a62))))) (q (q (q (q (w 0x16a4455889510fe 0x228402486151152 0x1c76457889f1a56 0x123430082c90c65) (w 0x21dc38e84610c16 0x185430c85971152 0x297a024c0490b52 0x2c4238ecce5094a)) (q (w 0x10416a487780c6 0x34ae64a8b3c90ff 0x18ca698c5f50c65 0x30c2474d338c16) (w 0x161c50085509a6b 0x155c52e84e29403 0x151420a854894bb 0x15264528d288a8b))) (q (q (w 0xc1c694c3a707e9 0x34e61d083f09a6f 0xc044e64d3b87ae 0x34f6024858e939b) (w 0xfc269fc7991709 0x9d45bf4d4187ae 0xb4a6a1c0d501ae 0xf5c2a44d45816a)) (q (w 0x3c40eb4d4787b2 0x11645c74d4983a6 0x9726a5c0db04fa 0x92c1674d4d84e2) (w 0x74415680929a9f 0xe9c2a44d51839e 0x6440ee4d538742 0x355e10587f69aab)))) (q (q (q (w 0x122621a80af0911 0x19b26acc435134d 0xc6431f4ca39946 0x2d0c6608b4a9ab7) (w 0x1eb457e882e9687 0x13cc67c84f895fb 0x357617986329983 0x1f9a574cae907cd)) (q (w 0x324427c4d5f86ea 0x35860a9885e9923 0x1b9a6b1c0f70449 0x94c1b446e78bb6) (w 0x88c11082d49acb 0x10042018b509acf 0x35a60618aae96a3 0x96260fc0b9183d))) (q (q (w 0x35ae2e385cf04e2 0x27ba6b6c5d71595 0x33240f34d6f8c1a 0xf9a6b9c14d1ae3) (w 0x13e26bac3c70412 0x35de21a8b3b0996 0xeea620c0bf1881 0x5340f34afb95f6)) (q (w 0x35ee22a85cc9af3 0x35f63f1814d0fa9 0x35aa6bfc4330b9d 0xc9c1b34d818866) (w 0x323412d823304da 0x361618c86409b07 0xd526c3ca951289 0x334449c4d898632)))))) (q (q (q (q (q (w 0x2b2a6c5c5a10b46 0x17326c6c3ff0b32 0x13bc2474d8f8866 0x364e316893c9b23) (w 0x206343869d0101 0x323234ecc4d0cf9 0x36566c18c4d8072 0x27aa6cbc2dd1959)) (q (w 0x5726ccc1510296 0x7b26cdc007001e 0x5446b14d9d9b32 0x19ea6cfc36906ca) (w 0x176c2e44da1958a 0x8c41358aea9b47 0xd940a8825b0466 0x146c3494aeb86ce))) (q (q (w 0x2fc54e4da58c8e 0x35ee2158d7a9b4f 0x2d3a6d4c45114e9 0x6ac0f44dab9a86) (w 0x36be2f2862c9b5b 0x1eda6d8c13309cd 0x36ce469882503fe 0x230c41b818f1025)) (q (w 0x36de0908a869b6b 0x27526dcc61711b5 0x1a2c36a4dbb8266 0x1f2417d88dc9b7b) (w 0x4400587589b7f 0xbbc0054dc19282 0x2c4244dc385ea 0x7aa6e2c8bf0022)))) (q (q (q (w 0xb3a6e3c13f017a 0x4400582230442 0x1c46164dc9847a 0x2e62616c2d1059e) (w 0x546e24dcb894a 0x372600a8dc89b8b 0x20cc00580110e89 0x19926e6c833002a)) (q (w 0x544264da19b42 0x373e46b800b0022 0x8ba6e8c0bd1099 0x30626e9c0b7017a) (w 0x375e2528dd58c8e 0x199a6e8c0b71ba1 0x10dc0214dd9930a 0x37762528c189bb7))) (q (q (w 0x377e139826d059d 0xdaa027c04f0305 0xa2416a4de181f6 0x157c2b088189bc7) (w 0x1ed424d88ba9bcb 0x159c4644de79186 0x205c28d87ce9bd3 0x249428d87e49bd7)) (q (w 0x22ec2b088009bdb 0x35e60d48d789bdf 0x2f405880b70031 0x37ce05e81ec9be3) (w 0x2e626fac25106d5 0x12b420f4df78abe 0x2940558a4a9bf3 0x15b44934dfb82aa))))) (q (q (q (q (w 0x25426f2cde51016 0x191c3258873103a 0x126c3e44dfd8b36 0x26a64d489549bff) (w 0x38063e686470f91 0x362398c73119c1 0x12040494e0380a2 0x15f2702c1cd03a2)) (q (w 0x2a6a703c413082a 0x381c2c64a9b9bca 0x382e1d483f49c13 0x383601b803d05a5) (w 0x165c3004e0f9ac6 0x20d430c881e9c23 0x19c422a8be2903f 0x2f8c3394e138cde))) (q (q (w 0x384c32e84d5082a 0x3856029818297c7 0x32ba70bc5db0c5d 0xbe431a4e198bce) (w 0x32be65786729c37 0xda405d80c11ac5 0x17b270ec2d306ca 0x19ac13d8e1f88aa)) (q (w 0x38862af882c8cd7 0x20da711c5e30b91 0x143c4324e258c2e 0x182c2ee841e90cb) (w 0x38a61cc83649c4f 0x1f6a715c4a50f61 0x18ca716c8c70a1e 0xe643394e2f855e)))) (q (q (q (w 0x24ac2838d869c63 0x141c28787e69c67 0x1fcc28489329c6b 0x146c3f14e379c6a) (w 0xe541fa4e399212 0x52c6f08cec9c77 0x38dc71c89149bc3 0x38fe1a083649c7b)) (q (w 0x19ea720ca4b13d5 0x14244984e438ef6 0x1cc1674e458fe2 0xd9407b83269c8f) (w 0xf5c6e64e4986d2 0x391c1694e4b87b2 0x39365c2858e9c8f 0x393e18483031b99))) (q (q (w 0x39461d483a31b99 0x12946708cd70c85 0x9dc13882d29ca7 0x39566d4848e84e3) (w 0x395e27e86731c79 0x10742d185430cd9 0x1c9272cc4170b4e 0x114c02a47258dae)) (q (w 0x13e40c480411cb7 0x1eb410a882e9cbb 0xc1c2a449c39386 0x15d47264e5f8602) (w 0x398e087818a9cc3 0x2112732cc9f074a 0x33e2733c139027e 0x1bc67a4cf9880a))))))) (q (q (q (q (q (q (w 0x28e605a8a3880df 0x354a67ac1551b31 0x270c6d94d53872e 0x366671a8e389387) (w 0x2d02605c4031815 0x5047334b41880a 0x1e5e00a87969b67 0x27b271ac13f1879)) (q (w 0x55c6fa49ed8512 0x329e20b8ca69beb 0x36326cec9c91b39 0x1694713421f843e) (w 0x1de620c87789b1b 0x323a4dec00d1379 0xfec38f4c8f8012 0x384e54a8e128e3f))) (q (q (w 0x2d5a713c23b1cc9 0x166c40e4b57800e 0x37f63248dfc903b 0x2b523cbc23d0f2d) (w 0x84c6884e398a5a 0x1a1c34f80a29a23 0x24d40fa88188147 0x371645f8dc48d3f)) (q (w 0x323262cc03718b1 0x191c4d04e6584a2 0xf40f549a199ca 0x4340d48e049ccf) (w 0x303a702c00f07ae 0x170c6a64c0f800e 0xe3c6e44e698082 0x2cf46014e6b872a)))) (q (q (q (w 0x39be0a58b729cdb 0x96a738c5ff05a1 0x39ce72483270012 0x16943174e75867a) (w 0xcf41b34e778b46 0x39ee01b83689cf3 0x384a73ec1a919d9 0x8f41104e7f84a6)) (q (w 0x81c4014e818022 0x30b603b8c2c9d07 0x17b62e48c7f0bd9 0x20b2742ccd50aad) (w 0x1bc41c54e879bba 0x302c2c6438b8d8a 0x1bc673780148d8b 0x3a260a58c8319d9))) (q (q (w 0x3372745c14103cd 0x9441104cdd817e 0x5446b34e8d9b3e 0xd2c3374e8f8296) (w 0x3a4e05881ea9d23 0x3a5606080bb0e89 0xd9a74bc0c11585 0x2bba74cc66f0682)) (q (w 0x546b34e9b879e 0x8f46e180111d3b 0x1d5a74fc2ef05ea 0xbbc6e18011002a) (w 0x23641c78ea185ea 0x543ba4ea39272 0x2514752c00b0022 0x29440a58c829d4f))))) (q (q (q (q (w 0x2d440618e8d1d1e 0x27ac67a8a4e9d53 0x33844844eab801a 0x3842756c9311232) (w 0x191c48b4eaf8c06 0x26143344eb19226 0x3ace55683b0930b 0x19f275ac0f502b1)) (q (w 0xd9a504cc4f1412 0x129431e4eb78292 0x3aee2ba8b389d73 0x39aa75ec5671835) (w 0x191c4a44e6b8b42 0x370275fc9451282 0x543ba8a0b0c8e 0x3afe75f800b0022))) (q (q (w 0x2c0088015044d 0x94c2f64ec18b42 0x3b1600a82209d87 0x254a763c23d0022) (w 0x2492764c9570c8e 0x248a765c8170ace 0x22b2766c8150ace 0x13645a14ecf8c8e)) (q (w 0x2e9c200848689b3 0xb26164848c974f 0xb42637c0c118dd 0x113c59b4ed185fe) (w 0x3b4e27b84fb149e 0x2c7a76ac50f19c1 0xe473d4b1f8842 0x3b5e0a783669cf7)))) (q (q (q (w 0x2bba76cc25306c9 0x27845774edb8ef6 0x339c71849e18b0e 0x18d276ec5e719cf) (w 0x3b861848edf8bbe 0x20d26a7c2f51a9d 0x32f43394ee38c2a 0xea42f18ee58cde)) (q (w 0x162c13a8a7c9dcf 0xea43374a7d87ea 0x3bae18c83569dd3 0x3b02721ce430c7d) (w 0x3ba63378ee90746 0x2bba776c45d15e1 0x35f2777c3e713f6 0x1f52778c4df02a6))) (q (q (w 0x1f52779c14b02a2 0x2c3f58011002a 0x2c1114ef58fd6 0xc8c1b24ef7802a) (w 0x3bee0c7880a9df3 0x322a77ec1dd137e 0x16943164eff8bb6 0x1dfc35f4f018b46)) (q (w 0x3bea782c63f1e07 0x18643ab4efb8342 0x3c2673b8dc89e0f 0x3c2e11f8281059d) (w 0x3c363f188891139 0x3c3e09981210fc5 0x4400a800b10bd 0x1dcc10580189e23)))))) (q (q (q (q (q (w 0x82c10387a89e27 0x74403680929e2b 0x6843fb4f1783ae 0x6444004f19832e) (w 0x208c09188b69e37 0x48c44e4f1d8fb6 0x1f0278fcf0f0fb2 0x62790c1f703f6)) (q (w 0x24ac7884f238022 0x3c9600587569e23 0x3c9e49c8011002a 0x6ca794c0151b81) (w 0xd62795c013002e 0xb7c1f34f2d8266 0xeec03282869e5f 0x1cec6274f318772))) (q (q (w 0x73404685769e67 0x18644964f3583a2 0x2ffc3058c9e9e6f 0x36162528d849e73) (w 0x19f279dc5bf1999 0x28dc1dd86410a9a 0x1e1a2a6ca050efa 0xcc418f86550dca)) (q (w 0x1b9629e858e8cab 0x169e2d385a30cd9 0x20242ba88e51709 0xfca79ec52b121a) (w 0x159c5044f3f85f6 0x391c6cf4a0987aa 0x3b460588ed09e83 0x2cfa7a1c30107e5)))) (q (q (q (w 0x1e3c2aa4b3f846e 0x227478f8c268f1f 0x3d1e04e81dc9e8b 0x113c2c74f498342) (w 0x2434472841f090e 0x3d362b487149e97 0x21a27a7c38718bd 0x6ac4f5486987a2)) (q (w 0x1c5a7a9c1e91ea3 0x241a2b4c56b0ad2 0x15ac7a64f558abe 0x3d5e0a283689e9b) (w 0x91a5ecc25517b1 0xdc434742478052 0x20c0e64f5986f6 0x3d760d489909eb7))) (q (q (w 0x356e4898eb11ab5 0x7a27afc0af1539 0xa341684f618162 0x3d962b688089ec7) (w 0xb4a7b3c26b1915 0x2d6a7b4c0c104a2 0x2a941dc4f6b8356 0x1e9c2554f6d8c7e)) (q (w 0x144428b855f0ad6 0xf944468abd0e02 0x111414d8c328957 0x161c33f84b908d2) (w 0x1cfc3a6879b0aa6 0xef43c786fb0de6 0xf242af81a11a36 0x6743404f6f8402))))) (q (q (q (q (w 0x3dce30a890e9ee3 0x19c27bac5db0cdd 0x92c7114f778a7a 0x31963638c649c47) (w 0x20227bcc5f70919 0x299c31a4f7b831e 0x6845c94f7d9222 0x3d2a7bfc45d120e)) (q (w 0x3e06472843b082a 0x18d27c1c60d1ab9 0xb3c16880391a9a 0x1654689875c9f0b) (w 0x3bac1dd8d5b0052 0x6bc37987a71396 0xc641e4885511c6 0x188c6194f879226))) (q (q (w 0xa6c260844b08ea 0x199c3328aef0cf6 0x1c043c5879b139e 0x24545178eb11f0e) (w 0x233c1e4890b11c6 0x2ffa7c3c89d1226 0x34fc2c74f898c06 0x163c79e87e29f17)) (q (w 0x3e3e7c588089f1b 0x2af47c8c4fd197d 0x244c758888d1f27 0x7cc7c789089f2b) (w 0x1f8c472890d0402 0x17fc2464f9783f2 0x25c16b82d11f33 0x1a5c38089bf07ce)))) (q (q (q (w 0x6841dd86fb0de6 0x20ac7cb83c9120e 0x233c45b89130632 0x6345284f9b913a) (w 0x1bcc77583bb0232 0x27a27cec319035e 0x3bb45c94f9f831a 0x3e7c1dd86fb0e7e)) (q (w 0x3d744044eed920e 0x27ac10782090fc6 0x2c405e80b70f7a 0x3e8e03b89ea9f43) (w 0x338a7d2cdc70fc5 0x38347d14ce38272 0x1c027d1c0f505a2 0x244c1e483e51f3a))) (q (q (w 0x24241e48eec9f3b 0x28bc1ba87e30dca 0x244c18c88cf1f3a 0x3e944f54eed913a) (w 0xb54775807706ea 0x296437b823f13ee 0x4640c680f50776 0x3bb47d081eb03d2)) (q (w 0xf247cd89130632 0x3bb645b889d119e 0x4a4097806318b9 0x3e6e1ec885698bb) (w 0x7741de80971a15 0xf641d388569a17 0x3e7669d83f307ea 0xf727d2c23f059d)))))))) (q (q (q (q (q (q (q (w 0x1a646854fa78696 0x382c7cd4d0b8d86 0x2e4a7d4c3f316aa 0x1cfc4b889bf18ba) (w 0x6841dd86fb0d2e 0xfd458689ee98bb 0x3c7c04b83f31f3a 0xbd417788569f57)) (q (w 0x24227cecf9d1a76 0x18145884fad8936 0x20242b38be70cfe 0x3c7c09780991a76) (w 0x1e6c4b889bf0252 0x1bec37986970e7e 0x215c48381a10776 0xbec17789110f7a))) (q (q (w 0x227442a82fd05ea 0x25c47d589be9f5f 0x6841dd86fb0d2e 0x3eae45b889d0632) (w 0xb4c140823f15c1 0xf5c7cd4ae185a2 0x3ebc7d589069f37 0x227448983191056)) (q (w 0x30747a24fab916e 0x20244838f9d0342 0x20ac7d583c1079e 0x3e927a2c8b71226) (w 0xdb44f783550546 0x3bb27d2c3f307ea 0x281c0f04f459e8a 0x20227d7c3bd1f57)))) (q (q (q (w 0x7dc0f887e31a76 0xbec17787bd10ae 0x63c52b4fb185ea 0xf0445b88091f4a) (w 0x1a447754a5787e6 0x3e747cd8f1f1bbe 0x2274489831914ae 0xdb41f983c1116e)) (q (w 0x3d144158fb107ea 0x68448346919dda 0x3d167d687bc94af 0x6c452c823f1699) (w 0x202408c8139079e 0x34ec4f48f9f03d6 0xb527cec0c3116e 0xfc01e85cf0bf6))) (q (q (w 0x3e745af81eb02ba 0x1a4430a890f0186 0xbbc42b82fd1222 0x244c18c8eed05ea) (w 0x2b827cec8b7113a 0xfcc1e080c3188a 0x22dc44e89130632 0x1a467ce86911dda)) (q (w 0x1a02570c5dd0c69 0x3ec5284c45825e 0x8c2228ac89ddb 0x11cc02d84c901be) (w 0x7740ed85870cfa 0x1d343cd81bd0376 0x1bec37986b70d2e 0xf3c0c7856d0776))))) (q (q (q (q (w 0x11ce22c863480b7 0x2b627cecb850b15 0xd240c281810066 0xe46a64f9f8686) (w 0x1e2c13386649a9b 0x3eb62b08cf69f4b 0xb4232bc4bd0cad 0x16527d8c9bf012e)) (q (w 0x3c2c1dc4fb38eba 0x3ed609f8af49e17 0x30c6718dc71ea5 0x7ac7d181e89f6f) (w 0x135e26b81d69f47 0xc64785cf0b1b11 0x1c043798b129f73 0x17445718d889f77))) (q (q (w 0xc644894ae3847e 0x3efe1d188569f7b 0x3e1a348c691122d 0x3d546654f878c32) (w 0x185c30c8911121e 0x19147c4867a9f83 0x3e2648789111eea 0x24241008fc11f0d)) (q (w 0x20ac48b88cf1102 0x3e1e7c3882a9f87 0x34ac5ff85ef17a9 0x1864488890f14ce) (w 0x2204472890d0c2e 0x22dc7e18f8717ab 0x3e1e48b86911102 0x14442ca856b0e19)))) (q (q (q (w 0x22342558abd0a2e 0x38d40d48f508e1b 0x20243f187bd19a6 0x3d461068213042a) (w 0x238c4898eb10e1a 0x220430c89171216 0x22dc48b83c91212 0x3e1c48a8a2f0e1b)) (q (w 0x3f027e1c691119e 0x3f0c7e0c8811ea2 0x245c34888b71212 0x1a4a7c3cf87119e) (w 0x163c2c684fd0ab2 0x245c48a8a2f1d62 0x34ac65285888d27 0x2444487869314ce))) (q (q (w 0x239448686170c32 0x11fc20f46939102 0x18da517c633152e 0x11fc24086379a96) (w 0xf243498f869a97 0x22dc48b8691119e 0x295652a83548d27 0x2b327c3c89d1f7a)) (q (w 0x164c37b85c912ee 0x3ac418c8f6d0772 0x243c45b889d1226 0x245434888810c32) (w 0x3ef628b8a44959b 0x22dc7c3823f1599 0x3e1e36189be959b 0x3624374854d120d)))))) (q (q (q (q (q (w 0x245c4898eb10632 0x227456682c1122a 0x2b363488881116e 0x27c05081290d15) (w 0x1a544fb82c706b6 0x165437c86f70eb6 0x3ac418c8f6d0772 0x227442a88e31226)) (q (w 0x1a444408619116e 0x295c7d7409f922a 0x22dc04f82c506a6 0x20ac56686911102) (w 0x15ac33e409f913a 0x390c3d386090f36 0x244c7588d5b0632 0x3d643ae876f0b2a))) (q (q (w 0x242c566809f0506 0x242445b889d10aa 0x220430c8617122e 0xb1a04fc9150d22) (w 0x3ef433240a18db2 0x356c3d3878b0cce 0x1a3c3ae87670b2a 0xf3430c88551216)) (q (w 0xb1e75889170796 0x1ef4332830d153d 0x2840d7809d0f16 0xc64163824106aa) (w 0x227445b89131d62 0x2444484882b0d26 0x245434888810c2e 0x27c1e08c1d013e)))) (q (q (q (w 0x4bc5de40a18d26 0x1df40f08d5b0252 0x238c37686e90d2e 0xdec565435390aa) (w 0xd6c6c48129025e 0xedc1da891306a6 0x28416182c1050a 0x238c04f83cd0796)) (q (w 0x227445b88551216 0x220430c882b122e 0xb1a04fc9150d22 0x362452a81af1f4a) (w 0xc6475882bd0572 0xdb41fa40a19226 0x245404f82d70142 0x242434988b7113a))) (q (q (w 0x241a04fc6911102 0xc6448b885518ba 0x1ef40ff889d1226 0x244430c8a6718e2) (w 0x31aa050c8810c2e 0x3dd43be875d0c8a 0xde41b686bd0d1e 0x2edc3f18f0d13a2)) (q (w 0x2741e083cd0796 0x31c43de81ff1102 0x243c48983191212 0x242c42a8917113a) (w 0x244404f8a670142 0x220445b86170c32 0x242441586930d22 0xdec1208354813f))))) (q (q (q (q (w 0xde60cc8f708143 0x162431684fd17f1 0x2bbc33d85590c06 0x1bdc37989770f36) (w 0x2e542e543b58772 0xc342ee842b1926 0x15d451785471e96 0x2fdc2c7858d1e7a)) (q (w 0x243c472890d1012 0x220430b89110c32 0xdc41bd821e876f 0x3624094812f1ab6) (w 0x1bdc1a98a590efe 0xb0c16082850506 0xf3c0c783b51626 0x245c48a8eb1076e))) (q (q (w 0x185c48886191056 0x2f5448983191102 0x4a4622421f913a 0x22dc10f809e850b) (w 0x3baa04fc6930d22 0x87e1be8ad11316 0x2e44f581390fc6 0x79c0f48119006e)) (q (w 0xf347ac82c686a7 0x16543ae8f5515de 0x1dfc3cd80a11ab6 0x242c37b86f313ee) (w 0x244c18c891710aa 0x38f439142c78c32 0x362448383a1035e 0xc24181836d10ae)))) (q (q (q (w 0xf0416083f307e2 0x6341638b13077e 0x242430b891106a6 0x245475889130632) (w 0x1a44440889d122e 0x27e349809f116e 0x215c163c3a307e1 0x3ea418483031f36)) (q (w 0xdc62af867c86a7 0x3efa1dbc619121d 0x243c5be8f750606 0x186430186451222) (w 0x1e6c33f867d0c2e 0x185c48846958de6 0x1bde5b283530db3 0x1a5433f86031c2d))) (q (q (w 0x244448789070abe 0x1bcc30b86190f36 0x244c48486f71626 0x215c1808f448d2b) (w 0xfc448883a30752 0xf3c404835307e6 0x22dc04f86950782 0x245c3488881113a)) (q (w 0x2cf42c7409f8d26 0x163434ac57506a7 0x165237cc8090def 0x262e34487238e16) (w 0x1e9c19480a11ab6 0x1e943cd88570dde 0x28bc57783090606 0x2fdc2c682830ab2))))))) (q (q (q (q (q (q (w 0x185c488858f076a 0x239442a890d1216 0x3ac448b89130632 0xed648a889d0c32) (w 0x1e2c52acbf30ccd 0xf0460e8d89035e 0x291252bc9131d62 0x1e2c33386650896)) (q (w 0x16546ad4a678f4e 0x1d743b38eb114ce 0x186452b82410d1e 0xf041e683cb183a) (w 0x21544858915076a 0x22045ea889d122e 0x1a44349809f116e 0x18fc32b8642813f))) (q (q (w 0x1a3c38587870b2a 0x3c7c41543b58d12 0x1a462698a2e8caf 0x33ba349c3ab1eed) (w 0x16523c3c7e31f42 0x3d34332875b0b56 0x12ac382851712ee 0x8041f28abd111a)) (q (w 0x34443c38abc8957 0x27c45b83c91212 0x38f4109888c8f0f 0x227648a89090fc6) (w 0x24243c38fb71ec9 0xf2448984ab1056 0x238c48588b71212 0x12ac415889d0e1a)))) (q (q (q (w 0x242c47189131d62 0x22dc48b83c91212 0xb5c68544ab922a 0x6845778eef0f4a) (w 0x241c10083c90abe 0x24244898915116e 0x3dbc15c8eee8e1b 0x185c10083c90abe)) (q (w 0x238c3868881120e 0x245445b89091216 0x30c0f5470d9226 0x227604f81410f0f) (w 0x3bbc18a82b90771 0x22744408f5106ce 0x3d5457787a50d32 0x244c386882b0282))) (q (q (w 0x12ac1b683870fc6 0xf24484809f122a 0x18ca255c8b7122e 0xe7442b470d85fe) (w 0x1cdc28f489d8726 0x184464b451f8d96 0x2eca308c6330c6a 0x3a459247379552)) (q (w 0x3a3252bc3bd0772 0x39c5884a678356 0xeec23880690136 0x26fc4b88be70cfe) (w 0x241c2af81a11ede 0x258c37989ff146e 0xf9c3de87010e06 0x242c47182d705fe))))) (q (q (q (q (w 0x245c1e4890910aa 0x19fa54fc61d116e 0x1d043d28f7f1d5e 0x6847b78d0b0502) (w 0x242c47189070abe 0x3df42d483c91212 0x12ac45b8917153e 0x1d9254fc61d1102)) (q (w 0x119457847659e9a 0xbe444e86f11d1a 0x12ac472890d05e6 0x3d8c7464aa9813e) (w 0x92442b86f11ba6 0x2aa4612889d1e82 0x27c25588e5121a 0x2a7e4408a9f1056))) (q (q (w 0x2aa648482f1160d 0x2aa416782531ee5 0x2204255889d0512 0x2aa654f8911013e) (w 0x241c565c11912e1 0x22dc30a890f1aca 0xa0453c4acd813e 0x258c5664b07812e)) (q (w 0xf241f38701159b 0x19fa592c8b7122e 0x2b343cd86231eaa 0xf244848aa9164a) (w 0x244444088b7122e 0x22c06b4aa9953e 0x202405882f1159b 0x28dc24d8c230f7a)))) (q (q (q (w 0x1c0438186f313fe 0x27c1b6889d07ca 0x244c25588b70792 0x3aa2592c9171212) (w 0x2c9404f8af108ca 0x2204554882b120e 0x383a54fca9f1222 0x94c6b283651c8e)) (q (w 0x1ef47a489069553 0x12ac04f889d060a 0x1c044b1882b153e 0x245c1e482d707ce) (w 0x3e2244ec8cf116e 0x1c0c51b889d0c32 0x245c1e482d707ce 0x233c54f84ab116e))) (q (q (w 0x18647be489d9222 0x233c54f84ab113a 0x3f044678a9f0c2e 0x242445b8a9f056a) (w 0x227646784ab122e 0x2c46718a6703c5 0xd045f141e38282 0x78c7e04a679c26)) (q (w 0x20243f187bd073e 0x83410982151056 0x245c255889d0402 0x233c04f88b711ca) (w 0x2c1c1de41e39212 0xeea255c1a1137e 0x258c37989711376 0x22760d083e70e02)))))) (q (q (q (q (q (w 0x2f5a4ddc13b13d5 0x14fc3394a9f84f6 0x1f8a29fc39f0bc2 0x2f7c7ca83871c9a) (w 0xf240f188e5121a 0xd92583c8cf116e 0x245a592c33d0686 0x33d2583c915160e)) (q (w 0xc54415836b169a 0x94c45b854d0956 0x1bcc4b18703013e 0xdb4554454d8e02) (w 0xf2465683e505ae 0x3ac42a6890696cb 0x2d9448a89171226 0x245c1e488e5160e))) (q (q (w 0x220404f88cf116e 0x28dc3cf8aee8a9b 0x2c1e48983c90e06 0x18cc31a8bf71b19) (w 0x23945838cad05ae 0x78c1db86171222 0x245446788b7122e 0x28bc2c743b78a9a)) (q (w 0x3484404454d97ee 0x241c59e8c23194e 0x1bcc4ff8a3717be 0x243465687010e06) (w 0x28be489891711ca 0x2f7c31985f31f01 0xedc51782d711ca 0x28be45b88cf03c6)))) (q (q (q (w 0x176c6958ca30b11 0x23944868a2f160f 0x27aa517c3b703c6 0x20ac73e8c8f169a) (w 0x241c61184ab1012 0x258c37989ff146e 0x94c5b287010e06 0x28bc4888615121e)) (q (w 0x245c1e488e51226 0x12ae04f88cf116e 0x1be25b2c60d17fd 0x239448689071846) (w 0x1c0c51b89ff0de6 0xb7c65687011226 0x28bc48881e3076e 0x233c48b84ab1102))) (q (q (w 0x92472443b7916e 0x1f8c64a8b848957 0x273c33183870ba2 0x1e943d0870912ee) (w 0x23944868eb10cfa 0x245427e89170792 0x16342c78559116e 0x2e9a517c8cf03c6)) (q (w 0x2cf423f847917fe 0x24342c7858d145e 0x1632517c1e311ca 0xb5c472890d0a9a) (w 0x78a2a6c1e3145e 0x8247c64a2f8b1a 0xedc46781e3041e 0x2f560a08cf2976f))))) (q (q (q (q (w 0xedc4678f971056 0x2bbc4894bd7813e 0x273c3818a3717f3 0x1ef45eb87e3070e) (w 0x233c45b83c9176e 0x81437c4bb78ab2 0x239448686e50fc6 0x22047d08fa28df3)) (q (w 0x24545db82d705be 0x3e5c4158a2f0df2 0x24441db81e3119e 0x3520f1c9170a9a) (w 0x3e7c1b1417582ea 0x3d2216fc33d0466 0x2021b1c55f16da 0x47c23b805d053e))) (q (q (w 0x6f41de867f0236 0x1ae434c8a371716 0xf3c3a887490d86 0x3d0c42b405d831e) (w 0x78c1c783951f36 0xc1c7cd4081813e 0x78c04083f107ea 0x176c17e8bca8103)) (q (w 0xddc1f2411f8732 0x15361bb87fe876f 0xc8237cc4a515bd 0x157c492485390a6) (w 0xb7457b488192ba 0x19062528640945f 0x19fa57bc0c105a9 0xdbc692871508e2)))) (q (q (q (w 0x204430a8812976f 0x307606082d297af 0x13aa622c96503b9 0x118a62ec3f907fa) (w 0x8fc15d8c9385a6 0x214a15dc2d7012e 0x122a10ec21d01d2 0xb3c231448b8842)) (q (w 0x325e30c846290a7 0x2f32685c27d030d 0x1a0a513c133144e 0x247a341c7010266) (w 0x2ec5874d258c32 0x34ae30c8950961f 0x2b6a6adc09d13b5 0xbfc5c14adb8616))) (q (q (w 0xa9c70b4e0f88c6 0xb746ad4e13855e 0x390e28385869ab7 0x372a22cc45900a9) (w 0x1efc3e485070322 0x313a6e5c7cb0f56 0x6445b74eaf894a 0x17362f185cc96df)) (q (w 0x150a777c5090fb9 0x19c433784d308aa 0x3d062af87309e1b 0x1fba7a2c2f105a1) (w 0x340c3ec4f4b8c2e 0x2c9c3ee4d0395ce 0x157c4c24b2795ce 0x3c7c09387d0930b)))))))))) (q (q (q (q (q (w 0x9241694f4d89be 0x4477b4f5185ee 0xe943384ef7847a 0x3d9630b88129eab) (w 0x1a9a7b6ca1f19c1 0x109a7b7c1370d0a 0x10846724f718e36 0x2dbe2b08b6e9efb)) (q (w 0x18b2794c9411e51 0xddc3d94f7f8bce 0x8841b24f818f96 0x1f342af87be9f13) (w 0x3886710883c9f1b 0x255a0eac55903a9 0x24827cac81307aa 0xefa7cbc8130322))) (q (q (w 0xae41f34f9f8582 0x258c5028701077a 0x28dc6114fa18d7a 0x39227d1c6f313fe) (w 0xb0c1de4fa5849e 0xafc1618d1a9f53 0xf240d08fa1137e 0x167c2cd86629f43)) (q (w 0x2f1e2af8bc69f6f 0x227a7dec5db0ce5 0x171a7dfc9070266 0x222a7e0c4070802) (w 0x2f0c39a4fc3946e 0x2b361828acc9787 0x2a1c35f82bd13f1 0x22c06a49f983be)))) (q (q (q (w 0x2bc12b8dda9f8b 0x3526edc04b028a 0x34a7e3c0830152 0x5e406d4fc980a2) (w 0x2c00a8f229f97 0x1c00481b29e47 0x3f3e2af89569f9b 0x73a7e8c1a11129)) (q (w 0x43c0c04fd3811a 0x3e261128f889fab 0x8044578fa1113d 0x32e61cd8cb89faf) (w 0x101c00684011ad5 0x4de35381369fb3 0x69a353c30b1dbd 0x20d20d3c6870d62))) (q (q (w 0x8543d546b18c32 0x4ec3a24fdb841a 0xddc28386689fbb 0x3f8632c8f549fbf) (w 0x3a9a2a6c54d102d 0x1dca7f1c54906ee 0x3f96008800b002a 0x6125d0c1ab1741)) (q (w 0x1dc229bc5370222 0x3f9e008800b002a 0x3fa618c84a50c85 0xf6e1ed82ad039d) (w 0x3fae11f811906b1 0x68e0d181a50d15 0x3fb646c861910f5 0x7827f7c61911b1))))) (q (q (q (q (w 0x3fce3c18ff18d86 0x200a7fac1f51005 0x13f47be4ff78ac2 0x176c79c86729ff3) (w 0xabc3174f39873e 0xa861508ef69ff7 0x7727fec1f51001 0x7fc3d54fff831e)) (q (w 0x1a7c41e500183ea 0x23244df883c8d3f 0x40046ab87aca007 0x40160f8880c9aaf) (w 0x1dc27bdcf7b116d 0x185c49750078c2e 0x402e72583f0a013 0xd8a806c6171279))) (q (q (w 0x12fc32a436383fe 0x313c611867d01c6 0x296c51b81bb0f22 0x355435e86b5140a) (w 0x313e1e7809d03e2 0x403e10081fb0fb9 0x404610082130fa1 0x54008800b10b5)) (q (w 0x7ec0fa87cea027 0x1f4410387f6a02b 0x24f47f35015a02a 0x24940d088c69fcf) (w 0x404e48e9012a02f 0x231a792c0111e49 0x8443de50198a36 0x1f0c791501b8fc6)))) (q (w 0x1f3c10887aaa03b 0x30e443a4f159e2a 0x161c30b855f12ae 0x257280fc9630e8e) (w 0x810c7f50a36 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(26,569517707961641409315949715604),(34,693282995252667918627511648273),(36,14564114486),(39,7969898747490334834823),(45,20771215915279992755492794126762762269),(46,480499473145944359174848778923432426545168),(53,8117274542246028501131),(55,111611974123661),(64,117658281451606),(79,14362787926),(80,11437526291494759424041),(81,163421989087055435124835434502),(137,65289853400927223210492040),(138,66498742214450520209424524),(139,116560246309013),(143,616566985941803192001534238888),(155,118477903405421912725274630),(180,9187505488733838819522),(186,8006576061755792933004),(209,122407096840672632358789126),(211,1338782645162543749576811622776838),(214,10604478619),(215,3383607),(234,6936682921528617173085),(241,14362869846),(267,80273610948643),(270,282270278373146871828672757766),(271,299616552599018869327990562838),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(277,14905419600110310195234),(278,873791246241448070),(279,873797843311214726),(286,107214464712872),(291,10847144907794660253719),(300,819750800968704134),(301,1035923583082487942),(302,1035927981128999046),(312,128104850071694),(319,70124486732194071539032209),(322,117570471175457090184601610),(323,1342097980676988938),(327,95669055742090),(332,25942769225122153478127861994331950864809295323162),(336,1026919682966642856),(338,132502896615590),(349,3288653839),(355,136902151209141),(356,111062554108075),(367,57128534202868601499861136),(368,1080959577744744497),(370,123616834470152191827386402),(374,2271877479334687806636249575604240),(392,594279228055603321694535753872),(398,11289668611578937106450),(399,11289920813158069854226),(400,11289920815357093109778),(402,101716839293074),(403,12081062034),(406,1414215499172503594),(410,6715331001493094449206),(412,517249969341432039186687935647780430217282),(425,1121521666641985730),(433,309514329630174494103362068497),(440,14020088509750865256508),(444,117570471193471488694116358),(453,2028399433919380983149711151349784),(454,614054529363309102598229131288),(470,1121523315305160857),(474,503638508511097501600358499547805483597858),(475,11806461178467179749408),(493,66498004479808205233537172),(517,14794739153262386675778),(531,1468229558448218118),(535,127008090284233),(541,1035945575597015234),(556,1049431081818857606),(557,7969898772231695442056),(559,181424519471114),(561,1425454),(569,132504641470601),(580,118211057164423),(581,13557153863),(597,828762948831142057),(599,14363033811),(600,119311374639250),(601,14228807826),(602,14363025554),(609,1163403),(610,1013428126947156118),(619,8117544790661948219532),(620,616568195126043881590753001672),(622,73752592532275843088703636),(655,2434136767347830231678982132613144),(657,13651613000388079149138),(667,9187437916593593720982),(671,1121523314298642585),(674,1117015867454570648),(676,819754099772031030),(678,9150404801458388541468),(692,123315045737123898500644930),(700,15034196124),(701,10671538315),(706,12618009843415447429145),(714,23757373539),(715,1884387),(723,16711983320),(742,1121523314097201318),(745,13872496542763753201752),(748,13282160193960348811304),(756,1080992019110232232),(757,1117020816129196200),(758,9150666051479267508390),(772,1639371844329504812),(775,124258572689581),(776,75264524628591470422917293),(777,131957301805228),(781,213862528630830),(795,8892393589807288295564),(800,13651113095329869389874),(810,36272091640008663909163026),(811,7896026205551489368087),(813,16645005492),(814,16443408564),(821,131957033476281),(826,1121520015226888345),(832,14351864145614343323654),(833,11843201539279130345503),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,8892357585753643434160),(841,1121530462734917785),(842,9187505493132287951005),(843,3514655),(844,3547451),(845,37782916774058281973399612),(846,114857140314784724117061689),(847,1008893188419584033),(849,1121528812729376962),(851,132506654679185),(853,3449113),(854,3514649),(855,3547417),(856,126454440779806),(858,3416349),(859,3514653),(860,3547421),(861,309517654212945806846964482062),(864,2810177),(865,3547423),(866,1026944424662884552),(867,14647165183078376472610),(868,14794739135668052885538),(869,14499591248083033849922),(870,217710819328046),(871,96217939001483),(875,3350827),(876,131955757334575),(877,8264857497636577525856),(878,14497276039),(879,3186995),(882,16711950489),(883,1121528813870129327),(885,136905573990457),(887,3547447),(888,68915560944106289157628051),(889,3383611),(890,864778549428609088),(891,1121521666641903773),(892,111830250545370408986271794),(894,1711498158918041660),(895,80273610948675),(900,3547457),(901,3187043),(902,132506990272657),(903,215511796072494),(904,14647165200672710262850),(905,224307889094702),(906,14942313105852063088706),(907,15052993570294320398402),(908,3187015),(910,34760011924706101771681818),(911,3689727158897085054986),(912,15503802569),(913,26106183779),(914,2711851),(915,103375185313602399407587400),(917,14905428604010761609222),(918,9150593972441799458873),(920,284755528881373903497283764246),(921,3514711),(923,4888496507156391971702417220108313),(924,2842945),(925,2842911),(927,3514715),(930,711649014735487006),(934,3514721),(935,3219811),(937,111832427540413526741770338),(938,3285347),(939,1035908187906162790),(940,80273610948722),(943,3383655),(946,109110167356652005697847362),(948,20771520163812818279267756103218511904),(949,792729752825897095),(950,114852565094406981989965883),(952,1080944184179867760),(953,702641815480746012),(954,1116972981198831736),(955,136355079839911),(956,15101173958),(957,3121523),(958,3416435),(959,3449203),(962,1121528813870309581),(963,11745353878),(964,8892375595203209781421),(967,27808651491857247890653210),(968,11585118278274758623261),(971,1026919683100868776),(972,15101173917),(974,1715919842378825750),(975,1843293),(979,3383667),(983,11806208973589243494429),(984,27808651550416138681237526),(1002,684627416971264024),(1021,132505983885488),(1038,2454431560583041301546289728946210),(1039,126455515430942),(1055,1040449725516931219),(1056,100067235995702),(1058,819735405792378934),(1060,80273610948666),(1062,864771402066083904),(1063,1035943925054292115),(1064,27808651527870649867649038),(1065,96768433111086),(1067,963869287847886934),(1069,80273610948698),(1071,1008886590141939808),(1074,4464634531228745654297),(1076,123617277192009961460531234),(1078,1163339),(1080,4612172457219889520669),(1082,98967590600828),(1083,2804242887868810387462),(1084,616566986052641299475461636290),(1087,896312544523829383),(1088,136347495702621),(1090,130881457380253090363727894),(1091,14056936948707468443735),(1092,16926990841650492131713038),(1093,7707625169460437396075983185444930),(1094,309521584070535900715876286496),(1102,3732416480631746550397719739105311),(1144,990879339733221515),(1199,126453434687504),(1200,16108011694),(1201,3383583),(1202,2629919),(1203,1445673074652561430),(1204,13557391499),(1205,9150621011629736509529),(1206,11437373169657520209951),(1207,1292568831210160160),(1208,10551947470165694996502),(1209,13557424273),(1210,1292568830941724704),(1211,3449209),(1212,3088705),(1213,36574286156377732283760672),(1214,9039931532844889342146),(1215,1008859099196284955),(1216,8412692696941886718105),(1217,26599578134303431016497166),(1218,309521583664748077786442694688),(1219,126450682552347),(1220,2892063),(1221,30831298194872739230449698),(1222,1654799),(1223,1080950781651984414),(1224,87421510426771),(1225,1022417731398590602),(1226,72846340947973834312057026),(1227,100617260548153),(1228,15503909066),(1229,74962256293719262832951494),(1230,13624721547),(1231,8412670172346411663499),(1232,309521584070549424160954171448),(1233,13557260427),(1234,1679502),(1235,13288743047),(1236,1117024658647875681),(1237,13288923271),(1238,1080949679992873053),(1239,87421711704206),(1240,86441553801713007995387935),(1241,8855139778499468304443),(1242,1163335),(1243,13288857745),(1244,7379494858986439647366),(1245,64684283546847403920375894),(1246,8412683683694915035271),(1247,10551947470165694996494),(1248,86441775180659589822799886),(1249,1008911880251637793),(1250,896295497529737232),(1251,282280554095039643588122443794),(1252,968374535870169230),(1253,11437526296992653131814),(1254,106114483200145),(1255,11806479192865622130736),(1256,10551974489564368805902),(1257,2629947),(1258,16926990841650492131688462),(1259,12876277769596593307714),(1260,1044962122311065775),(1261,19647258394216945615552526),(1262,13651153631026661310546),(1263,15101141145),(1264,309521584070576447957808676896),(1265,118208171548814),(1266,118208171557017),(1267,4612231017211802386520),(1268,11745353882),(1269,963850593868234838),(1270,132502896615566),(1271,103916265373852),(1272,6752269523437428572296),(1273,2892097),(1274,132504104665257),(1275,3449143),(1276,160949132097927575430135726094),(1277,3121473),(1278,309521584070549411513952895005),(1279,3383643),(1280,29319845736440270149992480),(1281,2842939),(1282,3416379),(1283,2580767),(1284,37783211917454912755327005),(1285,80273610948732),(1286,716158662817660986),(1287,103915929870492),(1288,106115221586076),(1289,1040432131049119914),(1290,1008893737302753326),(1291,36574286084320138514333728),(1292,309519768837001462063827255318),(1293,2810167),(1294,3449175),(1295,2810143),(1296,26599578080260235488083990),(1297,3383639),(1298,3088727),(1299,26296202859679909463449626),(1300,1292563332980850710),(1301,7121267458605139001480),(1302,106115489980589),(1303,96718529974000387191210001),(1304,1040432131183337622),(1305,9150593984536427307062),(1306,2892119),(1307,3416445),(1308,80274080784430),(1309,10671571083),(1310,69823878667341090608521391),(1311,96768768688287),(1312,14315123807345938333762),(1313,16107143215),(1314,1621353595046060072),(1315,29319845722916825407553568),(1316,9150670557827942875336),(1317,7932924192900087103622),(1318,788217356300238987),(1319,14430003350),(1320,96217939001494),(1321,1085473625686343855),(1322,1693477163070554168),(1323,52174511276858908223245567086349860904),(1324,18136064257745605194104854),(1325,3416411),(1326,27506309415048039130251290),(1327,1544785255830536218),(1328,1121524408642306150),(1329,15503909006),(1330,12765664863547799822362),(1331,75264487744119317680513191),(1332,1085494517078286505),(1333,121508719665298),(1334,123708816875679),(1335,132504104698029),(1336,8301904128513366237320),(1337,891808394335355014),(1338,1035945575462789254),(1339,1026944424327315654),(1340,1040432130981970062),(1341,16108011715),(1342,8302007716804031750297),(1343,85766269542459),(1344,85769557909565),(1345,105558955417664),(1346,15503745190),(1347,19647110820264355939139598),(1348,132506721837229),(1349,127008022642771),(1350,972895731307430035),(1351,118211795427475),(1352,16443138194),(1353,1035914786183626779),(1354,16711983288),(1355,132505715417264),(1356,10551929453568162258958),(1357,15033663581),(1358,15503310983),(1359,1040455771153162409),(1360,1116994424628682904),(1361,11806208971939372072977),(1362,3039547),(1363,3039553),(1364,8523269561548874842287),(1365,114856845238965178563526716),(1366,132503567728809),(1367,14429569159),(1368,1116998273120780461),(1369,7084382987553988771984),(1370,79172421296218),(1371,131951059804250),(1372,195),(1373,1715907196183052320),(1374,37783211921949166198521888),(1375,2332704912893443004169322554933270),(1376,3039543),(1377,10134601863),(1378,3121529),(1379,19647258443769736931311642),(1380,2028448957264014187361744988487686),(1381,10552217703737335218207),(1382,1085462628489371790),(1383,13872496542212319518776),(1384,13872496542762679066649),(1385,1116979576859156510),(1386,14497276105),(1387,55617118538808251510825103),(1388,977373487780929670),(1389,136905372278929),(1390,11208343687),(1391,13651153631026661179442),(1392,132506654941360),(1393,576930535424586147048366473271),(1394,8486322025257252348046),(1395,1116976274834137143),(1396,19647258443765338347929626),(1397,569510755531297408036413628572),(1398,1085473625417785500),(1399,14020088512500852293692),(1400,13557424287),(1401,3121467),(1402,10671538311),(1403,96218677297287),(1404,96216797241383),(1405,18136064262251954405949466),(1406,1080987066475610142),(1407,7084261359569871495198),(1408,1116999922856960055),(1409,13651108582383788974135),(1410,11476918411),(1411,9187564043226448666818),(1412,14430060745),(1413,68916704763853643288092819),(1414,103915594293390),(1415,96218677321867),(1416,2804242887868810346502),(1417,11585073225236054728730),(1418,7121204400513036157064),(1419,132506990731465),(1420,131949046538257),(1421,15237528569424879747159),(1422,2332704912893443004169322554933273),(1423,1040455769877454919),(1424,977391631870337164),(1425,1044931881177317406),(1426,103916131229862),(1427,1116998270905163831),(1428,8412728725739308417174),(1429,123709488177302),(1430,15101239507),(1431,1026944424528674966),(1432,127008023068814),(1433,7084252354570109820987),(1434,118211594215559),(1435,8412710712439907877058),(1436,8412728726839155589314),(1437,118211594076295),(1438,9187505493132019597506),(1439,1116998273120706712),(1440,1026942225236975816),(1441,75264487744119319828267208),(1442,6789090952341408063623),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1445,75264635363109006095352008),(1446,96218408804491),(1447,111063963263121),(1448,13087662239),(1449,8486326530506415587462),(1450,12953493680),(1451,60453412140099823989784715),(1452,9150454358654328406168),(1453,87421510361227),(1454,87421577486478),(1455,10671513742),(1456,12953518253),(1457,1950091627960090650),(1458,136905372786861),(1459,136902151209143),(1460,118211594494102),(1461,1292581477406097430),(1462,1292586425544015904),(1463,29319808829410534100279318),(1464,10551929440923711389721),(1465,828762948898046099),(1466,27808651491856696322809878),(1467,1292566082363932698),(1468,1121520016703504534),(1469,11806479192865420607517),(1470,1085497268072095913),(1471,109412682498185),(1472,109413823348873),(1473,136905372786864),(1474,8412728726838417309849),(1475,16174096433),(1476,931027632500050764523907579929),(1477,10551803340134145040406),(1478,5756068777307792465944),(1479,7379490355387416322188),(1480,127008023134358),(1481,12765709902292852490266),(1482,891808394939449488),(1483,1269899),(1484,29319845736440270149648410),(1485,1562812850090295378),(1486,900821639964467334),(1487,616566985867709920896671514656),(1488,716158662482206859),(1489,16926990841650492131721238),(1490,26599578080272879938953242),(1491,126458401571018),(1492,1085494518957400233),(1493,106115221495953),(1494,15503909069),(1495,13557293195),(1496,309517654212968340240143351840),(1497,309517654397557380915957006361),(1498,1589839395724034140),(1499,284361177655804617240669902433188085618758873109618722),(1500,1654919),(1501,1121530462130856089),(1502,30831261152755906758393862),(1503,111060809007239),(1504,15101296729),(1505,1544764912113598486),(1506,1622031),(1507,12987485177736650776608),(1508,616567892894588977933727752392),(1509,8486331036855090659496),(1510,10551929453568162258970),(1511,130307229155533),(1512,10588976081698453446681),(1513,950360688727310483),(1514,100615985504401),(1515,131956831649820),(1516,127008761045127),(1517,1121530463808970968),(1518,1715924790516842528),(1519,126458200170690),(1520,8486529212283407106242),(1521,75264487744119317680521383),(1522,828762948696744071),(1523,12765561280205473407007),(1524,614085967264501865862003212471),(1525,1121528813870399686),(1526,1697892797673570336),(1527,36573843362462369485094944),(1528,106114683740217),(1529,1843289),(1530,1121523865061171369),(1531,1843413),(1532,114855848632869799334690876),(1533,127008090284242),(1534,1418702609883824188),(1535,136905372827879),(1536,36574286084320138514137113),(1537,1121530462130938039),(1538,36573843362462369216593952),(1539,72846488039968136470396960),(1540,1622155),(1541,1026942225639629000),(1542,111063963394187),(1543,10470252679),(1544,100615380738099),(1545,1121515068766748853),(1546,1117015867454570701),(1547,111611101692043),(1548,4612208486017445355549),(1549,299616249518986732073845473305),(1550,96768768655495),(1551,13288857739),(1552,1292583676697788442),(1553,940939013525403965817992208413),(1554,16174678189),(1555,284744042757759830836367278102),(1556,309521584070549411513952870417),(1557,132504910045357),(1558,7158129430351393734795),(1559,130305081344173),(1560,36573216146123571549315086),(1561,277331515718236839119298248748),(1562,2271889873848535090615370251567138),(1563,13651113095330674655303),(1564,16174817453),(1565,19109721485375914416294164928141738016),(1566,87421241925767),(1567,10551929440373620023313),(1568,1302663),(1569,4021727996733640753158),(1570,1445673074652561422),(1571,8855306451275415355536),(1572,118761685434451),(1573,136903694680181),(1574,824241204979949703),(1575,170161123746613011926532778396934891323409),(1576,13872496542763148582935),(1577,3039579),(1578,35063091961364546388115530),(1579,106115490046105),(1580,118211594018951),(1581,972895731106177177),(1582,188022327369750),(1583,11806353092076122865689),(1584,1711436585461579836),(1585,118761685942470),(1586,277331515718200797126260490274),(1587,1085494518957662409),(1588,132504104698001),(1589,13652184952592550117426),(1590,8486322025257252274310),(1591,127007150432391),(1592,132506721984657),(1593,127008761110663),(1594,68915893012521213693763723),(1595,132504104665233),(1596,923349533773119624),(1597,37783211944482009621430304),(1598,29319845722916825407619104),(1599,127008761258150),(1600,1040450275608289415),(1601,828762947153215635),(1602,127558852468871),(1603,247603725590029681966163705866),(1604,1121502422705299632),(1605,8560329705972183711912),(1606,100616455241874),(1607,127005875232903),(1608,968389931650171026),(1609,96768164479022),(1610,16175136973),(1611,1425511),(1612,9187505488733838868674),(1613,95669055742107),(1614,136904701657289),(1615,9187505488733100589209),(1616,136902151110809),(1617,1121523865866707160),(1618,9187564043226448634072),(1619,136905372664009),(1620,1121523865061171353),(1621,11806479192865622130720),(1622,11806479192865622065184),(1623,1121528813937426601),(1624,127008090284179),(1625,16443408573),(1626,1121523865061089449),(1627,1121523315305275561),(1628,7969817691493336531089),(1629,7084346957107501006992),(1630,16443449524),(1631,15101263965),(1632,7969961822627082592394),(1633,1558357077607989274),(1634,75264229494205337832972438),(1635,309514329630174497402702397472),(1636,127008022683795),(1637,616566985867709920896671506464),(1638,1679558),(1639,74962256293719262833090758),(1640,127558852821207),(1641,10671571089),(1642,1622091),(1643,3039575),(1644,972895731307503763),(1645,100067437764751),(1646,13490184327),(1647,11584893080700599877643),(1648,12618090910408166268950),(1649,716158662683549838),(1650,12618090910408166268998),(1651,9187523489936128270516),(1652,284753715345052483775252078606),(1653,37783211944479808718872593),(1654,100615985512595),(1655,100615985504398),(1656,7121258450306439741580),(1657,10671538321),(1658,824246153117778006),(1659,12765561280206010277917),(1660,116009685147786),(1661,118761685434503),(1662,1008906379672862737),(1663,37783211944479808651763729),(1664,29319808829438021958082586),(1665,1116992773347090489),(1666,74960116147105199498666038),(1667,873792346357121158),(1668,14020088505352482938909),(1669,70427898814747242390536340),(1670,1080987068086222902),(1671,1433739),(1672,4464548965583463874585),(1673,123615100291544634567647238),(1674,11806479223652350337056),(1675,114859759342597481028821024),(1676,117269494144196338226946082),(1677,37781330205425513064038426),(1678,122407096840658888262115334),(1679,8412728729037172129949),(1680,8412728726288393060509),(1681,11806208973589042167833),(1682,15435776047),(1683,13758750865),(1684,106114684625049),(1685,15436054575),(1686,15101272277),(1687,120958493655094),(1688,16174678187),(1689,16174915760),(1690,13288988831),(1691,106114214731921),(1692,106115490029721),(1693,106115020071065),(1694,15100985398),(1695,8412728726837745918105),(1696,106115221594269),(1697,896299898462388364),(1698,96768768655505),(1699,7121294492848293650486),(1700,990895282651816076),(1701,8892326051757407010961),(1702,1049465169229701263),(1703,1040437628540108969),(1704,66498447057536491931697290),(1705,869296444452053046),(1706,10551947455322220896270),(1707,711654512695975969),(1708,14429593735),(1709,19647258389713345988182033),(1710,132506990272685),(1711,8264825944946160115767),(1712,67707778714526292569571424),(1713,873796744135131270),(1714,1040432681274695830),(1715,7158124910807975280774),(1716,118209245339783),(1717,8523413684433464967302),(1718,164714113796514690470278985388312387207174),(1719,1085497815009271964),(1720,1040449722094108819),(1721,127008022716563),(1722,11806208973588706598929),(1723,118211795402887),(1724,118208171581587),(1725,127008157278374),(1726,48060409819999336426815512),(1727,127008761372838),(1728,8523413693779313803398),(1729,8486326528305781686406),(1730,111829918476942290041921591),(1731,15369437304),(1732,11437499272096421175334),(1733,15369691238),(1734,8892398124748299206850),(1735,127558852731046),(1736,119311441256590),(1737,129757943210096),(1738,8486326528305781686415),(1739,96718677547955175890878481),(1740,1008923974476701785),(1741,963870386017198219),(1742,6752224487990373728342),(1743,7158165463547197513866),(1744,37783396497499936803749944),(1745,1121528813870399654),(1746,309521584070576447955929595929),(1747,15503450247),(1748,1049465171377447046),(1749,7453200761692026421388),(1750,87421711663243),(1751,136905372827849),(1752,12617969311018801094687),(1753,716156463526002742),(1754,1080950782457413659),(1755,160949132097932079029763121166),(1756,131954280759343),(1757,26296202859679909463449614),(1758,11031450212346624032774),(1759,797233348962942992),(1760,810742502202163314),(1761,8412584591307564245127),(1762,98967590600762),(1763,96217938993287),(1764,8412526042313250930856),(1765,5030423862522779892640633409757200),(1766,810742502202261534),(1767,864790096045736000),(1768,7084337941660231131200),(1769,7158151948349799022735),(1770,37783396492986989851140125),(1771,37783396492986990186684445),(1772,36574286124867380446691360),(1773,1040432129505370247),(1774,37783212025546253091168285),(1775,101716571013289),(1776,100616455315603),(1777,96218878623886),(1778,10469777501),(1779,131956428898362),(1780,51133398073373),(1781,9150287705671201398812),(1782,1116976276981891161),(1783,1008892084679827514),(1784,788217355763310608),(1785,788217356300238983),(1786,968374537145409671),(1787,37782510941183411468107802),(1788,68916704768357243050016915),(1789,7932924197847889485967),(1790,569488992394374353920775962668),(1791,79172488536161),(1792,79172958330896),(1793,792726453418598542),(1794,58337349292467098156687504),(1795,14832705692),(1796,15101141148),(1797,136902151110825),(1798,96768768532615),(1799,1121528813869735982),(1800,129757808771242),(1801,1121528813870096557),(1802,7969898747490334834833),(1803,1121528814205984944),(1804,136905372410025),(1805,132506721837225),(1806,7158165463547868733606),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,1121502422369714342),(1813,34760011924705551143452694),(1814,1116976276444995642),(1815,132503836164269),(1816,1121523865061171383),(1817,1031447472318914647),(1818,87421443252359),(1819,1117015863091470423),(1820,16711868617),(1821,106115154444457),(1822,1117015867252736089),(1823,1103483076057931942),(1824,6752183951195412414550),(1825,12987052816778924843040),(1826,1008889887065841751),(1827,96768768655499),(1828,101167352152230),(1829,7121294485151041167390),(1830,1026944423790395545),(1831,8892199937224012447774),(1832,9187347845151808798750),(1833,34760233285634986286137366),(1834,1049465171376980102),(1835,8560298174177856389209),(1836,1121522216330772632),(1837,896308694488260742),(1838,534855083523247080756565164176),(1839,7121262966551994310710),(1840,8412728729036769173657),(1841,7969822201690302128264),(1842,824254949143756935),(1843,91819892392071),(1844,128106460790951),(1845,68613661539609205741576364),(1846,616567892451844588970341572791),(1847,828762948898119827),(1848,111612242813070),(1849,69520023853918002529812648),(1850,69520208325863988520140968),(1851,16175112368),(1852,851281496925184150),(1853,101167351849095),(1854,100615985537171),(1855,75264635363083714307678375),(1856,68915413320611904489668742),(1857,7084252339176946802713),(1858,1558354328828919834),(1859,391226835626205710920311881757),(1860,101167351980179),(1861,100615985512601),(1862,58639691477383589835980938),(1863,58639654547857848767987850),(1864,1121523863249158325),(1865,96217938968721),(1866,788216806007496734),(1867,11745288327),(1868,9187523484988258820246),(1869,114852565094406981989916701),(1870,4624869764775942602002249773301894),(1871,8412584591307564245134),(1872,69521647212432485109850214),(1873,69520060747404500412448832),(1874,9150611980242568675448),(1875,1116991675178483832),(1876,828762948495466634),(1877,7195054434899507363926),(1878,12618581870388051640342),(1879,104576695600647841765384221),(1880,117655865303126),(1881,74962292980016535538368664),(1882,6715326496793754263686),(1883,968375087236792473),(1884,13651113095330339184727),(1885,68917073748281861346967709),(1886,2535600816705940878192147867844633),(1887,1116991675178483829),(1888,124806650757288),(1889,74962256293718160435437736),(1890,564559297457987292910505246854),(1891,8412526040113757872262),(1892,131949516464240),(1893,1116978477884440669),(1894,85770296508509),(1895,9150404784419448447030),(1896,1085463728873529489),(1897,8412710711340798935190),(1898,103367622207080622914215958),(1899,968375087236792467),(1900,1040432681274720431),(1901,13688047119174080364604),(1902,75264524470950089563996329),(1903,132506654736553),(1904,132506654875817),(1905,126454441320478),(1906,136904768422068),(1907,1121523313761747113),(1908,9187577554575019221164),(1909,11437499272096421175318),(1910,806240551238287507),(1911,7084234324780115484736),(1912,7932816107608877383704),(1913,6752224486891466080280),(1914,810742502202212376),(1915,1026919682631098536),(1916,828762948898177171),(1917,85765866643483),(1918,10552240204141474078734),(1919,75264524642109965081100456),(1920,1974501),(1921,3039519),(1922,1292596872448065586),(1923,1035908187906162735),(1924,8892141388229699272872),(1925,52178486817342868605389232924977979442),(1926,75264635291046463315312792),(1927,963853886832238615),(1928,1008905284121591904),(1929,47153494062834282639663137),(1930,702645114417979425),(1931,66498447197157976588845200),(1932,711654509138894875),(1933,702611573541429275),(1934,963857191876902935),(1935,963870386016215063),(1936,1008885483583037465),(1937,8412526040113757683728),(1938,69521647153881291303305318),(1939,1035926881885814886),(1940,98967590600818),(1941,13087522971),(1942,11437373169657520111647),(1943,11806425149670160719904),(1944,94911671369464737698267180),(1945,10588994098295986184221),(1946,67707668164669538577842321),(1947,126458870366255),(1948,75264524642111065398108313),(1949,128108608643277),(1950,8302030247994227081244),(1951,106115489980561),(1952,309519770017737215563647942678),(1953,106115489964177),(1954,788225053955334286),(1955,10551749296938616569873),(1956,86441553675605619815735313),(1957,131951596265496),(1958,6715326495140123959319),(1959,11806461196059701379097),(1960,824254950418817166),(1961,64683398121143515860746326),(1962,1121530462130839705),(1963,828762947891437703),(1964,123617129618052973334986786),(1965,6936682921528617214091),(1966,87421711753363),(1967,15503335559),(1968,96217939001489),(1969,96768768458891),(1970,131951864700956),(1971,70126220951324129169359015),(1972,100617126535303),(1973,87421711687819),(1974,10588949062300115591190),(1975,1744450650320982378149293051691014),(1976,1765467133854670854),(1977,126458199416918),(1978,1121530463808970936),(1979,1121530462734844057),(1980,15906201742),(1981,963856087935868955),(1982,12618469225971206258775),(1983,136905372827817),(1984,9150404794861318774800),(1985,16174669997),(1986,8892366571509669814442),(1987,15975290227836303171598),(1988,7158165463545855164550),(1989,1026944423119003801),(1990,79171347521552),(1991,68917073716744015410020380),(1992,15100256345),(1993,557110800890329562071922311200),(1994,1080949679992610877),(1995,1080949679992332315),(1996,1400974),(1997,7896075762190894997590),(1998,8412728728487684751513),(1999,11584821018158558404634),(2000,37782289463144991374442527),(2001,126045754268443157000052765),(2002,1040432681274736809),(2003,134702859387036),(2004,11584825526705987993615),(2005,1418650926796947470),(2006,12765583798204147130397),(2007,18136064199188363872485390),(2008,708154901664426648692720926751),(2009,27381252195),(2010,10671562887),(2011,206716307021912),(2012,6369444191570174390306302847287351),(2013,11843327642267988451354),(2014,1121528813870317752),(2015,963870381855465495),(2016,15571148995),(2017,8458074324795549201762031483027522),(2018,779209056929824904),(2019,86321394704520),(2020,6494015106405159256204),(2021,6826088024929591238796),(2022,10604470407),(2023,1080925489730396251),(2024,819705163584626715),(2025,8117490716677812420753),(2026,6789217056979600720008),(2027,55009703753582342098509855),(2028,127006680727726),(2029,702640713217089569),(2030,55314186107630342338822174),(2031,113643491624268673533354039),(2032,1121515068766724249),(2033,74960116241692341310070841),(2034,8412526040113757782044),(2035,1080962878159519856),(2036,111829881506892948957519927),(2037,1396207703839670327),(2038,126456723521600),(2039,126456722620463),(2040,1950075682826665998),(2041,1670852505929695246),(2042,7084252339176946802719),(2043,7084252339178893434944),(2044,12618550336945597931607),(2045,1085495066230128813),(2046,702614872076328991),(2047,10551803340134145040398),(2048,702640713216827423),(2049,10552249247078816153614),(2050,8264843959342521901073),(2051,1080944184179867695),(2052,131956428505135),(2053,7121271967152904314910),(2054,16108003375),(2055,864774697848676383),(2056,711652310518341665),(2057,98967590600794),(2058,711654513232846881),(2059,136347495161883),(2060,1116946039874994201),(2061,7895891089862395871265),(2062,810742502202146832),(2063,5821529455511053994025248992124960),(2064,1116976278793887833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205a80cd0190fb5 0x14243e850238ada 0x1fd42848916a04b 0xc041868fe6a04f) (w 0x408e811895ca053 0x3d1e3de8f471055 0x382a80fd01f12e1 0x8443e8502b860e)) (q (w 0x7ec3d4502d83fe 0x27d2817d02d0f5a 0x14243f65031872a 0x1f942af87f4a067) (w 0x204a81acf8d0422 0x392281bc7ef040e 0x2fe448a5039964a 0x2db44b84bf9922e))) (q (q (w 0x95c0ad503b8abe 0x40f65e5836506ce 0x1e5a81fc6590a85 0xf5c7944d879b0e) (w 0x410e4da84e8a083 0x41161ec83d72025 0xd942a1842b1729 0x339c71883410cb2)) (q (w 0xe647ba85db18ee 0x111c3b285d8a08f 0x25dc3558663008a 0x7ec04e81df0d7e) (w 0x1d946348f8c8ecb 0x248c82389250c8e 0xad430e8619123e 0x15fc091816109be)))) (q (q (q (w 0x1d962af891b11ce 0x41143b286171241 0x1d962bf855f1536 0x176c673834b07e1) (w 0x411e1cc8f8d9eea 0x23dc43387651875 0x41264ab89531242 0x22163a888850e8d)) (q (w 0x249c3e6809d19d1 0x161c3b28c7712b6 0x142409181fb110a 0x14240fd9048a097) (w 0x249a824c6170c32 0xe3c3b288c9203e 0x4124442904b0b0e 0x1d96091850903f6))) (q (q (w 0x22166708a1f12e1 0x218c47987691299 0x254a3b4c91f12a2 0x185c4ab89211e82) (w 0x8cc7d28596a03f 0x412e30c8768a093 0x7ec824901f1752 0x1d941ca81230a12)) (q (w 0xfbc1ec88088ecb 0x242c45b830300b6 0x215c48b885511c6 0x400e8018926a093) (w 0x41361818ffb07dd 0x413e46481a1124d 0x3a02828c4331729 0x3a065b083f107ae))))) (q (q (q (q (w 0x123a5e2cbc503bd 0xad453950538152 0x1744e68808a0ab 0x157c1b185870f7a) (w 0x238c45b88571c7a 0x15fc483891710aa 0x13e202ec1fb02c2 0x215602b8b8108ae)) (q (w 0x2743df81a10f69 0x35a5c0c1df03b6 0x55c11350578106 0x170c2435059829e) (w 0x1d1c22e85871cae 0x25c42af896316ea 0x15fc48b88b7120e 0x416e20189989caf))) (q (q (w 0x11944cc505d8442 0x395c76b905da0ba 0x38a43b281fb02c2 0xf41cc82b51796) (w 0x2d9a72bc1191c52 0x3dc193905f867a 0x40ec4834e579cae 0x15fc48b88b71c7a)) (q (w 0xd9482e8bcaa077 0x40ec0ab814f056a 0x7ec3b281191cae 0x17e44cc505d82c2) (w 0x404a831cd7f20c3 0x17ac3c488750abe 0x1564539842909ba 0x1d1c0b385870206)))) (q (q (q (w 0x46435f89630d56 0x3a943068a4889bb 0x13f428d8ad5128a 0xad426e8b808f13) (w 0x2c2226ec11903f6 0x31c431985eb0be6 0x418c3c484dd061a 0x418c4b044dd8cb6)) (q (w 0xdb41c7835f09ba 0xad481d815720ba 0x4643b281fb02c2 0xf6463a44dd9cae) (w 0x1e2659283f08cb7 0xd7407b832706c2 0x176c673435d89ba 0xd861cc833d1cea))) (q (q (w 0xd9a26ec0411729 0x361a63ac39920be 0xd9c32f8c7516c2 0x3a646734c758732) (w 0x10cc6484e578732 0xcf41f84e759722 0x3fc5c84ea586ce 0x3a9419390492077)) (q (w 0x96a752c367062a 0x1d9415a8ea509ba 0x13761ae836903f6 0x413407f877709f5) (w 0xcf43cb83272092 0x137418683ef1cee 0xda40fd876518ea 0x13761ae8367062a)))))) (q (q (q (q (q (w 0x152c20e8c390f2d 0x3fc27d84f7089e 0x1742bf8c8d06d6 0xd7463a84dd071e) (w 0x12ca20ec76502c2 0x96c0048b351aee 0x180259ac2b520a2 0x18bc2e080d300ea)) (q (w 0x44042828b0c1a 0x52042c30d1cee 0x21540428221184a 0x39dc527838f04ae) (w 0x18340054085861a 0x39dc042825b0c66 0x17420e8b35061a 0x1d941ae8c75056a))) (q (q (w 0x17626e838f02c2 0x257449283630f95 0x41846674085918e 0x1b642198d8b09f2) (w 0x1d941ae8c750b52 0x3dcc488428b80ba 0xad4145896086bb 0x10bc4cd405d80ba)) (q (w 0x16a42198d8b199e 0x323412b8e408517 0x365456e8d82883b 0x8cc7d244dd991a) (w 0x2584818805c8c5f 0x1741ca82b50c5e 0x1d9615a896080bb 0x3b7242ac3950c5d)))) (q (q (q (w 0x13e259ac3950466 0x2c7624c258866 0x22e263ac011047a 0xe547254ccf9bde) (w 0x1ac2752cc7718d2 0x174712805d208e 0x1d9c2048a449d8b 0xf2c1c4868f18ca)) (q (w 0x19e43318667079a 0x1d2c51b89770cfa 0x206c71085870e92 0x2b4c28d883d1062) (w 0x3b1441d88231072 0x1eb21c4c61d00ba 0xe2480a902d1d4a 0x174712805d02c2))) (q (q (w 0x34ec1ec8fe680bb 0x541108e288713 0x4411e87970016 0x4052204cd3b07b2) (w 0x1ea45d58ef507ae 0x3a961f883f5054e 0x40043e18d3b1e45 0x196c1f64ec583fe)) (q (w 0x3c8e1a58b669dbb 0x3d1a7b9c05d1e95 0x170c5e24f479ef6 0xd9c33786c30232) (w 0xcf41a58b250ea2 0xa9c54d83dd0b0e 0x15fc5b383f50812 0x18bc7c68f73152a))))) (q (q (q (q (w 0x2d9c2048f64978b 0x3e347b98bc503ea 0x1ea25e2c62f152a 0x1f941b18f7b98ee) (w 0x27827d2c7db0fea 0x21d479483c10abe 0x34ec1f883d9208a 0x20040c888b8a05b)) (q (w 0x27477ec1dd1dfa 0xda48288f471b96 0x1d443618b810232 0x2148168a9b0b0e) (w 0x2f14317857f056a 0xfc2042c05d1f4a 0x2148008ec507b2 0x18bc02e8fa518ee))) (q (q (w 0x34ec8168ea6810b 0x46480f8bf89b97 0x1d241b38eb7146e 0x2a6c1ee8587067a) (w 0xfd41e082a71b96 0x1747a5857f07e2 0x400630b83889f4b 0x3e940fa83f11eca)) (q (w 0x1745e280851e96 0x10241f840858c5e 0x9a41c54bc5952a 0xe2e09d8b7284d3) (w 0x1af25b9c5db1c61 0x157c0ff8f491f86 0x144428b8f7b1c63 0x1fc43f987e50c8e)))) (q (q (q (w 0x1fa43ef87db0fea 0x52472e4f658c3a 0xf6475385071f36 0x13f469d83f11c92) (w 0x24940c78c4e9cbb 0x257446387cb102e 0x22dc7588e30989f 0x245c48388e31216)) (q (w 0x41441b44e318f7a 0x145c2838e310292 0x397454d8c4f0a22 0xad41a78f6518ee) (w 0x2dcc30e805d0afe 0x3ac6317808509fa 0x40041f84f659ee6 0xa9c7d34f738c5e))) (q (q (w 0x13f43388ca116ce 0x2147588f651ee6 0x15408983269ef7 0x13dc21780ff0966) (w 0x1b640a48eb71902 0xd3c54d8c4f0a0e 0x18bc7b984fd0afe 0x3dec0428eb11eca)) (q (w 0x141c26187748227 0x95c0c580cf0db2 0xcf459283491d6e 0xfd415383dd0716) (w 0x10be7b984fd07e2 0x13dc0c284d1022d 0x44a08bc1491d6e 0x2147b28f7b085e))))))) (q (q (q (q (q (q (w 0x18643f640859d62 0xd845b3411380ba 0x32821b0cb351796 0x34ec6738bc504ee) (w 0x2a545f18e48885f 0x2f141198c46978b 0xd8604282b506c2 0x2d8477a83d716cd)) (q (w 0x2f2c18a805b0f9e 0x1f6c3fa8ea51756 0x31c3f487d30fbe 0xf7419e8bca97c7) (w 0x2d9c18383010812 0x2a541b08be31942 0xd86042805d056a 0xc247628e5d1b95))) (q (q (w 0x10261f883f507b2 0x25443e28363123d 0x360a5f1c6191182 0x13dc1b4804101fe) (w 0x38c40a48eb709f2 0x13f428885170a0e 0x102454d8c4f17c6 0x15fc15a834f0c3a)) (q (w 0x44e04283610226 0x25821b0c04104b5 0x44e04282b50226 0x2582204ce731795) (w 0x21415a811318ee 0x44e317900b010b 0x1c7a5f1cf8d1c49 0x145c24a83bd00d2)))) (q (q (q (w 0x3c645c98c190946 0x31dc3d6882d19d6 0x185c34c89ff106e 0x2b4c57787a50f36) (w 0x15b41e78be31076 0x20c441c81130fee 0x1ac40428823107a 0x30e47a54085810a)) (q (w 0xe3c1cb83951dea 0x202a02ec05d010a 0x3f92042cb8b12e2 0x6c46ce4113901e) (w 0x1cc25f1c0071cf6 0x4471987c30422 0x4640aa8f891f36 0x3bd411e88750abe))) (q (q (w 0xf6482283671b82 0x39f46a083f1064e 0x17bc5f54c818afe 0x5542a1844f162e) (w 0x176c7ba8e5709aa 0x11947c44b7396e6 0x308c4834beb8806 0x22dc4898809122e)) (q (w 0x85c37f8c3a99d7 0x2fac5d7885b0eb2 0x21844778c3a975f 0x39bc37890131e52) (w 0x28dc6758baf1872 0x1d1c3a4869913fe 0x16a471e85870ea2 0x2dcc54d8855191e))))) (q (q (q (q (w 0x12ca378c57f00ba 0x2e4427c84cb01fe 0x1bc40aa83670866 0x323c42a8c811e2a) (w 0x55426e46f180ba 0x1a648258cea89bb 0x28dc3a389ff0ea2 0x15fc54d85870e92)) (q (w 0x300c27e84dd10c3 0x39bc6a08a911e2a 0xad459a84091796 0x102226ec6f100ba) (w 0x23be6a083f50612 0x21862bf8e3d10c1 0x102412d8e6f17c5 0x21840aa836909be))) (q (q (w 0x13744778f1515da 0x1376378805d056a 0x1bc63f785091221 0x22da430c1ab1475) (w 0x2022477c7db0a12 0xa3a59ac7cf0a12 0x18bc3b24b05960a 0x137626e82b5188e)) (q (w 0x219c4a98c3b1241 0x311a5b9c61711ee 0x2dcc36c4baf8c5e 0x6ac73d8f8896e7) (w 0x55452781e703d6 0x33fc3e34be39cfa 0x255c46188131d92 0x367a4d4c9a90c2e)))) (q (q (q (w 0x305a640cf8904ae 0x54461e4c17814a 0x39f47b5900699d7 0x17426e8ceb18ee) (w 0x184c60b860099ff 0x150c20884191f12 0x19bc0aa85e10b82 0xd2c73c8aeb0ce2)) (q (w 0xf74582833d164a 0x2d9c1fa8301061a 0x40da2a1ce8919d6 0x2a6c71e8b730c2e) (w 0x2bac0aa85a90afe 0xc341ee833d1cf2 0x150c1f883f50602 0x15fc02e84dd19fe))) (q (q (w 0x5540f544dd856a 0x15040c245439bf6 0xc9c19f840d0822 0xd9c73d8f8917c6) (w 0x5040f381eb00e2 0x283a217c42f1cfa 0x10bc1f883f505be 0x7ac059842f8282)) (q (w 0x1742bf84dd0282 0xc0c7fd83f289bb 0x1c46648a4a8b83 0x2412d8de0941f) (w 0x2dce71789ee95d7 0x25645f1cc231249 0x33fe463895d102e 0x882537c3d914dd)))))) (q (q (q (q (q (w 0x10842e7835f0af6 0x38f442b90131342 0x8f473e8c8f06da 0x3b0443a8ea71e52) (w 0x367e0d581e69b3b 0x367426f8155083a 0xe5c1c78e7d14de 0x3afa20ec3950732)) (q (w 0x19a433385d10b82 0x27fc51b897719fe 0x1d1c3a4874b0d32 0x38f454d85870ea2) (w 0x3c541ca838f0afe 0x13741b683970732 0x79c50781ea99ff 0x107467f4a0f82aa))) (q (q (w 0x323c50784dd0afe 0x21848034d9d80ba 0x36744d48dc19cfa 0x15fc6478a0f1c7a) (w 0x13741cc839700ba 0x186449c8f249353 0xe3c02e8e7d14de 0x33fc26e89a9072a)) (q (w 0x2bac6ca81ea99ff 0x33fc3b24aeb82aa 0x17415a89a915d6 0x35a4d4c4dd072a) (w 0x33fe1568aeb8166 0x13742bf841d13de 0x26a4186805d18d2 0x39f47b58f069b2b)))) (q (q (q (w 0xc346ca8b7319d6 0x1744d484dd18d2 0x26a40a58cf296e7 0x185c8144d9580ba) (w 0x2940f4806d01ae 0x2dcc6758d95200e 0x1741c783951352 0x3b54809405d89ba)) (q (w 0x26a60618e9489bb 0x3bca5b9c1431de1 0xd3c7a64d958282 0x372e18390289b3b) (w 0x3a826fdc0131d55 0x103c5ef4e319272 0x38ce1c98e9897bf 0x3b9a702c2371c09))) (q (q (w 0xe9c53e4e5d8466 0x47e2f3811e94fb 0x3192619c59d1865 0xd0c16f4c658b3a) (w 0x356e0fe8d5a85bf 0x184202dc1f500b5 0xe6467346118472 0x299e54a8a6699cf)) (q (w 0x1a426fdc0171bf5 0xc1430846919cee 0x2dbe0fa8b6e9cdf 0x88a739c49b0031) (w 0x2d1a73cc1510296 0x1fbc4aa89111d92 0x316401d8c909d2b 0x247c30a892098b3))))) (q (q (q (q (w 0x34060cb8d009923 0x3a663da82110fb5 0x1d0271dc3071c75 0x18544964b6396c6) (w 0x3a9614b83b89d43 0x208a755c61712a9 0x20f43fb8ad31d0e 0x204475e87ec9d0f)) (q (w 0x2a4e549891f12a2 0x121c5ca85f90b9d 0x3ac66ee87e4972b 0x1af42b38a3717f1) (w 0x22dc7a38907079e 0x241e48b882b1012 0x10ba75ec1231715 0x3a24640442f872e))) (q (q (w 0x3b9e02e90089903 0x39f4778cf6b10bd 0x24642528c19101a 0x3cda779cceb1176) (w 0x37744064f2580ba 0x3c446a08ddd9232 0x191c1f883f5054e 0x17445d9031126a)) (q (w 0x28dc61189189e8f 0x1e2c3c6869913fe 0x10745a3880d0f2a 0x1f9c7928f4706da) (w 0x3bcc77388bb085e 0x242449889350c8e 0x151a20ec05d1266 0x151e2c7842f97ee)))) (q (q (q (w 0x54457a4ef39c12 0x38b475887ce9e8f 0x2482758c6470a1e 0x230c4098f4b9846) (w 0x185c34c89ff146e 0x199c3ca878b0f1a 0x290c75586471d62 0x323c18886d91b82)) (q (w 0x1d9415a8baf06da 0x185c4a94311883a 0xfd2188c3110db3 0xe5c53881eb019e) (w 0x35047794a438282 0x37060cb8818975f 0xf7411e8f6b1901 0x22e42b388009d63))) (q (q (w 0x1d945d78eb09e9b 0xa9c1888a431c76 0x3ac620e83f107ea 0xfcc7b2c6171b95) (w 0x185c67f8fe69ee7 0x3ac41c78f7307d6 0x152188c3111c76 0x29c40f5802f1486)) (q (w 0x290e818814113be 0x1e2c2c685591635 0x404c42b850f168e 0x3ca477a8ebf1d4e) (w 0xfcc1b6838f0606 0xc44521903107e2 0x172c3ab4cff883a 0x115422780110442)))))))) (q (q (q (q (q (q (q (w 0x163c2a3841719ba 0x8f41ee8e7d0c32 0xa9c52190311d82 0x39ec0f54eb187ea) (w 0x3ac27bdc1511ee7 0xc4467f8a43175e 0x2a5c2174baf883a 0x290c1f5842f8b1e)) (q (w 0x2ebc67f841d0622 0x15cc26b858a8623 0x1efc0fb87e4883b 0x7dc3d544d7905a) (w 0x2740f88d548ae7 0x1f3449388191487 0x290c40a4baf907a 0x290e41c87c91246))) (q (q (w 0x230c0d0879f1835 0x24444a987ef1242 0x402430b8955106e 0x372a67fc31100ba) (w 0xfc41fa881307ae 0x18bc2528c19188e 0x254c4908ec91186 0x25844aa89571222)) (q (w 0xad467f83970c2e 0x2e365c687d099ff 0x3ac641e81ef1031 0x3e3641b81ef1025) (w 0xfb27d2c3d71e21 0x7bc2b94fa787ae 0x288c26e4573971a 0x3bd40918b470f16)))) (q (q (q (w 0x3ca442b8ebf1d4e 0xdb41c783031c9e 0x40c418883f107e6 0x3ea40f044dd99fe) (w 0x68439a86c30d32 0x22ec09189191d5a 0x24244178e3d0fce 0x20e47258e869c9f)) (q (w 0xc342174e879056 0x113c0058a72885f 0xf5c2c78547082e 0x393c779842f14de) (w 0x17415a84dd0782 0x105e67f90310622 0x191c45d83d71bb9 0x242449889351e22))) (q (q (w 0x19f2217d0311266 0x29dc2ac84210f3a 0x249a26ec6470b1a 0x137626e8baf1eda) (w 0x1ef448381f11011 0x8ec1e084dc8f3b 0x62c29a84fd0232 0x277c16f814500aa)) (q (w 0xa9c21783dd0692 0x3a1c3ce805d07ea 0xe5c63b903107e2 0x13761888cff082e) (w 0x1de464a87771649 0x14d426e88fd083e 0xb7c0a280550316 0x40c41ee823b0692))))) (q (q (q (q (w 0xa9c21789df18ee 0x1741cb83f107ea 0x404a26eccff082e 0x16342ac867d110e) (w 0x21d475f858f09fa 0xf0469d8f9b1e52 0x16342ac8c4e8f3b 0xa9c217879d09ba)) (q (w 0x31dc1f883f51d0e 0x33fc8188417072e 0xc4602e834f0622 0x105e119827719cd) (w 0x392400580151d01 0x1de4736442f87ba 0x19d454a903d002e 0x2fac5a744dd8732))) (q (q (w 0x95c2e184dd1d12 0xd2c5928bcb0cde 0x3b9c623842f067a 0x2d9c1538a95056a) (w 0xc441cc83f5082e 0xd2c08f866e885f 0x102208fc399067a 0x10bc08f8ce70bb6)) (q (w 0xe645b383f5082e 0x238a188c2b50622 0x2c845c7441798ba 0x1376156842f8b1e) (w 0x1de64088197123d 0x1e764aa8615129d 0x1da2443cea1125d 0x3a6c46147698c2a)))) (q (q (q (w 0x1da44a989571026 0x2a6c2c38749146e 0x22dc28388ba920f 0x241e483835c9643) (w 0x241e483850706b9 0x22ec5a7cdd71019 0x24d448489311232 0x25dc74a4907920e)) (q (w 0x2a6c2c3874b0ed2 0x338445c47699c7a 0x191c2e9878b1446 0x230c4608f1d0a1e) (w 0x1f6c45b88c9118a 0x2a4c48745d3918e 0x22de30a894d106a 0x281452d8a371e95))) (q (q (w 0x20dc4098c3f0d7a 0x24443e387ef1b6a 0x2a4e45b895312ae 0x1f3c3f88e9b0fe9) (w 0x1e7454985d2975f 0x94c5428aa88ba7 0x30fe52984629527 0x15262ecf7905a1)) (q (w 0x18547f3447388e6 0xbd41ef838f1d46 0x3c544834ce785de 0xbec3ce8cff910e) (w 0x28f41c783f09b6b 0xbd476185a11d82 0x40144174a3d85de 0x241c6eecd570f82)))))) (q (q (q (q (q (w 0xf7416f81410f3a 0x28f46da839707e2 0x1da2483c2fb05de 0x33fc44380b1202a) (w 0x284c586879d06ba 0xf741b683970546 0x241c5aa83f307ea 0x1da630a8e3086bb)) (q (w 0xfc4483c3d71fce 0xbbc17a835d19ce 0x1da41c44a13947a 0x24e46e443899a76) (w 0x3f9c76187698c2a 0xfd41ec83951cd6 0xd745098b5507e6 0x359a1aec31108c6))) (q (q (w 0x29ec0618b5f0986 0x118c51e8ce71ef6 0x28f417d85d30622 0xfc4483831108c6) (w 0x28f417782f519ce 0x1dc22e9c31108c6 0x2f82483c6151a1e 0x14ec48387570026)) (q (w 0x4ec0a2858f0a6a 0xbec1ee823b05be 0xe241cb83f105de 0x118c51e82f506ba) (w 0x174c1cb83f10622 0x24847c68ce885bf 0x1fbc04b80c3106e 0x185458689531222)))) (q (q (q (w 0x38b42878bae8713 0x185474a45d397f2 0x15642e987a112ee 0xf041c484fd0b16) (w 0x2c3406188b68713 0xe261ee83891296 0x174e1ca87691fcd 0x174c1ec83890f39)) (q (w 0x2d54188846306ba 0xfd41cb836d07e6 0x17ec167435d85be 0xe541ae8ec304a6) (w 0xc4423182df07ea 0xbf45aa8f0885bf 0x30e41aed03108c6 0x245a16fc31105be))) (q (q (w 0x161a188c9350a0e 0xf5c7f343898abe 0xfd41f882f505de 0x1da61ec8a2c8ba7) (w 0x203245bcf8d0fdd 0x10445f4490783de 0x9ac20449178802 0x37ac4064a139c92)) (q (w 0x28f614083bc945b 0xb247084baf85a2 0x230430a88c28593 0xb2c5f5848c97d3) (w 0xcf476b8bcb1bea 0x40e4153826b07ba 0xb2e16f83f107ea 0x255c19ec61512a1))))) (q (q (q (q (w 0xd7c594892c97d7 0x159c167849f1b4a 0xf3c144860f1832 0x3c9c3f6891f0c8e) (w 0x253449c88c11022 0x24ba5fcc59706da 0x127c6d2835f1652 0x183c60c8567059e)) (q (w 0x3a8c5fc435f8512 0xe541cb838f07be 0xf3c177835e97f3 0x204c3f78fe71242) (w 0x254c49e8ec91186 0xb7c4b08bf90c2a 0xe541cb838f06da 0xb2e5f585970596))) (q (q (w 0x279a1afc2330955 0x2fe648f84ab8abe 0x18544a6892d12d6 0x33fe30a8f2699cf) (w 0xf641eb8a1305ea 0x36d616583f107ea 0x258430a87691e4d 0xb2c6da838f072a)) (q (w 0x174c1eb8a129b6b 0x25822e9c3f107ea 0xe3c1ca8fe70ed2 0x1e741658db50ba6) (w 0x174e2fc84868597 0x118a509c4330516 0x63c1dd4db58c2e 0x7bc40a4deb879e)))) (q (q (q (w 0x323c5074e2d8fe2 0xb7c50982ca941f 0x284e1eb8f648597 0x45e1cb852b022d) (w 0x24d2718c4fd1891 0x3502449c89300ba 0x32542be4e4f871e 0x3824290858d0bd6)) (q (w 0x3c9416590310b1e 0x1022735c46305be 0x3c9a204c3f107ae 0x10241c78e6d8c32) (w 0x118c8188e6b14de 0x186444844098596 0x1b0c5654891929e 0x2bbc24f87a51722))) (q (q (w 0xf3c48c8a9b1832 0x20bc498880d0c8e 0x118c02e88bb1126 0x2e562198b949127) (w 0xfd260cc5671d35 0xc343f38e6b872e 0x20344498ddd03de 0xac44f74893905e)) (q (w 0x2b841fa8b8f0c66 0x2e54158cc69061a 0x283c42a8893022e 0x17416582df0812) (w 0x2e3e18686909127 0x148453b4b958b1a 0x319c2c784331b16 0x29bc7278f111d82))))))) (q (q (q (q (q (q (w 0x21542d4805d1126 0x224e16f82cb0812 0xd3c08b82b1189d 0x24cc16f858d0ab2) (w 0x3a9a08bc2cb00ba 0x20ec08b8a6f1c9e 0x215450784631126 0x45e16582df0812)) (q (w 0x20043da809d1aa9 0x30bc1ae42b19172 0xb7e17e82b50c66 0x1eb208bc2cb022e) (w 0x15cc5c687f70406 0xd7667f8fe68597 0x215c75385071e21 0x2444283892e8813))) (q (q (w 0x2c84463457392aa 0x224e17a83f490ab 0x2c8678c8efb1059 0xfb2158c2b11045) (w 0x101448b4b8d860e 0x29c7b14917881a 0x403c8088824985f 0x319e10887b6989f)) (q (w 0x33fe46c861511b5 0x35566e882151be1 0x1f6a6c5c2130fa9 0x31f26e8c8b10426) (w 0xdb40d48de514fe 0x30c75481ed1496 0x18543ab4a4b82aa 0x339c4a84c7d8ee2)))) (q (q (q (w 0x157c6884ce78c2a 0x255c3f789210792 0x15fc5f48cff19ce 0x35540f54ce7822e) (w 0x5247204df18282 0x25445fc894c9c9f 0x2f741b84bf98c2a 0x39f441b4bdd8abe)) (q (w 0x2f7410682011026 0xf2468787711242 0x33fc5fc89571d92 0x2fe608b896117d2) (w 0x3a061b580ff1919 0x3adc30783910029 0x390454780ff083e 0x185468784291272))) (q (q (w 0x13e42bf89170b2e 0x13f427b8e810492 0x141c0f18ce70292 0x39064b0811717f2) (w 0x3f40d08a51106d 0x343c4ff87710aa6 0x24842af83710f36 0x255c4618ec90792)) (q (w 0x13dc24f8e4111b6 0x13f428381e30292 0x339c08b896117f2 0x339e05484c297f3) (w 0x1cc2720c0a720ad 0x2d446b34e878ac2 0x26ee0a489ba9d2b 0x1f7274dc1411fb9))))) (q (q (q (q (w 0x3a2c5ad8c6798ce 0x3a8e08381809d43 0x1f543a28e9b03cd 0x50410387dc9d6f) (w 0x1c40d581eb1006 0x3b9e7fa88249d7f 0x78a784c4610905 0x3c9627e850709ee)) (q (w 0x26ee07a89bb0fa9 0x3d2e0d581410f9d 0x3d8e07a8e9b0fa9 0x15542a984bd0e3d) (w 0x3db66878960897b 0x2972727ce4f0fa9 0x26d6246845d136a 0x30124afc49b12bd))) (q (q (w 0xeca312c6290c4a 0x3e24116822f02c2 0x245e26f89171c9e 0x1fda52ecff711a1) (w 0x3016773820d0402 0x393e46c82011069 0x60275bc2131d6d 0x1d1256cc18515b2)) (q (w 0x362a773c84d0402 0x29426c5c84d1be2 0x1a645d74df18296 0x8c0318d6c975f) (w 0x27044b885550cd2 0xf0c36189ff12ee 0x1d443a3874b078a 0xe1c0d085871a22)))) (q (q (q (w 0x155c31d85bc9adb 0xa0422e8421077e 0xaec168848d091e 0x27fc3af83e905ae) (w 0x1e543c587090d32 0x127215dc0970cd2 0x1c5c394868d0132 0x8c15d85d50e22)) (q (w 0xe1c0d089c112e2 0xaee6b6855b0aba 0x5c4c08ad5083d 0x2fe43ce449d951e) (w 0x18ee4368b748b7b 0x25a2394c6191105 0x1ca448f407b80f6 0x1d7e283904a8e53))) (q (q (w 0x20d2441c46303c6 0x360c4a881551f42 0x186446c88c108c6 0x3c08b84631106) (w 0x186446048839a1e 0x2fe64df883892d3 0x3de632383c917b9 0x23044a68f7b92a2)) (q (w 0x3e36231861911b2 0x1d5c0a7884f1e49 0x1d7c0f18f8d0c32 0x1d7e08b84631106) (w 0x21243ac8f791415 0x16c4331484f909a 0x1d2c511897719ca 0x191c2af85870e8e)))))) (q (q (q (q (q (w 0x141c46088c51192 0x1e9c569863c8b63 0x161c5cc87470342 0x1af452d8e849ef3) (w 0x6844da8097137e 0x10842db8f791c42 0x25c4da4e85894a 0x388480181a11ef3)) (q (w 0x1b0c3a385870abe 0x3a1467287351446 0x16c4283884f1be2 0x78c25288830ebe) (w 0x3dec46c4f8d822e 0x78c2d885071f1a 0x11b443b4f7b822e 0x4c44df8be70cfe))) (q (q (w 0x1b0c4ff8a3712e2 0x1d443a387491072 0x157c1e485871be2 0x3dec46e886b12b6) (w 0x141c42780dd0b62 0x45c441875f03c6 0x16ac1b6875290ef 0x25dc3a9c6630cce)) (q (w 0x3dee3a3874b0f4e 0x3e362af86470b0e 0x3ea646088c51192 0x25c401180631edd) (w 0x240c8018be71ada 0x191c56988e110e6 0x137c1a78df11ef6 0x1d44361814f01ba)))) (q (q (q (w 0x25dc7db874713fe 0x25427b7c5870e96 0x28dc7b788d90eda 0x53c7d485870e92) (w 0x1fd44d2849c8edb 0x187480182bb012e 0x21cc4a4894701ba 0x37f433442bb9206)) (q (w 0x1fd41dd8387078a 0x11842ab849d0c72 0x3dbe481894908ba 0x37f434783850cd1) (w 0xb8c1f3464b8c96 0x126438b864b078a 0x3dbc24680b50f9a 0x1d4c4818873128e))) (q (q (w 0x296c3be89770e02 0x1af435f8963140a 0x37c471081a10576 0x15742af895111c2) (w 0x45c7d4876d0ab6 0x34cc24e464b829e 0x157c16b8d110fe2 0x25044ad8cc70792)) (q (w 0x45c7d4864b11ba 0x220c48b85bd029e 0x21dc08b857f0ebe 0xe445448dc48c97) (w 0xf2455e4753a032 0x373a3b6c55f0c8e 0x1f741c8849d0c1e 0x2a2443a460f91ae))))) (q (q (q (q (w 0x183c3b690210722 0x165c08b836d0a36 0xbcc51b8aaa8b2f 0xe441f28f290e06) (w 0x256c3f8855f0792 0x16f408b859711ba 0x1ddc3a9836d0a36 0x3fc7408ed70492)) (q (w 0x192c27e8f2509f2 0x45c43b8917029e 0x16f43af88830afe 0x183e687885a8b2f) (w 0xb3a325cd2508c6 0x38723a9c2f90492 0xc8c3cb82f90492 0x12bc26581848ebf))) (q (q (w 0x2a6c083875f0202 0xe1c3f2813b18f6 0x191c1e4888d06da 0x23a4468857f124e) (w 0x141c49188b9123a 0x118c3258f8303c6 0x165c08b85bd1a4a 0xdb43af83668c97)) (q (w 0x53c48e88e9111a 0x22e449383c91246 0x182c524475f91a2 0x13f46f68ad5093a) (w 0x1ca43078f830ebe 0x24742de81170c96 0x18644a645978b2e 0x192e1e489e08c1f)))) (q (q (q (w 0x61a394c0ff17a5 0x1f12229c44f08a6 0x213c42d475f85ba 0x1dde2528df68edb) (w 0x271a427cb970b2d 0x1e4468482650536 0x20546638d1516f6 0x28dc46e893f12b6)) (q (w 0x1d2425287090d32 0x37942c38b990ea2 0x23743bb88e090ef 0xe1414989c68eef) (w 0x1a641f283bb077a 0x167c32987510e12 0x157c5ee858713c2 0x1cd2329ccc70792))) (q (q (w 0x26d427180971f0e 0x256c41e84a51d0a 0x6a43bb865312a2 0x3740c685b110ee) (w 0x265c50b45b183c6 0x249c45c86470792 0x16c43bbc8d11246 0x1db407a80fb069e)) (q (w 0x16c62cb8117109e 0x236446e8f8d11c1 0xd3c3298fa890ef 0x15741e28dfc8ca7) (w 0x35b47a786670cd2 0x258c3fa89770e02 0x5415d83910d7e 0xdac41e836d0492))))))))) (q (q (q (q (q (q (q (q (w 0x118c7c18a4b06ce 0x240c4ad88c90c32 0x251c4a8894910e6 0x6342de88770ca6) (w 0x3d42d880fb01ba 0x165c08b884f0eda 0x1db407d80f50eee 0x9264278597022e)) (q (w 0x26ec79280fd122d 0x924283851b03c6 0x165c2bf8117109e 0xaee1e789e08493) (w 0x1ea2229c45314e9 0x2d6c2cbc2150426 0x21322d8cea10282 0x33b40f385b11d6e))) (q (q (w 0x186472745b183b2 0x45c23185b10ca7 0x84c7a5476d8492 0x1c475f81eb041a) (w 0x647b18cf28eef 0x76442682150426 0x2cc3d5484f8eee 0x7ac7f7820d042a)) (q (w 0x92442780f50352 0x1db63b68463022e 0x45c3b6865308c5 0x3c1c23146538492) (w 0x213e10687728edb 0x270c17f8e411809 0x18c243bc57f022e 0x123c24e8c5d1b52)))) (q (q (q (w 0x235c24ec0b5134a 0x3b9c2bf89c305fe 0x194c2d88877189e 0x220e08b85bd0492) (w 0x220c10088330939 0x15fc4e182ff189e 0x16f432988771dce 0x127608b82490b62)) (q (w 0x3f6c401820b0f6d 0x6a40f580b10b63 0x1dde3bb8d8b01ea 0x36243bcc2d1dcd) (w 0x3b5c27b817f016a 0x14c53a488385fe 0x2d424780d9122f 0x15fc4e182ff189e))) (q (q (w 0x3ec07a80fd1106 0x270c17f8f2b10ee 0x45c24e8777189e 0x16f432982490afe) (w 0x20cc10088d68493 0x16f605a848e893b 0x343c329c2491121 0x194a3bbc2490eea)) (q (w 0x330a329c7771be2 0x25c48a848d094a 0x68434b873f1382 0x994284838c90ef) (w 0x19fc1f28b990536 0xf242af8cad1a2e 0x257441d81a10402 0x231c43b87070f46))))) (q (q (q (q (w 0x20ec1a78915094a 0x256408b88df0ca6 0xeea1c6c249124a 0x1c1c37d83e51822) (w 0x154c71885868f47 0x1e8c39f874d10ef 0x6844ae83c90abe 0x8041c6814f118e)) (q (w 0x45c46f86531076 0xe3612489250eee 0x246bb84b31675 0x1dde0048c588ca7) (w 0x2ca2441c0c31d29 0x224659580171bf2 0x2456202840109e5 0x3e241b581410765))) (q (q (w 0x8bc1168221044a 0x26ee05c84c2932f 0x32c466082271afd 0x2a7c31749c18866) (w 0x292e55d867a8c5f 0x2c4a544caa70c79 0x6345894aa5954a 0x2aee38489ce9557)) (q (w 0x2ce256ac3cf1625 0x2ce259dc40308c2 0x121c52484010c16 0x16242938b3b1332) (w 0x195e6ce865697a7 0x1b744cc84651381 0x2514480841e9823 0x163a616c5290a4e)))) (q (q (q (w 0x13645a54c599672 0x2d2e10487a889b3 0x1eaa61ec1531879 0x1f3a62ec205041e) (w 0x8b42f64b4b9696 0x369c1138da70442 0xf543238abc98f7 0x330610780189963)) (q (w 0x19b41b686451579 0x2a844f7466d8ce6 0x2ef24f7c3f507e6 0x31745a54bbd87fe) (w 0x31765aa83b09697 0x249a593cb27112d 0xdc27c4d119b82 0x7cc3d5403b8076))) (q (q (w 0x6842a947ab83fa 0x34ce4b8873b1a4b 0x40bc3f38f21105d 0x35de7628f109adb) (w 0x1e8a6c5c20111a1 0x362c4164d9d8e7e 0xb1e1eb82c69b17 0x370641681f31015)) (q (w 0x200c3ee81ef1049 0x37e60fc87ce9be3 0x1e3e0cb83cf0f1d 0x37f6028830701b5) (w 0x15da720c1f91199 0x1f022bbc413082a 0x165e2cb87e7041e 0x2462742c3091c15)))))) (q (q (q (q (q (w 0x18346e64d8b9b16 0x3a5631a86330bce 0x3a8618583052025 0x3ade6a38c690f65) (w 0x292275fcb551e21 0xc345aa4f0788fe 0x29bc1638f109e43 0x179c8094f2b9d0a)) (q (w 0x32d62f38cb49e9f 0xc927b1c43d1a3d 0xa8c582432581ee 0x3dee17587c49edf) (w 0x3e1e69b8d3b10e9 0xdc26fcc1f31bf1 0xe9c4494f8d8f36 0x3ea652d8be69127))) (q (q (w 0x234c40681f3105d 0xbfc1694c05980a 0x2b8617f8ae09f87 0x3f76083813d0305) (w 0x234a7f2c3810d11 0x35b2633c59718ce 0x3c641dd4ff59e7e 0x26ce4d988da9fef)) (q (w 0x37e43e882050fed 0x14ac2c74df19be2 0x20640f988e09ff7 0x208c79982b0a003) (w 0xac645c88c91002 0x17323b5c2550ed5 0x9542e745cd8496 0x5c40e644398872)))) (q (q (q (w 0x1fdc10487ac9e67 0x204c106892ea00b 0x24cc100883aa017 0x22841008820a03f) (w 0x1eae3d59004a053 0x306660c8af30f21 0x2bce1dd8af315dd 0xdac6fa814f0445)) (q (w 0xdb418a8ac69beb 0xdae1298d6506d6 0x118a563c6c303b5 0x179c5fa500585a2) (w 0x3c7c32b882097eb 0x3c7e1e78a588caf 0x18423c7c5670f1d 0x7dc3db46118606))) (q (q (w 0x287e50f84eaa05b 0x40be40883cf1181 0x33da01cc03904b9 0xe8c6e4503d9406) (w 0x353416850478752 0x25c478d4d4d859e 0x26244e84f1b83b6 0x1dde01b87769313)) (q (w 0x2052824c55f12b5 0x146438b504b9f16 0x259465545138a26 0x2aa4231504d937e) (w 0x3cbc1f2836d05ae 0x14a42c74aa987ce 0xe4c71f86709e5f 0x2d5e7048b56a0a3))))) (q (q (q (q (w 0x31160c78c451ae9 0x256a546c14f1519 0x33ea82bc8c5195a 0x17944be4cfb82ae) (w 0x37fa2f2c6730ce2 0x46c346497d816a 0x37fe139835e8237 0x38fe1c98e3f1ee9)) (q (w 0x4176003800f02b5 0x3ae25d80eb1591 0x38626380e11591 0x93c2ef839b04fd) (w 0x12ee3068e1684ff 0x131e0f381a90eb1 0x1d62564cba11c6a 0x1f225d0c0ab014a))) (q (q (w 0x83440a82151592 0x80441c82130fe2 0x4fc7b587589593 0x20543e48ac90272) (w 0x83410a88390fe2 0x1d62564c2010426 0x253282fc13f0272 0x31a44a986151ebe)) (q (w 0x70c58a8f28a0c3 0xc483083d907ae 0x23745d0875903d2 0x1fc410887c91592) (w 0x334a018c86120be 0x8443e4803101ea 0xc6430905f0fe2 0x81c3f889bb20bd)))) (q (q (q (w 0xfd2018c031102a 0x23746df80d302e6 0xc1c7944b158f92 0x5c408780d316c2) (w 0xc3436c506182de 0x5cc76e506391ba 0x223c83180d300a2 0x25040418071162a)) (q (w 0x2c563e487f111ba 0x3b761d383a11e51 0x205407a8b150365 0xf5c7018f28962b) (w 0x380e0458edd07da 0x134c40a857f1e69 0x43c1eb8e6303a2 0x380c18380d11e52))) (q (q (w 0x380e40a808b1dba 0xf5c79483071f91 0x380c83081cd07b2 0x3b741fa4e03902a) (w 0x3ca40878cf09cc7 0x33673180cd060e 0x22c1ec8f3316c1 0x205458a8e03019a)) (q (w 0x7fc0fa87f10f92 0x2374018883903f6 0x3f2c0e640319592 0xc0404583d916c2) (w 0x43c6fe8f28819b 0x1448204b15819a 0x3b7458a8181039a 0x2e347944b15819a))))))) (q (q (q (q (q (q (w 0x3b7408781c5171b 0x3447d38f2899e3 0x2c54678818100a2 0x1f2440a80cd1dba) (w 0x79c41c81ff03ea 0x3360188ac911ba 0x6040288d3b1e51 0x43c5c64b159dba)) (q (w 0x273476e8b150382 0x7fc0fa87c9102a 0x3340188ac911ba 0x6a405f87589593) (w 0x1f2258ac1eb00e2 0x2c5440a820b0166 0x334564883903d6 0x2e840f540cd8062))) (q (q (w 0x1f2440a81e70352 0x7ec10882071072 0xc601880cd0fe2 0x24c2066c617111d) (w 0x2c560188ac98b1a 0x16325c6c2fb0199 0x72c1f94ba18d22 0x163422b8b8d01b6)) (q (w 0x2ce45ca89530a8e 0x24c43cc858f167a 0x72e4a088fd0062 0x185c5c6cd3508c5) (w 0x25042c68d1f089e 0x20e4018893111fa 0x1fc40e587c903ee 0x33c61848690972b)))) (q (q (q (w 0x381466e8c1f0eb1 0x347c2278cf11e52 0x2e544a98a6f162a 0xc449888fd1282) (w 0x72c3e481f71072 0xc4498858f0fe2 0x298c6cd8c7a8397 0x23f408b8615129a)) (q (w 0x12046d54b958c3a 0x7ac5ca8b3d08f2 0x2cc2c7858d16be 0xc449888fd1282) (w 0x80c3e48e2d1072 0x2e563f881cb102a 0x163c67884dd1e51 0xc342c68c6916aa))) (q (q (w 0x80c3e48b9512a6 0x23f43f881cb102a 0x6020e5c0311262 0x123402a80b920be) (w 0x20e41f883491f6a 0x1f2476e8f2903e2 0x18cc18683030612 0x347c605847f102a)) (q (w 0x25042c7858d170a 0xc449889df11fa 0x2bc423144dd8396 0x16346058617172b) (w 0x24c44a0858f13be 0x72c26e89530062 0x36ae0d0892299e3 0x7c440a81c90b19))))) (q (q (q (q (w 0xc1c13a87c90302 0xfd467888390396 0x726018893107e2 0x20540f88dbf0199) (w 0x72479483d71bfb 0xf7c1fa83f1054e 0x33c441c84dd12a6 0x1f240f888148393)) (q (w 0x2e1476e83010f32 0xc449888fd1282 0x36c3e44e038396 0xab41ec881503e2) (w 0x20e40bf8e0307e6 0x72c0e48edd19e2 0x5fe01889310b1e 0xc449881770b1d))) (q (q (w 0x37f20bbc17f0396 0x20e426e895307be 0x5fe0bb83f519e2 0x34ec7948d3f14f9) (w 0xfd41f882a702fe 0x24c447e894102ee 0x20520bbc1cb0062 0x23f44a082091cc2)) (q (w 0x5dc46e80311262 0x5d42c7417f8f92 0x7a40f5905f00da 0x5fc01889310166) (w 0x20e40f9904a82eb 0x24c447e894102ea 0x5d60bb88dd0062 0x5fe0e7817b01b5)))) (q (q (q (w 0x26da0bac1751629 0x250468f858f089e 0x20e4018893111fa 0x205410787c903f2) (w 0x23740ba87f1040a 0xc4498858d02ee 0x5d61c88f288063 0x15420e4c675022d)) (q (w 0x338446841cb8abe 0x19d615680da89bb 0x2bdc58ac0bb0449 0x34fe0fb87dc99e3) (w 0x237a6fec1571099 0x28945a34e038492 0x173a716ced50c8e 0x5344264e6384a6))) (q (q (w 0x287c0f04f3382a6 0x3e9e18c8a269e6b 0x155a7e4ca1b09d1 0xa9c33a4fcb894a) (w 0x2a965528d848ceb 0x32f239dc73b0aad 0x2c74e4cbd8466 0x27b64f68e9d8022)) (q (w 0xb8243ccdaf10f1 0x230a820c2d7147e 0x275c2b8504b8632 0xb5423149d78a1a) (w 0x418e2ed8fc0a0c3 0x41963ee8127112d 0x419e14e82970779 0x2bea593cd03164d)))))) (q (q (q (q (q (w 0x3d44264afb8632 0x41a618c835a9a07 0x154a835c91511c9 0x1cec4df506d98a6) (w 0x3c6c45c506f8342 0x5446464085810a 0xa2477b4f1b8012 0x117c3928286a0e3)) (q (w 0x155c14a806908d6 0x1cfc1df83bb1a4a 0x190c3c187810d32 0xa247a2445f8342) (w 0x3d160fc8b708e4b 0x2b6056804b01b1 0x39ae0f18e6b013d 0x2424839c1c90fc5))) (q (q (w 0x202404f81f503de 0x1f8c17d8e6aa0eb 0x27c02e820708c6 0x2d5a735c0811012) (w 0x27ac5abcb5b00da 0x72467583991d12 0x20ac7358909022e 0x78c04f808120ea)) (q (w 0x20ac6718f528103 0x1ef4105880903fe 0x72604089092036 0x1c45adce8b013d) (w 0x20ac7ae81c913d6 0x1ef4105880903fe 0x72604089092036 0x27c51581c118ad)))) (q (q (q (w 0x4fc0f381eb005e 0x233c404882b0392 0x854105901b03fe 0x72604087bd1212) (w 0x6d40e48f3d0b19 0x315e5b381169457 0x80c40486f7022d 0x24344728a710fc6)) (q (w 0x9d40e480810f7a 0x29f21cac39507ea 0x7dc40487e31456 0x1ef41ca882b03e2) (w 0x41ca1cac1c90102 0xe547cd88090406 0x315c0e480810f7a 0x3e3c3f14395813e))) (q (q (w 0xe54467820f0412 0x239404087bd0392 0xe5c7b94081921a 0x78c04f89eb19ea) (w 0x7265ad81ab0352 0xe56026814513e1 0x36a1cbc97503b9 0xd0c74847bd84e6)) (q (w 0x23965da83888fc7 0xb3a486c24b05a5 0x155201cc2d10072 0x99c61a45618ac2) (w 0xb5c2e8897a84cf 0x37624bac6330c5a 0x1d54370497b86fa 0x3bac3308d848eab))))) (q (q (q (q (w 0x1d0437781331b62 0x129439e877f143a 0x13fc282871693d7 0x1c043c58b8893e3) (w 0xfc413982a09457 0x2ce42c44a7187e6 0x15860cb856094fb 0x3f925adcba10b1d)) (q (w 0xf9c1f282e305ce 0x125424c8a409713 0x123c2278c0a976b 0xf047d74c35891a) (w 0x33d629c858e98af 0x190a624cc490aa5 0x1c6c18e87270b5a 0x67c68e86850dc6))) (q (q (w 0x4ac0988db10342 0x339422184a509ce 0xb5405383128b5b 0x259c1f246e39c8e) (w 0x53c0ab87708e37 0x259e6e088d08e4f 0x2d468ecc350b1d 0x3efc4164dc18b1a)) (q (w 0x22c2735cce509d2 0x22aa748c8c706ee 0x163279ec839174a 0x1b127a9c0b31a3a) (w 0x27f229dc58f0a76 0x24844aa895303e6 0x20dc4ab88db1026 0x3dce2df860093fb)))) (q (q (q (w 0x3e3e1828c95051e 0xb5c7c7861713f9 0x2f7c666853d08c6 0x11fc2958f8b0a76) (w 0x2a42c6858f170a 0x205a4fecdc10166 0x12327c7c8df03e6 0x2e924fec53b13fa)) (q (w 0x3e5c490871d02ee 0x108430b8049106e 0x118c24680b3090e 0x14ac29e8117013e) (w 0xc342c7855909fa 0x14ec7c589fd0b1a 0xc454c41779b82 0x230a4fec8ab1072))) (q (q (w 0x234a5d2c9210342 0x281c6f54dc1a01e 0x3ebe50d8eea9f37 0x63c7d54fe589d2) (w 0x272472a4deb9bd6 0xe4c7548007172e 0x30c7cc4ea98186 0xb547348d349f33)) (q (w 0x30c2ed8ea91f32 0x8cc22a85e89d53 0x2dd22f4cbc50cde 0x298c4894cd599aa) (w 0x2e0c4ac4f998266 0xc0c1848f28a01f 0x36de1ba8db6a037 0x2cda4fec0c313f9)))))))) (q (q (q (q (q (q (q (w 0x115e0c0818508ae 0x1fb259bc2f30f2d 0x41ce41a892d03f6 0x20bc83ac1f91b81) (w 0xdc2627cc4f0fce 0x37c24fdc3e713f6 0x137446750778dee 0x1bc449744dd91ba)) (q (w 0x41ee26784b2a0f3 0x41f646d8f9507cd 0x24aa83fce21105d 0x1194598449d893a) (w 0x2a541cf8e589257 0x39de17e8e769cb3 0x232440c8fff1079 0x12942af8d32a103))) (q (q (w 0x3af45038ff6a107 0x2424406882f1232 0xfd2484c8bb0fce 0x3c846b64ebd8602) (w 0x3fde17d83f49e43 0x13a2842d06311f1 0x42262849087824e 0x2d760618b5d13d1)) (q (w 0x18d274bce9703d5 0x343c747508b9cd2 0x299a846c0c316a2 0xe641b483671aca) (w 0x3c8c5e2508f822e 0x45c1cc82531cfe 0xfc03d8222978b 0x2c5273fc2d5091e)))) (q (q (q (w 0x17a45428e7f006e 0x392407b90510682 0x45c1cc8bc51c52 0x100c24845e9a11e) (w 0x93c6234b158802 0x4022127c9610732 0x170c2438c0b0b1a 0xd2c3f18c0308aa)) (q (w 0xe6454a823304b6 0x2d9c01e846300ba 0xa9c7634bc5822e 0x2d9c5e28e3b07ea) (w 0xe6454a803d049e 0x40e45b3424f822e 0x2e2a5e2c1170732 0x93c5e24c039f36))) (q (q (w 0x170c5fb8a76849f 0x2a545338e570bc2 0xe64127836706d2 0x118c02e9009022e) (w 0x1294699405d8bd2 0xe3e1c78788849f 0xe3c1fa83031b0d 0x45c32f83991c52)) (q (w 0x384c763438f80ba 0x170e1b38bcb007a 0x32242e18e2f1b0d 0x170e1cc8a950cbe) (w 0x2a542e1830318e9 0x47c1fa45c38732 0x45c1cc85c316ce 0x26aa08bc05d071e))))) (q (q (q (q (w 0x45a08fc25b06c2 0xdc208bc05d2062 0xeec12dcd250c72 0x1af45028a5b146e) (w 0xd862af89bf0342 0x17602e82df022d 0x270c1088d9515e9 0x386a08bc0070f6e)) (q (w 0x2fc0f642df8bce 0xe3e8298a7283db 0x1cd21ccc24d023d 0xe9c1f645c39fe2) (w 0x7c43db45e9860e 0x1e263d58803104a 0x30b2533c1451d35 0x58483a4a738a42))) (q (q (w 0xe2e1c8838a96cf 0x9fa5e2cf4b1b29 0x7e46db427f8616 0x30b655c843a8617) (w 0x3ce2623c5a71945 0x24546084c89a0c6 0x361e2098f069947 0x321a6dbc23d1d39)) (q (w 0x3fc27b421b8436 0x179620285e481ff 0x99a622c1f31889 0x1c1c742678b36) (w 0x3ae1fe80ea871f 0x2d0a643c4df1cd5 0x169c26c4b438b4e 0x12f62cf84bc89b3)))) (q (q (q (w 0x12325dbc3e1176d 0x197c1244e1b8166 0x106e20d8d868493 0x77207bc0f701fd) (w 0x25be04e82dd12de 0x361e1d383a10015 0x37ca714c42109d5 0x28fc2314df3827e)) (q (w 0x38ee2838dd89c5f 0x109a57fcaff1041 0x65c40645b58b6a 0x39ae09187e49caf) (w 0xfca73fcee3106d 0x18da74dc2ef161a 0x257231bc2ad055e 0x1be441d4e9d9d96))) (q (q (w 0x7c44054ec7905a 0xb6c68b86c89d97 0x1b266e888ba85b7 0x241e80a89070fcd) (w 0x227a6e8c1d11be1 0x22ba783c7e50242 0x24d44ae87f515a2 0x6b403681d69e47)) (q (w 0xf6c0e84f398366 0x1f6c1c388c687b7 0x3e6e14480389e97 0x20ea7f8d01f11bd) (w 0x3a4444a501f95fe 0x236c1bb89549d23 0xddc65550319152 0x20dc17587aca073)))))) (q (q (q (q (q (w 0x4f47515075904a 0x42464c08fdca11f 0x2322849c25d05a5 0x425653f880107aa) (w 0x255a79ccf3903a1 0x2cda84bc7f51456 0x33c416a4b3785f2 0x42660608aae99e3)) (q (w 0x35b484dcd3b1bb9 0x2ec61e48bb0a13b 0x1d823b1c74f0ec5 0x19c58847618e32) (w 0x33c2588c02b01ce 0x94c09d8d63051a 0x3d02678cd651db2 0x234c627909f8a12))) (q (q (w 0x47b850a18fba 0x13ac286871f0d96 0x296c50e855719c2 0x1af435f85630aca) (w 0x60d089711a66 0x39f437a8dad1099 0x386c362858e8deb 0x3c7c47046c59c12)) (q (w 0x200c11f88dd0632 0x21340d58b4d1162 0x423444b8d35007e 0x4640f4818d16ba) (w 0x13aa78fc0c303d6 0x1bd2851c35b1436 0x82c40189c3022e 0x28c208bc8d30f6e)))) (q (q (q (w 0x3c047c546f5862a 0xf2418c895aa14b 0x256a853c3bd077e 0x327c6544ecd9d9a) (w 0x134e26989949953 0x78e0f1805d013d 0x203446982090f81 0xbc0f545b18b62)) (q (w 0x224c4e1402f827e 0x3dfe3058f7e932b 0x1a22371c28d0dc5 0x99433f8d170536) (w 0x86a854c3e707ca 0xeec1dc80650526 0x271c001821aa157 0xe19b859f14ae))) (q (q (w 0xcde3e883871075 0x2c2214cc4450531 0x35b24cec429133a 0x14ec4b94995932a) (w 0x95612a82d48a77 0x118a4e3c79918b1 0x1fec30c8b098592 0x20d42c48bcf08f2)) (q (w 0x1fec2948bde8ff7 0x1fee414883306a6 0x20943fb8df116f5 0x176c2698ca4979f) (w 0x2aa458d8700994b 0x14a429e882b1be2 0xf54416855909fa 0x347c3fb805d104a))))) (q (q (q (q (w 0x329441b8839107a 0x1c0a856c8331052 0xe7c5e787011f46 0x41444118e4906da) (w 0x1fdc30b846304a6 0x42b441b883900ba 0x20f468f882d194a 0x2f3a652c8331052)) (q (w 0x2f3e41287d1070e 0x3a42ca87550639 0x3b1c6ea85530c7a 0x3a641d882d094a) (w 0xe040748ffb1055 0x1e9c4ff834f0b52 0xf5441d8aef0f36 0x2c8a074c05d104a))) (q (q (w 0xf8c2e882d70c4e 0x25dc5e780e90cca 0x2bbc3d287a10e12 0x17441283d515a6) (w 0x20e441d883d0fee 0x20a468f8559194a 0x266425740e99066 0x2fea18ec4cd1682)) (q (w 0x280c58943e38a52 0xf3c78c8cf70c4f 0x2c8e3728df08eab 0x20ac25287551045) (w 0x30621f1c7f707c6 0x20ae41187558632 0x156418e83e31076 0x208468f87f7105a)))) (q (q (q (w 0x20a441e80e91072 0x129443240e99066 0xf8e17e8c96863b 0x2d061fa8b551d65) (w 0x185441b43e387c6 0x20b44158820994b 0x20ec68f87f7107a 0x20ae41c88331052)) (q (w 0x1c245e7841b1c99 0x2bbc30a87a5106e 0x20ac02e882507aa 0x1fdc41e85591076) (w 0x20e441988291a3e 0x1fea415c0e9106a 0x3dda3fdc82b01d2 0x1fec652482b873e))) (q (q (w 0x3dea074c0e9106a 0xe841f647fb8c2a 0x6241a28182979f 0x64478c8800994b) (w 0x8f267bcefb1172 0x30840ed4eb39a6e 0x28aa77dc4a51843 0x2fc45894a2b8a1e)) (q (w 0x27dc35e8a051dd6 0xdd44684bf18d7e 0x3f4444f4f198fca 0x20dc0f988129ef7) (w 0x20ec28787d09f47 0x109c38c86a09fa3 0x12fc1978047020a 0x3b4355816702d6))))))) (q (q (q (q (w 0x143c0ef8c310d7e 0x84355816a808f 0x22240ef80470d7e 0x861be850f0242) (w 0x164c18c89d90ffd 0x3e82023c63d15be 0x17440140ed8402 0x1f3c1be83870ffe)) (q (w 0x1f9c10687dc865f 0x81440644278f9e 0x2284513882e897f 0xb5456e8c6c8d57) (w 0x30c622480e08e33 0x30942198ccd1301 0x2ff65fe83bca15b 0x341a857cd1f0b19))) (q (q (w 0x3d847688dc70272 0x6a44264d079d26 0x9f422c50b183ce 0x1f1c0fe883684fb) (w 0xe7c7ab445991b6 0x1edc7c58d3e9eaf 0x3e2a69fc8d7119a 0x7f43d487bb0f86)) (q (w 0x1e244e18d3f03f2 0x12944f58d248f87 0x30362328c0c9a7f 0x3612859c9c10866) (w 0x1a641dc50b58c8e 0x4fc0f250b78ea2 0x269c42650b98156 0x3f0c23149a780ba)))) (q (q (q (w 0x236467f86192177 0x2bc4d384370082 0x313a4d3c05d109a 0x155a85ec05d1e8e) (w 0x430625290bf8342 0x213412885ff15ed 0x2ee442650c380ba 0x3fb2861d0c300ba)) (q (w 0x31327f6ca9d00ba 0x21348618fed006e 0x132c0c14c4d80ba 0x243c7a287ec9fdb) (w 0x3d143f850c3906a 0x163a862c8391226 0x242a22ac5eb08aa 0x166448d893f1d72))) (q (w 0x141c271490b8b3e 0x1f2c37c87cc9d73 0x3d1c4e146f98f7e 0xdc56150c780ba) (w 0x1fcc0fc883a9587 0x378c72c800aa193 0x242272cc0c104a2 0x432e54d9095148e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11419263973348417458901830885416978586895839862806),(1,427414095124480329959403410438135742824488),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,164713615011425913620837435368292778909710),(23,87421443186823),(24,933921),(26,569517707961641409315949715604),(28,8486322025807343861928),(29,118761685377159),(34,693282995252667918627511648273),(35,4125953682149676098323362418033412746221412380),(36,14564114486),(39,7969898747490334834823),(45,2535548817783202240660741470543901),(46,1581239),(53,8117274542246028501131),(55,111611974123661),(61,1400971),(64,14362001441),(66,1288115257482666006),(79,14362787926),(80,11437526291494759424041),(81,163421989087055435124835434502),(86,792729751953481863),(102,11677876337),(112,16617236399593237087901235419493253126),(116,1013431425616298014),(117,2028471242300489109506482273075206),(118,37782510941170765541007391),(123,118761685672083),(127,972895729025728659),(137,810742502202245148),(138,66498742214450520209424524),(139,8265006136765312401441),(141,1012654900665982928595003195398),(143,126455515512999),(155,118477903405421912725274630),(180,9187505488733838819522),(186,6826119560573618430066),(187,8412728714192221315217),(191,544759208005242478348265988236),(209,122407096840672632358789126),(211,1338782645162543749576811622776838),(214,10604478619),(215,3383607),(228,963857741969039446),(229,12765709902292852555850),(234,6936682921528617173085),(241,1753174),(246,87421510402183),(267,80273610948643),(269,30225064158939170161885194),(270,282270278373146871828672757766),(271,299616552599018869327990562838),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(277,14905419600110310195234),(278,873791246241448070),(279,873797843311214726),(286,107214464712872),(291,10847144907794660253719),(292,1035928528602734689),(295,284754017687187866718277197846),(298,1040427732599685255),(300,819750800968704134),(301,517286689366230118061172669833153459150879),(302,1035927981128999046),(307,277330306866150144393750085666),(308,2129900615736198756450881027457048),(312,128104850071694),(318,128102769434758),(319,8892371075658583056529),(322,117570471175457090184601610),(323,1342097980676988938),(325,1117024664487215319),(327,95669055742090),(332,3166841946426044110890936057734487742502641690),(336,1026919682966642856),(338,132502896615590),(344,47758325907492279991787552),(349,2535600816706162261670368614023197),(355,136902151151773),(356,1062975969454071983),(357,711654513233231905),(365,4471816694674765146555282767249191843557294112),(367,136905372328105),(368,1080959577744744497),(370,123616834470152191827386402),(374,2271877479334687806636249575604240),(389,2398324453952106733582),(392,1008923972597653593),(398,36574286205931623916429337),(399,11289920813158069854226),(400,11289920815357093109778),(402,12416606359),(403,12081062034),(406,1414215499172503594),(407,702645112874147868),(410,6715331001493094449206),(411,9150296712868308394014),(412,517249969341432039186687935647780430217282),(414,15436054641),(425,1121521666641985730),(430,1080990366487117992),(431,101167352111273),(432,2535585955985303143781221217329166),(433,309514329630174494103362068497),(437,4685689757393953241241532473016346),(440,14020088509750865256508),(444,117570471193471488694116358),(452,12987070831177367224352),(453,100617461899411),(454,9150620989089882620001),(455,108863329386635),(458,824251650810216583),(459,19647110820264355939172366),(460,1035928531287466119),(470,1121523315305160857),(474,503638508511097501600358499547805483597858),(475,11806461178467179749408),(493,8117432182527241699476),(497,9150670534185221029991),(516,74961665921321318558793817),(517,14794739153262386675778),(523,188030850195478),(525,1117025214175879373),(526,1013427026764472460),(531,8265006121922442043416),(535,8301827559072893902988),(540,1040455773166362759),(541,1035945575597015234),(553,569517102945257196904988704902),(554,1117020816129401000),(555,564567458592812495182448738452),(556,8855301933380123099169),(557,7969898772231695442056),(559,284755831075894770665110487071),(561,1425454),(569,8892123369431062618246),(580,118211057164423),(581,13557153863),(590,1031447472856350753),(597,37783396492999085485940824),(599,14363033811),(600,119311374639250),(601,14228807826),(602,14363025554),(605,1121528813869990061),(606,856689871660317657048476237834),(607,8264843959344669401113),(609,1163403),(610,1013428126947156118),(611,5866771763053768786034),(617,72846340947973834647601346),(619,711652313672663073),(620,9187559539076595646664),(622,12618536822296612962326),(649,123314123386405014953541657),(655,2434136767347830231678982132613144),(657,13651613000388079149138),(667,9187437916593593720982),(669,1026944421843902609),(671,1121523314298642585),(673,968374535870103697),(674,1117015867454570648),(675,1117016417008943256),(676,819754099772031030),(678,9150404801458388541468),(688,12765583798203610259485),(692,123315045737123898500644930),(697,9150666047630171045977),(699,15034196169),(700,15034196124),(701,10671538315),(706,12618009843415447429145),(714,23757373539),(715,1008889889078911009),(723,16711983320),(726,4126103387115895442750361603291121354371489819),(728,1008911880117420065),(730,12027750053606685204486),(734,13288988817),(736,132506721984685),(737,1544751716363321358),(742,1121523314097250473),(745,1859782),(748,13282160193960348811304),(754,75264524628593670587252920),(756,869298093518168209),(757,1117020816129196200),(758,9150666051479267508390),(772,1639371844329504812),(775,15435972655),(776,9187564032778806239405),(777,131957301805228),(781,213862528630830),(786,4464621020978478514208),(787,12802558334100885135386),(791,127008761110697),(795,8892181920626211225745),(797,42920261207088902091038742),(800,13651113095329869389874),(805,2535600816706162261670369016897568),(809,14429634695),(810,36272091640008663909163026),(811,963870386419859479),(813,8412584596254762442891),(814,16443408564),(821,131957033476281),(822,616564265231213465769741877280),(826,103915459846280),(832,14351864145614343323654),(833,11843201539279130345503),(834,14499438098204019736582),(835,14647012050793696149510),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,1085489020795371696),(841,1121530462734917785),(842,9187505493132287951005),(843,3514655),(844,3547451),(845,37782916774058281973399612),(846,114857140314784724117061689),(847,1008893188419584033),(849,1121528812729376962),(851,132506654679185),(853,4543710409148386094868209466605594),(854,3514649),(855,3547417),(856,126454440779806),(858,3416349),(859,3514653),(860,3547421),(861,309517654212945806846964482062),(864,2810177),(865,3547423),(866,1026944420770185361),(867,14647165183078376472610),(868,1008911879848280097),(869,14499591248083033849922),(870,217710819328046),(871,96217939001483),(875,3350827),(876,16107061295),(877,8264857497636577525856),(878,14497276039),(879,3186995),(881,72542633514826559015665803),(882,16711950489),(883,1121528813870129327),(885,136905573990457),(887,3547447),(888,8855401009271242760281),(889,3383611),(890,1040432130981806131),(891,1121521666641903773),(892,111834788547995332696752144),(894,1711498158918041660),(895,80273610948675),(900,3547457),(901,3187043),(902,132506990272657),(903,215511796072494),(904,14647165200672710262850),(905,224307889094702),(906,14942313105852063088706),(907,15052993570294320398402),(908,1035927981598785678),(909,19647258430245742634549270),(910,34760011924706101771681818),(911,3689727158897085054986),(912,15503802569),(913,26106183779),(914,96218878451854),(915,8855405529915917942896),(916,116010826260627),(917,14905428604010761609222),(918,9150593972441799458873),(920,284755528881373903497283764246),(921,3514711),(923,4888496507156391971702417220108313),(924,2842945),(925,1292583126337929242),(927,3514715),(930,711649014735487006),(934,3514721),(935,3219811),(937,1085468127255675049),(938,37783396492986988307603485),(939,1035908187906162790),(940,80273610948722),(943,8486150848332190588975),(944,2957639),(945,2957667),(946,16108011567),(948,106114617548957),(949,1040428282691068039),(950,1035923581605855366),(952,1080944184179867760),(953,702641815480746012),(954,1116972981198831736),(955,14429577351),(956,1035913683047768091),(957,3121523),(958,3416435),(959,3449203),(962,1121528813870309581),(963,11745353878),(964,864778000343892001),(967,4612095886679368613917),(968,11585118278274758623261),(971,1026919683100868776),(972,15101173917),(974,136355549855864),(975,1843293),(977,1059731987518848873676346228762),(979,3383667),(981,711654512695713825),(983,11806208973589243494429),(984,27808651550416138681237526),(990,833258849528021128),(993,864777999537676319),(1002,684627416971264024),(1009,136904768463029),(1021,1035907086716248113),(1038,2454431560583041301546289728946210),(1039,126455515430942),(1045,1121530462734835865),(1055,1040449725516931219),(1056,100067235995702),(1058,819735405792378934),(1060,80273610948666),(1062,864771402066083904),(1063,47153494035810483368894497),(1064,27808651527870649867649038),(1065,96768433111086),(1066,1117015867252219962),(1067,963869287847886934),(1069,80273610948698),(1071,1008886590141939808),(1072,10671595659),(1074,4464634531228745654297),(1076,123617277192009961460531234),(1078,1163339),(1080,4612172457219889520669),(1082,98967590600828),(1083,7140264899977870736787841149567002),(1084,75264524664629064877375682),(1087,896312544523829383),(1088,136347495702621),(1089,788217355763269766),(1090,284753715345052498618726211606),(1091,131956832206944),(1092,16926990841650492131713038),(1093,7707625169460437396075983185444930),(1094,309521584070535900715876286496),(1096,8412728725738905321619),(1097,106114617516185),(1102,3732416480631746550397719739105311),(1115,8855148809893817745441),(1138,309520072655047512639608127520),(1143,963853889651286074),(1144,990879339733221515),(1155,8264852999535111446559),(1156,4543789637313114261250614839623712),(1157,24832032869),(1158,1040428282691264654),(1162,14497276099),(1163,69521130730605173451858054),(1173,127008022577291),(1199,126453434687585),(1200,16108011694),(1201,3383583),(1202,2629919),(1203,864778000343449633),(1204,15435513903),(1205,9150621011629736509529),(1206,11437373169657520209951),(1207,19647258389713345988214801),(1208,10551947470165694996502),(1209,13557424273),(1210,72846488039983529633185824),(1211,3449209),(1212,3088705),(1213,299616551934913580619228512281),(1214,788208557522559073),(1215,1008859099196284955),(1216,8412692696941886718105),(1217,26599578134303431016497166),(1218,309521583664748077786442694688),(1219,126450682552347),(1220,13023838195441448722446),(1221,30831298194872739230449698),(1222,1654799),(1223,1080950781651984414),(1224,87421510426771),(1225,1022417731398590602),(1226,8264929567876005888033),(1227,614076899472173896322188918918),(1228,15503909066),(1229,74962256293719262832951494),(1230,14430052491),(1231,8412670172346411663499),(1232,309521584070549424160954171448),(1233,13557260427),(1234,1679502),(1235,824239005889544256),(1236,96217066496030),(1237,13288923271),(1238,1080949679992873053),(1239,87421711704206),(1240,86441553801713007995387935),(1241,8855301932278463569979),(1242,5239285192883954139162),(1243,13288857745),(1244,7379494858986439647366),(1245,1302667),(1246,8412683683694915035271),(1247,10551947470165694996494),(1248,8523368657783845109894),(1249,1008911880251637793),(1250,896295497529737232),(1251,1026944424528593053),(1252,968374535870169230),(1253,11437526296992653131814),(1254,106114483200145),(1255,11806479192865622130736),(1256,10551974489564368805902),(1257,2629947),(1258,16926990841650492131688462),(1259,168796671290074395025922142542957067337753),(1260,1044962122311065775),(1261,19647258394216945615552526),(1262,13651153631026661310546),(1263,15101141145),(1264,309521584070576447957808676896),(1265,118208171548814),(1266,118208171557017),(1267,4612231017211802386520),(1268,11745353882),(1269,859166961513258265664530341919),(1270,72846193220876314833387662),(1271,9150454355355390673048),(1272,123314123386405015691821122),(1273,2892097),(1274,132504104665257),(1275,3449143),(1276,160949132097927575430135726094),(1277,309520072249192106574746091552),(1278,86444911505497373790625806),(1279,3383643),(1280,29319845736440270149992480),(1281,2842939),(1282,3416379),(1283,2580767),(1284,37783211917454912755327005),(1285,80273610948732),(1286,716158662817660986),(1287,127008022913183),(1288,106115221586076),(1289,7121294490098776285231),(1290,1008893737302753326),(1291,36574286084320138514333728),(1292,309519768837001462063827255318),(1293,2810167),(1294,3449175),(1295,1292580927314640918),(1296,26599578080260235488083990),(1297,3383639),(1298,3088727),(1299,26296202859679909463449626),(1300,1292563332980850710),(1301,124528251295933721028591641),(1302,9150593952648576835612),(1303,96718529974000387191210001),(1304,1040432131183337622),(1305,9150593984536427307062),(1306,2892119),(1307,3416445),(1308,80274080784430),(1309,10671571083),(1310,1414224295265525786),(1311,96768768688287),(1312,14315123807345938333762),(1313,10552249264674559639599),(1314,1621353595046060072),(1315,29319845722916825407553568),(1316,9150670557827942875336),(1317,37783211994006760236449824),(1318,788217356300238987),(1319,14430003350),(1320,96217939001494),(1321,1085473625686343855),(1322,1693477163070554168),(1323,52174511276858908223245567086349860904),(1324,18136064257745605194104854),(1325,3416411),(1326,864776896872423488),(1327,1544785255830536218),(1328,1121524408642306150),(1329,15503909006),(1330,12765664863547799822362),(1331,824242854582894622),(1332,1085494517078286505),(1333,121508719665298),(1334,123708816875679),(1335,132504104575133),(1336,1026926830530494635),(1337,1013429227600052344),(1338,1035945575462789254),(1339,1026944424327315654),(1340,1040432130981970062),(1341,16108011715),(1342,8412728728488423030978),(1343,85766269542459),(1344,85769557909565),(1345,105558955417664),(1346,15503745190),(1347,19647110820264355939139598),(1348,1445719259778662482),(1349,127008022642771),(1350,972895731307700371),(1351,118211795427475),(1352,16443138194),(1353,1040432681274704047),(1354,16711983288),(1355,132505715417264),(1356,10551929453568162258958),(1357,15033663581),(1358,15503310983),(1359,1040455771153162409),(1360,1116994424628682904),(1361,11806208971939372072977),(1362,287236849089221411937397956634),(1363,3039553),(1364,792351447766887042228163149856),(1365,11585253399457786454071),(1366,132503567728809),(1367,14429569159),(1368,1116998273120780461),(1369,7084382987553988771984),(1370,79172421296218),(1371,131951059804250),(1372,195),(1373,15975443353523980795952),(1374,37783211921949166198521888),(1375,2332704912893443004169322554933270),(1376,3039543),(1377,1237127),(1378,3121529),(1379,1950076232918056982),(1380,14764884064),(1381,10552217703737335218207),(1382,1085462628489371790),(1383,13872496542212319518776),(1384,13872496542762679066649),(1385,1116979576859156510),(1386,94905289043713214034190362),(1387,55617118538808251510825103),(1388,55616786497414924738887814),(1389,136905372278929),(1390,11208343687),(1391,13651153631026661179442),(1392,1085494517279613073),(1393,576930535424586147048366473271),(1394,8486322025257252348046),(1395,1116976274834137143),(1396,19647258443765338347929626),(1397,96767694741644),(1398,1085473625417785500),(1399,14020088512500852293692),(1400,13557424287),(1401,309521584070553912365539541018),(1402,10671538311),(1403,96218677297287),(1404,96216797241383),(1405,34758831188952601950732314),(1406,1080987066475610142),(1407,7084369466306188484638),(1408,1116999922856960055),(1409,13651108582383788974135),(1410,95669055742111),(1411,9187564043226448666818),(1412,1062975969454071854),(1413,68916704763853643288092819),(1414,103915594293390),(1415,96218677321867),(1416,22972357904072624123895831),(1417,11585073225236054728730),(1418,1597582),(1419,132506990731465),(1420,131949046538257),(1421,15237528569424879747159),(1422,2332704912893443004169322554933273),(1423,1040455769877454919),(1424,86871888060443),(1425,9187491964187235811361),(1426,103916131229862),(1427,1116998272919207993),(1428,8412728725739308417174),(1429,123709488177302),(1430,15101239507),(1431,1026944424528674966),(1432,127008023068814),(1433,7084252354570109820987),(1434,7895909108658951888924),(1435,8892357563211104788655),(1436,8412728726839155589314),(1437,1026944424662982859),(1438,9187505493132019597506),(1439,1116998273120706712),(1440,9150670534185221226648),(1441,9187559539076260069576),(1442,6789090952341408063623),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1445,702645114417717281),(1446,96218408804491),(1447,4543646026293627706599692049244219),(1448,13087662239),(1449,8486326530506415587462),(1450,12953493680),(1451,68009198512693455824756875),(1452,9150454358654328406168),(1453,132506252230832),(1454,11745353875),(1455,10671513742),(1456,12953518253),(1457,1562782060006227994),(1458,136905372786861),(1459,1008911871862104089),(1460,118211594494102),(1461,1292581477406097430),(1462,1292586425544015904),(1463,3579078226246335963158),(1464,10551929440923711389721),(1465,968361341193633816),(1466,27808651491856696322809878),(1467,1292566082363932698),(1468,1121520016703504534),(1469,11806479192865420607517),(1470,1085497268072095913),(1471,109412682498185),(1472,10552186154348875866134),(1473,136905372786864),(1474,8412728726838417309849),(1475,16174096433),(1476,7870367244415686452791706793541649),(1477,10551803340134145040406),(1478,13288857646),(1479,8892326058355685073041),(1480,127008023134358),(1481,12765709902292852490266),(1482,13557293102),(1483,1269899),(1484,29319845736440270149648410),(1485,1562812850090295378),(1486,900821639964467334),(1487,616566985867709920896671514656),(1488,1085491219818627248),(1489,16926990841650492131721238),(1490,131948911779867),(1491,126458401571018),(1492,1085494518957400233),(1493,106115221495953),(1494,15503909069),(1495,130872714015405558066536474),(1496,37782916774043986778521632),(1497,309517654397557380915957006361),(1498,14315123814493300736017),(1499,34712057819312087065511462699363766470859855093794),(1500,1654919),(1501,1121530462130856089),(1502,3763581666092763922438),(1503,111060809007239),(1504,15101296729),(1505,1544764912113598486),(1506,6752224488540732620824),(1507,12987485177736650776608),(1508,616567892894588977933727752392),(1509,8486331036855090659496),(1510,10551929453568162258970),(1511,869298094323663001),(1512,10588976081698453446681),(1513,9150670553429560754391),(1514,100615985504401),(1515,131956831649820),(1516,127008761045127),(1517,1121530463808970968),(1518,37783211944481459865616416),(1519,15436792013),(1520,8486529212283407106242),(1521,7708172398804647232075067671666717),(1522,828762948696744071),(1523,12765561280205473407007),(1524,16108011578),(1525,16108011644),(1526,1697892797673570336),(1527,36573843362462369485094944),(1528,710635919714376543991970873366),(1529,1843289),(1530,1121528812863496361),(1531,1843413),(1532,86444025787033667468787726),(1533,127008090284242),(1534,37783211921946417352228890),(1535,136905372827879),(1536,36574286084320138514137113),(1537,37781108803955435071840278),(1538,1008911880251736097),(1539,72846488039968136470396960),(1540,1622155),(1541,1026942225639629000),(1542,13288988811),(1543,10470252679),(1544,127008090284226),(1545,1121515068766748853),(1546,1117015867454570701),(1547,111611101716619),(1548,37783396492986988307562525),(1549,299616249518986732073845473305),(1550,96768768655495),(1551,13288857739),(1552,27808651527870649867649046),(1553,940939013525403965817992208413),(1554,127008090284182),(1555,284744042757759830836367278102),(1556,309521584070549411513952870417),(1557,132504910045357),(1558,126458200146120),(1559,96768768483467),(1560,16617236399591422518548664261655207942),(1561,33853944717761840547381292),(1562,125359158403214),(1563,13651113095330674655303),(1564,16174817453),(1565,19109721485375914416294164928141738016),(1566,118208171483271),(1567,1085473625686343726),(1568,1302663),(1569,4021727996733640753158),(1570,19647221500728248306376718),(1571,136904768725208),(1572,104580053358461655569883162),(1573,136903694680181),(1574,100615112966208),(1575,1008911880251703329),(1576,13872496542763148582935),(1577,3039579),(1578,35063091961364546388115530),(1579,57123921881760154756759566),(1580,1026944424528675010),(1581,972895731106177177),(1582,74960522092585459152912536),(1583,11806353092076122865689),(1584,1711436585461579836),(1585,118761685942470),(1586,33853944681719847509622818),(1587,1008911879848984609),(1588,132504104698001),(1589,13652184952592550117426),(1590,8486322025257252274310),(1591,127007150432391),(1592,132506721984657),(1593,127008761110663),(1594,1026919682631073959),(1595,132504104665233),(1596,923349533773119624),(1597,74962256293700566638542986),(1598,1080990364205138054),(1599,127008761258150),(1600,8523269561548874702986),(1601,828762947153215635),(1602,127558852468871),(1603,103369872903525593663594566),(1604,9187564043226448322713),(1605,8560329705972183711912),(1606,100616455241874),(1607,127005875232903),(1608,16108011610),(1609,96768164479022),(1610,16175136973),(1611,1425511),(1612,9187505488733838868674),(1613,95669055742107),(1614,136904701657289),(1615,9187505488733100589209),(1616,136902151110809),(1617,15503917271),(1618,972877035583225992),(1619,136905372664009),(1620,75264192587193745604616345),(1621,11806479192865622130720),(1622,11806479192865622065184),(1623,1121528813937426601),(1624,309521584070553915114117136413),(1625,16443408573),(1626,1121528812863414441),(1627,1121523315305275561),(1628,7969817691493336531089),(1629,7084346957107501006992),(1630,16443449513),(1631,15101263965),(1632,44131105699797613446176793),(1633,1558357077607989274),(1634,75264229494205337832972438),(1635,309514329630174497402702397472),(1636,127008022683795),(1637,616566985867709920896671506464),(1638,1679558),(1639,123155772055610),(1640,127558852821207),(1641,10671571089),(1642,59845222681693710536925206),(1643,3039575),(1644,972895731307503763),(1645,100067437764751),(1646,13490184327),(1647,11584893080700599877643),(1648,12618090910408166268950),(1649,716158662683549838),(1650,12618090910408166268998),(1651,1187979),(1652,284753715345052483775252078606),(1653,100615985438855),(1654,100615985512595),(1655,100615985504398),(1656,69822624248208382640726150),(1657,10671538321),(1658,16711950537),(1659,86871887831067),(1660,116009685147786),(1661,118761685704839),(1662,1008906379672862737),(1663,131956831944768),(1664,29319808829438023770046493),(1665,7084247865269100265536),(1666,74960116147105199498666038),(1667,8892204438073652748433),(1668,14020088505352482938909),(1669,70427898814747242390536340),(1670,1080987068086222902),(1671,1433739),(1672,85770228949019),(1673,123615100291544634567647238),(1674,11806479223652350337056),(1675,114859759342597481028821024),(1676,117269494144196338226946082),(1677,37781330205425513064038426),(1678,125359426871438),(1679,8412728729037172129949),(1680,8412728726288393060509),(1681,11806208973589042167833),(1682,12765561280206010277919),(1683,13758750865),(1684,106114684625049),(1685,15436054575),(1686,15101272277),(1687,120958493655094),(1688,16174678187),(1689,27808651527885493341773846),(1690,13288988831),(1691,106114214731921),(1692,106115490029721),(1693,106115020071065),(1694,15100985398),(1695,299616249518986732075724759071),(1696,106115221594269),(1697,896299898462388364),(1698,96768768655505),(1699,7121294492848293650486),(1700,990895282651816076),(1701,8892326051757407010961),(1702,8597218666330316988586),(1703,1040437628540108969),(1704,66498447057536491931697290),(1705,869296444452053046),(1706,58034896418080613427060769),(1707,711654512695975969),(1708,14429593735),(1709,2398346971400487747601),(1710,132506990272685),(1711,8264825944946160115767),(1712,67707778714526292569571424),(1713,873796744135131270),(1714,1040432681274695830),(1715,7158124910807975280774),(1716,118209245339783),(1717,8523413684433464967302),(1718,1008893188151312417),(1719,1085497815009271964),(1720,1040449722094108819),(1721,127008022716563),(1722,11806208973588706598929),(1723,4543737650481146651058823999266847),(1724,118208171581587),(1725,127008157278374),(1726,48060409819999336426815512),(1727,127008761372838),(1728,8523413693779313803398),(1729,8486326528305781686406),(1730,111829918476942290041921591),(1731,8412584594056007590023),(1732,11437499272096421175334),(1733,1008911880251195425),(1734,8892398124748299206850),(1735,127558852731046),(1736,119311441256590),(1737,129757943210096),(1738,824246153117777944),(1739,96718677547955175890878481),(1740,1008923974476701785),(1741,963870386017198219),(1742,859185701154617269142688104474),(1743,87421711728779),(1744,37783396497499936803749944),(1745,1121528813870399654),(1746,309521584070576447955929595929),(1747,15503450247),(1748,1049465171377447046),(1749,62676122460187),(1750,87421711663243),(1751,136905372827849),(1752,12617969311018801094687),(1753,716156463526002742),(1754,1425521),(1755,8412526041763293757582),(1756,131954280759343),(1757,26296202859679909463449614),(1758,11031450212346624032774),(1759,797233348962942992),(1760,8265006119717513207839),(1761,8412584591307564245127),(1762,98967590600762),(1763,96217938993287),(1764,8412526042313250930856),(1765,869293696008462448),(1766,810742502202261534),(1767,864790096045736000),(1768,544751652661596248284513599521),(1769,7158151948349799022735),(1770,37783396492986989851140125),(1771,37783396492986990186684445),(1772,36574286124867380446691360),(1773,1040432129505370247),(1774,1008893188419747873),(1775,101716571013289),(1776,100616455315603),(1777,96218878623886),(1778,10469777501),(1779,131956428898362),(1780,51133398073373),(1781,37781108803954885181751310),(1782,1116976276981891161),(1783,1008892084679827514),(1784,864778000343957537),(1785,788217356300263559),(1786,532372856547274895651708911754),(1787,37782510941183411468107802),(1788,702645109115854879),(1789,107214665932886),(1790,64986847178252377344000064),(1791,100617193644201),(1792,79172958330896),(1793,74961887183172657987985472),(1794,7121258451406152687760),(1795,14832705692),(1796,15101141148),(1797,136902151110825),(1798,96768768532615),(1799,1121528813869735982),(1800,129757808771242),(1801,1121528813870096557),(1802,7969898747490334834833),(1803,1121528814205984944),(1804,136905372410025),(1805,13557293201),(1806,7158165463547868733606),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,1540340479806816278),(1813,34760011924705551143452694),(1814,309521584070549423609117614102),(1815,96768433053742),(1816,118207567044691),(1817,1121523862846480534),(1818,87421443252359),(1819,1117015863091470423),(1820,16711868617),(1821,36574286124867380379582496),(1822,1117015867252736089),(1823,9187564043223428407462),(1824,878307482668359705),(1825,12987052816778924843040),(1826,1008889887065841751),(1827,96768768655499),(1828,101167352152230),(1829,7121294485151041167390),(1830,1026944423790395545),(1831,8486367051903113371681),(1832,9187347845151808798750),(1833,34760233285634986286137366),(1834,1049465171376980102),(1835,8264843959346414444571),(1836,616561847306048517380836229255),(1837,896308694488260742),(1838,136904701386921),(1839,7121262966551994310710),(1840,8412728729036769173657),(1841,1040455772025577647),(1842,824254949143756935),(1843,91819892392071),(1844,128106460790951),(1845,684596627222290455),(1846,1035926881885814831),(1847,9187564032778806075537),(1848,111612242813070),(1849,5387097863744826253409),(1850,127008022642834),(1851,132506520658095),(1852,7158160953350030549130),(1853,101167351849095),(1854,100615985537171),(1855,131956831666206),(1856,116010759012502),(1857,7084252339176946802713),(1858,136905372475561),(1859,284755528844466903997535723542),(1860,101167351980179),(1861,100615985512601),(1862,58639691477383589835980938),(1863,58639654547857848767987850),(1864,1116998272918437945),(1865,96217938968721),(1866,9187564015185411948574),(1867,96217938903175),(1868,684626314707550241),(1869,106114617548942),(1870,136349911810141),(1871,8412584591307564245134),(1872,1085466478122246234),(1873,6789108968389319221384),(1874,11585046203638290464813),(1875,1116991675178483832),(1876,9187564044322805768351),(1877,136355548954671),(1878,12618581870388051640342),(1879,104576695600647841765384221),(1880,711654511353274393),(1881,7195099482442398113937),(1882,6715326496793754263686),(1883,72844901894741361357668368),(1884,12618117935304398225478),(1885,68917073748281861346967709),(1886,106115221528721),(1887,8265010636518528974944),(1888,124806650757288),(1889,74962256293718160435437736),(1890,477896845173195353846318374943),(1891,916150588301731650907580809246),(1892,131949516464240),(1893,702611022107893777),(1894,10469916765),(1895,9150404784419448447030),(1896,1085463728873529489),(1897,8412710711340798935190),(1898,103367622207080622914215958),(1899,968375087236792467),(1900,1040432681274720431),(1901,13688047119174080364604),(1902,869296444452053106),(1903,132506654736553),(1904,132506654875817),(1905,126454441320478),(1906,136904768422068),(1907,58034269170230913495998497),(1908,9187577554575019221164),(1909,11437499272096421175318),(1910,806240551238287507),(1911,7084234324780115484736),(1912,67705712670180088998838368),(1913,1117016417008582808),(1914,810742502202212376),(1915,1026919682631098536),(1916,828762948898177171),(1917,284754017687187851874803073046),(1918,1288115257482665998),(1919,75264524642109965081100456),(1920,1974501),(1921,3039519),(1922,1292596872448065586),(1923,819738701105192983),(1924,129757137707148),(1925,52178486817342868605389232924977979442),(1926,75264635291046463315312792),(1927,963853886832238615),(1928,1008905284121591904),(1929,47153494062834282639663137),(1930,702645114417979425),(1931,66498447197157976588845200),(1932,864774697379110967),(1933,100616455315591),(1934,963857191876902935),(1935,105564861620288),(1936,72846045642420674144436257),(1937,113648177637742084650664052),(1938,7748497284557959864409),(1939,1035926881885814886),(1940,98967590600818),(1941,9187564039375808602208),(1942,11437373169657520111647),(1943,16711950551),(1944,94911671369464737698267180),(1945,7932964730244871307328),(1946,26297162157915291007500302),(1947,126458870366255),(1948,8117414156034104262802),(1949,128108608643277),(1950,450657931076007211322122174490),(1951,106115489980561),(1952,309519770017737215563647942678),(1953,106115489964177),(1954,10551929459065653248025),(1955,12282224775),(1956,86441553675605619815735313),(1957,1116976274834145337),(1958,85770296336442),(1959,9187564044322738634842),(1960,824254950418817166),(1961,125359426363537),(1962,1121530462130839705),(1963,1121496923670519943),(1964,123617129618052973334986786),(1965,6936682921528617214091),(1966,87421711753363),(1967,15503335559),(1968,96217939001489),(1969,8412728729036769173577),(1970,869293696008462383),(1971,70126220951324129169359015),(1972,100617126535303),(1973,87421711687819),(1974,16108011659),(1975,103915527168159),(1976,1765467133854670854),(1977,8707912668511236317354),(1978,1121530463808970936),(1979,1121530462734844057),(1980,3357703786016605945871),(1981,100059182260251),(1982,12618469225971206258775),(1983,136905372573865),(1984,9150404794861318774800),(1985,16174669997),(1986,8892366571509669814442),(1987,7121217917909726273660),(1988,7158165463545855164550),(1989,1026944423119003801),(1990,15200680130468276559932),(1991,9150449837458353037343),(1992,15100256345),(1993,557110800890329562071922311200),(1994,1080949679992610877),(1995,1080949679992332315),(1996,8523035335876753481751),(1997,8486322025807343886504),(1998,8412728728487684751513),(1999,11584821018158558404634),(2000,37782289463144991374442527),(2001,8855148809891133005857),(2002,67706967192906584519057504),(2003,284752505349182113926925770778),(2004,15384998938672229736479),(2005,1418650926796947470),(2006,12765583798204147130397),(2007,12654984380961251581974),(2008,708154901664426648692720926751),(2009,27381252195),(2010,10671562887),(2011,206716307021912),(2012,6369444191570174390306302847287351),(2013,11843327642267988451354),(2014,1121528813870317752),(2015,963870381855465495),(2016,15571148995),(2017,1085463728604979342),(2018,779209056929824904),(2019,86321394704520),(2020,1400667868462891030),(2021,12765664862997775466522),(2022,10604470407),(2023,1080925489730396251),(2024,9150296712869919252510),(2025,8117490716677812420753),(2026,6789217056979600720008),(2027,55009703753582342098509855),(2028,127006680727726),(2029,702640713217089569),(2030,7969961800084342595720),(2031,113643491624268673533354039),(2032,1121515068766724249),(2033,74960116241692341310070841),(2034,284752808613717738307371589654),(2035,1080962878159519856),(2036,111829881506892948957519927),(2037,1396207703839670327),(2038,7859263319044351230088),(2039,126456722620463),(2040,9150593972440189042721),(2041,1670852505929695246),(2042,67706967188404633487999009),(2043,106115221545105),(2044,12618550336945597931607),(2045,15101255833),(2046,702614872076328991),(2047,10551803340134145040398),(2048,864776898683871263),(2049,1288116363168317454),(2050,96768432914478),(2051,1080944184179867695),(2052,131956428505135),(2053,8855446047466539458593),(2054,16108003375),(2055,1085494515601440882),(2056,711652310518341665),(2057,98967590600794),(2058,711654513232846881),(2059,136347495161883),(2060,1116976276981882938),(2061,1085473625149415538),(2062,810742502202146832),(2063,9150449851754554531870),(2064,1116976278793887833),(2065,1116978477548707933),(2066,5829855727767865974814),(2067,963853891463290969),(2068,8264961087019841667105),(2069,136902151053457),(2070,7084198277837396107289),(2071,1035913684591624253),(2072,9150666030035837517881),(2073,8486186877131357364311),(2074,684626314707836961),(2075,8855139800492855271457),(2076,96718677800160054364004384),(2077,1040449723436286099),(2078,11621863147636018077725),(2079,616568194535689516738900566168),(2080,8855202854738076377137),(2081,1540309143792574486),(2082,869298643206905946),(2083,75264044855604722401665196),(2084,62678673104987),(2085,1080927140004159539),(2086,309512515282083774287235506190),(2087,8321753115),(2088,1121515066753458342),(2089,13288743051),(2090,891799597302726703),(2091,1441214557283811360),(2092,1022435325195247754),(2093,15503909059),(2094,963857191877664907),(2095,716156463526002802),(2096,93469629595694),(2097,136905372786883),(2098,7084369463005371957271),(2099,1414190210337841178),(2100,11437499272096353927190),(2101,14497112150),(2102,1670886045396910106),(2103,27506087995559712257204238),(2104,1026919682832425128),(2105,8486511167094544711713),(2106,8855301933380122583070),(2107,616563056637746047823450931233),(2108,8855446079355061403737),(2109,16443400338),(2110,96722920871102612439957536),(2111,123155906273310),(2112,10552249264673216790542),(2113,2535585955985303265378411156332566),(2114,136904701403248),(2115,12617969311017995788313),(2116,12618009843414642122777),(2117,1085476923818508455),(2118,100617059295383),(2119,7932928700348475007112),(2120,564565645204083058395279679624),(2121,69519950035413760782483590),(2122,10469515325),(2123,1020108536127636229838955094048),(2124,14429839495),(2125,67706967156870089911959585),(2126,8265010639266368323617),(2127,309519770017737215010201083926),(2128,37222278495856541769557500755012222998),(2129,26297162157928486757777430),(2130,1085491218274820249),(2131,11584848044704661848090),(2132,64475265903537215234865257122017591328),(2133,6368924221690545833409223779008552),(2134,8523422700979373678742),(2135,1026944423521960093),(2136,58034306113265254154682432),(2137,8523368657783845412998),(2138,916113412467674390415538610231),(2139,1589803657770450986),(2140,716157013416091783),(2141,1085458779393343534),(2142,1008906932046585889),(2143,12765556771658043711519),(2144,104576326557677776622018591),(2145,708171223601783474278386638874),(2146,86446092020561845338775578),(2147,1008906931509714977),(2148,9150296712871999447073),(2149,37222724708869032028129010717957685280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9441698dff1cb1 0x3c340e84e598182 0xd9419f8341164a 0xe4c74682511f9a) (w 0x1c004800d1cb2 0x23bc60187d0867f 0x24248138b350a12 0x313419f90952196)) (q (w 0x42f416982d703c6 0x464004800d1d1a 0xe4c1b2831506d2 0x30400382511cb2) (w 0x47c19fc2511eae 0xd067ab824d04ae 0x20dc5d28f450fdd 0x2cd62ed8c849213))) (q (q (w 0x2a1a72cc36d2099 0x41643294e8d8246 0x36d2639cc73000e 0x2daa786cc73067e) (w 0x1fbc48484a50246 0x41e44a98921106e 0x2462683411e1a 0x78c12b8f1b000e)) (q (w 0x107a12bcb3518e6 0x168c12b8ccd17ee 0x3421b8c850bc2 0x2a441cf8be484af) (w 0xd06004839f1eee 0x10de655896512e1 0x7e409184fd1109 0x20cc2d3891d1282)))) (q (q (q (w 0x2f822d3c8bf0fd6 0x27b2299c5390a66 0x3041288cb520a2 0x186430a846312a6) (w 0x14e612b800d129a 0x14e47e5845d1771 0x296c0f1800d0a66 0x3992299c2570d7a)) (q (w 0x46464b85398012 0x68429990c303b6 0x95c0038009189a 0x14e42ff8bbe8a67) (w 0x946060825115ee 0x1fd441e904f16e1 0x20d4299891e95ef 0x31340f185a704ae))) (q (q (w 0x18641a080070012 0x95c4b4825108c6 0x169c83b825108c6 0x240038c4d03c6) (w 0xd061a0805d001a 0xd02299c52919f5 0x32321a0c5331e8e 0x2412b839d023e)) (q (w 0x47e5618341067e 0x2b0c08f839906d1 0x47e1a0833f04ae 0x34ac41a8fa1123d) (w 0x33ec21a816886d3 0x47e0068f01023e 0xd040608aaf067d 0x47e12b811f12c2))))) (q (q (q (q (w 0x10d44de8c790911 0x33ac24e804b015e 0xe447ea416980ba 0x444216854084af) (w 0x9341ca8cb90086 0x127412b8fc50016 0x12c0b48f47180a 0x47c02e90c7015e)) (q (w 0x11fc0e94043828a 0x3fb20b4c0910566 0x10c85e424d89a2 0x95e6cc8c008087) (w 0xace46e8eaf1005 0x37c219fc1f3101d 0x20ca1a0cc051ff6 0xd0219fc8d7067e))) (q (q (w 0x33dc836439580ba 0x30121ccc31515be 0x11fe02e842d8b1e 0x5ec1cc81ad0201) (w 0x3e3c4b380db094a 0x14d429e8481095e 0xe54040847f170a 0x5c80081770276)) (q (w 0x1e246f8833f180a 0x1634018855900ba 0x1dca080c05d180a 0x3620bdc9a703e6) (w 0x34057804b02ee 0x35c0438e4c835b 0x5ec00980a902ee 0x37c46028101035a)))) (q (q (q (w 0x21e02e833f0f12 0x203c3d5853b1b69 0x1fdc1ef8c051bf2 0x5ee1098bc48203) (w 0xcfe2e4827b0bd9 0xcc137824904b9 0x1854859881084df 0x1e9c56f4395900e)) (q (w 0xe6650c870109c2 0xe5223fc1450a71 0x1ff44088c25028e 0x20241cac6170c2a) (w 0x205c27e8a2d0a0e 0x205c54d89e7101a 0xe5629583948913 0x39c01585ad034d))) (q (q (w 0xcac2a9804700ce 0x12942a88ce119ca 0xe54404880b0c82 0x1e6c51189ff0f4e) (w 0x185c30f87fd0cf2 0x199c331832f0ba2 0xae32388050ff2 0x33846728b110aa5)) (q (w 0x202c32084a50aa2 0x2662023c7f91012 0x18f424f8bfb1676 0x1814023828b0b26) (w 0x27fc3d38a370cf2 0xac3c5878d1446 0x122430e880f17ae 0x1222015c8170c8e)))))) (q (q (q (q (q (w 0x12243cf802b17e6 0x54c0a687748057 0x6ac0d48774808f 0x69e4f98caa80cf) (w 0x54c5b982110031 0x3b046d1432b829a 0x179c657432f98ea 0x12260908970872b)) (q (w 0x5224ec0c314c5 0x24b2257c3d707b2 0x58c2754533a066 0x1cf435c8a1d0376) (w 0x129438e85530e82 0x14d60a981ea82c7 0x18022a0c51b1309 0x302c26985bf1b1a))) (q (q (w 0x16342c78d7b14ee 0x17c42e545a797ee 0x18642d3894c8b5b 0x163c2c68c3519b6) (w 0x1d622d3c8fd1282 0xfd22f3c0bd016e 0x7a441c45ed84ea 0x169a302c18d0342)) (q (w 0x256c34883cf147a 0x185c4a9858f0b1a 0x205452186bd140a 0x248c0d0805d11fa) (w 0x8479e471d9072 0xc43f889130043 0x429427e8ebb12b2 0x25342c78b070b1a)))) (q (q (q (w 0x250430b861912a6 0x20e404e88ab11fa 0x20e40d0871d036a 0x2763e4892300ba) (w 0x2e8238ecf8b0fe1 0x163c61c8b050b4e 0x17447e861712a6 0x27644788c5013a)) (q (w 0x163430b8b8f12a5 0x223c47e809d0b1e 0x169e5aa8f28813b 0xc3431986a70c1a) (w 0x185c30c8953129a 0x256a3fec88f0f57 0x20264988e4506c6 0x10cc407d04919a9))) (q (q (w 0x1fc409088091226 0x18644a6805d1156 0x203a404c93103fe 0x250421990ad0232) (w 0x419c619480f91fa 0x11a428284ff0672 0x157c5c983891c86 0x256c0d0893f11f6)) (q (w 0x2534404880f1226 0x281452d8a370e8e 0x1af44b186170c32 0x1ff43e481ff1e92) (w 0x248c462888f1072 0x3ba23fec09d1262 0x21e4181901b0cb2 0x176c77f85ef1c2e))))) (q (q (q (q (w 0x17447e89411cba 0x16d43b085d89013 0xd642a082450886 0x49c1be80452112) (w 0x1d4437786af0a0e 0x157c72187471446 0x1f424c84bc808b 0x20540cb81bd00fe)) (q (w 0x27fc3a886b91a76 0x1d2451b83710e8e 0xfd203fc55f1c86 0xfc41e0807f2036) (w 0x17442e0407f92a6 0x1fc1b68edd0cd2 0x1d2c4bb80450fe2 0x20244ac85071c86))) (q (q (w 0x1eac4a9894d0f92 0x256c2af86170c32 0x174455888f09be 0x2744988923118a) (w 0x2fc29a40458062 0x1fc2e98d8080ff 0x244c30c894d0866 0x17444787fd008a)) (q (w 0x2764e08912808b 0x13f472289bb1b4e 0x1d3424485871072 0x1c04383894d12c6) (w 0x223c47e83e90c32 0xdd449182130afe 0x110e02288dd0fe2 0x110c16b873712b5)))) (q (q (q (w 0x223c1ba861712a6 0x248c824804511ba 0x328c48944438fe2 0x110e22188c48a6b) (w 0x5ac0b680df0209 0x2dec133844d0ca2 0xe1c2a086670d4a 0x256c4ac8d1705b6)) (q (w 0x21ac16b82d91706 0x1874491888f127e 0x1d4435787090b52 0x1d2c4bb8749146e) (w 0x11446e82130b0e 0x191433c895a81bf 0x25645ff8f750c06 0x37c1f4836d070e))) (q (q (w 0x1d443a48709146e 0x11446e82130b0e 0x223c30789232092 0x2a4206fc88f0db2) (w 0x3ef45e5867101ee 0x3ca45b2860e81ef 0x254c1ca80f70726 0x146c4898959019a)) (q (w 0x223c06f84fd1c8a 0x110c45587f10afe 0x3ef465e830e819b 0x2e0c5b280df9eea) (w 0x23741b6838712b2 0x223c30c894d008a 0x2d9455980de81ef 0x223c022860f1706))))))) (q (q (q (q (q (q (w 0x1864651894c81bf 0x223c27e850f1226 0x3d8c522416d8fe2 0x21a41ea8767102a) (w 0x24fc43585590cfe 0x237444788fd1282 0x10848434267808a 0x17bc5d485cb1156)) (q (w 0x25341338bd31226 0x1c0451189410c32 0x256c3018703146e 0x18d4135825f180e) (w 0x1c144bb86690ba2 0x23743f8820f1546 0x25640b6888f008a 0x18d418780cd1262))) (q (q (w 0x19a460385d10c1a 0x25dc06f895902da 0x83c4478aa30e0a 0x11446e87f10f92) (w 0x223c36c87f101ee 0x244c4e38efc81bf 0x30d404b8a870246 0x258c47e858f0b1a)) (q (w 0x237401883e90e02 0x1fc44a08f531072 0x33449880df008a 0x5b647e8b5a81ef) (w 0x3dc16b80cd1262 0x2312066c88f0db2 0x223c491895b1f42 0x3de02288dd0062)))) (q (q (q (w 0x33ac3ac8c171c35 0x22ac07b88391d12 0x37c066836d06ea 0x33602288dd0fe2) (w 0x16342c781770d21 0x16fc65d860081bf 0x29dc269860b04ee 0x2fdc5c286911816)) (q (w 0x11406f858f13be 0x185c4a98619129a 0x250447e80cd111e 0x177c154830e84cf) (w 0x325423086330906 0x99c2c48b850c16 0x18644a9894d01be 0x223c47e89410c2e))) (q (q (w 0x62a133c0cd008a 0xe2449142db838e 0x24c4283830f8062 0x51c612444384ce) (w 0x16d622e8b928a83 0x3dac263d05f098d 0x3dc41c80cd1c6a 0x172e1e488c4819b)) (q (w 0x2722e9c04511ba 0x26ec6d389590886 0x191427e894d17b6 0x27ec1c4861912a6) (w 0x24c447e89230c2e 0x1c1c3a680f71072 0x99c01885d307ce 0x276447804511ba))))) (q (q (q (q (w 0x223c06687c905ba 0x21b2066c04511ba 0x231415c878f0166 0x248c04e82dd0f92) (w 0x237444780cd102a 0x256c07b8839008a 0x244c2a090b2808b 0x11447e84fd0a0e)) (q (w 0x3360608a9c813b 0x131c07bc1ab0d9d 0x2372133c0451b8e 0xdf41ac42dd87ce) (w 0x1854066894c8887 0x2d343ac44c7808a 0x131e02284c702b2 0x179c146892b18d9))) (q (q (w 0xf40ac875902ba 0x1dba263c045098e 0x150614386090dae 0x174e169908b091d) (w 0xb7616b82fd05b9 0x23122efc50f210d 0x39c6de46099b56 0xef41dd9067050e)) (q (w 0x37414687588c1f 0x42a416b868105a2 0x183c379870107ce 0x77404b80990136) (w 0x4643d185390d2e 0xad449f88fb10d6 0x256c33f8045118a 0xf9c17380028ca3)))) (q (q (q (w 0x1c041dd906707ca 0x76c35e8963140a 0x231402282b50ca2 0x22ac4ad867f0cfa) (w 0xf241f988dc8007 0x1af450283bd0782 0x131e26381ea8ca3 0x25c06181dd1071)) (q (w 0x163468e86cf808a 0xef437d86971282 0x185401088388daf 0x13f404b80c31226) (w 0x3c5c2c78d1d18b2 0xe8c1a289590f32 0x3b744a98f290fe2 0xbbc17e82f51b7e))) (q (q (w 0xfcc1f88f3f102a 0x22ac36b83c1079e 0x23f44a083df00ba 0xf2436b4021808a) (w 0x76a010c02111ba 0x36fa36bc6cf1f32 0x11436cc2fd1632 0x1cde1ef80211262)) (q (w 0x1d2639b86510d9d 0xb4c12587690b4d 0x169e39b80450e92 0x1bec58686970d9d) (w 0xfcc5aa83bd07ba 0x1142d38815079e 0xa8c01c45a78e6e 0xfcc5aa83dd0462)))))) (q (q (q (q (q (w 0x3e6a01cc05d008a 0x17402287498462 0x3ca413683f48eb3 0x1b3c16983f307ae) (w 0x11401c87590ca2 0x254a01cc5a70e6e 0x18a44a945a78c2a 0x11a414d8c648ca3)) (q (w 0x2e4c2af8d170cfe 0x187449183e504ca 0x1cfc380879b0ca2 0xf241de86fb0de6) (w 0x24c401c88dd1a36 0x11201cc86b0042 0xe44ad42dd85ba 0x19461c88cf08073))) (q (q (w 0x27628d809d0fe1 0x5d239bc39f06cd 0x1b6446e41758736 0x5d46b246d9808a) (w 0x48c09987f11156 0x23123acc0450232 0x28c2010c2810042 0xf244ad47618676)) (q (w 0x46e08d85128ecf 0xddc0188cab1189 0x126c2de87c88edf 0x39a4247478f808a) (w 0x11404b89fc8f33 0x1b6454083e68f57 0x248c2b087410e12 0xc40228af108ba)))) (q (q (q (w 0x2e4a2b0c1b505ae 0xc44ad8cad0e72 0x254c70284c68db3 0x17417e82fb1d3e) (w 0x117449186d911ba 0x1144a080c315e2 0x158440a826705ae 0x6344f4804484cf)) (q (w 0xe2133c8c504ce 0x23141408031031a 0x1144f48045147e 0x36ac36b426784ce) (w 0x99c41c88c50062 0x68401c44c79156 0xa0401c45619246 0x25f4018804505a2))) (q (q (w 0x99c41c80450342 0x1b5e49188c512a6 0xc41c4809d201d 0x1d1c36b895b1246) (w 0x1582263c4c712c6 0xa0413388390062 0x131c12982cf118a 0x28dc00144c7808a)) (q (w 0x2d436787c90d7a 0xe41e4828105a2 0x248c462855f0342 0xc41a7805d11ba) (w 0x1144ad82671072 0xe41408f848007 0xc446289230342 0x18544a982671072))))) (q (q (q (q (w 0xc02284c7129a 0xbf482b88dc8007 0xc022803105ae 0x7744b18701098f) (w 0x158613388390062 0x15b40dd81030309 0x195236bc031102a 0xd4407384c10cc2)) (q (w 0x183c1dd867f0cf6 0x23ec43585cb118a 0x26c17e88dd056a 0x1c0c51b86f30132) (w 0x131c380896303b6 0xc02282ff0f92 0x99c41c80310ac2 0x1d9c1dd435192b6))) (q (q (w 0xa1c369868701ce 0xad447d886b0072 0x258c0ed86f3008a 0xa1e13388390062) (w 0xcc36b810f030d 0x16a41a78c6d12b6 0x1a343708713063e 0xb541dd80e7000a)) (q (w 0xe41438281078a 0xad447d886b118a 0xbe479483290c3a 0x26404d809705e6) (w 0x13f417f87c90ac2 0x46438186b50de6 0xfa4380896303b6 0x11417e88dd06a2)))) (q (q (q (w 0x20e4018800305ae 0x179427b400584ce 0x146c08d895908ce 0x21ac00287f1218a) (w 0x26c4a0893f11f6 0xbfc3e485610132 0x258c0ed811909fa 0x23741a883e90e02)) (q (w 0xc16b804505fa 0x1613388390062 0x146c455839312b1 0x26e13388390242) (w 0x256414285111769 0x1fc40ba83a51156 0x258c0ed80050136 0x21ac1a883e90e02))) (q (q (w 0xb5c018893f11f6 0xbe479482fd11ba 0x1f242b0809905e6 0x20e4001804505fe) (w 0x1c24263400584ce 0x144ad830f0ea2 0xbc43ac8a20800b 0x108421987c91226)) (q (w 0xc4022878f0936 0x253400182671072 0x26e00289530c2a 0x1e941788759158d) (w 0x328c19c87c91226 0x124c24b849b0b02 0xc449f88fb0c42 0x13f400182671072)))))))) (q (q (q (q (q (q (q (w 0x11404d809d12b6 0x144a98615129a 0x99c30488388007 0x287482140038006) (w 0x2eb459c40058d7e 0x23f44a089130a6a 0x3cf204dc0031262 0x276c0d0811906d6)) (q (w 0x108404b883905d6 0x33342468af10f92 0xc41e48d2708c2 0x26c49188c5008a) (w 0x68479e409d92b6 0x333457884211072 0x248c018804508c2 0x231404e88dd00ba))) (q (q (w 0x24c204ec4fd0136 0x27408dc0030b1e 0x23f44a08352813b 0x254c04e80031262) (w 0x99e061883882eb 0xbd479483d71de5 0x1141fa83f105de 0x24c447e8941170a)) (q (w 0x34b420f42878006 0x24c447e89411c12 0x11747d4430f8006 0x30c24386bd1072) (w 0x347c68e844f0d9e 0x25041878f170ab2 0x24c4018804511fa 0xd0c1a282fb0006)))) (q (q (q (w 0x846ef8f2916aa 0x2a844ad80450062 0x26c26f88c5050e 0x250408d8b8502ea) (w 0x24c447e8953013a 0x99a04ec05d0006 0x274133c6050342 0x27649188c5008a)) (q (w 0xb52133c2670089 0x2aa438089630d9e 0x11401888fd04a6 0xb547f581ea850f) (w 0x6bc4d886cf1072 0x1dbc1bb870112c6 0x99c01082871156 0x27446e83c91246))) (q (q (w 0xc498803112b6 0x2564462809b008a 0x7a2010c95302ea 0x1eac04d409d831a) (w 0x1a423685408137 0x27fc5d88555052e 0x1e7c0baccad0e02 0x24c430e82b50072)) (q (w 0x11417e88dd0006 0x26a01cc03105ae 0x7a40f385e70296 0xe40c681a11072) (w 0x2374656870112c6 0x231401882d705fa 0x248c022802112b6 0x24c40b680208073))))) (q (q (q (q (w 0x36a2010c0390006 0x182c2fb848718b2 0x18d431980c11a9a 0x23f44a082fd0ba6) (w 0xc498834f008a 0x844a6861512a6 0x18cc2ff82c88073 0x18544a980450bea)) (q (w 0xb5204dc021129a 0x30c5fc416d8f32 0x1c044b1816d012e 0x18cc31682dd1246) (w 0x254c1a78031008a 0x5b6010894d0c2a 0x3b32133c62b1a99 0x30c41c830b0e3a))) (q (q (w 0x2ec447e8941012e 0xd3c133863505ae 0x254c0018931008a 0x180c010894d0c2a) (w 0x256c1e4809b02da 0xc4462803911ba 0xd3c022809b0e32 0x845ef40398042)) (q (w 0xc564409b8a52 0xe1c746883882db 0x1fc448980970186 0x106c5c28b391a3a) (w 0x237401080311282 0x24c401c88ab00ba 0x11434882d70006 0xc64ac88fd02da)))) (q (q (q (w 0x2504018809b06a5 0x169c001893111fa 0xe08d8021129a 0x2132010c0711a05) (w 0xc602e8a790176 0x349415382a903a9 0xe4c52d80150566 0x38b40f088df0d7a)) (q (w 0xc47088d10342 0xdb402e88d71506 0x13740d085c28073 0xe43ee404591a2) (w 0x4ec0778825119e 0x84018814b029e 0x29e41678ddf012e 0x3b6402e88b104a6))) (q (q (w 0x1e22010ca310232 0x13f485080011a42 0x238446880b518fe 0x2a0c2fd8003008a) (w 0x235446588d7012e 0x233c08c88b10b52 0x39e441282531bea 0x213409d87dd119a)) (q (w 0x1745188021051a 0x15646e889708003 0x68439a8c1b0d86 0x143c41288d109ba) (w 0x237c00188cf0fba 0x9cc77b8393164a 0x4ec077800105a6 0x37d44268e7901ea)))))) (q (q (q (q (q (w 0x23340108289051a 0x174458825311ae 0x676c8a310232 0x400380091899) (w 0x2a7c2fd8dde8003 0x1741918e490766 0x860b0800104a6 0x84646905d1899)) (q (w 0x197c0b0825303b2 0x358c77689968043 0x844128c8f169a 0x412988cd0cbe) (w 0x48c022402180ba 0x378c04b80c3104a 0xc8c724839d1b9e 0x233c00088b104a6))) (q (q (w 0xc602e802111be 0x8dc71f86e31899 0x237c01883270466 0x17400082530042) (w 0x209409180388043 0x378c16780970186 0x373c07d80f30512 0x414465b8e49064e)) (q (w 0x8427e850f11be 0x233c00088b104a6 0x129422f402180ba 0x30c41288d10063) (w 0xe7c19f8a790b26 0xc8c7248b370542 0xc54458825311ae 0x21ec6ff80030002)))) (q (q (q (w 0x1944193403980ba 0x233c00088cd0072 0x21ec01087dd08fe 0xe6c838403980ba) (w 0xe454982cf0676 0x94c46b80210fba 0x8602e887b0002 0xc9c192866b01fd)) (q (w 0xe611b82f31c92 0x1b8c03a862b0c01 0xe43cb8323045e 0x235c46689d90872) (w 0x37fc000825300ba 0x191c782403994f2 0x7dc46f88e103be 0x29c3ee8e3f0f6e))) (q (q (w 0x4646b181490dc6 0x374c6468e7b104a 0x23343cb83230676 0x418a825311ae) (w 0x11604b805d0006 0x392419383252075 0xe42c98045046e 0x37fc000825314f2)) (q (w 0xc8c6fe8c8c8073 0x37fc01c828d0542 0x4129805d11ae 0x1167408b908073) (w 0x8401c8a93064a 0x17443d82530002 0x55c0a7884c8003 0x467f402180ba))))) (q (q (q (q (w 0x2bba01cc61d0c2e 0x2f4a04dc1b9036e 0x18543f740a78836 0x26643f680a701e7) (w 0x1f8459c852908c2 0x3fe2c780a78fd6 0x118a08dc3151db1 0x1a74655416da166)) (q (w 0x1a6478541b78792 0x334a0dcc3190dde 0x339c7af87d50352 0x7563eb86190fda) (w 0x3d43ea803f136d 0x3dc7b080b103d6 0x6a411141d583aa 0x157452042878356))) (q (q (w 0x75421342b38ab6 0x165c3f3901107be 0x30f46bc87d483ab 0x2346a142c99ed6) (w 0xadc1dc42dd891e 0x3bd215bc3191b12 0x339c3ea430ba056 0x534679430f987a)) (q (w 0xc3e3f39015061e 0x22a218fc619114d 0x22a2192c7ef024e 0x49c75643279082) (w 0x48407f43398fce 0x163c29e842e8677 0xd4624f8b78867f 0xcfa1d9cbf103b5)))) (q (q (q (w 0x3d9c2e4433f855a 0x2d7c0d881e8884f 0x6847f98fe8885f 0xc3431944398266) (w 0xcee19d8f0e889f 0x13f42948ce1013d 0x24cc29d87ca88ff 0x7bc0fa81f10fe6)) (q (w 0x163224bc817128a 0x13764ef84c781d2 0x241a29ac2df08c5 0x14f60ec8dc10ed2) (w 0x1f522a0c1d50fb9 0x3b146e645618422 0x170e17d8ca08b4f 0x236a2e5c4fd09cd))) (q (q (w 0x7e43d445e59212 0x7f43e845e78f5a 0xeea2f3c5e7041e 0x42aa2fac1a10792) (w 0x17de132831906de 0x1eda302c3c906c1 0xa4c1f346099f02 0x18ae4d988c28c1f)) (q (w 0x79c05981a90b61 0x2cb4259465183d6 0x19ae1bb8cb08cab 0x31b2343d03d0f21) (w 0x1c05b868d851a 0x1a760d58a4c8d23 0x161c16b8baf0ea1 0x6bc77546cf948e))))))) (q (q (q (q (q (q (w 0x141c49246d38e02 0x6cc0e946d79232 0x3eb440b46d99a92 0x28a40f046e19266) (w 0x1c6610981d48e27 0x2f4238ecc3d1de1 0xfca39ccb71094a 0x84c44b902b1a8e)) (q (w 0xbdc05882d28eb3 0x20c6d942f78496 0x16423b3c1e501aa 0xbec193476f8092) (w 0x1e3e1fa8c77064f 0x354c72f808f15d5 0x7d4410878f0742 0x81c3ec820b0f66))) (q (q (w 0x23e3ff876f1142 0x33ca3b7c6171c5d 0xfcc6a9867502e6 0x354c3c7467587ea) (w 0x34ba33ac6750602 0x1ffc33a87d9040e 0x1f647ce88a0840f 0x1ecc101820b0ceb)) (q (w 0x1ffc44d88a5040e 0x7d433a4207811e 0x23c103882103de 0x15e43ff889b114a) (w 0x36a047c0490b1e 0x34f445042079cbe 0x23c44b820d0ceb 0xb6c2c8408f8ffe)))) (q (q (q (w 0x34ec72f42db970a 0x36cc81488970f1f 0x225a3cbc08f0302 0x6fc72f87672052) (w 0x20c16d8797021e 0x229406a80d9011a 0x40a23b3c08f1136 0xfb442288972172)) (q (w 0x20c0e281bf020e 0x2ac4224797811e 0xdc42240ab814a 0x62a3ccc07101ea) (w 0x3e2c814418b8092 0x229472f88970f53 0x1e5a3d5c08f1136 0x229406d808d05b6))) (q (q (w 0xb6e0c5808f1136 0xb6c047810f0f55 0x1d9c0c581070156 0xd0c2a4418b811e) (w 0x42e442242db84e6 0x36cc0c18107037e 0x1ea404780830092 0x22940458d53112e)) (q (w 0x6fe0c5808f1136 0x351c06987990399 0x23c1d083a71cbe 0xb6c06d40d382e2) (w 0x3d437b81cd1562 0x22946d988452052 0x225c0b8808f1136 0x2a40c581bf01a6))))) (q (q (q (q (w 0x34e0df80d5006e 0xeba06dc1bf01a9 0x2ac81486f70f7a 0x226c45283df01b6) (w 0x41c65281bf0316 0x23c02480d30306 0x2ac10388968157 0x1240df80d3194a)) (q (w 0x211403981688157 0x7340888107083e 0x1ce047889b114a 0x40a4319876f1151) (w 0xabc1518d47112e 0x40a2039c08f00e6 0x7341eb88970166 0x23c0398549021e))) (q (q (w 0xfb44e68d5280e7 0xcd481488971a8e 0x12c029808f00e6 0x2ac06580cf00a2) (w 0x23c44d88a51f16 0x23c44d8f8a80e7 0x2347ce40d3914a 0x7a206dc0531a3e)) (q (w 0x351c44b9029066a 0x2ac028804b011e 0x36ca0b4c0d300e6 0xcd40f2816f1eb6) (w 0x1cc055804b011e 0x5cc1f8416f82d2 0x34c0b79029112e 0x35a0b9c0ab02d2)))) (q (q (q (w 0x40a444b80730f1e 0x1ce04780d302de 0x2340458d5308ad 0x23c44d88a500e6) (w 0x34c0b79029112e 0x397c1f6407382e6 0x5ce047810f02f2 0x22c0688d5307d9)) (q (w 0x225c0b9807303ae 0x34c0b4816f2052 0x602039c08f0156 0x34a447882751b66) (w 0x20840ff8d2e8157 0x23c1f88d470156 0xfca055c0730f66 0x354c1ec81d70552))) (q (q (w 0x34ba055c08f0156 0x1ecc0558897042a 0x28ec42240ab80e6 0x3d740b4cfb5066a) (w 0x398445081ff1042 0x1ecc452889b0156 0x2082055c08f00e6 0x34c45081ff02d2)) (q (w 0x1cc3d980ab020e 0xbdc4204073811e 0x2d646a38615114e 0x8443d98e5f0eb2) (w 0x84c44b81fb1042 0x1cc3ec8d3d1142 0x2ab445440ab811e 0x2d646a383f50156)))))) (q (q (q (q (q (w 0x8443d98e5f0eb2 0x22841098897011e 0x2ae03987d91a7a 0x84c44b83d707e5) (w 0x2ac03987d9011e 0x84c33a40d38cea 0xc9a0b4c0730fb2 0x228410887b31d6e)) (q (w 0x34c0b488971a7a 0x8cc03987d9011e 0x185445440738156 0x83445d408f914e) (w 0x118a055c8b11002 0x395c48c40d39aba 0x5be0cb892482d3 0x5ce1bb8bed0cc9))) (q (q (w 0xd520b7c16f102d 0x270a0c5c357048e 0x3b9c47641bfa13a 0x4242103c00d0026) (w 0xe9c0084247802e 0x7d43b942a38742 0x7fc00c42db90be 0x51c42f432790be)) (q (w 0xebe4498dcc866b 0x22ea2a4c0cd1105 0x2b8423147599d32 0x1dbe0a68d608ecf) (w 0x234a25fc213097d 0x12fe2a084bf1d06 0x20ba3b9c4031c35 0x1dbc679478fa02a)))) (q (q (q (w 0x407410581128f2f 0x129452f8ce08f33 0x202c0fa89188f53 0x236410688108f57) (w 0x82440b47bd925a 0x9c46db47c98f96 0x2f46aa885e8faf 0x191c43247f1816e)) (q (w 0x20261d28dc48ffb 0x203e6c48ac11fd1 0x213240acedb2169 0x8544264841909e) (w 0x204a422c01910be 0x602427c8c31a02 0xc645e1404d809a 0x219627e804919c2))) (q (q (w 0x3eb212ac0bd04a9 0x2a9c1f346278c4e 0x1b063608aa290d7 0x3ef45ed8347065d) (w 0xce21a3c2f905e6 0xce6399874d0b0e 0x1cc2436c4a50b09 0x220449948798ab2)) (q (w 0x223e3fe87e690f7 0x212403cc07915e1 0x122462cdc716ba 0xfc433883c11626) (w 0x2b5440b48cf8756 0x233e46788ad12ba 0x235e54d86931d39 0x246427e820b0b0d))))) (q (q (q (q (w 0x170c34986710f7e 0x404c492880b0742 0x1cfc3a688d714ca 0x1a4e44988cf0df6) (w 0xd2e1f8834b1421 0xd2c1d083ab1d4d 0x404a1a5c8930d26 0x354c43a81130eaa)) (q (w 0x1e40d846938742 0x28441a48ad901ea 0xd2c3498ff707e2 0x118c4498dc7031a) (w 0x6ac7ae88828697 0x118c4628dc70696 0x2ccc470434b83c6 0x159c5324693a12a))) (q (q (w 0x233e3cd81b6918b 0x252246bc6151b25 0x276449c48dd8792 0x168430b861508c6) (w 0x16942d18d930b46 0x16942d188d691e3 0x118c780900c8b4b 0x296418c800291af)) (q (w 0x247445f88dd0342 0x8ec11c88570266 0x8d46e78cd1046a 0x23c445282390476) (w 0x16842d185c9047e 0xdb454a8fe291f7 0x23f611c82350476 0x23ee2d288fb1271)))) (q (q (q (w 0x16842d285c91271 0x14ac62d49098b46 0x63446e8afa9227 0x23f400189e9117e) (w 0x229411c823b1b9e 0x242411f88fb1066 0x168c2d289391916 0x169611a88f10b42)) (q (w 0x189246ec1af1b11 0x14e2478c3770a0e 0x55c32948fb82ae 0x23f673b85a482af) (w 0x20cc3f5834b14a1 0x428c08c8133024e 0x215c11f8421094a 0x24e466885c90b8e))) (q (q (w 0x23f449e8615123a 0x168c2d088d7056a 0xc6411a823b0472 0x169402e88a50006) (w 0x3b9c42f4235917e 0x8ee4e180a90473 0x168607c89a9103d 0x266425ac0f90969)) (q (w 0xdc3a280750b42 0x299c261803781f2 0x130c561815a8987 0x2894334415b81f2) (w 0xdc24744c389ce 0x121a01bc15b09e2 0x56e11a899d133e 0x2a1a2d0c58f1385))))))))) (q (q (q (q (q (q (q (q (w 0x68439d45a385ae 0x186423287568b4b 0x179c81680fe8b93 0x16944b8473b9386) (w 0xdb42d182ce8b4b 0x88c42680c51f12 0x123c04b807519f2 0x3e420281190e76)) (q (w 0x13b467d803700ba 0x28e201bc4870292 0x10144e0848f0b92 0x121c2768cfb01f2) (w 0x163c6274075806e 0x1d482980368b47 0x169445d4037896a 0x80446d40759232))) (q (q (w 0xb8617083e68e77 0xdc3f5c4f10969 0xc46188895c806f 0x1a4e34990951161) (w 0x3e401b86dd02b1 0x335240fc4b509da 0x217c50588490abe 0x20ce82a8463181a)) (q (w 0x2f6c6b585231249 0x1af430c877d123e 0x1244231809703be 0x216c4938465181a) (w 0x148e83d849f1066 0x3044243846518f9 0x1d12291c4050a46 0x1aa291c5231812)))) (q (q (q (w 0x1ae232849100e2 0x1ac193c3270e89 0x207c0a385231bba 0x134407c80370232) (w 0x13c40018c63099a 0x2122035c4b509da 0x216c505855f1a66 0x4640a3874510be)) (q (w 0x148e25a80f9093e 0x148c40fcd5902b1 0x1ac25a80f9006e 0x34941e08b628a47) (w 0x212479c81a10632 0x216c16d8a0b0abe 0x127c0a3874510be 0x1334291807309a2))) (q (q (w 0xc27684f118c6 0xb6e07c8037096a 0x133641181fb0fb5 0x148e41681fb0fc9) (w 0xdc07c82db103d 0x1ac829806b096a 0x232201bc4b509e2 0x2252035c9270b4a)) (q (w 0x316216dc89f0b4a 0xdc25a84f1199a 0x163a01bc235080a 0x163a258c0f90962) (w 0x78a258c4b109da 0xd9240fc03702aa 0x36400c436586da 0x1c241f48aa305ae))))) (q (q (q (q (w 0x2dfc24284e50e6a 0x50424f81190842 0x14244418463045a 0x358c1b28213103e) (w 0x33e46ca8c4d080a 0x20ce07c803702a2 0x264c41985cf0b91 0x54467c888308c6)) (q (w 0x1392419c0f9006e 0x2cc21080190d82 0x464419848d090e 0x14244418463093e) (w 0x358c1b28213103e 0x33e46ca8c4d080a 0x26ec07c803702a2 0x119442f44e5806e))) (q (q (w 0xdc0a880f909ca 0x139436d848d0962 0x12c401b80f902a2 0x576561815c8963) (w 0x3044272c5c908c5 0x54c27684f11a6a 0x57401b80f9080a 0x12d207cc4b101f2)) (q (w 0xde01b80f90286 0xde01b87eb090d 0x2ec6c88bfb0d19 0x3e601b800700ba) (w 0xa8c15489a30399 0x8d41f883f302e2 0xfd4184896082bb 0x5741ec82a30022)))) (q (q (q (w 0x2fec0ac80f91a76 0x174003815f006e 0x3e4272415d846a 0x57c01b8bfb02ba) (w 0x56a07cc05d000e 0x4c07c84ef0a4a 0x174003815902be 0x56e11a8d2081f3)) (q (w 0x271a0aec2350cb5 0xe9c4fa415f846a 0x8d43b48dc882e3 0x19a432383108963) (w 0xb1c73644b58cca 0x18cc30882fd08c6 0x182c207841917ea 0x8d430584131492))) (q (q (w 0x3b0423086008833 0x8d43058b7d1dee 0x1802272c4191856 0x1b4037828f1e76) (w 0x35041a281d103ae 0xbf4316830d07ae 0x10642728633046e 0x326c300406f8c16)) (q (w 0xd140e68ccd0b7e 0x11e41f883d7046e 0xbf4316806f0902 0x106427283d70c66) (w 0x8d420f406f8c16 0x106611a8980868b 0x2ca220fc23514ed 0x8d45974481846a)))))) (q (q (q (q (q (w 0x13b611a8b0a89cb 0x2ce2277c2351379 0x8d44cd44f1846a 0x184611a8bc88b7f) (w 0x2e1232dc2351679 0x8d400a468d846a 0x4611a8010802b 0x3262005c2350015)) (q (w 0x8d464f46c1846a 0x207e11a8dc28fd7 0x3722419c2351815 0x8d47694857846a) (w 0x1a5611a8694914b 0x3e2a37bc2350ded 0x8d477b48bf846a 0x23f611a8c8891af))) (q (q (w 0x2f4a448c2351121 0x8d459d4909846a 0x248e11a8eba923b 0x347a495c23518b1) (w 0x8d44f64931846a 0x24f611a8db69273 0x30d249fc235208d 0x8d40bb4941846a)) (q (w 0x251611a8a7082ef 0x115a150c2350541 0x8d463a4457846a 0x253611a8d869293) (w 0x134a4a9c2351951 0x8d436244d3846a 0x256611a8b068d8b 0x347229dc2350a75)))) (q (q (q (w 0x8d4197495b846a 0x12be11a84ae865f 0x37a4bec235215d 0x8d40d640df846a) (w 0xd4e11a8352835b 0x36a4c0c2351c99 0x8d453e40db846a 0x91e11a8246930b)) (q (w 0x1f5a151c2350545 0x8d41a347d7846a 0xd1e0938442846b 0x11bc0b38c3102d5) (w 0x15642c6907e8887 0x209483a83e69327 0x1da469d83ae9337 0xff41ff89dc875f))) (q (q (w 0x267e04b85d2933b 0x2664319847b0831 0x1b04651447b9822 0x12c23c2c7851347) (w 0x12c617e88931a76 0x22ca4d3c2ff16b5 0xffc58149b39956 0xfec85f49bd87fa)) (q (w 0x157c50049c187fa 0x157c2c688ea938f 0x240c47385510ab2 0xfec4de87810e7e) (w 0x26f6459800307fa 0x72e1fe83fb0395 0x328a4ecc61911e5 0xfe475c49dd8a52))))) (q (q (q (q (w 0x185c43e49ed87fa 0x155c47349f391ee 0x209a4faca51031a 0xfec4e08557013a) (w 0x28d4721409d87fa 0xbe416949fd93da 0x6de5e381b685f3 0x209c83781fd0f71)) (q (w 0x240c27e89c68f73 0x18644798ca311ce 0xff41fd80c310fa 0x21847a386fe938f) (w 0x28464de88991cfa 0x23fa4e3c9c714c5 0x240c2b68b9f13fa 0x83443e861711ee))) (q (q (w 0x26f444c805d1196 0x29e403d8e8e93fb 0x238c4fe80c31462 0x201410683f7138e) (w 0x226402e88cb1422 0x1e1a4fec8eb137a 0x226430c887d211a 0xf544814787937a)) (q (w 0x20143c388f313fa 0x226402e88cb1422 0x3ef44f94787937a 0x23fc3ef839f1aca) (w 0x27b408c84fd0a12 0xfe4471841709c6 0x271c4de889907fa 0x21f484689f4938f)))) (q (q (q (w 0x1cfc4e388f30c32 0xc5432187810e66 0x2844402820d0f0e 0x232c1fe83ff07f6) (w 0xc4de889900ba 0x1bac4d9478791d6 0x1914323870911fe 0x280462a874109fa)) (q (w 0xfec481855f0396 0x80400183fd07fe 0x1744658787104e 0x239c4de889911d6) (w 0x19a41b68d648397 0x13f460685d120b2 0x35fc2198ca31b1e 0x1e7c62a46eb84a6))) (q (q (w 0xfec47389030c8e 0x23fc00183fd07fe 0x1e1e0e583f712b2 0x23ae651891d1331) (w 0x21f430b878711ed 0x31523c3c87d13b2 0x156448188e70c8e 0xff41ff83fb1212)) (q (w 0x21f60e5800311fe 0x22fc33e83d51009 0x143c2c487df0ab2 0x1ccc3cd84e309fa) (w 0x191c4ce87810f4e 0x23dc43e88e31206 0xff41fb83f90c2a 0x26f444c805d1196))))))) (q (q (q (q (q (q (w 0x23cc00188ff0396 0x2f46f086fe87ab 0x270404e8827016e 0x1cfc3c389bd1132) (w 0x239c001899d0f02 0x26f444c878704a6 0x23fc1ea88b31206 0x2740618826816f)) (q (w 0x1bd204ec7871382 0x1dfc20b86430232 0x10cc04e873d143a 0x22641fe83ff1cc6) (w 0x2f63c38003137a 0xfec4b980c30f71 0x226402e88cb07fa 0x29e404b8787137a))) (q (q (w 0x226405e85fb0bf2 0x22cc4738787137a 0x209c2f3906e817b 0xfec04b80c3016a) (w 0x226402e88cb07fa 0x39521eac787137a 0xe4c37f862d1dae 0x123449c84650be6)) (q (w 0x23dc41582df07aa 0x190c30a8645062a 0x27439e877f0c7a 0xff41ff83f7023e) (w 0x226405b87870396 0x2f447988b3137a 0xd1204ec8e70006 0x2de200842b08c2)))) (q (q (q (w 0x213205ec24b05f1 0x72e73e8ceb1ed6 0xbe62f1839d1dc9 0x282a1eac6590689) (w 0x7b21fbc153029a 0x35e42a143f982a6 0x18d4698826687f7 0x397482243fd8c66)) (q (w 0x247c3b4893f07de 0x2e940d08b210c2a 0x2ddc0ed43ff8766 0x1edc0fb8824882f) (w 0x1f822a1c5e70fba 0x81a2f1c8291c82 0x8543dd4207802e 0x105a2fdc8ed119a))) (q (q (w 0x157c47246f58342 0x1e1e4e68f868dff 0x3ac40fd815f1269 0x1eba3dcc905107a) (w 0x40e44614205840a 0x255c46d88a912aa 0x234c6fb88d08fbf 0x3cb4531809e8fc3)) (q (w 0xafc1f48701035e 0x1062402c097058a 0x30942198827999a 0x48409987ef013e) (w 0x27e445488f90232 0xf7c81888a9100a 0x14cc48748058eca 0x20d402d88108a67))))) (q (q (q (q (w 0x24b44a8893710c6 0x15b415d487d813a 0x226677c8e488577 0x14ac7ee82790309) (w 0x3e5435d4279820e 0x1aee4ab88371f46 0x6f468b847718c9 0x1ad47ca88670d76)) (q (w 0x2dec13286bd146e 0x1c0483e881312ae 0xf7c41b81dd12c6 0x1c0483e86bb0536) (w 0x20dc1ef81dd12c6 0x1ad615a8b528537 0xf9c1f2826514ad 0x2862132c7090d32))) (q (q (w 0x1aee1ba812103f2 0x22ce1f88893095d 0x3f9a465c6f712a9 0x22ce45983a70742) (w 0x792369c6d30f5d 0x1d343d141e58166 0x26b41068f250b0e 0x18ac46d88131186)) (q (w 0xa471c95500ba 0x24843d1873f14ca 0x17431588db1186 0x1f1a472c18d0352) (w 0x244447282090166 0x17446d88131226 0x1cdc471892f03d6 0x63407e81a901f6)))) (q (q (q (w 0x24bc3cf81391322 0x63409c873711c6 0x26440d480fd01f6 0x26b42c6892e91c7) (w 0x23964c881a90ab2 0xc18c84a50d0d 0x2582473c8c31242 0x255c47389111992)) (q (w 0x26440d4881316ba 0x238e47288e31152 0x1f1a472c2812081 0x239e3f7821119a6) (w 0x30ea479c1a913d1 0x23cc23186191f9e 0x239c48886f110ce 0x248447180030352))) (q (q (w 0x1ff44ab48e7813a 0x5c46587ef1222 0x24bc0d48ced1152 0x244449084a511ce) (w 0x2da465c8e30006 0x258470d89b717ee 0x239a479cf6111cf 0x3d647980f51d26)) (q (w 0x24bc83c9037109d 0x244425288e301ea 0x3d646589210006 0x12944979079109d) (w 0x1f1c10189211222 0x239e40988e30fde 0x27fc479c8c512ad 0x236c52882e10e02)))))) (q (q (q (q (q (w 0x230c315819700ba 0x2444490805d0296 0x238c3f787c70406 0xc46580f51026) (w 0x23de1ba86d285c3 0x156439985cb0b21 0x12947758b1d0dda 0x11fc65f85528b97)) (q (w 0x2c4c37d87330e7e 0xdf41f889550782 0x23dc46d85cb06da 0x22a43e38203032e) (w 0xc94461847f894a 0x244447187ef05c2 0x3d447388131242 0x11fa170c0031196))) (q (q (w 0xef2192c34f024e 0x1c2434c83e711ca 0x11fc3a088f288ff 0x22a402e88db0c56) (w 0xb840c688c3064a 0x3d43e3820311ce 0x248448888cb1026 0x3d600188e30fde)) (q (w 0x5345ae8d7112c1 0x36c06b40f581ea 0x163206dc17701b2 0x2694448414d92b6) (w 0x26fc04b800f0e4e 0x248446180f5106e 0x3c39387a30d2e 0x20dc5d2805d11b6)))) (q (q (q (w 0x33920bbc8c301ea 0x1cdc21189550a16 0xf6c34080fb1482 0x15642b1856500c6) (w 0x3f2c09881070716 0x25c42f289bf14ca 0x1e8c34b87330e7e 0x252c49d886701ba)) (q (w 0x2e947d0846306d6 0xc49080f5106e 0x17446d88c30792 0xf240bb8911013a) (w 0xb8602e88db1186 0xdfc380860f0435 0x1fbc4b180690706 0x76c37a871b0b4a))) (q (q (w 0x129417081190276 0xc49d81771222 0x20dc5d283c91f42 0x17446d88c301ea) (w 0x140c4eb41779242 0x169450e846b09ce 0x179409186bf1a66 0x20dc490893b094a)) (q (w 0xb8604e87ef1186 0x22fa0bbc17712ad 0x7e43f78325802e 0x236c07a883702ee) (w 0x1df46c2417780ba 0x108e34a895487b7 0x108a23fc01702bd 0x22a400b89570ffa))))) (q (q (q (q (w 0x129419287ef02ee 0x2484001847f1222 0x2e9461341778b1a 0x308c46143259186) (w 0x2814409892112ae 0x76c35e8a3714b6 0x3d441b81771f2e 0x14ac3d489108847)) (q (w 0x255c2b3858f09fa 0x204c4908423116e 0x3d441b81771f2e 0x1a1c1a889548847) (w 0x230c2b383190eaa 0x244408c892112ae 0x108c0bb88130266 0xa6a1a8c0f5106e))) (q (q (w 0x3e5c4488461131a 0x17446d8fa3106e 0x24844ab856701ea 0x22a400787271026) (w 0x255214dc17706a2 0x191476487ef1056 0x12946108a090246 0x255c2b3829b1222)) (q (w 0x20dc7cb88131242 0x22a402e88db1f46 0x5de07a817706a2 0xa064c0c90379) (w 0x16ec1a3429b82ee 0x27434544238bbe 0x139e04e871088ff 0x1c52205c09d0815)))) (q (q (q (w 0x27452045bb813a 0x177e04e87168b97 0x1a022f2c09d0d95 0x2743424681813a) (w 0x1a2e04e8c3a8d0b 0x207234ac09d1a25 0x27461946cb813a 0x15a604e85688e23)) (q (w 0xa1202dc09d00b5 0x2741bc4285813a 0x1c5604e8bb686f3 0x87238bc09d1115) (w 0x2740d1421d813a 0x144e04e85128347 0x147a070c09d01c1 0x2744f8451f813a))) (q (q (w 0x1cde04e8bb48e4f 0xa62051c09d0145 0x2741594299813a 0x27604e84428567) (w 0xe2221c0bb0ee1 0x764483403980ba 0x20760ec8cf68f47 0x1e3a07cc00f01f1)) (q (w 0x15fc38c478f8f46 0x21e0ec80868e33 0x265a0e5c05d0395 0x1744f747a380ba) (w 0xce626f83389057 0x222e21988271945 0x20f2448c03911b5 0x232e47087cd12de)))))))) (q (q (q (q (q (q (w 0x30143c4853b1be1 0x4cc50f8bcc8a77 0x23962b68abc91c7 0x13441268b9d0309) (w 0x1a042e5424d8996 0xc6e1ab8acf0636 0x13463dc8ffb0fe9 0x1a7c100878711c1)) (q (w 0x7fc3e681fb0fea 0x134641e84d1126a 0x3bea2e5c2531c7d 0x20644938a9b0322) (w 0x238410983e88323 0x1cd443a87090746 0x3dd4672836d1c32 0xc26a87f5124e))) (q (q (w 0x24d45b284fd0fd6 0x10845c182d712b2 0x1e1e482842b068a 0x2f6c1ca865910e9) (w 0x241421583450f0e 0x17c4243439596ca 0x29845ff83950b8e 0x3f0a1cac5a912ae)) (q (w 0x1f923c3c253016a 0x1dc23dcc7f50bea 0x1fbc4f281ab1b8e 0x374096811d03c6) (w 0x1a241428681106e 0x24ec461862b0786 0xeea06ec3df10ce 0x1fba032c3b900ca)))) (q (q (q (w 0x8040fc892f117e 0x236c41b88f91f46 0x18ae7dd83e6823b 0xc961ba81210649) (w 0x289c473ca6303c5 0x23ce5d288c30632 0x255a47bc0610435 0x240e46188ff8792)) (q (w 0xd1402c84ad0ee1 0x42640518d2709ee 0x46409485311c72 0x2f340ed802303c6) (w 0x2c4c37d869703ba 0x230c43388f91206 0xad419287ef174a 0xf7c1a79031018e))) (q (q (w 0x1c041f282e30f8e 0x77415f84630de6 0x18ac58986fb0d2e 0xa1202ccba51186) (w 0x1a2417680c78132 0xafc1b9836f00b2 0x1c040ee81db07ca 0x18ac37d86f30d2e)) (q (w 0x230c433893b1626 0x16646188ff174a 0x4a61e690670cfd 0x112400e855d01c1) (w 0x1d340b581670b0e 0x2e8c02f86ed0d5a 0x4840fd888906ae 0x740cf809c81c3))))) (q (q (q (q (w 0x5ac0ed89d10b0e 0x7ec35686970e9a 0x18e45cc401d8242 0x102c190819f0aba) (w 0x1a8435286df0d02 0x7c07184c9020a 0x7ec0b58167089a 0xc6c10e401f8662)) (q (w 0x67c012855d088e 0x1d440ed89d10b0e 0x7c35486af12c6 0x2b4433483590662) (w 0x38400e87930dda 0x7628d81fb0242 0x7e3e282110fd9 0x215a04ec5610031))) (q (q (w 0xbf45a040e196aa 0x4165aa854081c7 0x2d744308e671105 0x59e0b08f150186) (w 0x2d54136893f0761 0x17417d872507ea 0x5840b38f1f0162 0xbec78f41678426)) (q (w 0x7a0b5c0b105a6 0x220c3e38615019a 0xb4c5ae886105fa 0x3c5463382110186) (w 0x15fc109816702d6 0xbec6a2416782c2 0x92c39280e082d7 0x38a10ec2fb016a)))) (q (q (q (w 0x185441b8b551d2a 0xbec0b5821d20e6 0x59c6278d6d00ba 0x38e0fd81610afe) (w 0x1a9c3068f211b99 0x20dc839830d0c66 0x185c0b08c4f1ada 0xcba0b3c4630c32)) (q (w 0x3b7c1d8416b8752 0x29bc63b8b5502d6 0x5ae02e8161061a 0x1bc40018fcf0f51) (w 0x54c0c68921013e 0x33cc66987710232 0x5840b580f510c2 0x54e02e84630c2e))) (q (q (w 0x2cc66981c301ad 0x54c4b0830d18d2 0x35c31b809482a7 0xc346348ce7134a) (w 0x5840a990370166 0x38c0b384630c2e 0x213204ac57f03f6 0x2cc6738da7135e)) (q (w 0x58404a84bf11b2 0x59c23186190426 0x2562bf81fb01c6 0x7a40d48da70031) (w 0x58478a88610422 0x1efc700831c82a7 0x40741848e0b0f96 0x646bc8e05013e)))))) (q (q (q (w 0x29bc0018153017e 0x7c02e807310c2 0x2546338f150f8e 0x118c30b861902ce) (w 0x58410881fb01c6 0x20543ac40958afe 0x40d43fa87e50782 0xc2470583f30fe6)) (q (w 0x29bc04f80150006 0x1f543f78d791c0a 0x17403980950afe 0x1dd2071c61710c2) (w 0xfcc65083c1102a 0x42d466b8ce082a7 0xc241978ea70812 0x216c505855f02a6))) (q (q (w 0x15fc0f381191092 0x1dc40018d3b14de 0x89c6c081c90c2e 0x21847ae875700ba) (w 0x3a9a0b0c4630c32 0xc243bf832f216a 0x157c2a981530e7a 0x283442d8a0b094a)) (q (w 0xc0e48161031a 0x89c5378d811a76 0x38c7ae87570ee2 0x185c430805d00e6) (w 0x38e62084630c32 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1292611164287197206),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,164713282907300581937537245383196120678425),(15,8486186900221437157409),(16,968374535333167168),(21,9150287690829002579996),(23,87421443186823),(24,284755831075917288663247339551),(26,569517707961641409315949715604),(27,1728663),(28,12281847872),(29,118761685377159),(33,123157584338977),(34,1040449723704852630),(35,9150553421901131235448),(36,14564114486),(38,6789163011584847675527),(39,7969898747490334834823),(44,72539792432453599763890207),(45,309515236545769524621889232925),(46,1581239),(50,1414163272303001611),(51,9150301219222755262584),(53,4575161866133491146774),(55,1085486271210987677),(57,12214255649),(58,67703388042617239539802134),(60,96217939009675),(61,1400971),(63,14429708423),(64,14362001441),(66,1288115257482666006),(67,100615783194655),(71,131956831862838),(74,6509830169),(77,114852565094406978030247963),(78,45944568243219653464956961),(79,14362787926),(80,11437526291494759424041),(81,13903901385238838151036934),(83,1013429227599626264),(85,1008911880116715553),(86,792729751953481863),(91,127007821750471),(94,1085494515534733454),(99,117570065252510226595323919),(100,5760432126539998129641394700165135),(102,15503581319),(105,132506990256174),(109,8301908617818939728014),(110,326700151378299546211801669983348491108358),(111,1085491218274787473),(112,869291496851210408),(113,58337090979502170682695713),(116,1013431425616298014),(117,2028471242300489109506482273075206),(118,37782510941170765541007391),(121,131951596724248),(122,131952066846832),(123,96217939026059),(124,869281600038428811),(127,123709487775768),(128,5829873750960857423900),(130,8264956593321657245720),(137,810742502202245148),(138,66498742214450520209424524),(139,8265006136765312401441),(141,1040432681274695731),(142,1080969474289303585),(143,16711606407),(148,114859537981668596111482906),(155,118477903405421912725274630),(166,1843342),(171,14429905031),(173,1013428676837523613),(174,869298643206905995),(175,123709488119965),(177,19109518646423085496001461745950605337),(180,1008892084880891931),(182,8523368657783845077038),(183,1116978477548396571),(184,132504104542361),(185,36574286156377732552253472),(186,170159794518617228824233075964402372706330),(187,1080987615492989040),(189,453134114898949621847144275996),(191,544759208005242478348265988236),(197,767611684168065468537604784168),(200,554644290282125825760641146902),(209,14942272559708702466054),(211,13023964301730452537376),(214,123705326968967),(215,3383607),(219,517287690242628605853346771535619414253600),(220,1072109273214080734491128037431),(223,1008905832937685025),(229,824246153520488512),(234,1008889883777048600),(241,1753174),(242,87421510402193),(246,87421510402183),(258,11806208973589243469849),(259,1008913531800895521),(267,80273610948643),(269,30225064158939170161885194),(271,299616552599018869327990562838),(272,873790146729820294),(273,873792345753075846),(274,873796743799586950),(275,124804368777350),(277,14905419600110310195234),(278,873791246241448070),(279,873797843311214726),(282,9187564043225642967215),(284,67706930159792552986853409),(285,67706930159792553322397729),(286,107214464712872),(291,7933018772341022417032),(292,1035928528602734689),(294,64383085321282157165019270),(295,284754017687187866718277197846),(296,12282355847),(298,1040427732599824519),(299,4543789635498434097596882393235481),(300,819750800968704134),(301,517286689366230118061172669833153459150879),(302,1035927981128999046),(306,71946777714161043026866710741162213408),(307,72846525437937515333279914),(308,2129900615736198756450881027457048),(311,1035919732711039073),(312,128104850071694),(316,68010010214469245141696659),(318,128102769434758),(319,8892371075658583056529),(323,7158106903557298151558),(325,1117024664487215319),(327,95669055742090),(332,386577386038335460941741772061737450971162),(333,131956496031856),(336,98967926169768),(337,869296444452053131),(338,132502896615590),(344,47758325907492279991787552),(345,14315123814493904920648),(347,6369444173129812637842476311650351),(349,309521584070576445756839034909),(355,136902151151773),(356,7932816110357723619352),(357,711654513233231905),(365,55009150391789777202700310),(366,923324245475467406),(367,136905372328105),(368,326702976920996851535639660737577523347484),(370,123616834470152191827386402),(374,2271877479334687806636249575604240),(379,1040427732532715665),(380,1121523313090658473),(389,75262753524965619140796440),(391,67707778701016043375304728),(392,1117015867252506713),(398,36574286205931623916429337),(399,126456051449903),(403,67705675727151245697269793),(405,64985629549024475609833505),(406,1414215499172503594),(407,9187564043223227007144),(410,67707778687504694805348448),(411,9150296712868308394014),(412,1062220259160979273055004450848),(413,1013393482733314071),(414,15436054641),(415,75263934157120933631164561),(416,968379483605401633),(418,116561924391106),(419,11437526309087280939033),(421,4340913555049092816095369543704622),(424,8855450546118566215735),(425,136904298823874),(430,1080990366487117992),(431,101167352111273),(432,2535585955985303143781221217329166),(433,309514329630174494103362068497),(434,100617260679225),(436,69519064258371369843417120),(437,4685689757393953241241532473016346),(440,14020088509750865256508),(444,14351832620417824284678),(452,12987070831177367224352),(453,100617461899411),(454,9150620989089882620001),(455,108863329386635),(458,9187518992379787739223),(459,19647110820264355939172366),(460,3579439765654531617179110517549393493321203744),(470,1121523315305160857),(471,7121231429258632699934),(473,3914940843157395123115444261830678),(474,503638508511097501600358499547805483597858),(475,11806461178467179749408),(490,9187582042779671871669),(493,126034796857414182844719159),(497,9150670534185221029991),(507,968361341193633916),(508,118208171556999),(509,968374535870193809),(510,1085493966248738991),(511,2776769480360502217774230455141569187490816022),(516,74961665921321318558793817),(523,18136064199188913963876374),(524,977399330331181209),(525,1117025214175879373),(526,1013427026764472460),(527,123709286842566),(529,103374595103368679958962201),(531,8560329705972183736494),(534,972883083232772129),(535,87421644554378),(539,309512515282083774287235506198),(540,284755831075917288663582760974),(541,1035945575597015234),(545,8855225365589321105520),(551,132506990420113),(553,569517102945257196904988704902),(554,1117020816129401000),(555,66800678679089828448092308),(556,8855301933380123099169),(557,7969898772231695442056),(559,284755831075894770665110487071),(561,1425454),(569,8892123369431062618246),(573,8892371093252447010969),(575,1823976541990764550),(576,1013428127752880278),(580,86441553675610017862246425),(581,13557153863),(587,9150373276264687738911),(590,127008022847647),(597,37783396492999085485940824),(599,869298643206906003),(600,1085473624813707417),(601,14228807826),(602,931005871208527255603281461304),(605,1121528813869990061),(606,856689871660317657048476237834),(607,1008911880117485601),(609,36573843362474465589395478),(610,1013428126947156118),(611,123708481191966),(614,711652310518284321),(616,118208104202273),(617,8892375600152152965314),(619,711652313672663073),(620,9187559539076595646664),(622,123705662578718),(626,123709488201878),(627,1787984033285242952),(630,7933045819780329840787),(631,968386083359498375),(632,1013429227600052418),(649,15052993577442018426905),(655,297135835857889432578000748568),(657,711652310518546465),(665,8486511197880870289497),(666,136905372278830),(667,9187437916593593720982),(668,100617059221639),(669,864787346327044129),(670,67706303038051334840655903),(671,1121523314298642585),(672,1008911879848075288),(673,864778000075456545),(674,1117015867454570648),(675,1117016417008943256),(676,1040427731861520522),(678,9150404801458388541468),(692,15053106169082507141192),(697,9150666047630171045977),(699,15034196169),(700,15034196124),(701,10671538315),(706,12618009843415447429145),(714,23757373539),(715,1008889889078911009),(720,972883083232673825),(721,972883083232739361),(722,27506087995559712257204246),(723,3914950763908924189811467533164577),(726,8744801653059095150758),(728,1008911880117420065),(730,12766061198457352970266),(733,1824012830304206920),(734,13288988817),(735,9150666051479267770566),(736,132506721984685),(737,1121502421832638609),(740,1035939524524425263),(741,9187564043223428407471),(742,1121523314097250473),(745,1085467577567010958),(748,13282160193960348811304),(751,1837523629186318408),(753,878307491057958945),(754,1769969634775760968),(755,711652313672458273),(756,869298093518168209),(757,1117020816129196200),(758,106115221495945),(762,94905288935630121780789279),(763,52174531559270023069093006316749070382),(765,1008913531800780833),(770,2535585955985303166299219354181646),(772,9150449851753615007760),(775,11806208974138261200928),(776,75264635363109005894017224),(777,131957301805228),(781,213862528630830),(786,4464621020978478514208),(787,2332717292293651395036583345496090),(789,284745856294081232413839851546),(791,127008761110697),(797,42920261207088902091038742),(800,13651113095329869389874),(805,2535600816706162261670369016897568),(808,8265006123571576201249),(809,14429634695),(810,15101223058),(811,963870386419859479),(813,1121520016837673154),(814,16443408564),(821,309521584070553915114050027549),(822,616564265231213465769741877280),(826,12214599734),(832,1751918947952836614),(833,11843201539279130345503),(834,1769933346462318598),(835,37782326473739374294351901),(836,14315123789751604543522),(837,2332729673507802052770283804442656),(838,1013429226861772953),(839,15089887040847405711394),(840,1035927981598695563),(841,12886179901),(842,15089702383366206349318),(843,3514655),(844,3547451),(845,37782916774058281973399612),(846,788217356501565579),(847,1008893188419584033),(849,1121528812729376962),(851,132506654679185),(853,4543710409148386094868209466605594),(856,126454440779806),(858,8486326530504804843567),(859,3514653),(860,3547421),(861,37783174906860529969782809),(864,1121515618656944322),(865,3547423),(866,123705729712273),(867,14647165183078376472610),(868,1008911879848280097),(869,299613227610234533879222730786),(870,217710819328046),(871,29079742750146929419105613692732178458),(873,284745856257174233466464870422),(875,1117015858930720855),(876,8117414156034104197258),(877,8264857497636577525856),(878,14497276039),(880,856729468851143229779579912251),(881,72542633514826559015665803),(882,16711950489),(883,1121528813870129327),(885,13872991993153287741561),(887,3547447),(888,8855401009271242760281),(889,3383611),(890,27505276271257128777539606),(891,136904298741917),(892,111834788547995332696752144),(894,1711498158918041660),(895,37783211994024354503131168),(900,3547457),(901,3187043),(902,132506990272657),(903,215511796072494),(904,4132561611054912176172),(905,16624574865262352122691598),(906,4237311745521495003114192187113910479922520098),(907,940872213068901049325681541192),(908,83569393803297),(909,19647258430245742634549270),(910,67707778714529591104512096),(911,3689727158897085054986),(912,15503802569),(913,26106183779),(914,96218878451854),(915,15052993577442018517068),(916,116010826260627),(917,14905428604010761609222),(918,9150593972441799458873),(920,284755528881373903497283764246),(921,3514711),(923,1747451637511389201),(924,299616249482075199291347124249),(925,8855301908088200896543),(927,3514715),(930,711649014735487006),(932,1035927981665935533),(934,3514721),(935,3219811),(937,1085468127255675049),(938,37783396492986988307603485),(939,1035908187906162790),(943,8486150848332190588975),(944,8523229028602338467990),(945,2957667),(946,16108011567),(947,1085494517279367214),(948,106114617548957),(949,1040428282691068039),(950,1035923581605855366),(951,8265109706363072757856),(952,1080944184179867760),(953,13087531153),(954,1116972981198831736),(955,14429577351),(956,1035913683047768091),(957,3121523),(958,3416435),(962,1121528813870309570),(963,1085494516071653521),(964,864778000343892001),(967,1008893188419813409),(968,11585118278274758623261),(971,8265109706362670104672),(972,54408008319310177917214753),(974,136355549855864),(975,1843293),(977,74960558977053760920043654),(979,3383667),(980,34760011924706101771321366),(981,1008892084478025759),(983,11806208973589243494429),(984,27808651550416138681237526),(988,94906284942713212645924888),(990,8486511185786510819361),(993,864777999537676319),(996,9150287701274698194977),(1003,1049437680969285774),(1007,96723216235200369814011936),(1008,554655170651274245634062024730),(1009,136904768463029),(1013,1121515617918664857),(1016,67706930236360894014677025),(1021,1035907086716248113),(1022,37783396492984790827851801),(1026,614090801749844775826272550943),(1028,9187311809207695777850),(1031,284755831075917288663650066470),(1034,2535600816705977789725482202652727),(1038,10469236763),(1039,869293696008708231),(1043,977399329928528025),(1045,1116998822272401560),(1049,121510599155912),(1055,1040449725516931219),(1056,58034195383254618657792033),(1058,67706930105748257946779681),(1060,80273610948666),(1062,864771402066083904),(1063,594258371096455074197872984096),(1064,27808651527870649867649038),(1065,96768433111086),(1066,1117015867252219962),(1067,810744701695393960),(1069,80273610948698),(1071,1008886590141939808),(1072,10671595659),(1074,537320987417808517285672173590),(1076,123617277192009961460531234),(1077,1670871199909281824),(1078,103367400765086945107173401),(1080,4612172457219889520669),(1082,98967590600828),(1083,7140264899977870736787841149567002),(1084,547204257560530228344279793686),(1085,136354475212893),(1086,69521499480840709301821490),(1087,896312544523829383),(1088,136347495702621),(1089,788217355763269766),(1090,284753715345052498618726211606),(1091,131956832206944),(1093,127008023003289),(1094,309521584070535900715876286496),(1095,4543636122773313423557492587774007),(1096,131954281734208),(1097,106114617516185),(1100,101167352037523),(1102,3732416480631746550397719739105311),(1106,995413729243398294),(1113,594269555984914069065441632368),(1115,8855148809893817745441),(1119,123708078530713),(1122,104576695600647841765367834),(1125,475416732968681575984312614938),(1127,8357145113593232685493246939848736),(1131,98967590625448),(1134,15237528551280588808230),(1137,26297162157928485549760538),(1138,309520072249075010235386822685),(1139,15503310934),(1141,15503990999),(1143,963853889651286074),(1144,36574175444400187866800160),(1145,4868350276095660599324580885299231),(1147,30225064158939170161885199),(1149,118209782341767),(1150,1121528813870047385),(1156,1117025213840326871),(1157,24832032869),(1158,1040428282691264654),(1161,1013428127752511641),(1162,14497276099),(1163,69521130730605173451858054),(1169,8302030247998388715677),(1173,123709488201922),(1176,1013431425616593053),(1180,8892204440823505682574),(1182,810744151738220686),(1183,9187347845152077373612),(1184,14832836750),(1186,106115490021547),(1188,98967590600871),(1190,869296444452053127),(1193,9187523495984113393817),(1196,1121528813870391490),(1197,15101304974),(1199,126453434687585),(1200,16108011694),(1201,3383583),(1202,2629919),(1203,864778000343449633),(1204,15435513903),(1205,9150621011629736509529),(1206,11437373169657520209951),(1208,10551947470165694996502),(1209,13557424273),(1210,72846488039983529633185824),(1211,3449209),(1212,3088705),(1213,299616551934913580619228512281),(1214,123708481487005),(1215,1008859099196284955),(1216,123708749922457),(1217,26599578134303431016497166),(1218,1013430876867494082),(1219,126450682552347),(1220,13023838195441448722446),(1221,30831298194872739230449698),(1223,1080950781651984414),(1225,10603962398),(1226,8264929567876005888033),(1228,15503909066),(1229,792354167776081625900378226718),(1231,1085467577567010831),(1232,309521584070549424160954171448),(1233,1121523315238338754),(1235,1085491218274967697),(1236,96217066496030),(1237,13288923271),(1240,86441553801713007995387935),(1242,5239285192883954139162),(1243,13288857745),(1244,7379494858986439647366),(1245,1302667),(1247,10551947470165694996494),(1249,1008911880251637793),(1250,896295497529737232),(1252,968374535870169230),(1253,11437526296992653131814),(1254,106114483200145),(1255,11806479192865622130736),(1257,2629947),(1258,16926990841650492131688462),(1261,19647258394216945615552526),(1262,136904701649111),(1263,15101141145),(1264,309521584070576447957808676896),(1265,118208171548814),(1266,118208171557017),(1267,4612231017211802386520),(1268,11745353882),(1269,859166961513258265664530341919),(1275,3449143),(1277,309520072249192106574746091552),(1279,3383643),(1280,29319845736440270149992480),(1281,2842939),(1282,3416379),(1283,2580767),(1284,37783211917454912755327005),(1285,80273610948732),(1286,716158662817660986),(1287,127008022913183),(1289,7121294490098776285231),(1290,1008893737302753326),(1291,36574286084320138514333728),(1292,309519768837001462063827255318),(1293,2810167),(1294,3449175),(1297,3383639),(1299,26296202859679909463449626),(1301,124528251295933721028591641),(1303,96718529974000387191210001),(1305,9150593984536427307062),(1307,3416445),(1315,29319845722916825407553568),(1317,37783211994006760236449824),(1319,14430003350),(1320,96217939001494),(1321,1085473625686343855),(1322,1693477163070554168),(1324,18136064257745605194104854),(1325,3416411),(1326,864776896872423488),(1329,15503909006),(1330,12765664863547799822362),(1332,1085494517078286505),(1333,121508719665298),(1334,123708816875679),(1335,132504104575133),(1337,1013429227600052344),(1338,1035945575462789254),(1340,1040432130981970062),(1341,16108011715),(1343,85766269542459),(1345,105558955417664),(1346,15503745190),(1347,19647110820264355939139598),(1348,1445719259778662482),(1349,127008022642771),(1350,972895731307700371),(1351,118211795427475),(1355,132505715417264),(1356,10551929453568162258958),(1357,15033663581),(1360,1116994424628682904),(1362,287236849089221411937397956634),(1363,3039553),(1365,11585253399457786454071),(1369,7084382987553988771984),(1370,79172421296218),(1371,131951059804250),(1372,195),(1373,15975443353523980795952),(1374,37783211921949166198521888),(1375,2332704912893443004169322554933270),(1376,3039543),(1378,3121529),(1381,10552217703737335218207),(1382,1085462628489371790),(1385,1116979576859156510),(1387,55617118538808251510825103),(1388,55616786497414924738887814),(1389,136905372278929),(1390,11208343687),(1391,13651153631026661179442),(1393,576930535424586147048366473271),(1394,8486322025257252348046),(1395,1116976274834137143),(1396,19647258443765338347929626),(1398,1085473625417785500),(1399,14020088512500852293692),(1400,13557424287),(1401,309521584070553912365539541018),(1402,10671538311),(1403,10552249262474193985568),(1404,96216797241383),(1405,34758831188952601950732314),(1406,1080987066475610142),(1407,7084369466306188484638),(1408,1116999922856960055),(1410,95669055742111),(1412,1062975969454071854),(1415,96218677321867),(1417,11585073225236054728730),(1418,1597582),(1419,132506990731465),(1421,15237528569424879747159),(1423,1040455769877454919),(1425,9187491964187235811361),(1427,1116998272919207993),(1429,123709488177302),(1432,127008023068814),(1439,1116998273120706712),(1441,9187559539076260069576),(1442,6789090952341408063623),(1443,13872496542762007986201),(1444,113643639274792352479641625),(1445,702645114417717281),(1446,96218408804491),(1447,4543646026293627706599692049244219),(1448,13087662239),(1450,12953493680),(1451,68009198512693455824756875),(1453,132506252230832),(1454,11745353875),(1456,12953518253),(1458,136905372786861),(1459,1008911871862104089),(1460,118211594494102),(1462,1292586425544015904),(1463,3579078226246335963158),(1466,27808651491856696322809878),(1472,10552186154348875866134),(1473,136905372786864),(1475,16174096433),(1476,7870367244415686452791706793541649),(1477,10551803340134145040406),(1478,13288857646),(1480,127008023134358),(1481,12765709902292852490266),(1482,13557293102),(1483,1269899),(1484,29319845736440270149648410),(1485,1562812850090295378),(1489,16926990841650492131721238),(1490,131948911779867),(1491,126458401571018),(1493,106115221495953),(1496,37782916774043986778521632),(1497,309517654397557380915957006361),(1501,1121530462130856089),(1502,3763581666092763922438),(1504,15101296729),(1510,10551929453568162258970),(1511,869298094323663001),(1514,100615985504401),(1516,127008761045127),(1517,1121530463808970968),(1518,37783211944481459865616416),(1519,15436792013),(1521,7708172398804647232075067671666717),(1523,12765561280205473407007),(1524,16108011578),(1525,16108011644),(1527,36573843362462369485094944),(1529,1843289),(1531,1843413),(1534,37783211921946417352228890),(1535,136905372827879),(1537,37781108803955435071840278),(1538,1008911880251736097),(1539,72846488039968136470396960),(1542,13288988811),(1543,10470252679),(1545,1121515068766748853),(1546,1117015867454570701),(1547,111611101716619),(1548,37783396492986988307562525),(1549,299616249518986732073845473305),(1550,96768768655495),(1551,13288857739),(1552,27808651527870649867649046),(1553,940939013525403965817992208413),(1556,309521584070549411513952870417),(1558,126458200146120),(1559,96768768483467),(1563,13651113095330674655303),(1564,16174817453),(1566,118208171483271),(1567,1085473625686343726),(1568,1302663),(1569,4021727996733640753158),(1570,19647221500728248306376718),(1571,136904768725208),(1572,104580053358461655569883162),(1573,136903694680181),(1574,100615112966208),(1575,1008911880251703329),(1576,13872496542763148582935),(1577,3039579),(1579,57123921881760154756759566),(1582,74960522092585459152912536),(1583,11806353092076122865689),(1584,1711436585461579836),(1586,33853944681719847509622818),(1587,1008911879848984609),(1588,132504104698001),(1589,13652184952592550117426),(1590,8486322025257252274310),(1591,127007150432391),(1592,132506721984657),(1595,132504104665233),(1597,74962256293700566638542986),(1598,1080990364205138054),(1600,8523269561548874702986),(1601,828762947153215635),(1603,103369872903525593663594566),(1605,8560329705972183711912),(1607,127005875232903),(1608,16108011610),(1609,96768164479022),(1611,1425511),(1614,136904701657289),(1616,136902151110809),(1617,15503917271),(1618,972877035583225992),(1619,136905372664009),(1621,11806479192865622130720),(1622,11806479192865622065184),(1625,16443408573),(1629,7084346957107501006992),(1632,44131105699797613446176793),(1633,1558357077607989274),(1634,75264229494205337832972438),(1635,309514329630174497402702397472),(1636,127008022683795),(1637,616566985867709920896671506464),(1638,1679558),(1639,123155772055610),(1640,127558852821207),(1641,10671571089),(1644,972895731307503763),(1646,13490184327),(1647,11584893080700599877643),(1648,12618090910408166268950),(1649,716158662683549838),(1650,12618090910408166268998),(1651,1187979),(1652,284753715345052483775252078606),(1653,100615985438855),(1655,100615985504398),(1656,69822624248208382640726150),(1657,10671538321),(1658,16711950537),(1662,1008906379672862737),(1663,131956831944768),(1664,29319808829438023770046493),(1666,74960116147105199498666038),(1667,8892204438073652748433),(1668,14020088505352482938909),(1669,70427898814747242390536340),(1670,1080987068086222902),(1671,1433739),(1672,85770228949019),(1674,11806479223652350337056),(1676,117269494144196338226946082),(1681,11806208973589042167833),(1682,12765561280206010277919),(1683,13758750865),(1685,15436054575),(1689,27808651527885493341773846),(1691,106114214731921),(1692,106115490029721),(1693,106115020071065),(1694,15100985398),(1695,299616249518986732075724759071),(1700,990895282651816076),(1701,8892326051757407010961),(1702,8597218666330316988586),(1703,1040437628540108969),(1704,66498447057536491931697290),(1705,869296444452053046),(1707,711654512695975969),(1708,14429593735),(1709,2398346971400487747601),(1711,8264825944946160115767),(1714,1040432681274695830),(1715,7158124910807975280774),(1716,118209245339783),(1717,8523413684433464967302),(1718,1008893188151312417),(1719,1085497815009271964),(1721,127008022716563),(1722,11806208973588706598929),(1723,4543737650481146651058823999266847),(1724,118208171581587),(1726,48060409819999336426815512),(1727,127008761372838),(1728,8523413693779313803398),(1729,8486326528305781686406),(1730,111829918476942290041921591),(1732,11437499272096421175334),(1733,1008911880251195425),(1735,127558852731046),(1739,96718677547955175890878481),(1740,1008923974476701785),(1741,963870386017198219),(1742,859185701154617269142688104474),(1743,87421711728779),(1744,37783396497499936803749944),(1746,309521584070576447955929595929),(1747,15503450247),(1748,1049465171377447046),(1750,87421711663243),(1751,136905372827849),(1752,12617969311018801094687),(1754,1425521),(1756,131954280759343),(1757,26296202859679909463449614),(1762,98967590600762),(1763,96217938993287),(1765,869293696008462448),(1766,810742502202261534),(1770,37783396492986989851140125),(1771,37783396492986990186684445),(1772,36574286124867380446691360),(1773,1040432129505370247),(1774,1008893188419747873),(1775,101716571013289),(1778,10469777501),(1779,131956428898362),(1780,51133398073373),(1781,37781108803954885181751310),(1782,1116976276981891161),(1783,1008892084679827514),(1784,864778000343957537),(1785,788217356300263559),(1789,107214665932886),(1793,74961887183172657987985472),(1794,7121258451406152687760),(1795,14832705692),(1798,96768768532615),(1799,1121528813869735982),(1800,129757808771242),(1801,1121528813870096557),(1802,7969898747490334834833),(1803,1121528814205984944),(1805,13557293201),(1806,7158165463547868733606),(1807,1117024664621359272),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1812,1540340479806816278),(1813,34760011924705551143452694),(1814,309521584070549423609117614102),(1815,96768433053742),(1816,118207567044691),(1817,1121523862846480534),(1818,87421443252359),(1819,1117015863091470423),(1820,16711868617),(1821,36574286124867380379582496),(1822,1117015867252736089),(1825,12987052816778924843040),(1827,96768768655499),(1829,7121294485151041167390),(1831,8486367051903113371681),(1832,9187347845151808798750),(1833,34760233285634986286137366),(1834,1049465171376980102),(1836,458075596825053846703043764238),(1837,896308694488260742),(1838,136904701386921),(1841,1040455772025577647),(1844,128106460790951),(1845,684596627222290455),(1847,9187564032778806075537),(1848,111612242813070),(1849,5387097863744826253409),(1850,127008022642834),(1854,100615985537171),(1855,131956831666206),(1858,136905372475561),(1859,284755528844466903997535723542),(1861,100615985512601),(1864,1116998272918437945),(1867,96217938903175),(1869,106114617548942),(1872,1085466478122246234),(1873,6789108968389319221384),(1874,11585046203638290464813),(1875,1116991675178483832),(1876,9187564044322805768351),(1877,136355548954671),(1881,7195099482442398113937),(1882,6715326496793754263686),(1886,106115221528721),(1887,8265010636518528974944),(1889,74962256293718160435437736),(1891,916150588301731650907580809246),(1892,131949516464240),(1893,702611022107893777),(1895,9150404784419448447030),(1896,1085463728873529489),(1898,103367622207080622914215958),(1899,968375087236792467),(1900,1040432681274720431),(1904,132506654875817),(1905,126454441320478),(1906,136904768422068),(1908,9187577554575019221164),(1909,11437499272096421175318),(1911,7084234324780115484736),(1914,810742502202212376),(1918,1288115257482665998),(1919,75264524642109965081100456),(1921,3039519),(1923,819738701105192983),(1924,129757137707148),(1928,1008905284121591904),(1929,47153494062834282639663137),(1930,702645114417979425),(1932,864774697379110967),(1934,963857191876902935),(1935,105564861620288),(1937,113648177637742084650664052),(1939,1035926881885814886),(1941,9187564039375808602208),(1942,11437373169657520111647),(1943,16711950551),(1944,94911671369464737698267180),(1945,7932964730244871307328),(1946,26297162157915291007500302),(1947,126458870366255),(1948,8117414156034104262802),(1951,106115489980561),(1952,309519770017737215563647942678),(1953,106115489964177),(1954,10551929459065653248025),(1955,12282224775),(1957,1116976274834145337),(1958,85770296336442),(1959,9187564044322738634842),(1960,824254950418817166),(1962,1121530462130839705),(1964,123617129618052973334986786),(1966,87421711753363),(1967,15503335559),(1968,96217939001489),(1970,869293696008462383),(1972,100617126535303),(1973,87421711687819),(1974,16108011659),(1975,103915527168159),(1976,1765467133854670854),(1977,8707912668511236317354),(1978,1121530463808970936),(1980,3357703786016605945871),(1981,100059182260251),(1982,12618469225971206258775),(1983,136905372573865),(1985,16174669997),(1988,7158165463545855164550),(1990,15200680130468276559932),(1992,15100256345),(1993,557110800890329562071922311200),(1999,11584821018158558404634),(2000,37782289463144991374442527),(2001,8855148809891133005857),(2002,67706967192906584519057504),(2003,284752505349182113926925770778),(2005,1418650926796947470),(2007,12654984380961251581974),(2008,708154901664426648692720926751),(2009,27381252195),(2010,10671562887),(2011,206716307021912),(2012,6369444191570174390306302847287351),(2014,1121528813870317752),(2015,963870381855465495),(2016,15571148995),(2017,1085463728604979342),(2019,86321394704520),(2020,1400667868462891030),(2021,12765664862997775466522),(2022,10604470407),(2023,1080925489730396251),(2024,9150296712869919252510),(2025,8117490716677812420753),(2027,55009703753582342098509855),(2028,127006680727726),(2029,702640713217089569),(2030,7969961800084342595720),(2031,113643491624268673533354039),(2032,1121515068766724249),(2033,74960116241692341310070841),(2034,284752808613717738307371589654),(2036,111829881506892948957519927),(2039,126456722620463),(2040,9150593972440189042721),(2042,67706967188404633487999009),(2043,106115221545105),(2044,12618550336945597931607),(2045,15101255833),(2046,702614872076328991),(2047,10551803340134145040398),(2049,1288116363168317454),(2050,96768432914478),(2051,1080944184179867695),(2052,131956428505135),(2053,8855446047466539458593),(2057,98967590600794),(2058,711654513232846881),(2059,136347495161883),(2060,1116976276981882938),(2062,810742502202146832),(2063,9150449851754554531870),(2064,1116976278793887833),(2065,1116978477548707933),(2066,5829855727767865974814),(2067,963853891463290969),(2069,136902151053457),(2071,1035913684591624253),(2072,9150666030035837517881),(2076,96718677800160054364004384),(2079,616568194535689516738900566168),(2082,869298643206905946),(2085,1080927140004159539),(2086,309512515282083774287235506190),(2087,8321753115),(2092,1022435325195247754),(2093,15503909059),(2096,93469629595694),(2097,136905372786883),(2098,7084369463005371957271),(2099,1414190210337841178),(2100,11437499272096353927190),(2101,14497112150),(2103,27506087995559712257204238),(2105,8486511167094544711713),(2106,8855301933380122583070),(2111,123155906273310),(2112,10552249264673216790542),(2113,2535585955985303265378411156332566),(2114,136904701403248),(2118,100617059295383),(2119,7932928700348475007112),(2121,69519950035413760782483590),(2123,1020108536127636229838955094048),(2124,14429839495),(2125,67706967156870089911959585),(2127,309519770017737215010201083926),(2129,26297162157928486757777430),(2130,1085491218274820249),(2131,11584848044704661848090),(2132,64475265903537215234865257122017591328),(2136,58034306113265254154682432),(2138,916113412467674390415538610231),(2139,1589803657770450986),(2141,1085458779393343534),(2144,104576326557677776622018591),(2148,9150296712871999447073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360860 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc30a80cd0fd9 0x220c09f8e0d05fa 0x38c0618b5d03d6 0x169a071c09510c2) (w 0x35b45378d3b02e2 0x7fc41b41538afe 0x224c80e41618f8e 0x35b40ff8d3b0ed2)) (q (w 0x58430b84630afe 0x118c1d780e302a6 0x35b40a981610c2e 0x118a071c57f01c6) (w 0x1e620b0c3b90582 0x3c540b883a11872 0x26ec789416781c6 0x355c7da8ad90272))) (q (q (w 0xc0c3cc83491e2a 0x5c40b383f507e2 0x3c4a0b3c0e31e2a 0x3ed45ae89e900f2) (w 0x3c543e3861708c6 0x1e60b380e31aae 0xc4f18e9b0695 0x185c23180c313d2)) (q (w 0x59c03c820b1026 0x1740718d571e2a 0x38e78f846280f3 0x220a0b3c8db0c2e) (w 0x5ae4308fb516ba 0x4e432841c988c6 0x270c4308fb50032 0x1e404a85410b62)))) (q (q (q (w 0x194442641fb8afe 0x8766e390b08423 0x270c2bd8da70421 0x23640b58c968423) (w 0x4e44dd884c850b 0x8541428211027e 0x15044e185b103f6 0x4fe04a857f00f2)) (q (w 0x3d46738f5f0ee1 0x5ae0b584630c2e 0x24f41178c1715e1 0x2d7439282f71b8e) (w 0x5ac805861708c6 0x15fc04a854102ce 0x5ae09f80b3162a 0x339c420813903d5))) (q (q (w 0x369c2bf80950a82 0xa0fdc13f0166 0x10247f18a0b1342 0x216c116832f1d4e) (w 0x2b34671884d045e 0x1084219808103f6 0x5ac6738da7136e 0x4fc0598b1519de)) (q (w 0x5ae2bf80950a82 0x208a0fdc73b106d 0x2382108c8b10402 0x1522142c83d0402) (w 0x3eac1df42bf96ba 0xef45018a6485ef 0x88e55c82228637 0x22a2190c11906b5))))) (q (q (q (q (w 0x5c1114325a096 0xd2e6b284628663 0x18fa1accf8308c5 0x4845d144098b5e) (w 0x3592223c37d0817 0x2be41df44498ec2 0xc64223444d9396 0x2c4c4e983b68993)) (q (w 0xdb411f83548a83 0xf0414083ef059e 0x1bb437d8b13077e 0x25ec3ed42cf8632) (w 0xa621aac8c72032 0xe7480942998d6e 0x68445843ef8726 0x1a1409b454991a2))) (q (q (w 0xbc417789c2826f 0xcd609e83348ac3 0x15ee0a3804b1949 0x208a2d3c31915e5) (w 0x3fdc23145af9ffa 0x7ac6d6832a8c6f 0xc2c16390148657 0x27342bf80951ada)) (q (w 0xb1e80a857f1ada 0xc2e02e8aa116c1 0x68418c855f15e5 0x1a861e087db0fea) (w 0x1f443f9800307e6 0xc1c02e80730fca 0x254163830b1dea 0x412185c57f1ada)))) (q (q (q (w 0x35b430b846305f6 0x41604a857f0616 0x35b40828c690fdd 0x17403987d10d42) (w 0x1f9416387f30006 0x3c52082c0950afe 0x272163c57f061e 0xb241958861017e)) (q (w 0x25408282c71af2 0x41607f87e6813b 0x217a163cd790e39 0x35e4430876f15ea) (w 0xbec61742c9813a 0x35c18690088617 0x7a4036830b08c6 0x203410187c1014a))) (q (q (w 0x1e5c04e81050592 0xb2440682030f82 0x10ba052c09d020a 0x1dcc0af41e98166) (w 0x2d5a0f4c0a503d2 0x7a605281e91ed6 0x45629089230229 0x10cc164cccd1255)) (q (w 0xc3e40388110617 0xb22195cab902bd 0xcac1878203138a 0xb2626f86191572) (w 0x20cc184899908a9 0x2d6c293852909a6 0x412187c58f0b1a 0x7a4052809d0592)))))) (q (q (q (q (q (w 0x137c539906a83d3 0x2d4423142c9881e 0x292217c1e9081f 0x1d5401544558b1e) (w 0x115453684f08a43 0x2940f48463085e 0x20ac118833e814b 0x3cfc1a182fb07ba)) (q (w 0xec20f4c15f1fee 0xb24111865f1bbe 0x7a40068013002e 0x1747fb8f3f0686) (w 0x20a40fb87ba83d3 0x274082815f0447 0x7a605281e90596 0x185449680b51219))) (q (q (w 0x112c3b185d88593 0x199c16485ab0b2a 0x1df43c5863f0cca 0xc6477586e9035e) (w 0xdf449a80030c8e 0x41412f902b1266 0x31da164c2fb1176 0xcfe02e8f2b18ba)) (q (w 0x2cc414585fd05a1 0x24b405a82dd1346 0xcfc49788ed0c2a 0x20bc17d81210592) (w 0x1cc0f48d6d0f1e 0x29404e810500ba 0x2744e68ebe83d3 0xfb45b08fa48593)))) (q (q (q (w 0x18646c7892c85bb 0xfd413d826d067f 0x7a4231809d0592 0x185c47c427b8656) (w 0xc34804815f0593 0x7a4231809d04f6 0x7a60f48db484f7 0xcae2c78527098d)) (q (w 0x22dc1868d4b1255 0x7bc403858d03d2 0x41413d878f0656 0x24aa0f4c0a5013a) (w 0x41411181ef8aea 0x7a46b682cb013a 0x7a46b6858d014a 0xac409409d814a))) (q (q (w 0x3fec04e402b9032 0x34ec4e68eb2814b 0x51c07c822c83d3 0x29ac0e2817e8447) (w 0x88c0c081c10312 0x17a402883a7211e 0x14604e81e9060e 0x5fe45c855f1191)) (q (w 0xfb479c817901b1 0xf5c1ec887482f3 0x35240388178838b 0x5e604581d30db2) (w 0x41141f683a12026 0x3c441ec817883a7 0x74c2af82dd0742 0x14404e80a509a2))))) (q (q (q (q (w 0x169c00141798ab2 0x6841fa83ab1d4e 0x392c82281c51b8a 0xfcc1e083d707b2) (w 0x27402e807302f2 0x51c5a2405180a2 0x3444a08d4882f3 0x4f48478185019e)) (q (w 0x2e5c0e640cf821e 0x5e4067822f0106 0x7a47b283a1021e 0x14417d8463013a) (w 0x14417d84631426 0x37340fa8f1080a3 0x2d439240838226 0x34630b80cf88c6))) (q (q (w 0x2742f48f430105 0x582087c051014a 0x1bbc34c8d891f72 0xc18c8aef0f4a) (w 0x20ec34f85af0ada 0x1cc1b683ab07d6 0x43c1e0809d00ba 0x1443fb80a5105e)) (q (w 0x2bbc3bd863e8227 0x3af20b0c83b15a6 0x2eac6e641798226 0x272089c11302f2) (w 0x29402880831a6e 0xabc18086328107 0xaa087c10f0106 0x14404e81f51942)))) (q (q (q (w 0x43c04183010226 0x44c068892e8227 0xc0528083021e 0x20c1d08c768107) (w 0x7d440940d1813a 0x2d54041410f906e 0x43e087892e8107 0x29402880d10c2e)) (q (w 0x14604182fb08c6 0x20e050898b0c7d 0x27405280512135 0x2534026800a8143) (w 0x3e4193404d828e 0x1446ee809d027a 0x35dc72540d1814a 0x44e6ee83d9074e))) (q (q (w 0xe9c0c0827507d9 0x91c72d84ec82f3 0x3f40bc80150122 0x1b47e680d1064e) (w 0x377404e81d103ae 0x1b605080a500a2 0x17b2048c13f067d 0x1b425781c5874e)) (q (w 0x27405280511bba 0x57415185ec83a3 0xf6402681d1064e 0x2940288ddd00da) (w 0x6020aec09d0142 0x134068815d0226 0x377404e806d07b2 0x1b605080a500a2))))))) (q (q (q (q (q (q (w 0x13e2978147009d 0x2742bb81c500a9 0x15603680a500a2 0x1540c0811307e5) (w 0x29402880a101a2 0x54c788406d813a 0x36d2089cddd0606 0x44c788892f0ac2)) (q (w 0x1540c083a700da 0x144050809d01a2 0x1560288079014a 0xf641548fcd0399) (w 0x1446ee80a1009a 0xfcc04e8055014a 0x28402a804d07b2 0x294028809d1bba))) (q (q (w 0x1561848112809b 0x460058011064d 0x1b604e814701a1 0x1340838b610021) (w 0x2940288ddd0142 0x9ac04840d1813a 0x29402883f504ee 0x274068889308c6)) (q (w 0xb4c01d83268123 0x14403c40d19c8e 0x118c2b080d08227 0x10d4496825d0c32) (w 0x44c27c805d1946 0x28408383a70022 0x5f405280511bba 0x1b404e804d0122)))) (q (q (q (w 0x1460a18af4809b 0x1b61f881c115b1 0x604297802f1371 0x2d541f88349030a) (w 0x8cc026814313c6 0x5e2017c09d0742 0x8b47ae80f107ba 0x278c03881430462)) (q (w 0x70456b409193ca 0x293c04883dd00da 0xfc41fa82a713c6 0x120a036c9e50286) (w 0xabc1568091890a 0x1b41d3801513c6 0x2a3c1a284fb005e 0x15e40a18b69149e))) (q (q (w 0x3d744f280fd1226 0x242050c04d013a 0x2841f982ab0552 0x2da427d83450af2) (w 0x5407e8a8f1226 0xe9c4f289e31eba 0x50c527802f00da 0x244a048c09d009a)) (q (w 0x314c56f40a18caa 0x372c03c40a58aa6 0x127c27b84fd13ce 0x28442f855f014a) (w 0xfcc42d88490632 0xeac3ba8a0b031a 0x1cc001802f00da 0x278c038809100ba))))) (q (q (q (q (w 0x274026814313ca 0xdc456286668143 0x244c27b885f09fa 0x2cc12640d18286) (w 0x216c06884b3082a 0xf0432380710286 0x24450587750142 0x1c4036836d0756)) (q (w 0x27402689e513c6 0x2512017c02f0006 0x144017406d9ede 0x200a017c09d009a) (w 0x1365a587b70406 0xd14005843108b5 0x2e006808d0116 0x1684025803b01a9))) (q (q (w 0xbc2d1807f005e 0xbc2d1403b80fe 0x71c027405180fe 0x13e00685911262) (w 0x6240c181110015 0x13c4e1804b0af6 0xbc01d8051028e 0x1fc017842d00fe)) (q (w 0xee727892c8017 0x352027c2111175 0x1064046804b015e 0xbc4e18c05001a) (w 0x2e03f800b0a56 0x37c2028c6190075 0x2c627807182be 0x2e03f800d005e)))) (q (q (q (w 0xb4c16a82730541 0x2463c586628117 0x16c204ec2851269 0x50c0f5802f0166) (w 0x328a050c02f097e 0xb1c05040d189fa 0x50c38c8f3281e3 0x3c40508f6b005e)) (q (w 0x15a078c0b303d6 0x15e06a80d704ea 0xbc0058d791089 0xbc63381431b3e) (w 0x35f2050c0a101e2 0x1eec5278913041e 0x137c2028013119a 0x45206ac00b005e))) (q (q (w 0x22629581ab0112 0x29c0448cc11099 0x15d46bc85910a56 0x29a044c00b005e) (w 0x163c017852b009a 0x134044892a809b 0x118a026c0a101aa 0x11f402b40899da2)) (q (w 0x100c005852709e2 0x3fec0598e1b0b1e 0x208a026c04d0142 0x1dc202bc80103e6) (w 0x7f442640a186a2 0x24ba00cc7450032 0xb3423140a783f6 0x10a401b84f281ab)))))) (q (q (q (q (q (w 0x3fec4e140379656 0x118a078c02f0a86 0x9c42f54113816a 0x118c17f80b50c6a) (w 0x3c430a8619023a 0xbc026858f0076 0x3f1c1238238822b 0x301408a841300a6)) (q (w 0x3c4005802f0b1e 0x325c01d4115809a 0x13408a852b005e 0x14bc29283451a4e) (w 0x45429580f1040e 0x1c2078c04d005e 0x3c4038cc4f0bc6 0x237a078c04d005e))) (q (q (w 0xe9400a4115a192 0x41c54781851cde 0x8e20a1c531027a 0x2b6c0a1815399ce) (w 0x30140058e3909b2 0x313c29882071386 0x3f4a0a1c02f1e5e 0x2a3c27b834501fa)) (q (w 0x38e40a9813d020e 0x81c4e18c050016 0x3cbc0a18c4f0a62 0x3c602680f1005e) (w 0x5c1a284791331 0x385207ec0f1151e 0x33240e741438a5e 0x50c1a280fd011a)))) (q (q (q (w 0x3c4547813d002e 0x396c7ee40fd820e 0x270c2958279098a 0x134005802f01fa) (w 0x1340178341027a 0x50e65180f081fb 0x8ea0a9c2ff08c5 0x50c295800b01fa)) (q (w 0x3c4531802f009a 0x2e017804d00e2 0xbe30481fd203d 0x89c4418d810ed9) (w 0xfec6bc8f6b187a 0x1c61d58fbc809b 0x3f92078cb5d08c5 0x3f62c0848f0842))) (q (q (w 0x36c421f802701d5 0x36ec02f81331fca 0x25b43768733144e 0x10fc27440eb8632) (w 0x50e2b585690e4e 0x6bc54c802506b5 0xd5a0aec13312c6 0xbcc23141798dde)) (q (w 0x32ac102857082fb 0x348c34787430706 0x11ac38085df09ce 0x16944b88d3312c6) (w 0x183c37a41838246 0x60c4b183c50e02 0x21744698c4f12e2 0x60e41781231252))))) (q (q (q (q (w 0x6264d88f032169 0x117a0e0c5cd08c5 0x1d6a0e2c8e30b6e 0xf2444641c78b76) (w 0xb6c423801c83a3 0x130c2a781a10b36 0x12943988e870e72 0xce423780ea83a7)) (q (w 0x227c45c8eeb0dda 0x3ae0e988591236 0x249a0d3c1a70711 0x1cd43ca8ce11692) (w 0x2bdc71688b883a7 0x1a2c61b8ce483d3 0x288c2af84a50c8e 0x7d61c487470f4e))) (q (q (w 0x7ee45c8f411191 0x80e7ba903f1f79 0x22ea102c2f30e91 0xbbc3a4421183f6) (w 0x25fc48c422380ba 0x8c61f085f6845b 0x57434a42339dd6 0xb94656862b0e02)) (q (w 0x3b0a11dc3c90632 0xacc61042478c5e 0x4cc25281a11286 0x28cc36b85070a0a) (w 0x23c4490424d83c6 0x1a641198cac84d7 0x41a2119c7090dde 0xf2442542718266)))) (q (q (q (w 0x141c32381f517ba 0x20ec099908284e7 0x9d651985070622 0x20ec80f8625106d) (w 0x126c0514277904a 0x9e609988848147 0x34f213dc6851ee1 0x2a92142c3c90a82)) (q (w 0x37bc61042a38c8e 0xab62e18d0c854f 0x42153c81d054d 0x141c0fa4011802a) (w 0x8161028be8858f 0x1822165c08b1ac9 0x3edc4a142cd8936 0x94c22482ca85ab))) (q (q (w 0xb6e1e385408597 0x22b44ae83c91625 0x241445f42dd91be 0xbce08c836a85cb) (w 0x7e4180c8bf0fc9 0x234447481d912ce 0x20741798084860f 0x17d41b6811a864f)) (q (w 0x25c435e8a05086e 0xcae1e485408237 0x6841e482f30235 0xbce7a6866a8237) (w 0x223219cc8bf1005 0x24943f28ded070e 0x7641838d8a867f 0x34606881e2860f)))))))) (q (q (q (q (q (q (q (w 0x28741a0cf7d090d 0x26fc83786bf08ba 0xddc3554351894a 0xd5e51985070632) (w 0xd5c1b5cf7906a1 0xe0e25281a103b2 0x31921d0c50704f1 0x3d2c1c2841908ce)) (q (w 0x2f7414e8dd907a2 0x13f445d86ff0abe 0x22d430e8ca30616 0x1a2a14ec8c7108e) (w 0x22ec42a83a78abe 0x38b21d8c1e3108e 0x22fc3ed8f4b1e3a 0x129450488010762))) (q (q (w 0x16a40ec829d03c6 0x23244638647116a 0x46c231429d9162 0x237c4ae83e19f42) (w 0x4164224887487f7 0x29a4606811b054a 0x46e21982531cc6 0x41bc505849f107d)) (q (w 0xe3c22e80970eee 0x118c7d08999091e 0x46e21981d90236 0x127c67380211721) (w 0x23841b187e10f6e 0x68408d800111a6 0x864758ca309fa 0x12940d0850706d5)))) (q (q (q (w 0xc9c4b28b888237 0x1a4c46584630c36 0x1fd406f88bf0f9a 0x24d44398947120a) (w 0x18742d481d907c2 0x375419c42a58342 0x233446988e10fba 0x129439c811b054a)) (q (w 0xfec0d0802103c6 0x25c4734021853a 0x1a5c4df89b10237 0x68445682dd0df6) (w 0x241441387f4854b 0x233441387dc864f 0x12426483270656 0x289a19ccca30866))) (q (q (w 0xa14457831906ee 0x2382142c1a10706 0x78c14288970312 0x68415283390313) (w 0x35fa010c021053a 0x48c3ee42858442 0x2074349871a853b 0x8601080028673)) (q (w 0xc2c48c8827067d 0xd8e4748ca30866 0x174465689790cc5 0x191c319862d05ae) (w 0x17444bb86628707 0x17c433d85c70f42 0x198a1c7c6470c06 0x1c244bb8cad170e))))) (q (q (q (q (w 0x180c33d87a50f42 0xe0e32383c90706 0x24941b181e30dae 0xe0a1b1c8b90792) (w 0x24941b1840597e6 0x234400189271172 0x13f457140218042 0xd8e6518d7f19a2)) (q (w 0x13c209c8bf0fb5 0x27fc2b28a64882b 0x12d46d0878b0e22 0x183418286310ba2) (w 0xdb41c880150522 0x13f42858501030a 0xa4609d86470c3a 0x305422b8c83039d))) (q (q (w 0x2ae40c081850196 0x330a065c1070276 0x10843c5848713fe 0x32c1b689a10cce) (w 0x8e40838291136a 0x2042528f5f19ce 0x191c627827f0016 0x2741e48ff1013a)) (q (w 0x2c5c1c784868197 0x151c27e83c90856 0x22fc2c781150fea 0x7e420a81a10196) (w 0x1f0c55c83070016 0x32e010808703b2 0x199c331812904d1 0x1e2c3cd83170d32)))) (q (q (q (w 0x299458d80a50e82 0x2d9c469855f0a0e 0x212c0058081094a 0x306a0c0c64711aa) (w 0x22fc2c687dd0ab2 0x22c446f88e10302 0x2c04080cb0a92 0x21c1a78ab9060e)) (q (w 0xa8a065c0030042 0x3fc404e822d0792 0x2c04081d9009e 0x156469f409d8402) (w 0x163408a87db0303 0x2040fc809d01be 0x1f0c55c83070016 0x84065807303b2))) (q (q (w 0x25c2108f34813b 0x3f2c22e848d090e 0x152445888df13d6 0x4cc18384a5013a) (w 0x2c04080cb00e6 0x2152010c0030042 0x29e204ec4fd1946 0x25cc12380b50bfa)) (q (w 0xdb46788f4a8197 0x12940f14115916a 0x1e9c4bb863d0dd6 0x4541f487010e0a) (w 0x1ed446482eb0c8e 0x94412380cb0b26 0x231c461861708c6 0xb2a08ac0211172)))))) (q (q (q (q (q (w 0x1c0404b89631596 0x6160d083e9072e 0x78a0e7c3e112ad 0x9a627e85071946) (w 0x12dc05b427f8c4a 0xe1c67887f4816f 0x1f34175818506da 0x32c542825107f6)) (q (w 0xf8430b846304a6 0x73e0108115039e 0x187c76c836d0cc9 0x25dc31f867b062a) (w 0x1c0c38287a7146e 0xf243238cad0e02 0x164c3df892705d6 0x185c23182470196))) (q (q (w 0x4540e789251242 0xb9c36341158042 0x25c3e383970d9a 0x23cc1e283c3016a) (w 0x2554818854108c6 0x219c49d8ba5100a 0x842d488a91186 0x3a4431241cf822a)) (q (w 0x25c2148c09d118e 0x1e0c36189bf018e 0x31e18c8689076a 0xdcc513811b072d) (w 0x18ac1e283c3018e 0xc640d085a905d6 0x117c391824c818f 0x24cc0f184a504f2)))) (q (q (q (w 0xa4208dc8ad0632 0x93608a81cf054a 0x1892151c2cd0e59 0x1f0447880d181a2) (w 0x4cc67e42cd8f66 0x258c4b88a6303c6 0xfa41cb8701012e 0x68415182cd05d6)) (q (w 0x12944da42a38522 0x298c0f18a33059b 0x1892182c1a106ee 0xc1453181e306ae) (w 0x68412682a3016a 0x73c30b84630522 0x342126c11503b2 0x246444f88f106ee))) (q (q (w 0x8412689251242 0xcec5d140d1822a 0xa8e15288c6849b 0x13ac016850b04f5) (w 0x3cb46d8819f0336 0x78c2528bcd0266 0x258c0d78a230616 0x16a417583e90e02)) (q (w 0x1ec213dc847116a 0x78c25281330f3e 0x123c531845d0842 0x9ec3da80b512e6) (w 0x2254748861708c6 0x45406881cf0546 0xa8c1bb8d3c839f 0x14ac18c824c84f7))))) (q (q (q (q (w 0x34f2126cca30092 0x9ec12681e31f4e 0x34408a81cf0342 0x6bc7df8eea839f) (w 0xbac1f487010616 0x93644f892111d2 0x298c7df8a19124d 0x118c12687bf016a)) (q (w 0x248444f83770c2e 0x3440e788b9124a 0x259a068c021022a 0x22a08ac8e90602) (w 0x94c05a8cf10722 0x376c30b808b88c6 0x7644e18207189e 0x12420e7c201125e))) (q (q (w 0x117439980b51c52 0x185c2ab86ed08c6 0x1cb409989eb1dd6 0x24bc25281cf00e6) (w 0x3fc46c589c3045a 0x20401081d9009e 0x73e068800b0402 0x36c6ed80a90ee1)) (q (w 0x23e422c829b0fde 0x2a1445f8542849b 0x185c23182530196 0x840ec8087049a) (w 0x21e06881cf03f2 0x36c0d680a90141 0x23e422c8fa30fde 0x2a645a84128143)))) (q (q (q (w 0xbc7758ac10df1 0x1cc18c800b0102 0x13f4215815a805f 0x2d455c89b5091e) (w 0x68430b8463005e 0x4cc05081010152 0x764252808700e6 0x7cc0fe80810042)) (q (w 0x73c068800b03f2 0x3440fc81cf022a 0x222c0f1402f83b2 0x225c26487dd0742) (w 0x234446688d30072 0xf6a043c8b10a92 0x26c451386bd0cc2 0xc6418581e304f2))) (q (q (w 0x23340438039112e 0xe6458854911a2 0x21e01780211121 0x16544b68f590eb9) (w 0x1e0c1e6845f0dde 0x238432390b5154a 0x21c03983190c2e 0xe40058081094a)) (q (w 0x152445888df11b6 0xbc42588d511a2 0x8600180210b52 0x110a017c2911185) (w 0x91c23140398182 0x1241bb8362810f 0x22647c440a19946 0x1cac13840a984a6))))))) (q (q (q (q (q (q (w 0x6740d7815d08fe 0xc641f3862b0e02 0x2074667855481a3 0x90c47b41019172) (w 0x6bc37989cb077e 0x57647d8248822b 0x6841bc891b0d11 0x6bc379844c833b)) (q (w 0xc6c76b81e2839f 0xa0403b81b301f6 0xb5c7b482d1071a 0xf246558cad06da) (w 0x28dc12d85f480ef 0x1c0438186f313fe 0x11a425e41b38792 0xe241b88063088a))) (q (q (w 0x1cfc3a6879b17ce 0x1dc16e86fb0de6 0x6841b080970366 0x840ec89251102) (w 0x118c463895d0792 0x1de010894f0c32 0x211c0f1885503e9 0x144430e871683fb)) (q (w 0x91e2af8dd90a2e 0x175c365849505d9 0x91c3d089770cca 0x376428886190c3a) (w 0x28dc38b42478abe 0x145c12383e90e06 0x37641e883d30a22 0x7f40ae8e91157a)))) (q (q (q (w 0x211c45e861d0abe 0x230430c84630c8e 0x8446482479172 0xc44166424d80ee) (w 0x9240ae80c103c6 0x23da060d04f124e 0x26fc4e590a704c2 0xc6436186ef0d32)) (q (w 0x96e2a083c50786 0x96c3a0875110ed 0xfa408a870084c3 0x424a08ac377072e) (w 0xb9c3e680b51ab2 0x145c2dd822b04be 0x15742ad86cb0cd2 0xb5c12d82610f2a))) (q (q (w 0xf0c1e28119022a 0xc641bb85411746 0x118c0608189115e 0x413c4a388730c32) (w 0x1dc010892712a2 0x14e423140c1849a 0x247c19f8619028a 0x9240ab81e304e6)) (q (w 0xe1410d41158792 0x228c03082931a2a 0xcac5fe81b3157a 0x6842af836113f6) (w 0x23720c4c3c90c8e 0x40e40b987010b66 0x191c48f889f06ee 0x3e840c441738792))))) (q (q (q (q (w 0x30408a81730313 0x1de12680770042 0x5d436182d71f61 0x2bbc5fe87a50502) (w 0x30623183c90c8e 0x252208ac3c91139 0x38747c1835f0716 0x45416b8f6910be)) (q (w 0xdb41c387e71a1e 0x118c19588a111da 0x24b430c8919045a 0x22ec49989350042) (w 0x1754388417380ee 0x25dc33d866520ce 0x1c0c38286f3146e 0x158c0b98cab0e02))) (q (q (w 0x246411680c10aca 0xf2449986470c3a 0x24b430c88bb126a 0x324203bc02100ee) (w 0x55c124417397ba 0x62464841578042 0x5cc28381e302ae 0x843ce86470792)) (q (w 0x1dc0108be917d6 0x1de0108077110e 0x55e40888bf0fd9 0x13920b9c33b1dd5) (w 0x78c08c848d08c2 0x2bdc4b88175812e 0x7644b189272006 0x62648288bf1192)))) (q (q (q (w 0x78c27e803702b5 0x1fd40c48a2b212e 0xde482861d117e 0x8bc084868d030d) (w 0x11842328e5b0232 0x12342478b8b10ea 0xa0404b89630ea6 0xf9c5748c450e02)) (q (w 0x37c3e68251031e 0x46420b4109920a 0x40c03e81870436 0x1f60c781bb037a) (w 0x42041de80990435 0x1f435989630de6 0x182c34685890ab2 0xb8c31a863304fa))) (q (q (w 0x37c3e6810905ae 0xe041c383850fea 0x24144a381d906da 0x9444648819031e) (w 0x25c0a6407d88c6 0x1c044b190810207 0x1504457807d07ca 0xdc3498819031e)) (q (w 0x254430c84631f06 0x257401081d91192 0x23d40ab403780ee 0x8401b8bea80fb) (w 0x45416b8b5a806f 0x22b4480836d124a 0x2f8a084c7f30d76 0x28dc38089ff0de6)))))) (q (q (q (q (q (w 0x3d140ba41898e06 0x24940d0904d086e 0x424655870112c6 0x1dc46380370fe6) (w 0x1ae40648ffe8213 0x156433f87a50d86 0x180c305868d0b12 0x6246ba82d70c66)) (q (w 0x37c40b87cb031e 0x231c1e48109117e 0x32603b80371202 0x2d1c2ac890903c5) (w 0x1c1451b89770cf2 0x3c740f441098e06 0x19e42ac890903c6 0x1e543c686c3146e))) (q (q (w 0xb5c31a85d10cca 0x25d4301810907d2 0x4263238f4b0fb6 0x78c30581490901) (w 0xb5c24f84a50c66 0x3a4445c8c291412 0x1ed445f88010c8e 0x292a0a4c8b501be)) (q (w 0x5244ba81758c06 0x22d408488bf0d26 0x324323807703b2 0x15640604109806e) (w 0x13f43f285890342 0xe1c3f686190706 0x3e4c0e840c18c3a 0x3061e486470182)))) (q (q (q (w 0x15640a4cbc10705 0x1c0c51b867d0313 0x6ee1e48647195a 0x46426d8d0b0bd5) (w 0x1b0c042857d1c0e 0x180c305867b0f4a 0x18cc0a4863509fa 0xdb41e486470706)) (q (w 0x42406081bb05ae 0x3240108077006e 0x7a655c88be8377 0x6ec0c4c1891579) (w 0x4241e480c103d2 0x1dc01080c90c8e 0x21c401540c1806e 0x25cc05a845d01b6))) (q (q (w 0x1fb408a86230ff6 0x31f40bb86151922 0xe1c04782511a1e 0x25843ce836d06ee) (w 0x63c2b740c994f6 0x139c83387430342 0x199430f844b0e22 0x167423a86f312ee)) (q (w 0x292c26087010e0a 0x3240e88cab157a 0x1e743238be90792 0x1dc2bf80370182) (w 0x1de47080378042 0x310a060c0370a91 0x2e4c33c812f00c2 0x1e6c0ed81dd077e))))) (q (q (q (q (w 0x1e9c36186990e7e 0x1862af87830f02 0x326034837b0435 0x25dc1df8b930cca) (w 0x1af435f8a0514b6 0xefc1408c6c81b7 0x1e9427a8699086a 0x157c37f867909fa)) (q (w 0x161c22287168213 0xefc0648b92825f 0x1bbc34c89ff1b12 0xf341e587510e8e) (w 0x3262af831915e6 0x11c40ddc4450e21 0x25c08480c90b0e 0x36c0ed81dd0232))) (q (q (w 0x18431f85b90b56 0xf3424f84a90946 0xc6457980a50796 0x9cc0f1815d112e) (w 0x22c446a884b0abe 0x186423186150c8e 0x1dc06088d111b2 0x186010803711be)) (q (w 0x12940f181ef1211 0x28dc611863d1006 0x23345028a5b0efa 0x30646f86471162) (w 0x12940f188a51211 0x2e6c2ab40c9893e 0x123422e84610192 0x76c0ee8119012e)))) (q (q (q (w 0x1dc32380c10d7a 0x184469854911be 0x30601b802119fe 0x2f9c094846d0e21) (w 0x156421e85150cf2 0x22fc2c4815b0fba 0x308c331880309fa 0x281452d8a3712ee)) (q (w 0x191c46686bd0d7e 0x25dc62887dc81b7 0x155c401873d117e 0x117423080c91baa) (w 0x77408c8097091a 0x3042d580db03b6 0x1dc32388b1119a 0x152446c861511be))) (q (q (w 0x8467f806111a6 0xa045fe4061806e 0xdc03088d080ef 0x1860ab892c806f) (w 0x118a060d09908c5 0x22fc40040c98e1a 0x167c2ce867a81b7 0x154c71883888213)) (q (w 0x1af44b18a5b0e8e 0xdc00141578abe 0x50e3478142806f 0x16f20f4c55f0c75) (w 0x2d406c80ad122e 0x1864443846305fe 0x76401d8c4f1386 0xdc100800b0042))))))))) (q (q (q (q (q (q (q (q (w 0x7e40f9807c815b 0x150c4d387ee80fb 0x37c3e141ef9572 0x6b43b841f383b2) (w 0x7cc7b6817708b2 0x186455c846303de 0x764056807d0c2a 0x1f601b81f90042)) (q (w 0xa056c2e50fe9 0x16f4231407d80fa 0x36413788d2835b 0x2d417f8fc316b6) (w 0x33fc30c87c308c6 0x1f446688df11b2 0xde0ec8021006e 0x1f61b982e907d1))) (q (q (w 0x24f20f7c6950bbd 0xd120f9c7251ea2 0x14b465341f9994e 0x8be1ce835e8403) (w 0xdb432281751c2d 0x3ef45ed82350792 0x5620bac049115e 0x5c52789150a62)) (q (w 0x6640514159801a 0xf340ce405f80be 0x66611382848147 0xb423785bb0e55) (w 0x13a42c384a1087e 0xefa016c98305aa 0x91421f846f03de 0x9c42748e430582)))) (q (q (q (w 0x28144fb8a1d0e8e 0x1af435f89630942 0xc640998a991306 0x98c016419d8a0e) (w 0x27dc50e874704e2 0x275435f896312ee 0xb618c81331532 0x940138fc906b5)) (q (w 0xf34752867a804b 0x1af47ac8a05146e 0x31aa013c1df13aa 0x9c35e875d0efa) (w 0x22ba013c31903be 0x28cc0f7c89f03ea 0x15fc02e8843115a 0x24841d08954844f))) (q (q (w 0x1402f8bcc846b 0x9e404b802510b2 0x1618c8133005a 0x1436b85070235) (w 0x78c11382350c2e 0x1fba002c57f00ba 0x2e944aa84c9104e 0xa2c20384331946)) (q (w 0x127c22f8ab4804b 0x118c5318b91016a 0x51c0cc402d8c2e 0x191c492405f827a) (w 0x25c408dc63f124e 0x1bb437486970efa 0x387c6c7823f06b6 0x4644cc85fd1a9e))))) (q (q (q (q (w 0x9430b8463005a 0xa2c02485930632 0x16a402e80051946 0x960fe88c8800b) (w 0x230c016c4ab1191 0x1446388b9013a 0x2a6c5b640058afe 0xa0a3c57f010a)) (q (w 0x12941b54005800a 0x2254519889f1ef6 0x7f60f1857f00ba 0x12c43f2837d01d5) (w 0x405c40e81a10a0e 0x15fc02e82fd0766 0x108464340eb8266 0xd6c3768733091e))) (q (q (w 0x24940ce8097058a 0x76413c88591236 0x1b5a0cec3190266 0x3ac231819d04ea) (w 0x7f42bf81d900ba 0x7ea075c1e3000a 0x7f409980eb013a 0x113a075c57f03c6)) (q (w 0x360406284870be2 0x298c73a8653001e 0x87a007c43300ba 0x1f9449380c58c8e) (w 0xdf4193419d924a 0x2dd45d188810abe 0x17c22e819d0342 0x4640a380f91332)))) (q (q (q (w 0x10cc0ec8ab9001e 0x328c024831909fa 0x7f6075800500ba 0x293c265847b0a95) (w 0x87e6518a971722 0xecc25881a10339 0xbf410f8119028e 0x13f4002857f03fa)) (q (w 0x1740758ca30092 0xd5407c805e83fb 0x464323855f028e 0x140ec800f1192) (w 0x3ac651804909fa 0x22e446388b500ba 0xdf400e414783fa 0x2dbc40084b10fb6))) (q (q (w 0x51c17e821f0232 0x22f442388c71172 0x328c27e804903fa 0x142bf805d01d6) (w 0xb0c1df40058006 0x3ae258881c803b 0xc2c0f181810b19 0x2484461895511f2)) (q (w 0x1402e892f1152 0x19d20a3c4630c2e 0x40c013418180ba 0x249449389190c8e) (w 0x24d2013c8591236 0x16245898d850cee 0x1af42ac8a050efa 0x9e44d88d3309fa)))))) (q (q (q (q (q (w 0x4cc01381a1094a 0x9e00281810b52 0x1f9c40680f90669 0x24cc49a84c90eaa) (w 0x3c1858919045a 0x76455c802703c6 0x9e00281470302 0x1f6c45f80df0561)) (q (w 0x22e425288c90ffa 0x231c45d830b03c6 0x51c55c8181004e 0xc231800503b2) (w 0x3bac37781d2804f 0x22fc3f2850f06fa 0xc644938c031016 0x246406fc8e90266))) (q (q (w 0x13040e34103924a 0x11042cc859508d6 0x238c22f85a51a66 0x51e0d084a504f2) (w 0x74e18c81330206 0x127c3f383351721 0x8b4499845f0992 0x101c2c9830b1232)) (q (w 0x78c219828b181a 0xad42d4831903a6 0x7f60028181004e 0x22fc2ac881d1841) (w 0x1ff446442278b1a 0x4cc25282270fb6 0x22e445d830b03c6 0x6040fe88b5118e)))) (q (q (q (w 0x68406f41fd800a 0x4cc1d99017045a 0x23a41858918844f 0x87c2628104846b) (w 0x6841d981190242 0x89c0f18433046a 0x7f417e80050302 0x2d6c45d4105804e)) (q (w 0x7f417e8105116a 0x160018027000a 0x101c20684010b7d 0x24d43aa880c804f) (w 0x4cc8418956820b 0x7f666689a28303 0x230c0c081e30866 0x421449788a91242))) (q (q (w 0x195a0c0c4630c2e 0x328c0f19083055a 0x124450889f115e 0x174002818103b2) (w 0x21d469d8190843f 0x2adc13c9083204e 0x71c2ca41918266 0x11ac26081c78882)) (q (w 0x1d469988e308be 0x8b449484a504f2 0xbec17781911232 0x7640f1813307fe) (w 0x7f203ac319056a 0x87c03a843302b2 0x60472e85a903b2 0x371203ac00500ba))))) (q (q (q (q (w 0x23bc15387691a76 0x78c0998211094a 0x22ec02e88951172 0xe244c487da8323) (w 0x298c27e8531012e 0x22ec46481911946 0x397403a88b9112a 0x1d6002805d0302)) (q (w 0x129413c8f911a65 0x230c18581e30266 0x185c84288a91242 0x1d4002805d08c6) (w 0x64602e8d3c8303 0x249c37b8c031015 0xc64099814711d2 0x60415a85a90322))) (q (q (w 0x1403a89dd03c6 0x20046f48c20828f 0x1bdc2528133103a 0x51c45a88b9112a) (w 0x17403a89dd03c6 0x420c4574075800a 0xee20a3c8a1113e 0x249c32783bf0146)) (q (w 0x86416082450482 0xc641388fe90c7e 0x28143be89f7028e 0x195c5c086bd0d7e) (w 0x1740f186a312a6 0x1e12051cc7103b2 0x195c0fd4181a0c6 0x28c4a988bb11de)))) (q (q (q (w 0x164c0c081e30d46 0x1b9c4ac84631916 0x418c2ed81d900ba 0xc00280751d0a) (w 0x1d67e7892e800b 0x28e2e789ab1ad5 0x4cc79a82c52145 0x7f637782708323)) (q (w 0x3fa421c8783058a 0x64421080a30b26 0xc945d28921094a 0x2c04086171186) (w 0x118c02e800500e6 0x6462b386868147 0x204c4ab821f894a 0x6fc00842279242))) (q (q (w 0xfd417a82fb05de 0x25248228bce837f 0x2d439282d30496 0x246403c852305f6) (w 0x4417d8856846b 0x463b48d3b1126 0x38f44b68a1b19c1 0x8d40df801106da)) (q (w 0x2c040813303b2 0x8d602e80730632 0x43c24b85210d3d 0x1cc0ec82350f56) (w 0xb445d410f80ba 0x231c45c809d1186 0xb60518005021e 0x3fd429e83eb10ad))))))) (q (q (q (q (q (q (w 0x6fc1d583a90746 0x140ec83df005a 0x2d40a6402d8146 0x22fc0f8802a821f) (w 0x76447484d70f7e 0x34ec449823c846b 0x86a11ec769117e 0x18c1318333052a)) (q (w 0x3bac58983bf2182 0x1bbc34c8a5b03c2 0x1cd439785990d86 0x13f44328ce11ca6) (w 0xc6400580810266 0x18e2c781a100e6 0x1f6a10dc2b500ba 0x1ed40fb81f101b6))) (q (q (w 0x86c11a40db916a 0xb4051810f01b6 0x23a437b41f1800a 0x3b2a0fbc81d0342) (w 0x18c47487bf0dee 0xb408780db03e2 0x1402e80a3056a 0x2afc2c18ce0805b)) (q (w 0x6fc167836d0e66 0x174039800b0102 0x281400e81e08147 0x7637686e90d2e) (w 0xb041628c5707d9 0x74775827106da 0x41145e7852283e3 0x7640d0822d2026)))) (q (q (q (w 0x20409981f08437 0x17403983190016 0x7c410d881c83e3 0x1a9c18686330c1a) (w 0x86e002802d08c6 0x8b40f88d3b00a9 0x7646b68ddd027e 0x86c2318005005a)) (q (w 0x174425a881680ab 0x215c2e08e1307b2 0xee40c782811a9e 0x1ba43ca8a051626) (w 0xdb41e08eeb0372 0xbf40df83f316aa 0x4cc0ec831900aa 0x2c040805d00e6))) (q (q (w 0x215202ac02d000a 0x242038c4fd00e2 0x231c4648b1b0c8e 0x2e0c0bf85d11172) (w 0x1ed4186807118e2 0x15445d84cd03fe 0x14005808103b2 0x6843d44055805a)) (q (w 0x24645f880a80e3 0x1c449384d71bd6 0xc342ac895b012e 0x163c5ad858d09fa) (w 0x2c040813303b2 0x1c602e80730632 0x9c416082c505ed 0x5fe18c8133003a))))) (q (q (q (q (w 0xb40028ab900e1 0xc345ad418f80aa 0x36e45a80db03e3 0x140168055031e) (w 0x21fc63640058006 0x224c793402d8922 0x324202acd3b0ed2 0x7a20c7c0050342)) (q (w 0x1543f6812112be 0x76430a895110fa 0x1fbc4598c7c80ab 0x17404781212132) (w 0xf2c34785128437 0x4a42c387ef04c6 0x1d1c09e83610e26 0xe42348a05146e))) (q (q (w 0x1af44b18157012e 0x76c0f48ba316ea 0x157c02d88130436 0x154433893b12ae) (w 0xc6444382231a1e 0x156648805d011e 0x16642358cdf0e3d 0x117c2d28d33140a)) (q (w 0x129435e84ff0a0a 0x78c0998bcd04f2 0x23c15a831900aa 0x63c4438c9100ba) (w 0x258202ac003000a 0x1544b0405b800a 0xbec0514055800a 0x258464881a10006)))) (q (q (q (w 0x4cc00281d900f2 0x154039800b0102 0x156002888700ba 0x174a051c0eb1e0d) (w 0x17405140eb816a 0x294c16f90448147 0x2074258819d127e 0x14051822305fa)) (q (w 0x28e00180550342 0xb3c34b899f03b9 0x15417e805d027b 0x3dea051c0030146) (w 0x32ca0c7c0a300ba 0x19c427b8a53099e 0x17402482fd127e 0x39c28d81368437))) (q (q (w 0x2945cc80230132 0x13dc0ab849f03ba 0x22bc2af811909be 0x86c45680491086) (w 0xefa011c05d0232 0x28dc03487170c72 0x1af4251871f140a 0x34cc5ba8499092a)) (q (w 0x22bc011855f03b6 0x187444f80eb0f66 0x228c111805505fa 0x1402e818f0146) (w 0x11cc0198c1c8047 0x2bb41ee8349030e 0x31dc52984b105fa 0x17408c86571aa6)))))) (q (q (q (q (q (w 0x8c0f1814703b2 0x28c11180550092 0x8e001805d000a 0xce2318619130d) (w 0x34ec0b88a6f1e4d 0x76430c87ed10fa 0x15423181210632 0x3e7a051c0050046)) (q (w 0x7435e835b140a 0xc6401980a303b6 0xc002802308c6 0x1740118463063e) (w 0x8e116801d800a 0x17445082fd0279 0x325c0118055003a 0xc002801d125a))) (q (q (w 0x215c0758994803b 0x76417e822316aa 0x74019802380ba 0x29d2019c00500aa) (w 0x123c06c84510096 0x41cc3e2830d18e2 0x16d448f40a38016 0x36a435e848714b6)) (q (w 0x25c057895103c2 0x1e430c8c710146 0x7fc01184630066 0x4cc02a800503b2) (w 0x74039800b0102 0x8c64b403380ba 0x1400e8033125a 0x145f4401d80aa)))) (q (q (q (w 0x4ba019c01d0047 0x12e428f88c90c8e 0x154c2c38469088a 0x22e440e8ccf0202) (w 0x258c52d8a370e8e 0x22ec45e8efd0d7a 0x12c4099861d0006 0x17444a81210fb6)) (q (w 0x230430c84630066 0xbf44cf801d000a 0x14460861908c6 0x15600e805d0066) (w 0x191c529893f118d 0x180c33f86790782 0x22e4464855f0c66 0xc45d86bd146e))) (q (q (w 0x118c102803305fa 0x1400e88c10c32 0x267c0ef407980ba 0x118c17e805500f2) (w 0x17400288c10c32 0x325a019c033003a 0xcc2d784cd0022 0x22ec00288c103b2)) (q (w 0x3fec0f14011803a 0x23c00881330676 0x34e200ec00500ba 0x28141ae8b130782) (w 0x8f4042881d0d7a 0xce00280111126 0x57a02ac4470f39 0x440d0881d11d2))))) (q (q (q (q (w 0xd7432c8b4280f3 0xbd471c86110a52 0x3fc03c83b300aa 0x7401983190022) (w 0x21601180050446 0x40c0d0805501e5 0x14008857f03a6 0x110438f40558632)) (q (w 0x242c23580690982 0x169469988e3077e 0x9e42528a050efa 0x7dc0ed8c910d7a) (w 0xcc04281e300aa 0xad401180110632 0x23c00e80050446 0x144b0800500ba))) (q (q (w 0x185421187ee803b 0x7600e80028047 0xce02e82fd07f9 0x1400e88c1192e) (w 0x3b3c03b8d4c80ab 0x88c10d83cf0c6a 0x186423188af05fa 0x261445387ff0ab2)) (q (w 0x195c19d807902be 0x1402e81d90232 0x7455c898100aa 0x37c0f140698022) (w 0x3dec0fb8079124a 0x1de008805d0342 0xf041b682c1187d 0x2c4c0b983bf06b6)))) (q (q (q (w 0x308c45740798632 0x2ae402e815f0ffe 0x16242ac8a64810b 0x227c042804903c6) (w 0x296c51b89f700f2 0x76c35e86bf140a 0x4455c898100d2 0x7402a807700ba)) (q (w 0xc0c03d828e80ab 0x118401986331c22 0x7400280550c16 0x17437b83e2803b) (w 0x7400140339572 0x16c0878234803b 0x745f481a103ee 0x324202ac0050022))) (q (q (w 0x2fa402a817f00c6 0x2c0408011000a 0x1602e801d00e6 0x74008807101b5) (w 0x1655c8003000a 0x4609a8bbd1fd1 0x18dc5aa826d1279 0x2d417d82d30e4a)) (q (w 0x3d7442f401d856a 0x220a02acfb510c2 0x263a02dcb5d0d22 0x20dc30b8463003a) (w 0x224c6d287d080c7 0x24fc6e683c11076 0xfd45aa83f306da 0x1864231822305fa)))))))) (q (q (q (q (q (w 0x16540b04069906a 0x1c3c1f9874f0782 0x20f415a86e705fa 0x1f42038c5a90c3a) (w 0x46407c80c500be 0x20b43aa87f7001e 0x3c16381e2801f 0x1441688231036)) (q (w 0x1a2c4a99024801f 0x6042ed81e30d46 0x16a4038800f1076 0x20b440d831900d2) (w 0x144118063107a 0x14417907f1072 0x30c74b805a801f 0x220a02fc05d12c2))) (q (q (w 0x18e5ae80cd1376 0x10cc03f8c1f0ee1 0x3ed4430877080d3 0x1a2c34386f11026) (w 0x157c03481e3094a 0x230c4338921064a 0x185c07a892f12ae 0x16a402e806308c6)) (q (w 0x7aa02fc00300be 0x30c02d82fd1c1a 0x35e43ab407180ba 0xa7c0dd407790c2) (w 0x6f42c38d0908ee 0x128c35b874d0f36 0x1e4434386fb0de6 0x2304408902f0ef2)))) (q (q (q (w 0x1da03cc91f0abe 0x3d743ab407780fe 0x1a2c2998fb500f7 0x1e4430807703c6) (w 0x157c46088630632 0x2544001891f125a 0x187403884630c32 0x2f4070407780be)) (q (w 0x1e606182fd1d36 0x10cc60f8d730331 0x3bc0378d50810b 0x3d7466981e70a8a) (w 0x37944308a0b0352 0x21cc188868b0ab2 0x1a8c1ca40a3924e 0x2142d4861d0146))) (q (q (w 0x216c10b82c68147 0x21e40ce40a58eea 0x3bc03781fb1aa2 0x79c2a28e3d0232) (w 0x2940d48f5d19a6 0x202a037c1e310c2 0x22e449286d70576 0x205c3fc82c6815f)) (q (w 0x12941d883190d0e 0x78c0378a9b015e 0x2c5c1ea832e80df 0x1a8c2e08ee90bde) (w 0x17472e85db1dfe 0x16a403780a2815f 0x1be007808503c6 0x1ff440680550fcd))))) (q (q (q (w 0x24d449984a50eaa 0x2bc03788bb1232 0x1e4001808503c6 0x3104007805f00ee) (w 0x17c410400f801e 0x325a02fc05d000a 0x14410806f80e2 0x3c02e88a700be)) (q (w 0x1a8c4a987d880e3 0x1a2c51985090bb6 0x228442188af0abe 0x78c2d4805f113e) (w 0x17400780491946 0x17400788ab00e2 0x1b411b8b04801f 0x1b66e3877480bf))) (q (w 0x3122038c5070575 0x3fa408d4077831a 0x1f8c1f840858632 0x176c2e0832f0746) (w 0x1a4403640a39d0a 0x2be55c800e80db 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1581087),(5,1761313),(7,123158323011616),(8,503637012764459445047401273813714778341386),(10,98967590600851),(12,58034269170234212299620385),(14,12953444497),(15,8486186900221437157409),(16,136354945564703),(17,846844687477342010843352195127),(18,5030592243525210094917861253791776),(19,136355549864131),(21,1117024659453141020),(22,8486412101098426155150),(23,5030631862748202336551914992779296),(24,284755831075917288663247339551),(25,8892344059557571657831),(26,569517707961641409315949715604),(27,16644571167),(28,1080960127635415152),(29,8486511185786645037089),(33,123157584338977),(34,1040449723704852630),(35,9150553421901131235448),(36,14564114486),(38,118208171581585),(39,1008911880250933281),(40,8486511185786644586529),(42,1008893738242744416),(43,711654507394056225),(44,72539792432453599763890207),(45,1035927981598695558),(46,1581239),(47,106114550423711),(48,8486376028315639316504),(49,15503581343),(50,1414163272303001611),(51,9150301219222755262584),(52,8855477605102678851696),(53,4575161866133491146774),(54,614087779435579517714021105784),(55,1085493966986797159),(56,309521584070576445207083221021),(57,12214255649),(58,1080987063388184667),(59,104580053358464408241274971),(60,1085494516742742175),(61,69519101399605880581832806),(62,11806425149669825126432),(63,14429708423),(64,14362001441),(65,33800682143498843958449921802457903283449052364834),(66,111834788417381597654245431),(67,9150666051479267631150),(68,1085460979356147758),(69,69822624243688288325517358),(71,131956831862838),(72,1013416579054649372),(74,6509830169),(77,114852565094406978030247963),(78,1117019716214005818),(79,14362787926),(80,571996610391573586907226447931),(81,136905372786881),(82,5030399101909970663308831400583200),(83,8855446067260836151329),(84,69822624248208382640603270),(85,1008911880116715553),(86,123705595232280),(87,15033966624),(91,127007217737813),(96,14429511726),(99,172866049626291125017397218024846268452603669332090897),(100,132506990026798),(101,9150666051476381884561),(103,11611021358),(104,86062534449152447851824828839845156601116689093091346),(105,132506990256174),(106,792727004046802990),(110,326700151378299546211801669983348491108358),(113,105563787100206),(116,1013431425616298014),(117,1085467577567010961),(118,37782510941170765541007391),(120,10671513646),(122,131952066846832),(123,96217939026059),(126,2880386919247455449561810877210646),(130,554644290171445366270145814583),(132,208915598712892),(137,9731956782),(138,3732416490908575270331898757644319),(139,8265006136765312401441),(142,1080969474289303585),(143,16711606407),(148,114859537981668596111482906),(151,63145469517484062153555043572781842464),(159,9664471073),(161,465527049163759106171934264840357689966614),(163,4543710396152101366515728780615702),(164,4888617853993263303116805355560992),(166,1843342),(169,132503030603822),(172,1121514517802959006),(173,1013428676837523613),(174,8486470648443337384033),(175,123709488119965),(177,19109518646423085496001461745950605337),(179,131954281537600),(180,1008892084880891931),(181,1040437077709955105),(182,8523368657783845077038),(183,1116978477548396571),(186,5050916748230382974608704941768736),(187,1080987615492989040),(188,1950089428668399638),(189,453134114898949621847144275996),(190,132503030833198),(192,136905372786903),(193,2497944825348561153315777677290815382715064345),(194,38385170492553433296406812990801969183),(196,328069588784766946546676218885891290497056),(197,767611684168065468537604784168),(200,4612095891077415190557),(204,8523364142636124422278),(209,14942272559708702466054),(211,309514329630174497402702463008),(214,13288742958),(215,3383607),(217,6510963002542203947807878729392159),(219,517287690242628605853346771535619414253600),(220,1072109273214080734491128037431),(221,4132561613804228149292),(223,8265010640916776730657),(224,1121523314097201198),(226,1282433060372415482014186588631965640765464602),(227,30831298194893082880213063),(228,87421711753262),(229,824246153520488512),(231,8377068488243220769338017951662106),(232,309521584070535900715809177632),(234,1008889883777048600),(241,1753174),(242,87421510402193),(244,351612753667989165536545333270),(246,87421510402183),(247,3691698164114307457820413336502304),(248,1085491218275115153),(249,824257699600539790),(250,2535600816706162257166770865717280),(252,9187564034979037544642),(253,34760196378635488282804246),(254,130870463116266168224366623),(256,136905372655817),(257,5050916748231932676825507436077208),(258,1035927981598810170),(259,1008913531800895521),(264,67704089045920786837405718),(270,475421871456965930291498664000),(271,37783175023969513712795677),(272,873790146729820294),(273,126456790638765),(274,873796743799586950),(275,72541305079004283500191794),(277,14905419600110310195234),(278,123151745015835),(279,136901480013993),(280,6368961371981203983421693099384878),(281,71947000857815462659191851700164231190),(284,67706930159792552986853409),(285,37361029557394780168056576227783341733437218488351),(291,2765620475039357668203515561168394067154255904),(292,1035928528602734689),(295,284754017687187866718277197846),(296,12282355847),(298,1040427732599824519),(299,4543789635498434097596882393235481),(300,819750800968704134),(302,1035927981128999046),(306,71946777714161043026866710741162213408),(307,72846525437937515333279914),(308,127001713975385),(309,594247792442099596583349182496),(313,3894532165485191297845280232661024),(315,614090802119094960404421672990),(316,284753715345052498620269723679),(318,128102769434758),(319,69819930703770761120120864),(323,7158106903557298151558),(332,583941158852479769750499044372163013615642),(334,7084234319280879165463),(336,98967926169768),(339,554644289064492082165188911126),(345,14315123814493904920648),(347,6369444173129812637842476311650351),(349,309521584070576445756839034909),(351,127005338361994),(356,16107724847),(357,1040432130981806222),(365,299616248522718419313334919194),(366,777501305156404365060546715674),(368,326702976920996851535639660737577523347484),(377,3164365419753731018449847020945437),(380,1121523313090658473),(389,127008694264002),(391,1085491219684409537),(392,1117015867252506713),(398,36574286205931623916429337),(399,126456051449903),(400,1396198901304148006),(402,1080963973845483571),(406,1414215499172503594),(407,9187564043223227007144),(408,107213860454534),(411,9150296712868308394014),(412,58034195018417962018398230),(414,15436054641),(416,12618482736770088370263),(418,116561924391106),(419,11437526309087280939033),(421,1040432681274490926),(424,284753715345052498618726211598),(425,136904298823874),(426,614064202946775497104503005216),(428,16174653486),(432,2535585955985303143781221217329166),(434,100617260679225),(436,69519064258371369843417120),(440,14020088509750865256508),(449,596724882332046277840820723744),(452,12987070831177367224352),(453,100617461899411),(458,9187518992379787739223),(460,3579439765654531617179110517549393493321203744),(467,2535585957496681918855927258431520),(470,1121523315305160857),(471,7121231429258632699934),(475,11806461178467179749408),(490,9187582042779671871669),(496,571983611118188938019704406047),(503,1121498024323154010),(507,968361341193633916),(508,118208171556999),(514,596755105625137632601035989024),(516,111829918476949987696984103),(517,16926990841650492131721241),(519,13087531054),(525,1117025214175879373),(526,1013427026764472460),(527,123709286842566),(531,8560329705972183736494),(541,1035945575597015234),(553,569517102945257196904988704902),(559,284755831075894770665110487071),(561,1425454),(575,1823976541990764550),(580,86441553675610017862246425),(581,13557153863),(590,127008022847647),(605,1121528813869990061),(607,1008911880117485601),(617,8892375600152152965314),(622,123705662578718),(631,968386083359498375),(656,5030423856781267796783771928715319),(665,8486511197880870289497),(666,136905372278830),(667,9187437916593593720982),(669,864787346327044129),(671,1121523314298642585),(672,299616248522722925113529073690),(675,1117016417008943256),(676,105557411487771),(678,9150404801458388541468),(688,8264938578374802260001),(697,9150666047630171045977),(706,12618009843415447429145),(714,23757373539),(715,1008889889078911009),(726,8744801653059095150758),(728,1008911880117420065),(733,1824012830304206920),(740,1035939524524425263),(741,9187564043223428407471),(751,1837523629186318408),(754,1769969634775760968),(755,711652313672458273),(762,94905288935630121780789279),(765,1008913531800780833),(770,2535585955985303166299219354181646),(777,131957301805228),(786,4464621020978478514208),(787,2332717292293651395036583345496090),(789,284745856294081232413839851546),(800,13651113095329869389874),(805,2535600816706162261670369016897568),(808,8265006123571576201249),(811,963870386419859479),(813,1121520016837673154),(814,16443408564),(822,616564265231213465769741877280),(826,12214599734),(832,1751918947952836614),(833,11843201539279130345503),(835,37782326473739374294351901),(837,2332729673507802052770283804442656),(838,1013429226861772953),(839,15089887040847405711394),(840,1035927981598695563),(841,12886179901),(844,3547451),(845,37782916774058281973399612),(846,788217356501565579),(849,1121528812729376962),(851,132506654679185),(856,126454440779806),(858,8486326530504804843567),(861,37783174906860529969782809),(864,1121515618656944322),(866,123705729712273),(868,1008911879848280097),(869,299613227610234533879222730786),(871,29079742750146929419105613692732178458),(873,284745856257174233466464870422),(877,8264857497636577525856),(878,14497276039),(880,856729468851143229779579912251),(881,72542633514826559015665803),(882,16711950489),(887,3547447),(889,3383611),(891,136904298741917),(894,1711498158918041660),(900,3547457),(901,3187043),(903,215511796072494),(904,4132561611054912176172),(906,4237311745521495003114192187113910479922520098),(908,83569393803297),(911,3689727158897085054986),(912,15503802569),(916,116010826260627),(920,284755528881373903497283764246),(923,1747451637511389201),(930,711649014735487006),(932,1035927981665935533),(934,3514721),(935,3219811),(938,37783396492986988307603485),(939,1035908187906162790),(943,8486150848332190588975),(946,16108011567),(947,1085494517279367214),(949,1040428282691068039),(951,8265109706363072757856),(952,1080944184179867760),(954,1116972981198831736),(956,1035913683047768091),(963,1085494516071653521),(964,864778000343892001),(967,1008893188419813409),(974,136355549855864),(977,74960558977053760920043654),(979,3383667),(980,34760011924706101771321366),(983,11806208973589243494429),(988,94906284942713212645924888),(990,8486511185786510819361),(996,9150287701274698194977),(1003,1049437680969285774),(1007,96723216235200369814011936),(1009,136904768463029),(1013,1121515617918664857),(1016,67706930236360894014677025),(1021,1035907086716248113),(1022,37783396492984790827851801),(1028,9187311809207695777850),(1031,284755831075917288663650066470),(1034,2535600816705977789725482202652727),(1039,869293696008708231),(1049,121510599155912),(1058,67706930105748257946779681),(1060,80273610948666),(1062,864771402066083904),(1063,594258371096455074197872984096),(1064,27808651527870649867649038),(1065,96768433111086),(1067,810744701695393960),(1069,80273610948698),(1071,1008886590141939808),(1072,10671595659),(1076,123617277192009961460531234),(1077,1670871199909281824),(1078,103367400765086945107173401),(1085,136354475212893),(1088,136347495702621),(1089,788217355763269766),(1091,131956832206944),(1094,309521584070535900715876286496),(1095,4543636122773313423557492587774007),(1096,131954281734208),(1119,123708078530713),(1122,104576695600647841765367834),(1127,8357145113593232685493246939848736),(1131,98967590625448),(1137,26297162157928485549760538),(1138,309520072249075010235386822685),(1143,963853889651286074),(1144,36574175444400187866800160),(1150,1121528813870047385),(1180,8892204440823505682574),(1184,14832836750),(1196,1121528813870391490),(1200,16108011694),(1201,3383583),(1204,15435513903),(1205,9150621011629736509529),(1209,13557424273),(1210,72846488039983529633185824),(1211,3449209),(1214,123708481487005),(1216,123708749922457),(1219,126450682552347),(1223,1080950781651984414),(1225,10603962398),(1228,15503909066),(1229,792354167776081625900378226718),(1233,1121523315238338754),(1236,96217066496030),(1240,86441553801713007995387935),(1243,13288857745),(1245,1302667),(1247,10551947470165694996494),(1249,1008911880251637793),(1252,968374535870169230),(1253,11437526296992653131814),(1255,11806479192865622130736),(1261,19647258394216945615552526),(1262,136904701649111),(1263,15101141145),(1264,309521584070576447957808676896),(1265,118208171548814),(1266,118208171557017),(1268,11745353882),(1277,309520072249192106574746091552),(1279,3383643),(1280,29319845736440270149992480),(1283,2580767),(1285,80273610948732),(1286,716158662817660986),(1287,127008022913183),(1290,1008893737302753326),(1291,36574286084320138514333728),(1292,309519768837001462063827255318),(1294,3449175),(1297,3383639),(1301,124528251295933721028591641),(1303,96718529974000387191210001),(1307,3416445),(1315,29319845722916825407553568),(1317,37783211994006760236449824),(1320,96217939001494),(1322,1693477163070554168),(1324,18136064257745605194104854),(1326,864776896872423488),(1334,123708816875679),(1338,1035945575462789254),(1340,1040432130981970062),(1341,16108011715),(1343,85766269542459),(1345,105558955417664),(1346,15503745190),(1347,19647110820264355939139598),(1348,1445719259778662482),(1349,127008022642771),(1350,972895731307700371),(1351,118211795427475),(1357,15033663581),(1363,3039553),(1365,11585253399457786454071),(1369,7084382987553988771984),(1372,195),(1373,15975443353523980795952),(1374,37783211921949166198521888),(1382,1085462628489371790),(1385,1116979576859156510),(1389,136905372278929),(1390,11208343687),(1391,13651153631026661179442),(1394,8486322025257252348046),(1395,1116976274834137143),(1399,14020088512500852293692),(1401,309521584070553912365539541018),(1402,10671538311),(1405,34758831188952601950732314),(1406,1080987066475610142),(1407,7084369466306188484638),(1408,1116999922856960055),(1412,1062975969454071854),(1415,96218677321867),(1417,11585073225236054728730),(1418,1597582),(1419,132506990731465),(1421,15237528569424879747159),(1423,1040455769877454919),(1425,9187491964187235811361),(1427,1116998272919207993),(1439,1116998273120706712),(1441,9187559539076260069576),(1446,96218408804491),(1447,4543646026293627706599692049244219),(1450,12953493680),(1453,132506252230832),(1458,136905372786861),(1478,13288857646),(1480,127008023134358),(1482,13557293102),(1484,29319845736440270149648410),(1489,16926990841650492131721238),(1491,126458401571018),(1496,37782916774043986778521632),(1497,309517654397557380915957006361),(1501,1121530462130856089),(1514,100615985504401),(1516,127008761045127),(1518,37783211944481459865616416),(1519,15436792013),(1524,16108011578),(1525,16108011644),(1527,36573843362462369485094944),(1529,1843289),(1531,1843413),(1535,136905372827879),(1537,37781108803955435071840278),(1538,1008911880251736097),(1539,72846488039968136470396960),(1542,13288988811),(1543,10470252679),(1545,1121515068766748853),(1548,37783396492986988307562525),(1552,27808651527870649867649046),(1553,940939013525403965817992208413),(1558,126458200146120),(1564,16174817453),(1571,136904768725208),(1573,136903694680181),(1574,100615112966208),(1575,1008911880251703329),(1583,11806353092076122865689),(1584,1711436585461579836),(1587,1008911879848984609),(1588,132504104698001),(1590,8486322025257252274310),(1591,127007150432391),(1597,74962256293700566638542986),(1598,1080990364205138054),(1600,8523269561548874702986),(1607,127005875232903),(1608,16108011610),(1609,96768164479022),(1614,136904701657289),(1617,15503917271),(1619,136905372664009),(1621,11806479192865622130720),(1622,11806479192865622065184),(1629,7084346957107501006992),(1634,75264229494205337832972438),(1635,309514329630174497402702397472),(1637,616566985867709920896671506464),(1638,1679558),(1641,10671571089),(1644,972895731307503763),(1646,13490184327),(1649,716158662683549838),(1651,1187979),(1652,284753715345052483775252078606),(1653,100615985438855),(1655,100615985504398),(1656,69822624248208382640726150),(1657,10671538321),(1658,16711950537),(1663,131956831944768),(1664,29319808829438023770046493),(1666,74960116147105199498666038),(1667,8892204438073652748433),(1671,1433739),(1672,85770228949019),(1676,117269494144196338226946082),(1681,11806208973589042167833),(1682,12765561280206010277919),(1683,13758750865),(1685,15436054575),(1694,15100985398),(1702,8597218666330316988586),(1709,2398346971400487747601),(1711,8264825944946160115767),(1715,7158124910807975280774),(1716,118209245339783),(1719,1085497815009271964),(1727,127008761372838),(1729,8486326528305781686406),(1730,111829918476942290041921591),(1732,11437499272096421175334),(1735,127558852731046),(1739,96718677547955175890878481),(1740,1008923974476701785),(1741,963870386017198219),(1742,859185701154617269142688104474),(1743,87421711728779),(1744,37783396497499936803749944),(1747,15503450247),(1751,136905372827849),(1756,131954280759343),(1762,98967590600762),(1763,96217938993287),(1766,810742502202261534),(1770,37783396492986989851140125),(1771,37783396492986990186684445),(1772,36574286124867380446691360),(1779,131956428898362),(1785,788217356300263559),(1789,107214665932886),(1793,74961887183172657987985472),(1794,7121258451406152687760),(1795,14832705692),(1798,96768768532615),(1799,1121528813869735982),(1800,129757808771242),(1808,86867928915998),(1809,1121523315976298665),(1810,131951998918686),(1811,75263159416390583672053896),(1813,34760011924705551143452694),(1815,96768433053742),(1817,1121523862846480534),(1818,87421443252359),(1819,1117015863091470423),(1820,16711868617),(1821,36574286124867380379582496),(1822,1117015867252736089),(1825,12987052816778924843040),(1829,7121294485151041167390),(1832,9187347845151808798750),(1834,1049465171376980102),(1836,458075596825053846703043764238),(1844,128106460790951),(1845,684596627222290455),(1848,111612242813070),(1849,5387097863744826253409),(1850,127008022642834),(1854,100615985537171),(1855,131956831666206),(1861,100615985512601),(1864,1116998272918437945),(1872,1085466478122246234),(1873,6789108968389319221384),(1874,11585046203638290464813),(1876,9187564044322805768351),(1877,136355548954671),(1882,6715326496793754263686),(1891,916150588301731650907580809246),(1892,131949516464240),(1898,103367622207080622914215958),(1904,132506654875817),(1905,126454441320478),(1906,136904768422068),(1909,11437499272096421175318),(1911,7084234324780115484736),(1924,129757137707148),(1928,1008905284121591904),(1932,864774697379110967),(1934,963857191876902935),(1937,113648177637742084650664052),(1939,1035926881885814886),(1943,16711950551),(1944,94911671369464737698267180),(1947,126458870366255),(1951,106115489980561),(1955,12282224775),(1957,1116976274834145337),(1958,85770296336442),(1959,9187564044322738634842),(1962,1121530462130839705),(1966,87421711753363),(1968,96217939001489),(1977,8707912668511236317354),(1978,1121530463808970936),(1981,100059182260251),(1983,136905372573865),(1990,15200680130468276559932),(2000,37782289463144991374442527),(2007,12654984380961251581974),(2009,27381252195),(2010,10671562887),(2014,1121528813870317752),(2015,963870381855465495),(2016,15571148995),(2024,9150296712869919252510),(2027,55009703753582342098509855),(2028,127006680727726),(2029,702640713217089569),(2031,113643491624268673533354039),(2032,1121515068766724249),(2036,111829881506892948957519927),(2039,126456722620463),(2042,67706967188404633487999009),(2044,12618550336945597931607),(2049,1288116363168317454),(2050,96768432914478),(2051,1080944184179867695),(2052,131956428505135),(2057,98967590600794),(2063,9150449851754554531870),(2064,1116976278793887833),(2065,1116978477548707933),(2076,96718677800160054364004384),(2086,309512515282083774287235506190),(2087,8321753115),(2093,15503909059),(2096,93469629595694),(2097,136905372786883),(2098,7084369463005371957271),(2106,8855301933380122583070),(2111,123155906273310),(2113,2535585955985303265378411156332566),(2118,100617059295383),(2127,309519770017737215010201083926),(2130,1085491218274820249),(2132,64475265903537215234865257122017591328),(2138,916113412467674390415538610231),(2139,1589803657770450986),(2141,1085458779393343534),(2144,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2360860 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d627e8ca312d5 0xdf433485b31b11 0x1bbc3fa895112ba 0x2f63a589770ea2) (w 0x249a062c2970e21 0x38f2066c7f510da 0x102433240b5816a 0x36618c86471b12)) (q (w 0x36e02d8c0f13d1 0x24c1a283d70839 0x337457a8e0d103e 0x88c3488a6d01b6) (w 0x258402e801d00b6 0x38617d846281bf 0x2f7c34680330af9 0xc3c2c78bf70b1a))) (q (q (w 0x3c9c70287568067 0xc24019857d017e 0x2fdc2c68bdf1282 0x163c5ad8c391376) (w 0xd4a05fc1f1061e 0x3be79780e78d46 0x57c3e8831d03c5 0x2b4c4168521117e)) (q (w 0x20ec41b8823107a 0xaa079c0051072 0xc7460c87ef117e 0xc94764892112ae) (w 0x118c30b88c312aa 0x17418581e300c6 0xad412c402b8006 0x3fe146846281f3)))) (q (q (q (w 0x118a080c28908c5 0x2c4231410384a6 0x2ee05d84628163 0x118a061c0c308c5) (w 0x2b94231410f85e2 0x4de15a8ab28237 0x118a09ec97308c5 0x349c2314157969a)) (q (w 0x586636846282bf 0x118a0b8c2b51b05 0x359c23141739ad2 0x63e6e3846282ff) (w 0x118a0cec85708c5 0x294423141a99352 0x74e53c8462837b 0x118a0eccb0f08c5))) (q (q (w 0x39c423141db9a1e 0x7867fa846283bb 0x118a0f3cf3f08c5 0x1dac23141f19c46) (w 0x7fe15a8cba83ef 0x118a10bc93908c5 0x3d84231421b9a9a 0x8d64f484628447)) (q (w 0x118a11bcea908c5 0x4234231423d9be6 0x92e67884628483 0x118a126c6e308c5) (w 0x3dc23142539a0e 0x966133846281ef 0x118a12dc2b5084d 0x1f5c23141b98372))))) (q (q (q (q (w 0x986367846284bf 0x118a131c49d08c5 0x3034231426797b2 0x9be348846284db) (w 0x118a12ac25508c5 0x1a7423142719106 0x9ee3f8846284eb 0x118a142c3af08c5)) (q (w 0x14ec23142898e92 0xa363c384628517 0x118a147c5cb08c5 0x374231421d843a) (w 0xa462b0846281bb 0x118a149ca6d08c5 0xafc231425184a2 0x8161028462852b))) (q (q (w 0x17a03cc07908c5 0xad47ec405f856a 0x3ae0758462852f 0x118a01cc03908c5) (w 0x8bc23141f383e6 0x1b60368462845f 0x118a14dc2cb08c5 0x16c23140a98152)) (q (w 0xa7e637846280b7 0x118a016c02d08c5 0x57423140cb8196 0x5d60ba846282bb) (w 0x118a0dfc1bf08c5 0x18c231401d803a 0x73e0e7846280c7 0x118a0c2c18508c5)))) (q (q (q (w 0x4c19840db81b6 0x2c04042a3801a 0x186400e813e8103 0x2b4c6c2401d906a) (w 0x20bc00e80ae854b 0x17fc248401d800a 0x7ac01e803f20c2 0x174061803d80b6)) (q (w 0xf7201fc765003a 0x35c31982af0386 0x334c1868c6916aa 0x1bc01f40d78166) (w 0x1ec408406f803a 0x1f1400f820b1f6a 0x26ec06b806f125a 0x7601f801d015e))) (q (q (w 0x1e9404d856d15e5 0xa140dc87f7107a 0x3840f387d10782 0x7e18c813f012a) (w 0x39443c783d903c1 0xdb400f883b0756 0x14411882f037e 0x740318003015e)) (q (w 0xfd47258d6e803f 0xc3463486a70c66 0x2bc30b8837027e 0x1400e882f003e) (w 0x46403a87a8807f 0x4fc6698cf3031a 0x2c490892f0ae6 0xfc00180af0102)))))) (q (q (q (q (q (w 0x4fa037c01f0c2e 0x1ee45d807581ae 0x24d42528055111d 0x20403a89331232) (w 0x41448c4055815e 0x15406b813f1266 0xc057806f00f6 0x38d43b84055807e)) (q (w 0x334c3f788130356 0x4fc04a855f0d0e 0x3d41928957094a 0x185c49088c3125e) (w 0x17400180550146 0x7c00e80af0102 0x3fa4001401d807e 0x226c007401f8b26))) (q (q (w 0x3e00e805d00e6 0x13f42848ca3013d 0xfe079800e803b 0x12943fb81911079) (w 0xc2c41686f7013e 0x185418c8835007e 0x17441188370006 0x18a01fc00f000a)) (q (w 0xfc5f488c30c2e 0x1be06f800e80ab 0x3a03ac23f14b1 0xae01f806f0056) (w 0x1bdc04f821f1025 0x185c4ab892113ba 0x1bc001805d00c6 0xc18c802b001e)))) (q (q (q (w 0x20d2015c03f00aa 0xac00780050066 0x3a44ef87d08067 0x20b404f858d063a) (w 0x3c002805d0616 0x1441d8ad30066 0x3a002c0051072 0xce002802b017e)) (q (w 0x20cc20f860b1ee5 0x163c4ef868d09a6 0x16b201fcbf70b1a 0x17743908b170856) (w 0x17c07c803f0a8e 0xc2c03c8da71dc2 0xac019800f00ba 0x3c01580ef000a))) (q (q (w 0x34f400740059572 0x39fa002c00500ba 0xae002800f806e 0x202019c1a30455) (w 0x20b483f8abd102a 0x156569883d0792 0xd3c80f88251046 0xc00280371076)) (q (w 0x17e0028cfe80bb 0x6bc5118023013d 0x63438083f9047a 0xddc1a7854107ca) (w 0xb5c56e8c928047 0x372037c70107d2 0x272c77581a50486 0xf1403781af039e))))) (q (q (q (q (w 0x3d463e801b0046 0x30c18c83770c2a 0x278c4b5401b8eca 0x252c4788625013e) (w 0x324413780c30036 0xd3c5f48765110e 0x1c6200dc37700ba 0x1d94443805b1f6a)) (q (w 0x4640c681bc8047 0x1e613d817e80df 0x38c02d8fb50b2d 0x3f6c7ae807880b7) (w 0x84c0ea8253031e 0x1ee0028fee80f3 0x6e001801b00bd 0x17400d802300bd))) (q (q (w 0x38a00dc79d069e 0x1446c805d0c32 0x19a424a86ca80bf 0x3c8c81087cd0c92) (w 0xf0c3c581c9009a 0x15040e78693078a 0x141fb81bd031a 0x21cc0618377069e)) (q (w 0x1502026c8c90632 0x206453f86d300de 0x3f4721406f86ee 0x7243fa80bd024e) (w 0x13404f831100de 0x23240618377069e 0x9bc02f800312a2 0x91a026c34f00ba)))) (q (q (q (w 0x17c00d8003000a 0xdc448f409b809a 0x25dc001864701b2 0x1c140d787a7146e) (w 0x40e41e487010e06 0xddc026809b0147 0x28c4b4404d80be 0x17c1bb804d1a56)) (q (w 0x6f4140832c809b 0x26e0b9876f02c2 0x2fba051c1c901b5 0x1f9c6cc83470b66) (w 0x285404d809f0146 0x6bc379861904de 0x24d481c83c90e02 0xddc02688bb125a))) (q (q (w 0x13602e834f00be 0x1e415180890bf5 0x172204dc26f00f3 0x2cc2468ce31f6a) (w 0x75409f86190f7a 0x13402f809b0426 0x141a7805d0036 0x28e7ae85b080bf)) (q (w 0x23b40c7825310be 0xa1c02089b6815f 0x54c05882231926 0x2bc2cb84bf0112) (w 0x23b4469834f04de 0x13402f892d0c32 0x10600d805d000a 0x6f4001818d05b9))))))) (q (q (q (q (q (q (w 0xf241f287010de6 0x9bc02388df12ba 0x18ac14c86fa809b 0x63440b902305ba) (w 0x21bc00181bd0392 0x11c4ae83c91286 0x27c0268ae704de 0x231c499801b0136)) (q (w 0x10446f834f00ba 0x408c130405f800a 0x30c0de81c9031a 0x11c0268ae700be) (w 0x257446383c9013e 0x237c499809b04de 0xd3c02e801b0082 0x5bc0944047800a))) (q (q (w 0x38dc23881c90e22 0xe2433f844509fe 0x28dc3a6892510f6 0x1c0438187070de6) (w 0x25741e4893307ca 0xd3c078806c809b 0x26c023804d15ce 0x6c30e805d069e)) (q (w 0x10446f88c71266 0x1044a78619000a 0x25dc06c80028037 0x1c0438281af0f4e) (w 0x20d4411883d2072 0x1401b901f104a 0x54c2f34041869e 0x20dc1458b5b117e)))) (q (q (q (w 0x10441288291dc6 0x186400280370036 0x1060028037106a 0x63c10e81391099) (w 0x30c1a7803c808f 0x14071403d8eca 0x176061814c809b 0x301a02fc01b0082)) (q (w 0x163427e85590dfa 0x106c2be406d8b1e 0x1b204dc58d17ee 0xf2481c8703146e) (w 0x230446c895106ee 0x1401e805f0c32 0x17a036c0410036 0x1ec02f40bd8eca))) (q (q (w 0x17e30c805e817f 0x2cc030820f0f89 0x23d404d814d036a 0x1042bf80bf00be) (w 0x10600d80bd00da 0xdc41d805d0035 0x253c30c8041000a 0x185408e401b8082)) (q (w 0x18a4315403b8076 0xf2430a89870083 0x16419e800519fe 0x2fa40028cff1cfe) (w 0x18a43108bb080b3 0x18544a8855f00bf 0x1bcc55581bc80c3 0x32ac50c87010232))))) (q (q (q (q (w 0x6c411e406d8792 0x1b41ba87ef0392 0x1844ab80f518fa 0x9bc4438cff1922) (w 0xd3c0028be900b2 0x1401d40618eca 0x2834111403b80c2 0x2ac10a818f0f6a)) (q (w 0x1445d88b10d92 0x1341a780228157 0x8e3b280610076 0xee1ba86e50fb5) (w 0x15a01ec03d00b1 0xa2a026c8b50dee 0x1453d80578dee 0xf601e801b0046))) (q (q (w 0xf4207829306a5 0x22c2011c0230036 0x8a01ec005009a 0x1232011c0030eca) (w 0x10d4277404d8be2 0x186547884900b3 0x119405d80ff0059 0x2f608990ba805b)) (q (w 0x3ad405e80930399 0x12b433884f70686 0x3714424810d0cb2 0xce429a86dd04ba) (w 0x1843ed83750242 0x22d41a786c1068a 0x18641180051162 0x182c2308b090c65)))) (q (q (q (w 0x81401680608127 0x1864049834f0402 0x18600d80231182 0x6b434087370f69) (w 0x11747158035084a 0x211c1a28111185a 0xd646088b5117a 0x14d41d283591b89)) (q (w 0x329c0cf819b006a 0x23bc27f82a71842 0x8442af84a509fa 0x18404f81331172) (w 0x232441186190126 0x8c1a788bb1182 0x16450540358036 0xdd42054061951e))) (q (q (w 0x20f4030904f0fea 0x2132030c00511c2 0x1c0446740bd8182 0x1ee43f286f30abe) (w 0x3a9205fc6bb0fce 0xd82060c7110de6 0x216c42f83c9012e 0x16405e817f0e8a)) (q (w 0x312c0974059951e 0x2e8c51b874706da 0x122409086bd12c6 0x23442a487dd0abe) (w 0x2fc00288d511a6 0x11c406040bd8632 0x69c5d987010a32 0x1f441e4837518be)))))) (q (q (q (q (q (w 0x20944178e21105a 0x12dc0308059017a 0x56410086c1068a 0xd418c861d000a) (w 0xb400d80230126 0x12940e24061869e 0x20f44a88927209e 0x420c46840bd8632)) (q (w 0x281c2fa40bf91a6 0x4cc05f40d79362 0x19647a740d9904a 0x1f943f586710ce6) (w 0x5f414440db8822 0x1fac06d81f881bb 0x35c3f288e901b7 0x4cc35d8a1906da))) (q (q (w 0x1e6c0db40df8632 0x1bec379874d0e02 0x126424a80c481c3 0x32416b87ad1762) (w 0xa0430e82590436 0x1fac32b8730818b 0x312064c09f09fa 0x329c3368345096e)) (q (w 0x20b407083b90192 0x37c414882f20fe 0x2f406c83c901ba 0x140498061013e) (w 0xc6400d8023069e 0xda446c4061806a 0xd403080bd8c32 0x29d45c64035800a)))) (q (q (q (w 0x4e41384061981e 0x72403081bd047a 0x23bc093821080c3 0x22ec1a7809f0fb6) (w 0xdd40938178818b 0x32606687f50e6a 0x1a4c40c8d110c4d 0x249c25280c90392)) (q (w 0xc6400288e1126a 0x41942848730819b 0x3be40181c90fba 0x203403681c91abd) (w 0x33641a240f391a6 0x5cc10086c104e2 0x33446440f9881e 0x1fac6538060819b))) (q (q (w 0x18607c840f018a 0xdb41ba80db1e31 0x36e20788d100da 0x634140811b0379) (w 0x3841e48b130772 0x30c1a7855f01de 0x3cc18c84a50322 0xc6406d84a50322)) (q (w 0x3e404f80cd00c2 0x14137809301ba 0xd400d8023069e 0x11c432681ba806b) (w 0xa0c4fd8a471762 0x157c07083b90572 0x254448f83190792 0x186446088d9125a))))) (q (q (q (q (w 0x8c30e8005006a 0x270a01ac0030036 0x54c075405b80b6 0x14202dc05b00c3) (w 0x12c7134051800a 0x2b346718f270eae 0x23d43de81d517be 0x25456d80b311b2)) (q (w 0x1444dd813f0c32 0xd3c011801b00b6 0x3cdc01a800b000a 0xd3c011803500b6) (w 0x4cc1274035800a 0xd4a025c82511a2 0x8c01a8ab90126 0x2f44b440518036))) (q (q (w 0x2c073405b800a 0xaf457d40959572 0x1de43f6862b06ea 0x25a4372861911b2) (w 0x2ae400286f70d26 0x8c01a809500a2 0x286200dc0030036 0xf92011c375024e)) (q (w 0x4cc60140358d06 0x1401788b080a3 0x20bc2838276805f 0x98c13b40bd9076) (w 0x3f2070cca309fa 0x29740e48b2720ca 0x234c46885070d16 0x30c1a7884b11be)))) (q (q (q (w 0x3ce135892481d7 0x72414a8d9b04e9 0x3cc48c40f9869e 0x5bc1e3804081e7) (w 0x1061348573102e 0x213c68088f1102d 0x27c07984a50082 0x5a416d4041869e)) (q (w 0x3e40208933101a 0x16a404f80bd01d6 0xd3c00d8021005e 0x841a780e1000a) (w 0x11a017c0050036 0x9c185404181ee 0x40e2017c02f0036 0x20b441e82a5154e))) (q (q (w 0x209441d834f013e 0x1400d80211046 0x3dc14a4047805e 0x2322070c01b017b) (w 0x11c070880105e6 0x38600288b1118e 0x1ba075cfaf1da9 0x2f4036895d00da)) (q (w 0x15340c8895c80df 0xddc49284a50392 0xc640b3806f15ce 0x1400d804701c2) (w 0xbe1a7802f013e 0x2bfc023c0551075 0x205202ac34f1076 0x20ec41e83c91326)))))))) (q (q (q (q (q (q (q (w 0x208c4128081105a 0xbc002801b0042 0x20f2017c01b00c6 0x20ec57f826903a2) (w 0x844128823069e 0x2092031c0050036 0x11d4060405580aa 0x2af438084c10a3a)) (q (w 0x40e41e481d11496 0x22fc3e8883d15a6 0x1be18c883b0c3a 0x1b540c582291e61) (w 0xa405ec47f0da2 0x64c0d786f31396 0x1b4c2a08701032a 0x1bc3fb83c70f5e))) (q (q (w 0xc6440d883b0b52 0x179c3b3854680df 0x1bc26e80c18016 0x2bfc411882500aa) (w 0x6c010834f1076 0x283202ac02f000a 0x22e2037c9e5031e 0x1bc1aa80e18abe)) (q (w 0x38471d406f9176 0x231c45d806f013e 0x1be002834f1d22 0x1bc34988e51001) (w 0x22c474888c90c8e 0x141a788bb118e 0x38ec2af88d080df 0x98c470809f0c8e)))) (q (q (q (w 0x10459340f3869e 0x10646f834f01e6 0x98c4708071013d 0x237c46980411006) (w 0x1bc002801b069e 0x3d74505404180aa 0x74406480f7031e 0x1c61bb83190a0e)) (q (w 0x40e4079c39903a1 0x98c04f8071126a 0x1c61bb8319069e 0x86401480e50179) (w 0x1bcc6c48eeb00ca 0xedc2a08701035e 0x16a41bb80710d26 0x1bc18c80050036))) (q (q (w 0x1792014c04100aa 0x1c3c5ca8b8d016e 0x94c3e584950932 0x24cc4ae806d15ce) (w 0x1bc02080291286 0xbc30e801b0b52 0x5ac469402980aa 0x88c0fb82868083)) (q (w 0x2bc63381530112 0x1be07b804100f2 0x1bc2d88253097d 0xbc00d80050052) (w 0x49c075402980aa 0x1f32017c0ad124e 0xa2037c8190412 0x3682014c05500ba))))) (q (q (q (q (w 0x3f0432383c90ba2 0x240430089050c06 0xa8c58088cd116a 0x6c01484070806) (w 0x185c4614029800a 0xa202ec02900ab 0x31ea038c0051b72 0x3d4219848f0172)) (q (w 0x1400d80211c4a 0x2c7a03cc0290c2e 0x138c00f8fdf047e 0x288c3d389771396) (w 0x2263808705035e 0x1c2c2ca82bd101d 0xedc1f483c31a32 0xc642d484a50112))) (q (q (w 0x15cc490808986ee 0x24ec4978079013e 0xa41a7861710ce 0x3aac038805d0036) (w 0x3cc3ef40798052 0x185c185809f12ae 0x6c014834f06ee 0x1e402e8319000a)) (q (w 0x1e60148eab00e2 0x273a056c16b2011 0x1c243778699056e 0x190449040af8792) (w 0x255c76480af0f06 0xddc02e83190c2e 0x1c403c80810052 0x20a02ec0291d56)))) (q (q (q (w 0x1d443a386ef0f4e 0x2f741c483cb079a 0x16a447088d10c8e 0x9a418c88d51096) (w 0x237c458802911a6 0x1f72038c0050036 0x1e618e8803117e 0x238432388d11832)) (q (w 0xc64038830b013e 0x6c1a788b111be 0x3846ec4071800a 0x22ec04e88c90c8e) (w 0x20e00288c71d22 0x6c0108063105d 0xfdc5454063800a 0x1c043d389bb0c86))) (q (q (w 0x26dc3e6409d945e 0x13f42c981d1013a 0xd3c65184330142 0x249a04ec3770632) (w 0x21cc4a383110112 0x2261a7809f126a 0x2bc270878315bd 0x27c04481d11432)) (q (w 0x6c1a78377013a 0x18e01480630632 0x331c1c482b9216d 0xf2465184fd124a) (w 0x1bcc03280108113 0x2bc380812d0f06 0xf2418c8cab1432 0x34643038bb08023)))))) (q (q (q (q (q (w 0x1d7438585bb0d1e 0x1c5465640658eb6 0x1e0c3d387090f36 0xdbc0328595010a) (w 0x13fc282801106e6 0x27c492887b0d16 0x250c499895d0112 0x20c18c806310de)) (q (w 0x1c400d85a9069e 0x182c4c040638052 0x191c3fe89750fb6 0x27c45c84a51192) (w 0x18c00d834f0616 0x196038837700ba 0xbc3498d110a81 0x622041c377000a))) (q (q (w 0x27c04186470792 0xd3c1bb80650616 0x18c038805d0036 0x1fcc45f881680cb) (w 0x257425280230322 0xc64185809f124a 0x1c40318065118e 0x22ea031c01b069e)) (q (w 0x196002804f02d6 0x1c609a824506b5 0x2462020c0411049 0x24d40578783216a) (w 0x2041bb804702d6 0x18c01480650082 0x106002801b0042 0x10441d816b1265)))) (q (q (q (w 0x18c002801b0042 0x199c58d878a8083 0x232427e85590c8e 0x3a442c7858d1172) (w 0x204002834f118e 0x3b1a023c04100c6 0x209441e80af0f06 0x19618c834f15fe)) (q (w 0x191c468875500f1 0x2cc037407991c2 0xddc040814d005e 0x2bc3ca8a54805f) (w 0x1e41bb802f0c8e 0x273a017c08100ca 0x1f2438088bf164e 0x13f42ac80b31636))) (q (q (w 0x16340a6892505ae 0x20ec4ae8b5b0b1e 0x104023802f11be 0xd3c02e80630102) (w 0xa4002801b0042 0x6c1a78029052e 0x1c541f340218006 0xca014c7010f36)) (q (w 0x1c41dc83bb0506 0xeb2017c1af0de6 0xf52020c1c11ff2 0x3c413840478bc2) (w 0x177c43483e680bb 0x141427f84930c52 0x18e2af807d0d16 0x1c24031816b009d))))) (q (q (q (q (w 0x157c25285510e82 0x230c45d88c91172 0x1442388bd1162 0x2382032c01b0b52) (w 0xc4493406f81b2 0x18a40684031907a 0xdcc3c18643094e 0x21647df80350466)) (q (w 0x27c490891b105a 0x1c61e48319069e 0x7c41b862910d5 0x27c2d4807101ae) (w 0xf242c98319069e 0xd3c04f806f0062 0x1c7a00fc5930632 0x4cc610819f0926))) (q (q (w 0x13e055804e80f3 0xe9433980470ce1 0x1f6c3f580411b8a 0x268c04f84a50b0a) (w 0xd3c45a88bb1172 0x268a020c01b0042 0x17143004047a0b6 0x764232826d049a)) (q (w 0xa8c300407d81fe 0x18a041c4070806 0x10439a8709009e 0x230c45d88c91172) (w 0x1442388bd1162 0x84023809f0b52 0x1aa020c34f0036 0x20f44938133094a)))) (q (q (q (w 0x1ae3f58fe080c7 0x1a6a042c7e52026 0x35c41b907f0c42 0xf240118085094a) (w 0x84002806f00c6 0x22618c86130106 0x8e4627806b0029 0x32741a2805d0112)) (q (w 0x11742fc81f104ce 0x84023809f0106 0x6c309807d069e 0x212035c041000a) (w 0x3d52042c9270046 0x32449a40898fd6 0x8c06b87d0813b 0x19640428089013a))) (q (q (w 0x3274300834511ae 0x20c00f806f03e2 0xd3c023809f0c26 0x140108b950632) (w 0x10600d806b0082 0x10402e813d1385 0x1403e806b053e 0x6a020c6130036)) (q (w 0x8ec7d9405d9332 0x246c493885900e2 0x1ae1a7809f1242 0x251c4ab80c70f99) (w 0xca403580d710e6 0x1bc0f88313033a 0x2bf402e809f003e 0x6c2d4834f000a))))))) (q (q (q (q (q (q (w 0xc6423080210cbe 0x7e020815f1bce 0x10400f84611729 0x319c0e485b0803f) (w 0x57c00f80719386 0x20da00fc041000a 0x236c4ab89211f42 0x10600280550c2e)) (q (w 0xdbc1b9802f0051 0x1a2c27f80110a0a 0x462af83c90632 0x24840088069013d) (w 0x24ec46d80f512ae 0x10402a861710ce 0x16a41a780052012 0x185c05340298036))) (q (q (w 0x1401480ad000a 0x7e00f80298036 0x1fac7de83ad1011 0x418c0c086a3018a) (w 0xbe00d8021003e 0x37c034d07f1995 0x1c3c3a785950062 0x18742d4800500de)) (q (w 0x60404f90630d46 0xd3c00d801f0042 0x8c203ec02f0632 0x1b41e48cad0212) (w 0x1c2434c879b01c6 0x16547f487830f4e 0x33406d870f0e9e 0x16a4002802f00fa)))) (q (q (q (w 0x27c83186a30c3a 0x6c00f80210302 0x147078071069e 0x1b6010801f0036) (w 0xcba038c55f1995 0x1fac7de83ad074a 0x274470407da0c6 0x1f74832909e8107)) (q (w 0x42042c8d311a2 0x1f943f387e90fa6 0x1f404180850046 0x1a8c017809f0632) (w 0x16a41a780050302 0x6c010801f20c6 0x1345ff401180da 0x319c31a80b304b6))) (q (q (w 0x418c351807d189e 0x1b4008800b0bb6 0x6c1a78005003e 0x118402e40118042) (w 0x2334010801b1346 0x644077401f800a 0x7c04f806f094a 0x238446883190abe)) (q (w 0xd3c00288b111a6 0x141427f8078803f 0x27c252868b00ca 0x57c71780471046) (w 0x22e46f3855f021e 0x22f446188bb1192 0x6c2d4834f108e 0xbe00881010042))))) (q (q (q (q (w 0x6c2198ccd008d 0x141415940478042 0x9e4099870b1842 0x20f425285950342) (w 0xc644a389270062 0xd41b7806a8063 0xd3c04f831901ae 0x33c4c740358792)) (q (w 0x442d48031006a 0xbc00f834f013e 0x20ba018c01b008e 0x16a40188935006a) (w 0x11c017801f0036 0x6bc19081bc8063 0x32b43158701031a 0x41841e482d7047e))) (q (q (w 0xc406180cd1c5e 0xbc18c8047013e 0x441a78101003e 0x6c0108b650052) (w 0x8fc0fe401f8022 0x44c69280d50e82 0x12944e18291104a 0x238446880e30abe)) (q (w 0x20400288b111a6 0xbe0088101003e 0x4012018c005009d 0x4044e182910226) (w 0x1d406a403582d6 0x20bc0898133045a 0x20400289c30522 0x5fa023c0310202)))) (q (q (q (w 0x285412a80f101ee 0x12940c8880d008e 0x23b449a89190792 0xbc0188319006a) (w 0x4400d80050202 0xa200fc01f0102 0x6c010801f16ca 0xec45840118022)) (q (w 0x28dc630401f800a 0x3d3400f83e50e06 0x230c46486f70d26 0x4400288b51162) (w 0x71c471401f8042 0x152422f85630aca 0x209402584a504f2 0x1446a88e111a2))) (q (q (w 0x444ee809f0b52 0xc641a7801b0042 0xbe09e87cc8053 0x20f403180c708ba) (w 0x21cc4a38957124e 0x444ee809f0cbe 0xa41a7801b0042 0x2443f24035803e)) (q (w 0xee06b805111d2 0x129445f81910fed 0xec41688290fa2 0x27c01480350046) (w 0x6c010801113ba 0xa600f8319069e 0x234454181911005 0x774017403591c2)))))) (q (q (q (q (q (w 0x344431582d705d6 0x87c3e7402f92ae 0xbc01186e50fca 0x30c37b8693006a) (w 0x7c18c8029081e 0x444ee809f000a 0x8e1a7801b0042 0xc6437b8617044d)) (q (w 0x27c0118297003e 0x6c010801113ba 0x4f400c401f869e 0x3400980170806) (w 0x47430b801980ae 0x39a46234023800a 0x6c42c5826d02ae 0x3c411a86f70cb6))) (q (q (w 0x1f1a014c40f0526 0x185c36288130412 0x59c01482970dee 0x44002801f0046) (w 0x7e1a7801b0042 0x7c011d06312b1 0xc00880210036 0x1401b8ad28023)) (q (w 0x20f41e4899a8037 0x9ec0518c66803f 0x15b402f40218162 0x208c01e80368053) (w 0x2d6a017c0050062 0x22fc3c4403182a6 0x4404740358182 0x90406181ea8077)))) (q (q (q (w 0x39fc023c03b007b 0x92a025c005006e 0xdb419b834b028a 0x2094417827f009b) (w 0x208441b883b1052 0x12c00280370022 0x22bc139889e809f 0x22b40248ca3013e)) (q (w 0x4400288951142 0x15e120829a80a3 0x12c02780c300a2 0xc8c46b404b8006) (w 0x46480283670202 0x32ac0f482d706da 0xd840d98097195a 0x324463e83c90abe))) (q (q (w 0x39fc5f48cff17d6 0x76c117811f000a 0x13e443803b0096 0x13a02ec24103d5) (w 0x217a027c003008e 0x2ec08980391ce6 0x18a40d98cac8073 0x208444f88af0abe)) (q (w 0x225c44a88a91142 0x2a202fc011000a 0x324c07f82a10726 0x40c542822f03a6) (w 0x4640228f1c80c7 0x208c3da82eb150e 0x53c66240459186 0x5b46bf81991b1e))))) (q (q (q (q (w 0x1960818a85023e 0xb5c54381851cd5 0xe400a810110a6 0x2bf404b80010206) (w 0xe4c022806503c6 0x2ec054836d073e 0x47c03180970226 0x40c542822f0002)) (q (w 0x56025804f00be 0x1ffc00e81c90fb1 0x22bc2af80290d16 0x228442185a9113e) (w 0x1444b88951152 0x5413181e30022 0x47c031401d809e 0x13c00a80c3003a))) (q (q (w 0x7ca00ac0030096 0x313c11c81130716 0x17200ec0431386 0x76c00e80218042) (w 0x540398005003b 0x22c62740158022 0x40c54280431386 0x2a345a140218042)) (q (w 0x4302014c5291c72 0x39fc648870113fe 0x19cc1b68cff07d2 0x77432d82d71caa) (w 0x78c246845d08c2 0x2c540bf8be90052 0x540ed8251000a 0x452014c03b0056)))) (q (q (q (w 0x32445f587fb1cb2 0x5dc089800519fe 0xa404b8be918fa 0x5401d825103b6) (w 0xa602380031cfe 0xa40028019001d 0xa4039803d002a 0xd94826400f8022)) (q (w 0x4469e80148053 0x7c2528a888057 0x208c0658593105a 0xdc00180870036) (w 0xc2c0f18001000a 0xac0818a85002a 0x26fc735401f801e 0xbac170403983be))) (q (q (w 0x1ebc65583e90f9a 0x2a140ad403b800a 0x3c2432d40478206 0x214c15482ab008e) (w 0x373461181010fee 0x400c01c80e9105a 0x258c37989ff146e 0x11401d87010e06)) (q (w 0x2a41b6839f0726 0x8bc04b81130176 0x7c67a800300c6 0x78c12880010afe) (w 0x40c54280150616 0x15a00fc00f0056 0x3c00f803b8186 0x2aec3c1401f8056))))))))) (q (q (q (q (q (q (q (w 0x164c125863d06da 0x6c25285e720ea 0x20b441e80cb010e 0xbc00c80370006) (w 0x540028251007a 0x40c54280010102 0x3c008801f00e6 0x1f640b28caa801f)) (q (w 0x157c02c81b304c2 0x227c7bd834503d2 0xdc45783c90402 0x225444d800f1042) (w 0x444508005112e 0x27fc3cd90a8802b 0x26469281b30d02 0x12942af812b0262))) (q (q (w 0x78c44f814706c2 0x1ecc4518843002a 0x24c45783c900c2 0x225c44a800f1042) (w 0xb400888a1000a 0x25c1b0889e802b 0x208445783c9002a 0x22840028897112a)) (q (w 0xd4a00ac0030022 0x208401b80931136 0x4400a800f000a 0x27fc03b81bc802b) (w 0x278404f879b1a0a 0x124456827315de 0x1444b88950792 0x97a00cc55f0022)))) (q (q (q (w 0x157c00c866d046e 0xf2402480c3001e 0x440028897112a 0x22bc44f80dd0cea) (w 0x3c00880150006 0x225c0ba800e802b 0x540088895000a 0x1242c780508033)) (q (w 0x4400a80190006 0x20f40fa882c802b 0x540ae81e30a0e 0x1401b881b1076) (w 0xcdc45f8e068033 0x5242ac80e9157a 0x20bc41e801b0792 0x209441188290032))) (q (q (w 0x3c00280371076 0x1b0460983448033 0x23bc500401f8402 0x1294424845d0716) (w 0x7c0f181db091a 0x24c08f82170726 0x22e42af88b5045e 0xae00a88c9001e)) (q (w 0x8043608a8d0689 0x23bc1c58dc4805b 0x11742f98a0101a6 0xbe46488b90abe) (w 0xbc5d38ca70875 0x212401681e3094a 0x22ec45c802b0176 0x8bc049811f116a))))) (q (q (q (q (w 0xae00a800f0032 0x19bc33984d50689 0x12342f98e551b5e 0x2c5410b8393003e) (w 0x216a00fc093023e 0x8941108a0b0052 0x47c01681a9109a 0x23a2014c0bb012e)) (q (w 0x233448288290c0a 0x3c0028028805f 0x42c0c34029802a 0x4ec772865d04fa) (w 0xe7c3f58bbb0716 0xb9c1718142808b 0x1d1c4ed8d230b0e 0x48c2848a1d0e02))) (q (q (w 0xe43f286bf12c6 0x1efc49383c9008a 0x216448d88d110b6 0x282c02287f48073) (w 0xd4442885090abe 0x47c01c81a1094a 0x4941bf80328073 0x69c5cc82e705c6)) (q (w 0x1f442848cc70e62 0x1eb40d484a5008a 0x20c441e882d20fe 0x78c01c88251036) (w 0x47c002802f0052 0x2ec08980970126 0x5400c822f003e 0x60a017c02b001e)))) (q (q (q (w 0x1294674850d0a06 0xa402281e30fce 0x23b4417885f1232 0x47c002802b005e) (w 0x2ec08980970126 0x5400c822f003e 0x2ae41a9401f801e 0x3c00c8093003e)) (q (w 0x22ec01288b88033 0x2d3c48c401f918e 0x62012c933126a 0x660018015007a) (w 0x13f42ac858920fd 0x20f41e481d1157a 0x20ec411801b009a 0xdc0818a850002))) (q (q (w 0xec00a8019000a 0x12ea014c019002a 0xa3c117832f02fa 0x5400c800f0052) (w 0x92441740158006 0x1a342f340198086 0x64018858f17be 0xf441d88251052)) (q (w 0x54039800f0016 0x6600280370022 0xa34010803d0069 0x640818a850002) (w 0x54039800f000a 0x25400e40018022 0x1cc000800f000a 0x1d94000c011002a)))))) (q (q (q (q (q (w 0x1ad407d8170801f 0x200ac1551392 0x1401b80198d62 0x4008831e803b) (w 0xa603d80008043 0x24b4001840512a1 0x1864460894f0492 0xa4010800f0002)) (q (w 0xae4b480008053 0x3374006897d181d 0x33ac3af8cc6801b 0x24b4283891f12a2) (w 0x40158619129e 0x1c03f8c4d03c6 0x5440f6800d0012 0x1e00e80290042))) (q (q (w 0x8343ba8e7d102d 0x1942004ce030492 0x367a3885f0296 0x2e9c04d8e7d0b91) (w 0x3d1c004800d0b1e 0x4002801d1376 0x1c039800b001e 0x388432540078022)) (q (w 0x20bc1348839107a 0x1c41d8823104a 0x1fda004c005006e 0xe0c6ea8fd1214a) (w 0x78c41684a5107a 0x185c41b88290616 0x20ec41188251072 0x1401b8001000e)))) (q (q (q (w 0x185c00040098012 0xf2458d8f8c803b 0x20b441e8e210036 0x208c41d882f04d2) (w 0x20e40048081104a 0x6e0028037000e 0xf2458d879b15dd 0x20f427e882d0ab2)) (q (w 0x20e400d858f0b1a 0xdc41288231076 0x260048081000a 0x6e008801d1151) (w 0x2242014c0550001 0x26ec3b8402b800a 0x24000861701ea 0x6c0048007191e))) (q (q (w 0x328c0f781e2805f 0x1c13488430092 0x1d42018c011115a 0xe2416c82b904ca) (w 0x227c45783c9198e 0x1444b80010062 0x1c13488a3112a 0x444508011115a)) (q (w 0xdb43948e748063 0x78c6ec81551722 0x191c46881f50abe 0x24002884b11c2) (w 0x1a019c00704d2 0x1e8a01ac009141e 0x1a2c54d89bb1cfa 0x323c2d48873124e))))) (q (q (q (q (w 0x9a401a81e30012 0x320201bc031000e 0x9cc1b6880b10c2 0x1401b82bb03a2) (w 0x2401a801f03c6 0xc4019800704d2 0x5c05289048067 0x1c64780330026)) (q (w 0xc401a81e30012 0x33bc73e86da8027 0x5c12b87e6802f 0x9449a83c90c8e) (w 0x323c002801311a6 0x2401a801f03c6 0x3a2a009c031000e 0x5bc6ce401780ce))) (q (q (w 0x2d40a080170dc2 0x220425283c90d16 0x237c437893312ba 0x78c00f8013124a) (w 0x16a40028c8f006a 0xc00380310012 0x5e0088d3d0027 0x1dc43f780b919dd)) (q (w 0x143c50b401f82ee 0x3b2400f83c9070e 0x154015861712ae 0x4013830b03c6) (w 0x240038c8f0026 0xe6c1504025802e 0xe2c6408b5b007e 0x2232013c9bb1572)))) (q (q (q (w 0x22c44648bf31e96 0x200a018c013000a 0x23444708a831baa 0x1f946eb87ce8067) (w 0xd0449340358fea 0x301c1c18a230be6 0xd41c3850f1456 0x39f434980310066)) (q (w 0x26ec0f187a3004e 0x323c0128ab90616 0x5c0098009000a 0x231200bc003000e) (w 0x39f440b816f1b3a 0x24944dd87750296 0x78c1e48003191e 0x231c009830b12ba))) (q (q (w 0x1c480800511be 0x240088017115a 0x72c67784be8027 0x12fa00bc1170166) (w 0x1e8a012c5b117aa 0x9473e88611572 0x2cfc09b40319e8e 0x2cc3d18c81004e)) (q (w 0x2ae40a68b5b1376 0xc47a38001005e 0x24009801100e6 0x2003c005000e) (w 0x225400288971fae 0x256418f40098022 0x2284003889b0002 0x208400d80110012))))))) (q (q (q (q (q (w 0x4e01580098022 0x24bc4ab80ed1241 0xa40098001003a 0x2009c0011c4a) (w 0x33341a2401d8082 0x41c29b805308a6 0x339c11c813b1d46 0x81c602800b023e)) (q (w 0x2e627839f1386 0x4c5918ab90ded 0x4e0038005003a 0x200ec6f71645) (w 0x23bc0fd402780b6 0xae0f188bb1e3a 0xbe470829d017d 0x78c018c61d0729))) (q (q (w 0x123a019c0070302 0x276c10180970856 0x2d9416b8ea107de 0x48c6ad87bf0c6a) (w 0xcc1f083c90fca 0x23f4351802b005e 0x9c0c081e30bb6 0x2400980011572)) (q (w 0xae0018005000e 0x1a441e40198032 0xac4118019104a 0x660098007000a) (w 0x1c55c8959004d 0x75a00cc0130032 0xcbc1a6808d0fc6 0x3ef47ba84d300fa)))) (q (q (q (w 0x2c2ed8b650a7e 0x30144e1839f15b6 0x2ae40048005189e 0x7400c80070026) (w 0x1c0028ab90032 0x47c4dd90068013 0x1c004801b0002 0x2c30b80f48017)) (q (w 0x227a005c0090002 0x418f88af00e2 0x22540028897000e 0x2c00888a10022) (w 0x140c08fee8027 0x66003800b0002 0x236434588fd1ddd 0x157c00c81e30c32))) (q (q (w 0x1442588e111a2 0x2c00980030002 0x7fc7084019800e 0x11843058f7f0c66) (w 0x540b880b3005a 0x137c0c081551bf6 0x2408f8001000a 0x7940224015800e)) (q (w 0x1a2c35a853301f6 0x247c351814b0abe 0x186447a88630eae 0x47c00089bb1a56) (w 0x24001801503c6 0x76003800b0026 0x232445c88ef074d 0x216a013c1e3108e))))) (q (q (q (q (w 0x2d94809402b9376 0xac0a58e3305f2 0x1a8c013803100e2 0x16a42ed906311fa) (w 0x78c08f8019003a 0x4c0048003002a 0x203200cc0070016 0x13ac61181191b3e)) (q (w 0x1bcc51189ff146e 0x10846cb87010e06 0x119467384910f82 0x7625286db10be) (w 0x38cc17c8b651e21 0x3cdc2ed801d0296 0x22ec46989351232 0xc00a81e30032))) (q (q (w 0x240058001000a 0x4e0038013023e 0x8455c801501cd 0x3e009800f000e) (w 0x2e4232848b02c5 0x204c3b881970ace 0x3d400f89571242 0x400286930c2e)) (q (w 0x78c00d8029023e 0x24009800f13ba 0xb2437b4015800e 0x1c0098001002a) (w 0x8c00940018006 0x60008007001e 0x34679817b19a5 0x6d473e8861108a)))) (q (w 0xe7a38025002e 0x1cc00180950015 0x1400380090002 0x22) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h80 h95 h103 h117 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3945 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,Z787,(R u98 (R u65 Z1689 65) 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨(R Z270 u2 2),Z4023,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1023,(R u98 Z1949 98),Z3317⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,Z1222,Z2226,Z3614⟩,⟨(R Z612 u80 80),Z1407,(R u40 Z2446 40),Z3840⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z859 65) 82),Z1746,(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z317,Z4041,Z317,Z317⟩,(R u82 Z1103 82),Z2067,Z3412⟩,⟨⟨Z518,(R Z4129 u109 109),Z518,Z518⟩,Z1260,Z2250,Z3663⟩,⟨Z634,Z1432,(R u98 (R u82 Z2577 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u103 Z345 103),(R Z4059 u93 93),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1142 55),(R u34 Z2128 34),Z3465⟩,⟨⟨Z544,(R Z4148 u121 121),Z544,Z544⟩,(R u82 Z1323 82),Z2270,Z3741⟩,⟨Z703,Z1500,Z2624,Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4002,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z971 18),(R u117 (R u103 Z1881 103) 117),Z3087⟩,⟨⟨(R u1 Z411 1),(R Z4078 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2174,Z3559⟩,⟨Z565,Z1381,Z2333,Z3793⟩,⟨(R (R Z750 u31 31) u47 47),Z1617,Z2681,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,(R u34 Z1719 34),(R Z2776 u53 53)⟩,⟨⟨Z282,Z4027,Z282,Z282⟩,(R u117 Z1053 117),(R (R (R u103 Z2006 103) u104 104) u111 111),Z3323⟩,⟨⟨Z488,Z4115,Z488,Z488⟩,Z1226,Z2230,Z3619⟩,⟨(R Z616 u80 80),Z1414,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z890 18),(R u103 Z1777 103),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨(R u103 Z330 103),Z4046,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1114 82),Z2083,Z3432⟩,⟨⟨Z524,Z4133,Z524,Z524⟩,Z1288,Z2255,Z3691⟩,⟨Z645,Z1438,Z2594,Z3895⟩⟩,⟨⟨⟨Z161,(R Z3986 u93 93),Z161,Z161⟩,Z948,(R u40 (R u34 Z1812 34) 40),Z2968⟩,⟨⟨Z356,(R (R Z4064 u93 93) u126 126),Z356,Z356⟩,Z1158,(R u34 Z2137 34),Z3491⟩,⟨⟨Z548,(R Z4152 u126 126),Z548,Z548⟩,(R u82 Z1331 82),Z2274,Z3759⟩,⟨Z716,Z1504,(R (R Z2642 u119 119) u123 123),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),(R Z4084 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,(R (R Z2195 u47 47) u59 59),Z3574⟩,⟨Z589,(R (R Z1392 u95 95) u123 123),Z2341,Z3810⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2696,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,Z795,(R u98 Z1732 98),Z2795⟩,⟨⟨Z293,Z4032,Z293,Z293⟩,Z1076,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3331⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1231,Z2235,Z3635⟩,⟨Z622,Z1423,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3973,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),Z1781,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z334,(R Z4050 u93 93),Z334,Z334⟩,(R u82 Z1121 82),(R Z2112 u109 109),Z3445⟩,⟨⟨Z530,(R Z4138 u121 121),Z530,Z530⟩,(R u18 Z1297 18),Z2259,Z3719⟩,⟨(R (R Z669 u93 93) u109 109),Z1444,(R u55 Z2600 55),Z3900⟩⟩,⟨⟨⟨Z184,Z3991,Z184,Z184⟩,Z960,(R u98 Z1828 98),Z2977⟩,⟨⟨Z391,(R Z4069 u109 109),Z391,Z391⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3505⟩,⟨⟨Z555,(R Z4157 u126 126),Z555,Z555⟩,Z1344,(R (R Z2297 u47 47) u61 61),Z3764⟩,⟨(R Z720 u80 80),Z1513,Z2647,Z3919⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1000 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4090,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,Z2211,Z3582⟩,⟨Z594,Z1398,Z2355,Z3818⟩,⟨Z779,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u117 Z2732 117),(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3960 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z302,Z4036,Z302,Z302⟩,(R u18 Z1088 18),(R u40 Z2029 40),Z3339⟩,⟨⟨Z512,(R Z4124 u109 109),Z512,Z512⟩,Z1248,Z2241,Z3642⟩,⟨Z630,Z1427,(R u34 (R u18 Z2551 18) 34),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z912 82),Z1792,Z2922⟩,⟨⟨(R u103 Z341 103),(R (R Z4055 u93 93) u109 109),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3458⟩,⟨⟨Z539,Z4142,Z539,Z539⟩,(R u18 Z1306 18),Z2266,Z3733⟩,⟨Z675,(R (R Z1469 u31 31) u61 61),(R u55 Z2607 55),Z3904⟩⟩,⟨⟨⟨Z194,(R Z3997 u109 109),Z194,Z194⟩,Z964,(R u98 Z1841 98),Z3007⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4073,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1184,(R u98 Z2160 98),Z3539⟩,⟨⟨Z559,(R Z4165 u121 121),Z559,Z559⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3771⟩,⟨Z724,Z1540,Z2670,Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4018 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1010 82),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4096,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨Z605,Z1402,(R (R Z2378 u109 109) u126 126),Z3825⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R u125 (R u117 Z2743 117) 125),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3946,(R u1 Z12 1),(R u1 Z12 1)⟩,Z788,(R u98 (R u65 Z1692 65) 98),Z2753⟩,⟨⟨Z275,(R Z4024 u109 109),Z275,Z275⟩,Z1025,(R Z1955 u104 104),Z3318⟩,⟨⟨Z459,(R Z4101 u126 126),Z459,Z459⟩,Z1223,Z2227,Z3615⟩,⟨(R Z613 u80 80),Z1411,Z2448,Z3841⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3965 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z862 65) 82),Z1754,(R u55 Z2863 55)⟩,⟨⟨(R Z323 u39 39),Z4042,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1107 82),Z2070,Z3415⟩,⟨⟨Z519,(R (R Z4130 u109 109) u121 121),Z519,Z519⟩,Z1264,Z2252,Z3665⟩,⟨Z637,Z1433,(R u98 (R u82 Z2583 82) 98),Z3878⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,Z926,(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u103 Z346 103),(R Z4061 u93 93),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u55 Z1145 55),(R u34 Z2131 34),Z3467⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,(R u82 Z1325 82),Z2271,Z3745⟩,⟨Z705,Z1501,Z2630,Z3911⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4005,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R u103 Z1882 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R (R Z2191 u47 47) u59 59),Z3560⟩,⟨Z569,(R Z1388 u95 95),Z2335,Z3794⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z1628 u31 31) u64 64),Z2682,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3951 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z792,(R u34 (R Z1729 u2 2) 34),(R u117 Z2782 117)⟩,⟨⟨Z287,Z4028,Z287,Z287⟩,(R u117 Z1059 117),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3325⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1227,Z2231,Z3620⟩,⟨(R Z617 u80 80),Z1415,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3970,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),(R u103 Z1778 103),Z2898⟩,⟨⟨Z331,(R Z4047 u121 121),Z331,Z331⟩,(R u82 Z1115 82),Z2086,Z3434⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R u18 Z1290 18),Z2256,Z3697⟩,⟨Z646,Z1439,(R u55 Z2595 55),Z3896⟩⟩,⟨⟨⟨Z172,Z3987,Z172,Z172⟩,Z950,(R u34 Z1813 34),Z2969⟩,⟨⟨Z380,Z4065,Z380,Z380⟩,Z1161,(R u98 Z2145 98),Z3493⟩,⟨⟨Z550,Z4154,Z550,Z550⟩,(R u82 Z1332 82),Z2275,Z3760⟩,⟨Z717,Z1507,(R Z2643 u119 119),Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4011 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),(R u34 Z1910 34),Z3117⟩,⟨⟨(R u1 Z424 1),Z4085,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1202,(R (R Z2196 u47 47) u59 59),Z3575⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),Z2343,Z3813⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1643,Z2697,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3957,(R u65 Z30 65),(R u65 Z30 65)⟩,Z796,(R u98 Z1735 98),(R Z2805 u126 126)⟩,⟨⟨(R Z296 u66 66),(R Z4033 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),(R u40 Z2025 40),Z3333⟩,⟨⟨Z501,(R Z4121 u121 121),Z501,Z501⟩,Z1234,Z2236,Z3637⟩,⟨Z624,Z1424,Z2488,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R u103 Z1789 103),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u103 Z335 103),(R Z4051 u93 93),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1126,(R (R Z2115 u109 109) u121 121),Z3451⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,(R u18 Z1299 18),Z2261,Z3722⟩,⟨(R (R Z670 u93 93) u109 109),Z1446,(R u55 Z2601 55),Z3901⟩⟩,⟨⟨⟨Z185,Z3992,Z185,Z185⟩,Z961,(R u98 Z1829 98),Z2978⟩,⟨⟨(R Z400 u80 80),Z4070,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3521⟩,⟨⟨Z556,(R Z4162 u121 121),Z556,Z556⟩,Z1349,(R (R Z2299 u47 47) u61 61),Z3765⟩,⟨(R Z721 u80 80),Z1515,Z2652,Z3920⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4015 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1007 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4091,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨Z599,Z1399,Z2368,Z3820⟩,⟨Z780,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u125 (R u117 Z2734 117) 125),Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3961,Z88,Z88⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨Z305,Z4037,Z305,Z305⟩,(R u18 Z1089 18),(R u40 Z2031 40),Z3341⟩,⟨⟨Z513,(R Z4125 u109 109),Z513,Z513⟩,Z1251,Z2242,Z3644⟩,⟨Z631,Z1428,(R u34 (R u18 Z2557 18) 34),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z914 82),Z1796,Z2932⟩,⟨⟨(R u103 Z342 103),(R Z4056 u93 93),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1135,(R u34 Z2122 34),Z3460⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,(R u82 Z1316 82),Z2267,Z3735⟩,⟨Z694,(R (R Z1470 u31 31) u61 61),(R u55 Z2613 55),Z3905⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3998 u109 109),(R u1 Z195 1),(R u1 Z195 1)⟩,Z966,(R Z1850 u104 104),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4075,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1187,(R u98 Z2161 98),Z3540⟩,⟨⟨Z560,(R (R Z4166 u121 121) u126 126),Z560,Z560⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3773⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1548 u93 93) u126 126),Z2678,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4019,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4097 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z606,Z1403,(R (R Z2379 u109 109) u126 126),Z3833⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R u125 (R u117 Z2744 117) 125),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3947,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z789,(R u98 (R u65 Z1694 65) 98),Z2767⟩,⟨⟨Z276,Z4025,Z276,Z276⟩,Z1037,(R u103 Z1997 103),Z3319⟩,⟨⟨(R Z484 u2 2),(R Z4102 u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,Z2228,Z3616⟩,⟨(R Z614 u80 80),Z1412,(R u40 Z2453 40),Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3966,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z864 65) 82),Z1766,(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,(R u82 Z1109 82),Z2076,Z3417⟩,⟨⟨Z521,(R Z4131 u109 109),Z521,Z521⟩,(R Z1282 u93 93),Z2253,Z3670⟩,⟨Z638,Z1436,(R u98 (R u82 Z2586 82) 98),Z3879⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,Z934,(R u40 (R u34 Z1810 34) 40),Z2965⟩,⟨⟨Z347,(R (R Z4062 u93 93) u121 121),Z347,Z347⟩,(R u55 Z1148 55),(R u34 Z2132 34),Z3488⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,(R u82 Z1328 82),Z2272,Z3756⟩,⟨Z714,Z1502,Z2636,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4006,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),(R u117 (R u103 Z1894 103) 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4082,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,(R Z2192 u47 47),Z3561⟩,⟨Z575,(R (R Z1389 u95 95) u123 123),Z2337,Z3799⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1629 u31 31) u64 64),Z2690,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z793,(R u98 Z1730 98),(R u117 Z2783 117)⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,(R u117 Z1065 117),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3327⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,Z1228,Z2232,Z3632⟩,⟨Z618,Z1418,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3971 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z901 82),(R u103 Z1779 103),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,(R u82 Z1119 82),Z2094,Z3437⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R u18 Z1293 18),Z2257,Z3716⟩,⟨(R (R Z667 u93 93) u109 109),Z1440,Z2597,Z3897⟩⟩,⟨⟨⟨Z175,Z3988,Z175,Z175⟩,Z951,(R u34 Z1815 34),Z2971⟩,⟨⟨Z382,Z4066,Z382,Z382⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3495⟩,⟨⟨Z551,(R Z4155 u121 121),Z551,Z551⟩,(R u82 Z1334 82),Z2283,Z3762⟩,⟨(R Z718 u80 80),Z1509,(R (R Z2645 u119 119) u123 123),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4012 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4086,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1205,Z2200,Z3578⟩,⟨Z591,Z1394,Z2345,Z3816⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1653 u80 80) u95 95),Z2699,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3958 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,(R u98 Z1736 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z298 u66 66),(R Z4034 u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R u40 Z2026 40),Z3335⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,Z2239,Z3639⟩,⟨Z626,Z1425,(R Z2511 u53 53),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z909 82),(R u103 Z1790 103),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u103 Z336 103),(R Z4052 u93 93),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1129,(R (R Z2116 u109 109) u121 121),Z3452⟩,⟨⟨Z532,(R Z4140 u126 126),Z532,Z532⟩,(R u18 Z1302 18),Z2262,Z3724⟩,⟨Z671,Z1452,Z2604,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3995,(R Z190 u66 66),(R Z190 u66 66)⟩,Z962,(R u98 Z1839 98),Z2989⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4071,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3524⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3767⟩,⟨Z722,Z1516,Z2655,Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4016 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1008 82),(R u34 Z1922 34),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R Z2218 u111 111),Z3591⟩,⟨Z600,Z1400,Z2370,Z3821⟩,⟨Z781,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u125 (R u117 Z2735 117) 125),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3962,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2859⟩,⟨⟨Z308,Z4039,Z308,Z308⟩,(R u18 Z1094 18),(R u40 (R Z2034 u39 39) 40),Z3375⟩,⟨⟨Z515,(R Z4126 u109 109),Z515,Z515⟩,Z1256,Z2243,Z3651⟩,⟨Z632,Z1429,(R u34 (R u18 Z2560 18) 34),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R Z916 u66 66) 82),Z1799,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z343,(R Z4057 u93 93),Z343,Z343⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3462⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,(R u82 Z1319 82),Z2268,Z3737⟩,⟨Z695,(R (R Z1471 u31 31) u61 61),(R Z2618 u59 59),Z3907⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3999,(R u1 Z200 1),(R u1 Z200 1)⟩,Z967,Z1852,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z406,(R Z4076 u121 121),Z406,Z406⟩,Z1190,Z2166,Z3546⟩,⟨⟨Z562,(R Z4167 u126 126),Z562,Z562⟩,Z1370,Z2331,Z3774⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1551 u93 93) u126 126),Z2679,Z3925⟩⟩,⟨⟨⟨Z249,Z4020,Z249,Z249⟩,(R u82 Z1012 82),(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4098 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,Z2223,Z3596⟩,⟨Z607,Z1404,(R (R Z2380 u109 109) u126 126),Z3835⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R u117 Z2745 117),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3948,(R u65 Z24 65),(R u65 Z24 65)⟩,Z790,(R u98 (R u65 Z1695 65) 98),Z2773⟩,⟨⟨Z277,Z4026,Z277,Z277⟩,(R Z1046 u53 53),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3321⟩,⟨⟨Z486,(R Z4114 u109 109),Z486,Z486⟩,Z1225,Z2229,Z3618⟩,⟨Z615,Z1413,(R (R Z2458 u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z866 65) 82),(R Z1769 u39 39),(R u55 Z2866 55)⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,(R u82 Z1113 82),Z2080,Z3424⟩,⟨⟨Z522,(R (R Z4132 u109 109) u126 126),Z522,Z522⟩,(R (R Z1286 u93 93) u121 121),Z2254,Z3690⟩,⟨Z639,Z1437,(R u98 (R u82 Z2587 82) 98),Z3881⟩⟩,⟨⟨⟨Z159,(R Z3985 u93 93),Z159,Z159⟩,Z940,(R u40 (R u34 Z1811 34) 40),Z2966⟩,⟨⟨Z353,(R Z4063 u93 93),Z353,Z353⟩,(R Z1150 u31 31),(R u34 Z2135 34),Z3489⟩,⟨⟨Z547,(R Z4151 u126 126),Z547,Z547⟩,(R u82 Z1329 82),Z2273,Z3758⟩,⟨Z715,Z1503,(R (R Z2641 u119 119) u123 123),Z3914⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z983 18),Z1905,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4083 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,(R (R Z2193 u47 47) u59 59),Z3572⟩,⟨Z588,(R (R Z1390 u95 95) u123 123),Z2339,Z3800⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2691,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,Z794,(R u98 Z1731 98),(R u117 Z2789 117)⟩,⟨⟨Z289,(R Z4031 u121 121),Z289,Z289⟩,(R Z1070 u93 93),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3328⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1229,Z2233,Z3633⟩,⟨Z621,Z1421,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3972,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z903 82),Z1780,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z333 103),(R Z4049 u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1120 82),(R (R Z2111 u109 109) u121 121),Z3439⟩,⟨⟨Z529,Z4137,Z529,Z529⟩,(R u18 Z1296 18),Z2258,Z3718⟩,⟨(R (R Z668 u93 93) u109 109),Z1442,Z2598,Z3899⟩⟩,⟨⟨⟨Z176,Z3990,Z176,Z176⟩,Z952,(R u98 Z1827 98),Z2972⟩,⟨⟨Z385,Z4068,Z385,Z385⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3496⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1341,Z2285,Z3763⟩,⟨(R Z719 u80 80),Z1510,(R (R Z2646 u119 119) u123 123),Z3918⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2205,Z3579⟩,⟨Z593,Z1395,Z2351,Z3817⟩,⟨Z778,(R (R Z1654 u95 95) u128 128),(R u125 (R u117 Z2731 117) 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,Z830,(R u98 Z1737 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z300,Z4035,Z300,Z300⟩,(R u18 Z1083 18),(R u40 Z2028 40),Z3337⟩,⟨⟨(R Z510 u66 66),(R Z4123 u126 126),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1242,Z2240,Z3641⟩,⟨Z628,Z1426,(R Z2538 u121 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3977,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z910 82),(R u103 Z1791 103),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z340,(R Z4054 u93 93),Z340,Z340⟩,Z1130,Z2117,Z3456⟩,⟨⟨Z536,Z4141,Z536,Z536⟩,(R u18 Z1303 18),Z2265,Z3726⟩,⟨Z674,Z1455,(R u55 Z2606 55),Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3996,(R Z191 u66 66),(R Z191 u66 66)⟩,Z963,(R u98 Z1840 98),Z2991⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4072,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1182,(R u98 Z2158 98),Z3525⟩,⟨⟨Z558,(R Z4164 u126 126),Z558,Z558⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3769⟩,⟨(R Z723 u80 80),Z1538,Z2656,Z3922⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4017,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1009 82),(R u34 Z1924 34),Z3196⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3593⟩,⟨Z601,Z1401,(R (R Z2376 u109 109) u126 126),Z3823⟩,⟨Z782,Z1659,(R u117 Z2736 117),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3963,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R u55 Z2860 55)⟩,⟨⟨Z314,(R Z4040 u109 109),Z314,Z314⟩,(R u18 Z1095 18),Z2064,Z3385⟩,⟨⟨Z517,(R Z4127 u109 109),Z517,Z517⟩,Z1259,Z2247,Z3661⟩,⟨Z633,Z1430,(R u34 (R u18 Z2561 18) 34),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R u40 (R u34 Z1800 34) 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u103 Z344 103),(R Z4058 u93 93),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1139 55),(R u34 Z2126 34),Z3463⟩,⟨⟨Z543,(R Z4147 u121 121),Z543,Z543⟩,(R u82 Z1322 82),Z2269,Z3739⟩,⟨Z702,(R (R Z1473 u31 31) u61 61),Z2623,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,(R (R Z1875 u39 39) u53 53),Z3071⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2170,Z3553⟩,⟨Z564,Z1375,Z2332,Z3784⟩,⟨(R (R Z749 u31 31) u47 47),Z1606,Z2680,Z3926⟩⟩,⟨⟨⟨Z262,Z4021,Z262,Z262⟩,Z1021,(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4099,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2224,Z3613⟩,⟨Z611,Z1406,Z2435,Z3837⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R u125 (R u117 Z2746 117) 125),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
