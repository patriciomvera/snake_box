import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 106113677910173) (lf 1859779) (lf 64329148424243)) (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749927) (lf 13893189774) (lf 3383707)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 66526963769369) (lf 3457359)) (node (lf 1286173) (lf 66524279136297) (lf 860261) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 123708011454617) (lf 127007486189767) (lf 16712114389)) (node (node (lf 96216999387275) (lf 16107044931) (lf 96216999387275) (lf 96216999387275)) (lf 1053936882281627786) (lf 7584096273) (lf 3178789)) (node (lf 47830836371463) (lf 8855301943827497287824) (lf 136903761928345) (lf 3375457)) (node (lf 6936696433977169445004) (lf 9150449853405433594008) (lf 15504007367) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 105565330604086) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 15638012103) (lf 1693419988130267192)) (node (node (lf 7600770206283894702214) (lf 14362124374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8707709976289488486540) (lf 5973385237) (lf 3277107)) (node (lf 118208171532423) (lf 7852171315) (lf 53332555702301) (lf 3342697)) (node (lf 88521357615255) (lf 11658617006051033448476) (lf 8855486620552901755048) (lf 13087506460))) (node (node (node (lf 80396297311661228071944203) (lf 14362001466) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96218610196615) (lf 15772246155) (lf 16376496348)) (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 26941189365777) (lf 1540279456911474710) (lf 3473729)) (node (lf 7969822190145161560200) (lf 16443154581) (lf 1843297) (lf 3187075)) (node (lf 53328528793625) (lf 106115557171377) (lf 16175177933) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 1679561) (lf 16443662515)) (node (node (lf 17043571204103) (lf 136352327729216) (lf 17043571204103) (lf 17043571204103)) (lf 15637881001) (lf 7583948877) (lf 3293463)) (node (lf 954848893111279762) (lf 132503030849681) (lf 119311441764505) (lf 3195219)) (node (lf 85837127663781805736280076) (lf 106115288719541) (lf 1941733) (lf 128652524994576))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (lf 8265006124671624773776) (lf 118211393151111) (lf 2040039)) (node (node (lf 113809185431687) (lf 16643981379) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 14430150867) (lf 3326245)) (node (lf 87421443301523) (lf 32439284424723) (lf 9150593986187843141784) (lf 3539297)) (node (lf 8117414155484147122316) (lf 4094124075) (lf 1908841) (lf 15369175064))) (node (node (node (lf 110511187370119) (lf 117659958689846) (lf 110511187370119) (lf 110511187370119)) (lf 1876137) (lf 15638012041) (lf 16712114361)) (node (node (lf 97317584773263) (lf 131955757547606) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899417102) (lf 14564368595) (lf 3408183)) (node (lf 7896026205551422750854) (lf 4094074901) (lf 1843421) (lf 3457393)) (node (lf 720663361889681550) (lf 12953559213) (lf 130307900334283) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 15435874362) (lf 10403045515) (lf 10403045515)) (lf 127005338427527) (lf 893005) (lf 134156258083004)) (node (node (lf 82814444134824463330082835) (lf 16242221170) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 14564384979) (lf 3178821)) (node (lf 32437673631771) (lf 31339772796951) (lf 123709823844512) (lf 3383707)) (node (lf 18143888220177) (lf 106115490054320) (lf 1974385) (lf 15369224222)))) (node (node (node (node (lf 1335435) (lf 15436374118) (lf 1335435) (lf 1335435)) (lf 88521223381137) (lf 1876181) (lf 16309182643)) (node (node (lf 25840603750411) (lf 14362894422) (lf 25840603750411) (lf 25840603750411)) (lf 58827831894059) (lf 5302198289) (lf 3244315)) (node (lf 17044108140563) (lf 106114751733905) (lf 136903762043081) (lf 3359063)) (node (lf 103914386186389) (lf 106115288703129) (lf 1612345848116297798) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 123156980039726) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 598087) (lf 1990871)) (node (node (lf 96217938911371) (lf 13825253454) (lf 96217938911371) (lf 96217938911371)) (lf 12684992683) (lf 14430134419) (lf 3162411)) (node (lf 100615985504407) (lf 133602945179827) (lf 14161633435) (lf 3342691)) (node (lf 18144022454287) (lf 3959775259) (lf 108807456308923179341512744) (lf 133051108442136))) (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 1026919682631073954) (lf 12175328511995280900106) (lf 1121530463204868280)) (node (node (lf 792721505079378060) (lf 15369764960) (lf 792721505079378060) (lf 792721505079378060)) (lf 792729753094504590) (lf 14832836821) (lf 3522871)) (node (lf 84122774184073) (lf 12685058227) (lf 1810637) (lf 3309941)) (node (lf 87421510402190) (lf 864795044384964764) (lf 129758144512170) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 16643981370) (lf 13624369291) (lf 13624369291)) (lf 3825541159) (lf 13758980237) (lf 3285391)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 1777753) (lf 3293509)) (node (lf 87421711769747) (lf 1396146674501730326) (lf 123709823844512) (lf 10939924496)) (node (lf 53328528777233) (lf 1597507) (lf 16175169768) (lf 133051511095326)))) (node (node (node (node (lf 873787397950750854) (lf 16107462768) (lf 873787397950750854) (lf 873787397950750854)) (lf 123705863938193) (lf 56630151012359) (lf 13724904574675183108148)) (node (node (lf 43432789794823) (lf 15435874371) (lf 43432789794823) (lf 43432789794823)) (lf 129204227498123) (lf 7584096333) (lf 3440927)) (node (lf 30238650327059) (lf 7084346957107568115856) (lf 136903762026649) (lf 3539287)) (node (lf 103914654638229) (lf 136902151184553) (lf 15638257891) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 1466531) (lf 860233) (lf 1761463)) (node (node (lf 113810124955783) (lf 131955220676686) (lf 113810124955783) (lf 113810124955783)) (lf 15906250925) (lf 6241820755) (lf 3457327)) (node (lf 100615985488019) (lf 1089971177395601554) (lf 14765605018) (lf 3506535)) (node (lf 1288047087694594070) (lf 35738222026781) (lf 136905372803273) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 12885426234) (lf 1812062219) (lf 1812062219)) (lf 30239724199943) (lf 13758980235) (lf 207815348928570)) (node (node (lf 1812111379) (lf 133055940280416) (lf 1812111379) (lf 1812111379)) (lf 96768768655502) (lf 14832803989) (lf 3350935)) (node (lf 7969714099905612644488) (lf 12416622741) (lf 123709890863261) (lf 3424633)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 16175177963) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 1695823) (lf 3449251)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 66526426882121) (lf 3244363)) (node (lf 10537361547) (lf 66524279136309) (lf 133606435250403) (lf 105562780467216)) (node (lf 53330676293657) (lf 811075) (lf 1990771) (lf 475171))))) (node (node (node (node (node (lf 155659) (lf 1597603) (lf 155659) (lf 155659)) (lf 123705863954589) (lf 11953940565911115726914) (lf 7718199347)) (node (node (lf 918828892453707914) (lf 128655746220096) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416589993) (lf 13893157006) (lf 3391755)) (node (lf 46731190542357) (lf 132503030849705) (lf 103971162662587912732344344) (lf 3490127)) (node (lf 33537051025429) (lf 66524279136281) (lf 958565) (lf 123154966773776))) (node (node (node (lf 1543626759) (lf 100067235512366) (lf 1543626759) (lf 1543626759)) (lf 123708011454609) (lf 113812943986823) (lf 16712114357)) (node (node (lf 113809185431691) (lf 16107724912) (lf 113809185431691) (lf 113809185431691)) (lf 1053937981793255562) (lf 1728595) (lf 3195173)) (node (lf 47832447049751) (lf 8855301943827363070096) (lf 9150593986187843240136) (lf 3440993)) (node (lf 8117288054694580748428) (lf 9150418326558640242840) (lf 15504007335) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 1482915) (lf 13490512009) (lf 1693419988130136120)) (node (node (lf 7600842263877932630150) (lf 15369683030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 7852499029) (lf 3309875)) (node (lf 7896026205551489900690) (lf 4094107701) (lf 1567303803253391388) (lf 3285391)) (node (lf 88521357615247) (lf 106115557138589) (lf 9150634525732254580904) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 15033172026) (lf 9597722763) (lf 9597722763)) (lf 127005338443943) (lf 8634004080183119200394) (lf 16376496316)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 62125695688749) (lf 1540279456911376406) (lf 3506497)) (node (lf 1269787) (lf 9002857885867424759956) (lf 1585320401323098144) (lf 3219847)) (node (lf 35736342749201) (lf 106115557171361) (lf 16175177901) (lf 113260301500446)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 106113677910161) (lf 1745097) (lf 134706483716307)) (node (node (lf 25840603766799) (lf 13825065027) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 5302231057) (lf 3424537)) (node (lf 954862087250813074) (lf 106114751766673) (lf 123709622509769) (lf 3277139)) (node (lf 103914654638235) (lf 106115288719529) (lf 2007269) (lf 131951059927056))) (node (node (node (lf 4764917767) (lf 13087653934) (lf 4764917767) (lf 4764917767)) (lf 8265006124671490523280) (lf 127007486173319) (lf 2040023)) (node (node (lf 96217938927759) (lf 16644595832) (lf 96217938927759) (lf 96217938927759)) (lf 3288702989) (lf 16309199059) (lf 3162407)) (node (lf 100615582834835) (lf 63225878470707) (lf 14832787659) (lf 3162467)) (node (lf 8117414157133615890572) (lf 4094124059) (lf 66528037642343) (lf 126454038577176))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 1482925) (lf 1044953874296258696) (lf 16712016057)) (node (node (lf 97316510998665) (lf 133055269191766) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899384334) (lf 14832804051) (lf 3424567)) (node (lf 1253401) (lf 7852236853) (lf 15101304989) (lf 3482023)) (node (lf 87971601793174) (lf 12953559197) (lf 130307900334251) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 15704342586) (lf 11476787339) (lf 11476787339)) (lf 8486322024707362447522) (lf 630797) (lf 3162371)) (node (node (lf 10134659219) (lf 16643981413) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 14430134423) (lf 3195205)) (node (lf 32437673615379) (lf 30239992635415) (lf 123709823844512) (lf 83572547584016)) (node (lf 35736342732825) (lf 106115490054304) (lf 7584161841) (lf 126454441230366)))) (node (node (node (node (lf 1597579) (lf 15704342563) (lf 1597579) (lf 1597579)) (lf 106113677893785) (lf 1026937276964864194) (lf 1099011914909499570)) (node (node (lf 43432789794827) (lf 15033172035) (lf 43432789794827) (lf 43432789794827)) (lf 90068884532266470469812234) (lf 7584096335) (lf 3391773)) (node (lf 30238650343447) (lf 132504104607913) (lf 119311441666201) (lf 3424599)) (node (lf 121506572230805) (lf 136902151184565) (lf 1612345848116297766) (lf 86871619387416))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 811043) (lf 7047028807) (lf 1990839)) (node (node (lf 113810124955787) (lf 15369617486) (lf 113810124955787) (lf 113810124955787)) (lf 15906218155) (lf 16309182611) (lf 3359023)) (node (lf 118208171548823) (lf 133602810945683) (lf 14765670602) (lf 3359079)) (node (lf 17044242358287) (lf 11584825526706189451290) (lf 108807751488355205353373736) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 131953610063926) (lf 900812294115631238) (lf 900812294115631238)) (lf 1368103) (lf 13893214411) (lf 942187)) (node (node (lf 792721505079378056) (lf 126458870415456) (lf 792721505079378056) (lf 792721505079378056)) (lf 96768768688294) (lf 16443449557) (lf 3391803)) (node (lf 101715094462613) (lf 12148170901) (lf 1810589) (lf 3342709)) (node (lf 1318945) (lf 1581121) (lf 129758144315562) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 2751782921) (lf 15906611405) (lf 3293443)) (node (node (lf 10403111059) (lf 133056342933606) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 66526426882133) (lf 3342661)) (node (lf 87421711769739) (lf 1396146124410372118) (lf 1859683) (lf 95667175669776)) (node (lf 53330676293661) (lf 581699) (lf 132506990739632) (lf 136350046027806)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 123708011454621) (lf 98530627489893313900199942) (lf 16712114419)) (node (node (lf 43433863536647) (lf 15436636262) (lf 43433863536647) (lf 43433863536647)) (lf 129204361715851) (lf 6510190609) (lf 3473695)) (node (lf 47830836371475) (lf 8855301943827497320616) (lf 136904298930377) (lf 3211609)) (node (lf 121508719763613) (lf 136902151184537) (lf 15638257863) (lf 10201022488))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 1859747) (lf 598025) (lf 1117025763931635894)) (node (node (lf 113811198697607) (lf 133054732320846) (lf 113811198697607) (lf 113811198697607)) (lf 12684992653) (lf 7852433491) (lf 3506479)) (node (lf 118208171532435) (lf 1482805) (lf 14094516378) (lf 3539303)) (node (lf 1288047087694594062) (lf 33539064438813) (lf 136905372803241) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 548922) (lf 2885804043) (lf 2885804043)) (lf 56628540203047) (lf 15772278987) (lf 16443613405)) (node (node (lf 3422724115) (lf 136354475212896) (lf 3422724115) (lf 3422724115)) (lf 96218677297294) (lf 1761367) (lf 3375425)) (node (lf 7969822190145161576596) (lf 16443187381) (lf 15101304989) (lf 3449251)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 132507057873101) (lf 10603675678))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 1504245711217672206) (lf 3482023)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 66526426882073) (lf 3342667)) (node (lf 10671579283) (lf 35737953558569) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 53330676293649) (lf 1630403) (lf 7852679267) (lf 1335354))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825761358) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 1646787) (lf 16443662563)) (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 11879653513) (lf 113813011087502) (lf 3391763)) (node (lf 86321931657363) (lf 106114751783057) (lf 123709622509781) (lf 3539279)) (node (lf 51131384569877) (lf 66524816023605) (lf 1876195) (lf 15369109520))) (node (node (node (lf 2617368583) (lf 11677417518) (lf 2617368583) (lf 2617368583)) (lf 8264866511433774596240) (lf 118210990497927) (lf 9150688575524852891828)) (node (node (lf 87420906365063) (lf 16241279043) (lf 87420906365063) (lf 87420906365063)) (lf 3288703019) (lf 12470512451469814947906) (lf 3260709)) (node (lf 47832446984199) (lf 1466419) (lf 9150593986187843240088) (lf 3490145)) (node (lf 8117414157133615939732) (lf 33539064487963) (lf 15503777959) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 15638143177) (lf 1693419987324829752)) (node (node (lf 1140973581) (lf 126458199326806) (lf 1140973581) (lf 1140973581)) (lf 26941189349415) (lf 6241820693) (lf 3326259)) (node (lf 7896026202252887867526) (lf 3825639445) (lf 15101305045) (lf 3375473)) (node (lf 87421577519247) (lf 12953559221) (lf 9150666052578913616040) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 827450) (lf 10403029131) (lf 10403029131)) (lf 100617059360903) (lf 630859) (lf 16376365244)) (node (node (lf 5570256915) (lf 16108003440) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 1540278906820018198) (lf 3522881)) (node (lf 17044376608787) (lf 1499191) (lf 123709890961569) (lf 3342715)) (node (lf 53328528793617) (lf 106115557105825) (lf 15906480301) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 123705863954577) (lf 1745101) (lf 134706483585203)) (node (node (lf 43432789811215) (lf 13826023502) (lf 43432789811215) (lf 43432789811215)) (lf 32438747504683) (lf 6510207049) (lf 3490073)) (node (lf 954862087519248530) (lf 132504104607917) (lf 136904298930391) (lf 3293523)) (node (lf 121506840682651) (lf 106115288719513) (lf 1892455) (lf 133050571571216))) (node (node (node (lf 9597689991) (lf 113261375242286) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 8486466154191170060422) (lf 2039991)) (node (node (lf 113810124972175) (lf 117661569302606) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 14295916691) (lf 3211559)) (node (lf 118207768879251) (lf 63225610002451) (lf 14832787611) (lf 3260771)) (node (lf 1302559) (lf 3959840811) (lf 66527500754985) (lf 128653061865496))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 1876141) (lf 1663051) (lf 136905641238745)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 16443416787) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 7852171285) (lf 1810645) (lf 3178869)) (node (lf 87971601793166) (lf 12685058205) (lf 130307900137643) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 16107044922) (lf 13624270987) (lf 13624270987)) (lf 8486322021408760414342) (lf 14832738507) (lf 3187075)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 14430036119) (lf 3227973)) (node (lf 32437673615371) (lf 1396146674501828646) (lf 15101296800) (lf 85771570872336)) (node (lf 53328528777241) (lf 106115489988768) (lf 1657386792527921200) (lf 128653464518686)))) (node (node (node (node (lf 1335443) (lf 15704809578) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 1630279) (lf 2007157)) (node (node (lf 43433863536651) (lf 15033983072) (lf 43433863536651) (lf 43433863536651)) (lf 96218878664843) (lf 6510206993) (lf 3359007)) (node (lf 47830836387863) (lf 132503030800529) (lf 136904298930389) (lf 3473751)) (node (lf 103914386186381) (lf 136901614280857) (lf 1612345848116068390) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 4899528713) (lf 1892567)) (node (node (lf 113811198697611) (lf 126457662455886) (lf 113811198697611) (lf 113811198697611)) (lf 12685025453) (lf 8929188018558074372242) (lf 3408175)) (node (lf 100615582834823) (lf 819754100241744018) (lf 120960373571738) (lf 3424615)) (node (lf 10551681742394114621454) (lf 1548349) (lf 132506789404873) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 133053121708086) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 129206509478091) (lf 942139)) (node (node (lf 792721505079361672) (lf 128657893703776) (lf 792721505079361672) (lf 792721505079361672)) (lf 792729753094504590) (lf 14564368533) (lf 3522875)) (node (lf 101715094446217) (lf 16443154611) (lf 15101305045) (lf 3252619)) (node (lf 18144022470681) (lf 35738222010417) (lf 129207784521898) (lf 10940039198))) (node (node (node (lf 15944059559947) (lf 13087801408) (lf 15944059559947) (lf 15944059559947)) (lf 3825606697) (lf 15906480269) (lf 3326211)) (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 66526963769431) (lf 3162439)) (node (lf 10671595675) (lf 828762948696850582) (lf 63229100089443) (lf 100065222246416)) (node (lf 35736342700049) (lf 614467) (lf 16175169712) (lf 11678277678)))) (node (node (node (node (lf 1006706695) (lf 16241680498) (lf 1006706695) (lf 1006706695)) (lf 106113677861009) (lf 98531217785703672605851654) (lf 16443662549)) (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 783720904639398026) (lf 7584096329) (lf 3490079)) (node (lf 47832446984211) (lf 8855234388183685070992) (lf 123709622395033) (lf 3244381)) (node (lf 103914386137229) (lf 136901614182553) (lf 15638257831) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 10773348927599370633250) (lf 7047028745) (lf 2039929)) (node (node (lf 113811198828687) (lf 136353267253326) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 5704933397) (lf 3522863)) (node (lf 118209782145171) (lf 3825639475) (lf 1810525) (lf 3211625)) (node (lf 1288047087694561294) (lf 35738221977629) (lf 132506789159081) (lf 10469457948))) (node (node (node (lf 2885902347) (lf 1597498) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 13893197963) (lf 16443613373)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 48934106587159) (lf 3408193)) (node (lf 7969822186296669536392) (lf 12685058197) (lf 14832803997) (lf 3506553)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 15906726093) (lf 105563719991326))) (node (node (node (lf 112710479126669) (lf 12885729344) (lf 112710479126669) (lf 112710479126669)) (lf 12416524455) (lf 13893189830) (lf 3514795)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 132503030849709) (lf 66526963769429) (lf 3359055)) (node (lf 10671579275) (lf 35737953558553) (lf 8929260084949279064226) (lf 13087408144)) (node (lf 88521357631641) (lf 1663171) (lf 7852679251) (lf 12885426211))))) (node (node (node (node (node (lf 1138823) (lf 14362001443) (lf 1138823) (lf 1138823)) (lf 106113677910169) (lf 1679555) (lf 16443662547)) (node (node (lf 25839664226315) (lf 133053792796736) (lf 25839664226315) (lf 25839664226315)) (lf 15637815465) (lf 6510207053) (lf 3162391)) (node (lf 99516339658901) (lf 132504104607919) (lf 136903762043093) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 66524816023577) (lf 1908965) (lf 126453501706256))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 8265006124671624773784) (lf 127008023109831) (lf 2040051)) (node (node (lf 96216999387271) (lf 16241942642) (lf 96216999387271) (lf 96216999387271)) (lf 4094009387) (lf 12470512450370236071954) (lf 3309861)) (node (lf 84023517438318590189256710) (lf 32439284441139) (lf 9150562459341049888920) (lf 3514795)) (node (lf 8117414157133615939724) (lf 4094124083) (lf 1044962122311188646) (lf 123155503644696))) (node (node (node (lf 92919001325703) (lf 113261912113206) (lf 92919001325703) (lf 92919001325703)) (lf 1482921) (lf 14564270217) (lf 16712114393)) (node (node (lf 97316511015053) (lf 128657222615126) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899417126) (lf 7852433429) (lf 3359031)) (node (lf 7896026205551489900678) (lf 7852204085) (lf 15101305037) (lf 3441009)) (node (lf 720663361889681550) (lf 106115557073053) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 13624254603) (lf 1876026) (lf 13624254603) (lf 13624254603)) (lf 127005875364007) (lf 761933) (lf 15839494332)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 26941189333009) (lf 119311441748167) (lf 3547567)) (node (lf 17044376608779) (lf 31339772796967) (lf 15101296856) (lf 3416479)) (node (lf 53330676293663) (lf 869298094524989600) (lf 8855504637150434525356) (lf 123155906297886)))) (node (node (node (node (lf 1204363) (lf 15435874339) (lf 1204363) (lf 1204363)) (lf 123708011454623) (lf 1876173) (lf 16309313747)) (node (node (lf 43433863553039) (lf 14362001475) (lf 43433863553039) (lf 43433863553039)) (lf 32438747488267) (lf 7583948873) (lf 3522841)) (node (lf 1237015) (lf 132503030833297) (lf 123709622509721) (lf 3342675)) (node (lf 86322065875085) (lf 101717107875993) (lf 57731273252903) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 1646665) (lf 1990887)) (node (node (lf 113811198713999) (lf 123159127523406) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 16309215443) (lf 3309863)) (node (lf 87421443301511) (lf 92487031319405306755432466) (lf 14832722075) (lf 3309923)) (node (lf 18144022454295) (lf 3959840795) (lf 66528037642281) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 1876149) (lf 43435877294091) (lf 136905641107641)) (node (node (lf 720655664502898824) (lf 15033213024) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524510351) (lf 14295916693) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 14832803997) (lf 3277173)) (node (lf 87971601760398) (lf 12684992669) (lf 129758144512202) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 16241279034) (lf 11476885643) (lf 11476885643)) (lf 3288670247) (lf 15906480331) (lf 3227907)) (node (node (lf 12013707411) (lf 128658296356966) (lf 12013707411) (lf 12013707411)) (lf 62125695688721) (lf 972895731106496662) (lf 3260741)) (node (lf 10404224881745549475850) (lf 1396146674501828630) (lf 15101264032) (lf 86871082516496)) (node (lf 35736342732817) (lf 106115221553312) (lf 132507057856689) (lf 131951999451166)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 106113677893777) (lf 56630687948871) (lf 66528306159701)) (node (node (lf 25840603750407) (lf 1876163) (lf 25840603750407) (lf 25840603750407)) (lf 129204361732267) (lf 7583948817) (lf 3408159)) (node (lf 47832447000599) (lf 132504104607889) (lf 123709622493337) (lf 3490135)) (node (lf 121506572230797) (lf 106115288604825) (lf 1612345298024710182) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 1400995) (lf 729161) (lf 1892535)) (node (node (lf 96217938911367) (lf 128656685744206) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 5973385299) (lf 3440943)) (node (lf 118207768879239) (lf 1089970077883973778) (lf 14765670554) (lf 3457383)) (node (lf 10551681742394114621454) (lf 35738222026805) (lf 132506789404841) (lf 10940022812))) (node (node (node (lf 1006739467) (lf 136351656640566) (lf 1006739467) (lf 1006739467)) (lf 56628540153895) (lf 15772262603) (lf 876603)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 96768768688270) (lf 16443482325) (lf 3277117)) (node (lf 6789122479188201341064) (lf 12685090997) (lf 15101305037) (lf 3375481)) (node (lf 18144022470673) (lf 11806208974138999439392) (lf 1941613) (lf 95668115193886))) (node (node (node (lf 24740957921293) (lf 113262583201856) (lf 24740957921293) (lf 24740957921293)) (lf 7046832169) (lf 1062970472097464460) (lf 3350935)) (node (node (lf 14161207443) (lf 131957099724906) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 53332287348761) (lf 3293511)) (node (lf 10537361555) (lf 1515577) (lf 106994141370980030466244642) (lf 9664151568)) (node (lf 53328528744465) (lf 680003) (lf 16175136944) (lf 12215148598)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 123705863905425) (lf 118211393167559) (lf 16443662517)) (node (node (lf 87420906365067) (lf 15705071722) (lf 87420906365067) (lf 87420906365067)) (lf 1053937981860438178) (lf 6510157841) (lf 3522847)) (node (lf 30238650327047) (lf 8855301943827497320592) (lf 136904298930329) (lf 3318163)) (node (lf 121508719730837) (lf 9150449853405433594024) (lf 128108608413863) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 12214288438) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384611) (lf 14564270279) (lf 1693419988130267224)) (node (node (lf 6420178585566483398790) (lf 123159664394326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 7852466261) (lf 3162419)) (node (lf 100615985488007) (lf 4094074931) (lf 53332555767837) (lf 3309929)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 136904835670185) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 13825065018) (lf 5033385995) (lf 5033385995)) (lf 100617059377319) (lf 129206509461643) (lf 15906611389)) (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 1540279456911474758) (lf 3440961)) (node (lf 7969822190145161576584) (lf 16443220149) (lf 14832738461) (lf 3539321)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 15906726061) (lf 10603749406))) (node (node (node (lf 918820095555379338) (lf 15369502784) (lf 918820095555379338) (lf 918820095555379338)) (lf 11342766217) (lf 113813011087502) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 66526963769417) (lf 3440975)) (node (lf 711654513434574986) (lf 66524816023607) (lf 827491) (lf 113259361976336)) (node (lf 88521357631633) (lf 1728707) (lf 7852679219) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x240e17782f7104d 0x240c3b982ed0ef1 0x241624988bc9207 0xb22483c8ff11b6) (w 0x1da439949098116 0x1a563b486948e67 0x24360dc890b8db6 0x1cd4487c75b0d6d)) (q (w 0x244e03584809223 0x245646985ab11b5 0x2fa48bc7690db5 0x19fc37240bf80d6) (w 0xf7c33e86e28dcb 0x1d6c3ac49198d3a 0x190448ec6df1237 0x1d1a490c3df123f))) (q (q (w 0x1d7a3a3c7590eb6 0x248e34f86430cfe 0x1aca492c5130825 0x1d6c39149278ed2) (w 0x16ac31f47598eb2 0x24ae34a87209253 0x1c82496c7690ead 0x1ccc3ab492f8ed2)) (q (w 0x23c425087869263 0x1fbc250876e9267 0x1bc438f86a6926b 0x24e62018937847a) (w 0x1aca49dc67b0e6d 0x24b436346b3922e 0x24b622d8532922f 0x1e2249ec42708f9)))) (q (q (q (w 0x1a4240493f8942 0x250e22e85391283 0xb1a34fc67f0d3d 0x182c2e7494584b6) (w 0x252617683de928f 0x252e35c874b0d35 0x120a4a6c3b90f9d 0x2546042894f882a)) (q (w 0x1e0a4a9c12f039d 0x73a4aac1e703c6 0x1d8435f4957841a 0x25661bf836c8d7f) (w 0x256e220859f0b85 0x6f24aec94b0375 0xcd24afc1e10226 0x83c0e7434f869e))) (q (q (w 0x258e2a4887a92c3 0x1f324b2c5d90be1 0x174a4b3c7c308b6 0x8842b649698bb2) (w 0x173a4b6c54912d7 0x242c0de496f8bb2 0xf2c42c497187ba 0x25d609981ce92e7)) (q (w 0x7324bbc1330395 0x202400c4979817a 0xe3c0ab497b9122 0x1c963938724871f) (w 0x1d2c380497d8dc6 0x1d2e18983ee8e03 0x1b2a381c7270e05 0x5e400c46798cf2))))) (q (q (q (q (w 0x1d9c369497f82ee 0x21743fd897e8da7 0x21d43ff80189303 0x203444a80188fff) (w 0x21743fd8018901b 0x260e0b881730ff7 0x145c20985570ad9 0x104a4c2c56f0a3a)) (q (w 0xfb24c3c5570aaa 0x26261e486670572 0x15b2284c5091249 0x19ec35c49258a92) (w 0x262e37082cb0d73 0x263640680b3115d 0x263e45780bd1061 0x2646009801702fd))) (q (q (w 0x264e0bd817d0031 0x26561fe83ff0a65 0x190a4cbc7690d8d 0x265c36d4999923a) (w 0x1c6c3b186ea9337 0x1b3a281c5030806 0x1a741b8871b8cfa 0x16242c58660933b)) (q (w 0x1c4e3ad8712933f 0x268e27189a18d32 0x1d5c388c7690e21 0x269e33c8698934b) (w 0x26a634e871b06e5 0x624d5c0f30291 0x1af23fbc8450fee 0xbe41f646bd8cfe)))) (q (q (q (w 0x23324d7c3c9135b 0x26c643c884906fe 0x215a4d9c5510825 0x26d6425884909ea) (w 0x1a724dbc7110e41 0xdfc46d467d8cfa 0xb5a34ec84b10f6 0x268c0db49b9817a)) (q (w 0xcbc33886c0836f 0x202412846718d4a 0x1ba420148099186 0x16242c586629377) (w 0x8f433b86a8937b 0x100c1a289368cef 0x1aa607b8536868b 0x72a49bc0b10399))) (q (q (w 0x25f41ee49bf8252 0x21dc05987fe9383 0x271605e81d09387 0xf724e3c30707d1) (w 0x5ec0e549c99316 0x1bf63b486fc9397 0x120a0dac9a70369 0x1c0434d4427884e)) (q (w 0x273649d87148ed3 0xb2c365c90f0d95 0x273e18683ec921f 0x67c08649d18792) (w 0x10b20cfc35d09b2 0x268c0de49d387f6 0x275e3eb882f13ab 0x1bfa075c0eb033d)))))) (q (q (q (q (q (w 0x1174299419f8eb6 0x21a41dc87ca93b3 0x1f441dc886e93b7 0x246648c81bc93bb) (w 0x277e3fa882b0031 0x3b426c81930219 0x223440280188327 0xb2c4a581bc900b)) (q (w 0x97c17f82d893c3 0x1fac0b487ca93c7 0x11142fb49e590d2 0x1d2633d874893cf) (w 0x27a641784f51079 0x27ae15882bd0ba5 0xe841d1828307d9 0x120a1d0c35b0c92))) (q (q (w 0x16a42fb442b8856 0x91412583a293db 0x27c617583de93df 0x27ce22684a30a75) (w 0x11f24fac1fd0395 0x23224fbc3fb07fa 0x18c447949f98942 0x18bc46549fb8c6a)) (q (w 0x120a4fdc9fb118a 0x1b2c16649fd8076 0x28063b0866a93ff 0x280e11e80050d42) (w 0x190a502c5a90c81 0x2b43bb46178c2e 0x190a503c85f0fb6 0x13540864a098a02)))) (q (q (q (w 0x282e223805289ab 0x232a2ddc5bb0bed 0x2332506c6270c56 0x283e50689010c62) (w 0x284642486331195 0x284431c863110a9 0xb2435983dc9423 0x19b433580049427)) (q (w 0x19b622e84808cd7 0x1a0634086c706dd 0x74250ac03d0905 0x2032354c17b0d52) (w 0x245c3224a1782f6 0xabc150491786e2 0x286e16d82d91433 0x287611a823705b5))) (q (q (w 0xdfc3d94a1b9436 0x8d41354a1f86fa 0x208c1bf882684d7 0x25fc05d829c9443) (w 0x19fc36a4a2380d6 0x1b561c186428cff 0x165a504c3831411 0x16142be4a2584b6)) (q (w 0x2e40e74a278476 0x19ee33d86cc9453 0x28ae03780710ba9 0x1202516c45b0909) (w 0x12843bf4a2f88b6 0xf7c4cd89589463 0x28d61bf83de9467 0x191251bc4a11171))))) (q (q (q (q (w 0x17642e84a398b56 0x28f630a86609477 0x199251fc03d05b1 0x1982520c615076a) (w 0x12843f74a438bb2 0x291e1bf87dc948b 0x1e02524c9f90f01 0x189c2be4a4b8942)) (q (w 0x18dc2be4a4d8c52 0x15344d94a4f8c66 0x22e2528c5331367 0xa72518c8af1462) (w 0x72a529c06b015e 0x134c3124a5581ee 0x266e4cd836e94af 0x6d41b74a5987b6))) (q (q (w 0x28f20dac3830226 0xd7c3304a5b8bae 0xae416b4a5d8cce 0xad416b4a5f8566) (w 0x297c3338a618562 0x298e13d82d694bf 0xb6c13d803904d9 0x19ec39b427b85ae)) (q (w 0x744275853a8cf7 0x175c30a86628e6f 0xe0c10387a494cb 0x14ca533c3651362) (w 0x1982534c54d0956 0xd4419a4a6b8c0e 0x29b631986650c26 0x332537c4cd0969)))) (q (q (q (w 0x16d42f84a718622 0x29d625088fc94e7 0x199a53bc2dd0bed 0xffc29d4a7989ae) (w 0x1d843834a7b87fa 0x164253ec6e90e0f 0x83c0e54a7f8b52 0x2a0e2a485669503)) (q (w 0x2a1605c80bd13bd 0x2a1441680b71009 0x73c0e5806902f6 0x2a1e22d853a950b) (w 0x1e2a4a9c0b912a5 0xbb4544c83905d6 0x240c5444a8b8586 0x2a361c188889513))) (q (q (w 0x2a3e26484cb0acd 0x14ea548c53103a1 0x1d6c39a4a93895e 0x2a5e2a38412952b) (w 0x120254cc4d10825 0x2e44e14a9b817a 0x125c3bc49c390ee 0x2a7e0bd81d0953b)) (q (w 0x17c42fa82870b85 0x141428584128b87 0x2a8e15a83d09543 0xb1a552c2030ad9) (w 0x146c20946cb8d96 0x2a9e27d86428a37 0xc7e1908245063d 0xdc2190c9970e89))))))) (q (q (q (q (q (q (w 0xb6a554c5950cf6 0x2f42424aab8536 0x1e843ca8018955b 0x2abe33c836e8f2b) (w 0x2ac61f7835707d9 0x100c0028a010dd1 0xcd41a883ea8dd3 0xca4501434f869e)) (q (w 0x8fc00c4a01864e 0xfac14183a2847f 0x27c0e64ab387da 0x2ade107856c956b) (w 0x102420685270add 0xfbc15a83ea9573 0x2af626986609577 0x158a2bdc5850af5))) (q (q (w 0x115c29c49c19382 0x116c23e4abf8aa2 0x2b0e27b85629583 0x8f2562c5490cc9) (w 0x268427046718ce2 0x24ac2b14ac78372 0x14ec23685369593 0x2b3608a81b89597)) (q (w 0x15f2567c2230ad9 0x118a2bec6310c6a 0x2b4629b853300e2 0x2b4e1b789a70379) (w 0x2b561aa860d0c49 0x17ca4ccc99907b5 0x145c2094ad78626 0xb744f64ad98a3a)))) (q (q (q (w 0x27b61c383df0c8a 0x6e228dc5150a35 0x75c3c84adb82d2 0x298c16d4add8ed6) (w 0x2506038894094c7 0x115456fc5dd0b9d 0x2b8e10281ce95c3 0x1752572c1750399)) (q (w 0x8140e34ae788c2 0x1c6c38b4ae9813e 0x2bae192836e8e37 0x6e44d3c9a706dd) (w 0x13844d081bc95db 0x2bc6249883895df 0x48c4d1c9a30371 0x2bd60ed87b895e7))) (q (q (w 0x100a57bc3cb07d5 0x2bd42b146f38de6 0x20c22a7c53d0a9e 0xe1c4134af58ace) (w 0x1b1e49786c695f3 0x1c5a497c2211309 0x135c2b347178e4e 0x87c2b74afb89a6)) (q (w 0x2bfe104856e95fb 0x48c2a7892b0371 0x18cc313882313d2 0x20c40ed8631105e) (w 0x25fc3eb85450f72 0x14ec4c9853302c6 0x20b22a7c82b0fea 0x1b9c368497f8926))))) (q (q (q (q (w 0x264e4f688268da3 0x187429b80f90c25 0x172423080190a9a 0x153e41587f50a9e) (w 0x2c06240803708f9 0x159a581c1d30ad9 0x15145364b0589e2 0x1fd441c84931062)) (q (w 0xc4c1f447f5905a 0x116c2ec87f494db 0x2430e8a690b92 0x2c04216454f8a9e) (w 0x11bc299442d88fa 0x20ac2a7841308e6 0x48c0dc454f9066 0x1fd624b87728b93))) (q (q (w 0x1864378871f0ea1 0x12ac2094a698806 0x2c262d58590960f 0x2c2e391871309c1) (w 0x1e5a376c6ed0805 0x208c51083830442 0x20cc2ee8b06961b 0x19822a7c54f1056)) (q (w 0x11542164b0f8c36 0x14ca22ac97f1056 0x20e24bfc4570a8e 0x4543cb445588aa) (w 0x1bc42014b1189c6 0x129c53e84028de3 0x2c4e091836e94fb 0xf6a58ac5c31071)))) (q (q (q (w 0x10b258bc645123a 0x1cd258cc82d08b6 0x1554330419f833e 0x208a39ac61d0aab) (w 0x153c2aa4b1b8246 0x15b4268856e8aab 0x20ac5788b18963b 0x155631885551062)) (q (w 0x155258cc0f50395 0x189c2a788330b86 0x2c7e4c386608aab 0x1554590c97f0825) (w 0x1152591c8331056 0x104c59188310b86 0x153c41588330aaa 0x2c8222ac6270c62))) (q (q (w 0x1154415883315f6 0x124c22d882c8aab 0x173c2aa8831162a 0x153c41984550c0a) (w 0x6ea22ac62f0c4e 0x10045134555811a 0x15ee11d857a944f 0x189219bc239066d)) (q (w 0x8dc14e46258b16 0xa7e11b829e853b 0x12d2150c2370541 0x8d413644b587fe) (w 0xce611c833884db 0xcd24adc58712b5 0x8dc15143358472 0x179e2c485e68547)))))) (q (q (q (q (q (w 0x1702231c3fd08c5 0x161c2e245c18b0e 0x2a261e98a888b8b 0x295a1ffc3ff14dd) (w 0x8ec5264a578b16 0x286611b8a18949b 0x2b52527c23b149d 0x8ec2be4a6f8b16)) (q (w 0x16c62c085b08afb 0x114230cc5830c31 0x8bc149445187ea 0x16ce2c085b28527) (w 0x129a197c231065d 0xfdc25244a787ee 0x976116825c894b 0x106a20ec3f30839))) (q (q (w 0x8cc2bb441b87e6 0x2aae0588aaa8aef 0x9ea533ca671199 0x8e41a7427b943a) (w 0x287611b8a22869f 0x12511c23714a5 0x19d400246738ce6 0x1633780048ceb)) (q (w 0x3a2030c68300c1 0x1a8411e40e98d0a 0x1a0e351823c8cdf 0x8f2342c6a50479) (w 0x1bac201423d8d4e 0x100e37784028d43 0x1a4a32cc7650cb1 0x1d9c03046938ece)))) (q (q (q (w 0x3a63b380e880c3 0x1a32345c75b0d15 0x1b9c347468d8e4e 0x1a8e3b0872a8d1f) (w 0x1a1a352c7610de9 0x1d8435546878ec2 0x1aae3b086b08d4f 0x1a0a358c7630e11)) (q (w 0x1d8c35046838ec6 0x163aa80048d43 0x1cb2373c7550dd9 0x1d0c34246eb8e86) (w 0x100e3a184028d0b 0x1bda344c71f0d11 0x1c7c38646ed8e3e 0x19ce38f86728ddf))) (q (q (w 0x1b12378c71f0de1 0x1b6433a46c58db2 0x8d611a80188ceb 0x62121c2430031) (w 0x8dc00c423b8476 0x8e611c8018846f 0x62120c2410031 0x1f5400c46d99002)) (q (w 0x1bde40880188deb 0x62384c81d0031 0x1edc00c470d9032 0x1c9e41080188e3f) (w 0x62395c8150031 0x2c12840198ee2 0x4600882508017 0x94200ac01504a1))))) (q (q (q (q (w 0xfe42bb42519006 0x10042bd45778afe 0x1cb6140895a8aff 0x293a3a1c4011499) (w 0x133453747558802 0x15f6200857c8eb7 0x1b6211dc4010475 0x225c12846d987e2)) (q (w 0x1bd63f086f484a3 0x1c2237bc89b0ded 0x228c3864709914e 0x1c7e3e0871e8e1b) (w 0x1caa393c8ab0e4d 0x1df400c472b913e 0x20ac58384548033 0x13cc37847619066))) (q (q (w 0x115c2e744f989f2 0x153c3b0860f0ec7 0xf54320445588aa 0x44005823887ab) (w 0x1d962ac856c8a9f 0x275a3b3c3b907b5 0x19cc3614771811a 0x190c4d284e08d87)) (q (w 0x1f5632b88248f6f 0x20e2400c4530859 0x1f5c2d5820f1326 0x1b7c3ab8acd0c8a) (w 0x1b3c33c89970cfa 0x184c08b832506de 0x13c428b84d30f2e 0x2c742b381d3161a)))) (q (q (q (w 0x18c4417857b106a 0x58c22a8627107a 0x104c2a284ab0a6e 0x18cc411882b1066) (w 0x20462f085c29007 0x1f5c3b981230ee1 0x149c20b8209043e 0x159c41681d309e2)) (q (w 0x10342a388010ada 0x189c411882f1006 0x20d441586330c62 0x11ec3b481ba8ee3) (w 0x1dc631787708ed3 0x2c5a401c3c707d9 0x8343fa4815870e 0x206633a87308feb))) (q (q (w 0x20762ac82190ad9 0x1912410c2770ced 0x226e1ef8897923a 0x17d42f882dd0b52) (w 0x5400589de92b7 0x2140dd49938022 0xed44cc4a4d8d2a 0x14da527c6670c2a)) (q (w 0x1384529c1630946 0x4545634a6f959a 0x1ede08b87b695ab 0x199257dc90b07b5) (w 0xcac5764b07899a 0x2c5608b84e0961b 0x1eda590c0350469 0x77457747b78706)))))))) (q (q (q (q (q (q (q (w 0x190a591c4fb022a 0x1d5c592c3db1482 0x1c6438886e5164f 0x1cf639e85b09653) (w 0x2940e746838d06 0x105c04681b69657 0x250458089de836f 0x18043214b2d8a62)) (q (w 0x1954412460186de 0x2cc60ee8acc965f 0x6e2597cb2f1075 0x58c29b4b3382c6) (w 0x11340b18538966b 0x2ce63108660966f 0x2cee251844d0a65 0x189259ec35f0ccd))) (q (q (w 0x2cfe330866706be 0x1e5c1e5838d07d5 0x2d060f381e1104e 0x2702419c8331325) (w 0x26dc26f499383e6 0x15742af8412936f 0x2d0e15a86668abf 0x20ca55ec4d11579)) (q (w 0x2af459f4b45861e 0x2d260fc83da968f 0x1cf25a5c31707d9 0x2d043dc46a18d42) (w 0x17c239ec1d303b6 0xc5c2fb4b418882 0x19141a38618969b 0x38425343478c7e)))) (q (q (q (w 0x118a070c4df09c6 0xc444194b4f88de 0x1c742a14b51878a 0x176c3b145438dce) (w 0x1c762da89648dcf 0x1d8e1ed897d0ac5 0x25f633382b10539 0x14e25a9c0550cd5)) (q (w 0x17f44944b5588c2 0x2d661aa862496af 0x2d12585cb0b0ac5 0x25942fa861f0b7a) (w 0x124c41c85d91486 0x17425a2c4950ee6 0x1764521897d0c0a 0x20dc578853308c2))) (q (q (w 0x25f659788250cae 0x198a5adc3b91325 0xc4c419861f078a 0xb745ad8827061a) (w 0x195c41b85d90bea 0x29fe53f89649067 0x154c3dc88331049 0x209629e84931072)) (q (w 0x20ce4f48b2f12fa 0x1d8655f8b450ec1 0x2bc42ec89471485 0x1f5441b87610a62) (w 0x2cbc4128833165e 0x18c4597476193d2 0x11144b247618ec2 0x20ce2ff836e904b))))) (q (q (q (q (w 0x251e29c80fb0969 0x10342a3845712fe 0x2bc610d856c92fb 0x2c46278851d1621) (w 0x5825a2c41709bd 0x3ae1f5815f01d6 0x15ba5aec50b0acd 0x24944184b5f904a)) (q (w 0x1d8457a4b618ec2 0x290652083da95eb 0x20943eac7d5106d 0x20c459787710ace) (w 0x88c57c4b638ec2 0x2343ab87730c8a 0x105c58889d70e22 0x1f5c08a81d30b56))) (q (q (w 0x2d8c41c84f10fea 0x142c417883d16c2 0x1dc457a851d0f2e 0x1dc63b08831165e) (w 0x2cbc3b8862f1069 0x1d863b088310a92 0x19823b8c3170be9 0x176c2f847f58bc2)) (q (w 0x144428384128bb7 0x148428c84128a0f 0x146659a85c88a23 0x14da290c9470a65) (w 0xf2c333494782ee 0x2bd622b8ade93af 0x2be62ef83cf0ccd 0x6e2588c2bd0cc9)))) (q (q (q (w 0x178c3314b358226 0x1d843138b2e96c3 0x15dc351866e8ec3 0x2b40ff81cc96c7) (w 0x11f421f842c96cb 0x2d9e264892c885b 0x14825b4c45b0859 0xacc14e445388a6)) (q (w 0x2a405189de96d7 0x2db62ef866293bf 0x135e26b84cd1259 0x104a58ac4f71629) (w 0x14e259cc9b31672 0x177459f4b6f8abe 0x244c2ea4b718826 0x2d9a5b9c45f1227))) (q (q (w 0x108423e4b6789a2 0x2dde22d893c96eb 0x24b429c80fb1659 0x1d642b14b2d88b6) (w 0xfac1858b508eb3 0x19da5a8c21d07de 0x164a178c2f105ea 0x6f217ac5ad04ae)) (q (w 0x2d4451045ad8246 0x16644b24a2186ee 0x2d4610b83ea8b33 0x254627189510379) (w 0x251a236c46d1531 0x1f5c0ed87b90aa6 0x1ee64ef80ad0966 0x2c6a4efc0f90a6d)))))) (q (q (q (q (q (w 0x43c0e787d70e7a 0x110423e473d83a6 0x2c6e22f84808faf 0x17644128abd0825) (w 0x1024206852296f3 0x2df61a8833496f7 0x17d25bfc5b715ad 0x28843cb4b818bb2)) (q (w 0x138a3cbc8230706 0x1ee4241873d082a 0x1d7438887250ac6 0x1dcc3cb86450eae) (w 0x18cc3b0882d0942 0x16ac31889e9105e 0x20f431788351072 0x2d04560473d8c4e))) (q (q (w 0x1cf43ea85d908aa 0x20c45978761105a 0x1cf6378875088ab 0x20b422a853d1659) (w 0x12cc4a344558ec2 0x10342f08b3e8ee7 0x19142f583de8f2f 0x19022f5c91b0db6)) (q (w 0x11543ea47b98696 0x20c6211848288ab 0x72a41ac1710391 0xf0c0d048398272) (w 0x251e08a81bc907b 0x2b124f4c98716e1 0x2cb43ea4a218c2a 0x1d8441684550a92)))) (q (q (q (w 0x1d8630f866488ab 0x17c23eac61f0cc5 0x19362f086610c9a 0x1642416c2b90cc5) (w 0x11c40404b2d8aee 0x2cbe24a884688e3 0x1dd25b8c4a11095 0x124c4234b838942)) (q (w 0x11ac2608344970b 0x6240c382750556 0xaae0b887f684eb 0x212a1a2c4970ee9) (w 0x1284429446b892a 0x214c249884a970f 0x2e2e1c388569713 0x214a5c6c30505b1))) (q (q (w 0x5cc1554b8f970a 0x14041c387628557 0x5ac0b686749723 0xb7c172866e9727) (w 0x5400887f6972b 0x17525cbc00b109a 0x4a40e84b99944e 0x2d42424b9b82f6)) (q (w 0x298c13682da973b 0x2e861a88664973f 0xb6a5d1c56d1095 0x134454b4ba5807a) (w 0x14e407d8532952f 0x275608a89d4974f 0x158a5d4c0bd0905 0x11ac3ba4bab8a7a))))) (q (q (q (q (w 0x15ec309863a88d7 0x2eb601e8ba88af7 0x1496292840b0a51 0x2e5a1a3c73d068d) (w 0xe5c1f74529909a 0xfaa5cbc3110e7b 0x2ec61e18baf8722 0x15b2401c30b1005)) (q (w 0xf0c1f54bb38a96 0x2ede05782d8976b 0x226e17685ab1135 0x16525dcc5a504d9) (w 0x16ac498c6451262 0xec27681449777 0xa06140826c8077 0x2dc2276c20b07dd))) (q (q (w 0x2dc61058775041e 0x68c0d282bb0101 0xaee1a288528347 0x2ef61c883970a51) (w 0x133630384cd0c49 0x1d461a087510c31 0xa745dfc3070be9 0x2f0e0f887b49783)) (q (w 0x1f9a5e2c9b30a6d 0x17d2522c76f148a 0x5044064bc785fa 0x8e607a82389793) (w 0x2f2e16d806f1435 0x1e0a4e5c13b1395 0xa9c5014bcd892e 0x8dc11a82da979f)))) (q (q (q (w 0xfec1fe8aac97a3 0xee40f783dc97a7 0x285e0be8a1697ab 0x2dae2ea8b6b0b9d) (w 0x72a487c90f06e5 0x4ec3ca4bd78276 0x110c0ac4bd98f4a 0x2f762a987c497b7)) (q (w 0x69a5efc17d0399 0x116c2ea4be18aa6 0x2f96177877697c7 0xb1a5f3c32b06d9) (w 0x265c1b646b38d66 0x125c4c64be98db6 0x3dc0e8498d8942 0x154c29c4beb82f6))) (q (q (w 0x3c0a24bed82ea 0xae42f34145800e 0x12d25f7c3e90cc6 0x96c46944cb8996) (w 0x104c2558bc497e3 0x15345838bc497e7 0x2b62583ca7b0816 0x2e421547658eca)) (q (w 0x274e22089d297eb 0x73219bc351066d 0x1dc501435182e6 0x16e42f8407580ea) (w 0x2fde24b877680ef 0x124c43b4bf990be 0x1dba5fec87b17f7 0x1dfa5ffc08f013a))))))) (q (q (q (q (q (q (w 0x2ffe5ff87e30116 0x211a5f8cbf11095 0x48c563446b88d6 0x300e09184e09803) (w 0x1de25fecbfd1109 0x301643d87dd03ca 0x301e3f184930fcd 0x211a604c493117d)) (q (w 0x124c4784b899712 0x1f8c0b487c29817 0x5a43e74c0d90be 0x2462607c86d0fde) (w 0x301c3f74c118226 0x3544aa8c04980f 0x48c5694c1383a6 0x305e24987e2982b))) (q (q (w 0x105c23d4c198fde 0x22b260dc8b911e2 0xc144434c1d8926 0x2c3844c1f8f1a) (w 0x1fea610c8e90022 0x308e43380110016 0x4bc612c0b7039d 0x30a60bd89be984f)) (q (w 0xb4a615c49710d9 0x440058237046a 0x124c3864c2d84a2 0xb4c0348b20985f) (w 0x12543bb4b2185ae 0x308a619c85f1863 0x124c42f4c23802a 0x30b600a8c2c986b)))) (q (q (q (w 0x1bd261bc4970fc5 0x543f4800b0022 0x125c3b74c398fd2 0x4400a87fe9877) (w 0x1ffa61ec87f0016 0x125443d4c3f816e 0x13ba621c7791883 0x2c461f4c458962)) (q (w 0xa5405b8236987f 0xa5617e82d305b2 0x21e23acc7590c85 0xb4a623c881082e) (w 0x2caa624c28304fa 0x29e43124c4b840a 0x2c46588866094f3 0x1ddc431849510bd))) (q (q (w 0x313e2f18bc6989b 0x314614b85df0ba1 0x28da629c4a110d9 0x8240e74a37892a) (w 0x315e250877698ab 0x2fe44364c5990da 0x31762ec85f298b7 0x19125ebc17117ad)) (q (w 0x15ba62fc56b09e2 0x2c400c4c619542 0x2212631c0b70156 0x124c3c54c6597f6) (w 0x14ec565846298cf 0x31ae05b81d098d3 0x742636c4a111ed 0x1e2211cc2390186))))) (q (q (q (q (w 0x12543c74c6f892a 0x1e32639c8bd18e3 0x31de47e8c758942 0x55a63cc417108d) (w 0x4bc023815f09aa 0x31ee23985e689ab 0x34a63ec4950f45 0xa140ab4c7f809a)) (q (w 0x15ee317857a9903 0x22bc5e6cbcd11ad 0x28dc633877e9907 0x31a2633cc83146f) (w 0x199252ac00f14aa 0xb4263dc66318f6 0xf62641c261014e 0xe416c4c8597d2))) (q (q (w 0xbf461c4c878066 0x5e429c4c898606 0x74c2b74c8b88c2 0x28c05486f4991b) (w 0x1fa43f08986991f 0xb6403582a09923 0x9f41228c491927 0x16ac2f64c958506)) (q (w 0x30e264cc2ed192f 0x15ba64dc30f062a 0x2cf45214c9d8446 0x1c40bf4b3d8bb2) (w 0x328632a87f0993f 0x198a651c9b30cc9 0xf343324ca58bb2 0x171622285c4994f)))) (q (q (q (w 0x24e23dbc4fb0f6d 0x1e6a020c0430082 0x1e62021c87109f6 0x1c9a49cc85709f6) (w 0x1e9a654c79509f6 0x236a655c4f509f6 0x32b665587b309ee 0x32be45f85010f49)) (q (w 0x32c617f838b07dd 0x8d60bd817d0469 0x32b66568caf1199 0x14d2639cc7311b5) (w 0x1eb229ac54708b2 0xfa2659c8d509ee 0xb4a65ac2f90792 0x12543f14cb780d6))) (q (q (w 0xf1c1e18c389973 0x32de65b82d89977 0x199c03284750101 0x15ba65ec1a50356) (w 0x18bc3f84cbf95b2 0x2cd60ea8b349983 0x1e22661c46d08f9 0x251c3f64c6d98da)) (q (w 0x251e04281d30f5a 0x1a7c4a3820b127d 0x74c47b85630e52 0xcac487493f91aa) (w 0x23e4435825b022e 0x18b431388ef10a2 0xb7418388370c52 0x1eb429e893f0bee)))))) (q (q (q (q (q (w 0x120c042844509e2 0x231c44f88e31986 0x89a222c5650a4a 0x11142a9822b015a) (w 0x14da113c5650906 0x7ec3f344458a7a 0x199a292c9550ede 0xc4429445658bba)) (q (w 0x156465f48378616 0x24fe2108ac0921f 0x2a5a4a3c17517c1 0x4bc3fb49558a16) (w 0xf443334a978252 0x330e106856c97c3 0x1d523a1c5850e85 0x16142be47558b0a))) (q (q (w 0x19e03384708afb 0x30121c6c38d1779 0x84c5d844718a4a 0x2e5e10e8b968a4b) (w 0x32ba5d8c03d1771 0xff42364bb99956 0x2ef60568c8e88db 0x153a54bc131152d)) (q (w 0x17fc3a8454f802a 0x30160978c4a8ea3 0x304a568c99515a1 0x10445834c13835a) (w 0x135612384d48823 0x200252ac17b14a9 0x240a348018812 0x9442a741438286)))) (q (q (q (w 0x135600484d4828f 0x2d622a7c1f91721 0x219c6114b078c12 0x1c004817e96b3) (w 0x308e18485f69723 0x73a625c549174d 0xc1c15d4c8f8072 0x167c14042bb860a)) (q (w 0xf141f4459f807a 0xacc1504cab8712 0x33162e68073195f 0x32be1698cb7195d) (w 0x15da663c25305b1 0x16242f94cc98e62 0x18cc19b4ccb8b0e 0xcde004803306ea))) (q (q (w 0x1202666c1711071 0x125c45a4ccf80e6 0x88c3b74cd18f0e 0x4c40e54cd38fce) (w 0x173c039829c99ab 0x80457b4cd78ba2 0xf861f0866295ef 0x255a418c0b91061)) (q (w 0x2ec4fe49578156 0x23bc2d588fa99b3 0x337600a8bd099b7 0x2c00880150e4d) (w 0x116c5804cdf91da 0x33862f185f49603 0x1cb616c872d0905 0x32e63b78cb90fcd))))) (q (q (q (q (w 0x17da671c5e30ccd 0x29e45b04ce58b7a 0x15645504ce78bc6 0x33ae24b88bc99d3) (w 0x22ea03fc07f0581 0x8ea160c78d092e 0x16140058011002a 0x1b5e34286d699db)) (q (w 0x1212677c51b0acd 0x211a51fc0bb147e 0x24e442442bb8576 0x17063eb85c09273) (w 0x10b621683fb08f9 0xb5a3ebc5ab0c81 0x12243794cf18612 0x111625184448913))) (q (q (w 0x1f8a379c5ab0b25 0x8841f74cf3882e 0x45c48b4cf5872e 0xdba48bc38309f6) (w 0x5045ec4cf78656 0x543ca4bd989b6 0x1ea400587a90022 0x44005872a99f3)) (q (w 0x8da471c8e3002a 0x201267dc0150016 0x22cc00a80110016 0x22d412d884699fb) (w 0x244648882ca99ff 0x15d420b808f0b2e 0x1c244bd825b100a 0x189c31586f708fa)))) (q (q (q (w 0x227c31686290fee 0xfec00682dd0bb2 0x20ac1fe80170026 0x4c00b80190cc6) (w 0x195c47143fb801a 0x4241b1857596b2 0x194c43741098672 0x31a4113c2270cae)) (q (w 0x5ec007836301e2 0xce411382388673 0x24007801502f6 0x10fc11284d10212) (w 0x19942a984d10826 0x18ac31685110a36 0x17842f786510c4e 0xfec33185890bb2))) (q (q (w 0xc5c53689c707d6 0x238a084c3e9061a 0x308411b8a3b0ca6 0x94400a80110016) (w 0x162c30d862319da 0xfa41868a6d0212 0x308432a8b588213 0x161c2c485f0844f)) (q (w 0xf1431382268473 0x52113c1090792 0xf141e482270472 0xc4c2dd41098212) (w 0x178c2ba41098212 0x4241cc83930bb2 0x89c1f085f2844f 0x426084864b0c92))))))))) (q (q (q (q (q (q (q (q (w 0x22ea03fc2a300fd 0x194c4354227811e 0x44c3d242a38caa 0x96c55443398246) (w 0x54005880c86c7 0x7c400c43e18022 0x7b43b543fb8e3e 0x194040458783e2)) (q (w 0xb5a2ddc1ab034a 0x17be00380350542 0x1e6c3ed811510c1 0x1e6408a88488c97) (w 0x7843c1482b8672 0x4400c489f83ba 0xf8646883e0938f 0x4400a800b0ded))) (q (q (w 0xf141f548df91be 0x2aa600a8c2094db 0x308642b825b11e9 0x18cc4308123107d) (w 0x248c59a4d018c62 0x340e2ad85669247 0x341620b809d08f5 0x2cd2683c12306e1)) (q (w 0x82c1f64d0982d2 0x1ace35983d89a17 0x17ee32085fb0b25 0x72a33dc67b0b25) (w 0xbb41ee4d0d8066 0xdf40ef83da9a1f 0x344e19483729a23 0x2744574d1581ba)))) (q (q (q (w 0x346604e89e09a2f 0x1992362c6c50ea5 0x346e3e287538aa6 0x240e54589031109) (w 0x34406782850635 0x347e18283ec9a3b 0xfb2678c0ab19e1 0x17643b84d218616)) (q (w 0x21244158b0c8ee3 0x348e1c38b48961b 0x2476322891d07b1 0x3496613817312f5) (w 0x19da693c9b107b5 0x28ba694c38106f2 0x5c44df4d2b810a 0x34b60578a2e937f))) (q (q (w 0x124c25088ad0f02 0x302660488ac9a5f 0x972698c0ab0399 0xa6c16b46a78d4e) (w 0x34d622d8ba69a67 0x22fa69bc1731569 0x2dc4bd4d399492 0x34f614085f69a77)) (q (w 0x34fe16982d7006a 0x1e043e2881d197d 0x79c0f181d9117e 0x1e9444888c303a6) (w 0x2f4517481d83be 0x1e944df87c49a83 0x1e044bd81f503de 0x74c05580b70162))))) (q (q (q (q (w 0x321c037897a937f 0x1f126a1c0f305ae 0x7d40f787a51a4a 0x74c0e781cd01e6) (w 0x15b445f49bf937e 0xc1c1828a489a4b 0xf1c1cb88089493 0x84c29283ed07de)) (q (w 0x351e2a58af09a8b 0x16ea6a4c1690f8a 0x16ee5da8ab906b2 0x22b255cc221197d) (w 0x292445f4bb5945e 0xbfc17c88089493 0x22fa6a2cd450a4a 0x151c2294d4b8942))) (q (q (w 0x94c1684453881a 0x1f146a287a485a3 0x1f126a6c1db03c2 0x7740eb87a50a4a) (w 0xc1417c87811012 0x352c4644d4f85fe 0x354631389b09a97 0x34422dac5b50bed)) (q (w 0x1e94415837d1336 0x47c335499b9092 0xf341e788089aa7 0x21e46a883da9aab) (w 0x355e2db8c5c9aa3 0x35666aa830313f1 0xc0c404861f0ea5 0x35644fc875385fa)))) (q (q (q (w 0x26c430a8a049ab7 0x2c3c33085f3119a 0x281632b88c68be7 0x21842f98d5d8bb2) (w 0x354436f891b13f2 0x199a0cdc3b50336 0x33944044d5f9aba 0x187430f85e10826)) (q (w 0x224446186650cce 0x356c0cd8ce10aa6 0x85445f82110f02 0x84445f878113f2) (w 0x261445f419b842a 0x1e0444888c30942 0xc0c18088c919cb 0xc046724d5b9aaa))) (q (q (w 0x199c30f82b91012 0x23242a98ce58cca 0x15aa3a9cd5b0ea6 0x35742fa4d5b95b2) (w 0x17d26b1c8611ac3 0x16ac4fd4d658cbe 0x1b7c48d86411acf 0x185446689b107b6)) (q (w 0x21e42fc8661161e 0x195c69788c6961f 0x356e2ee8d5a9ad3 0x35a445f8657118e) (w 0x218444888c3161e 0x1d4c6b188c9076a 0x522587c5530336 0x17bc0af8161020a)))))) (q (q (q (q (q (w 0x32bc64a89e700a2 0x17842ec84131012 0x1994333861d0c3e 0x416461889119c2) (w 0x32bc2f785b51a79 0x4142af85f50bb2 0x41644888c319c2 0x22fa0a4c5df1409)) (q (w 0x26ac0af45b59a5e 0x2dec2f7827f034e 0x179c64a8caf08ea 0x186c0a488090b6a) (w 0x187c43088c90cce 0x230c6ad41498cca 0x52413fca051122 0x4142a988610cce))) (q (q (w 0x4160cd8753161e 0x8a4404861f1589 0x66e59e8a048293 0x8a618482290a92) (w 0x87c23acd69117d 0x91c11488c90646 0x8a643082b507a2 0xc2417e83030291)) (q (w 0x16d631788c48293 0x175c46685ed0b56 0xb7433286670c36 0x127426086e88ea7) (w 0x270408c811f00ae 0x22fc56d81bb0932 0x1a5440388c1111e 0x5a40c381890db6)))) (q (q (q (w 0xee41ee86dd0d26 0x1d4c02bc53d0a92 0x23241ee86e10e92 0xee442482290292) (w 0x1f9408287c510f2 0x282a08fc2dd10c2 0xd740ad81570062 0x3140c4414986ae)) (q (w 0xee41ee86dd0d26 0x2cf40038a18818b 0x14f4223805305b6 0x3140ad81570292) (w 0x2b6c0dd810f010a 0xee41ee86db0d2a 0xd5c16e886102d2 0xc243c0824706ba))) (q (q (w 0x177446340538fca 0x147456c8657163e 0x11d456d810f02b6 0x23241ee86db0d2a) (w 0xd5c1ae861f00a6 0x224446182b507a2 0x1f1408f82dd0772 0x218443c87e5020a)) (q (w 0x187c6ae866280a7 0x31617e83031012 0x314464805719c9 0x212416e811f00a6) (w 0x1f9408287c510f2 0x290c502405390c2 0x17d2062c86100af 0x3594062411f8cba))))) (q (q (q (q (w 0x47c0624149823e 0x22fc6b48860818b 0x61e02981491192 0x12fc23484370a05) (w 0x26c4320891d0bda 0x23143138a0f0b56 0x1b8448d87490c5e 0x1e0417b83dd0dbe)) (q (w 0x23240c38561043e 0x17e4460888f0292 0x1f141dc80530296 0x5264308879020a) (w 0x35840a5c4751191 0x32bc01a8280830f 0x17dc2fa872d0bb2 0x35420c4c62f0c4e))) (q (q (w 0x22b42aa86950db6 0x62610f87810312 0x26c43208a650bd9 0x23143138a0f0b56) (w 0x1b8448d87490c5e 0x232417b8d510dbe 0x61c10f87810312 0x21e41dc85f90292)) (q (w 0x1f9408287c502d2 0x21820a4c05310c2 0x9fc3304189830e 0x293436d422990c2) (w 0x26c41e883db14c2 0x21e41dc861b0c3e 0xd7643087c502d2 0x6241ae85490451)))) (q (q (q (w 0x52402987e5020a 0x152413f8666820b 0x14c0a48105030e 0x35643c0405390c2) (w 0x41645f8d550602 0x185430d8a091199 0x17b2082c1050cca 0x5262d5864114b6)) (q (w 0x266c34a83af0371 0x1f9441583db0db6 0x61e42487a506fa 0x6e434c83a7155d) (w 0xdf40c383ab0313 0x1e943f2882b1092 0x14e430887900a6 0x23220c3c2150ad9))) (q (q (w 0x195446542299abe 0x20221aec86104ff 0x14c13f44698bc6 0x189c13f405390c2) (w 0x1f9440e8052897f 0x1b44bd405390f2 0x2fb46148ae5184e 0x22fa260c05303fa)) (q (w 0x1b7c48d8aa5020a 0x4163d2837d07b6 0x191452185ab1191 0x27ec5078cad0c0e) (w 0x231c0ba86270a6e 0x246c55288cb0cae 0x1e941be83db0dbe 0x2124430832b0982))))))) (q (q (q (q (q (q (w 0x14a195c05310f2 0x21e442484c1020a 0xb62082c86104fe 0x231c55587731a76) (w 0x21841b682530cae 0x265c082827f1092 0x1e941be83db0db6 0x2124430832b0982)) (q (w 0x2b92082c05310f2 0x74c4df87810156 0x41643c8053020a 0x231c2ec8d2f1191) (w 0x199c55288bf0cae 0x350c0e6432b90c2 0xcac02944c1839e 0xc8a082c105076a))) (q (q (w 0xf44123835f00ae 0x15e4308105056a 0x15c45f8d5f13f1 0x14c10482050f02) (w 0xc2402b432b90c2 0x175c4668c971192 0x18bc3308627118a 0xf7402bc6e10e92)) (q (w 0x21e443087c50772 0x4141e8835f05ba 0x218432a88cb056a 0x155618188c88a07) (w 0x187c15c8ce51012 0x232c28186650cce 0xcae430832b0caa 0x140e0e981f31a49)))) (q (q (q (w 0x4143e288790656 0xdf402b83d68657 0xcac3d281eb1092 0xb7443087c50772) (w 0x4141e8835f10f2 0x15e430827f056a 0x23344048c970aa9 0x186c30f85d70572)) (q (w 0x18bc3328667118a 0x1d2402b827f05ba 0x21241be83d70dc2 0xee419587a503d6) (w 0xb7443081050f8a 0x2cf41e8405790f2 0x313c0cd83d08657 0x218408284a11192))) (q (q (w 0x8143c08209117e 0x91c136419b80a6 0xaf465785ef07a2 0x15c08285f30bb2) (w 0xd7e31388cc80af 0x8343c082f70292 0x231402b88c908ea 0x1b7c48d80530c5e)) (q (w 0xdf41ed86e10e92 0xee4424819b0f4a 0x21e443081050f8a 0x349a0a4c86104fe) (w 0x15c3af86270dca 0x218408287c50772 0x11d202bc62f10f2 0xf6c36f891b18be))))) (q (q (q (q (w 0x189c46689b10b56 0x18bc46280571192 0x218408287c50772 0x218413f814910f2) (w 0x19042d5822880af 0x26c41ed86df1236 0x231430a861b119a 0x1f141dc862f0cca)) (q (w 0x15c43c8861020a 0x199202bc86104fe 0x140c02b41498c36 0x15e08287c510f2) (w 0x2ea45a0859b0b85 0x22fc24a85f1115a 0x81426041059186 0x12844568781017a))) (q (q (w 0x23342a787a50926 0x1954506419b90f2 0xf5e2a980568453 0x176416d80731435) (w 0x22b405e81051762 0x8a402988bf092a 0x22b405e8ba90902 0xc241818781092a)) (q (w 0x41643088bf00a6 0x11d6240852f0399 0x11d410282291959 0x124c3c088ad0156) (w 0x2d6c08288c90942 0x15c29e8053117e 0x21e443083d70f8a 0x41602b854905ba)))) (q (q (q (w 0x17dc2f7859d0501 0x17d42ec85e3195e 0x14c45f819b1192 0x1f141dc80570a7a) (w 0x41443c886107ae 0x218411480570a92 0x351410d85ba80a7 0xfac1108b0c80af)) (q (w 0xf1430f835b1196 0x1e92082c3c50cca 0xddc1c183eb0442 0x1f140b481048337) (w 0x66c6a7830500ae 0x20241e287e51492 0x212446682f905fe 0x2b1202bca490a92))) (q (q (w 0x292410783eb06b6 0xbe440483c500ae 0x15e029886105fe 0x3252082c35b0cc9) (w 0x352c140c28918ba 0x27bc3c081051012 0x35141f683e9042e 0xfa21ebc0530796)) (q (w 0x52a23ac3c5020a 0x3164308057018a 0x292a234c28108d1 0x130645f83a3043a) (w 0xe5c3d28cad1245 0x185423488c90982 0x233442486650cce 0xf5c3e2816908ea)))))) (q (q (q (q (q (w 0xfa41bb83ed10c2 0xf5e02b80c500a6 0x27e2234c2070e79 0x81c3c083a30502) (w 0x3141f683e91a16 0x22fc1eb87e508ea 0xa82062c05700a6 0xb4c65b811f1486)) (q (w 0xf5e5828644823f 0x94c08f88c90b56 0x246c33c88c506e2 0x2cd446586990c5e) (w 0x20ac4308169161a 0xe0c1e587c503aa 0xf244048cf50f4a 0x14c0628057078a))) (q (q (w 0x47e3f28849119a 0x231446486150fad 0x18bc140891b0cca 0x2cd446583a30d32) (w 0x66c1f48b0d08ea 0x1e940e98849119a 0x86c3e281690442 0x14c02b811f07da)) (q (w 0x2adc43087e5018a 0x52a062c053018a 0x15c430865f0bea 0x34245ee411f818a) (w 0x32b42b187290d3e 0x22fc29e88490f4a 0x1e0467089f88297 0xe441cb821d1012)))) (q (q (q (w 0x47c1f683e90296 0x15c02988611a9a 0x307208fc8bf018a 0x231413182d9017a) (w 0x16a456b88c90b56 0x158c391891b0c8a 0x1e94656838303da 0x197c40487c508d2)) (q (w 0x14f41e283c90796 0x28120a5c8cd117e 0x16a469c886118ba 0x158c391891b0c8a) (w 0x74c1038a67195a 0x1f940a583ed1a16 0x14c42488bf023e 0x31429e8057119a))) (q (q (w 0x218411480c50a92 0x15e1e4880880a7 0x31622d891316d5 0xb342cb82910aed) (w 0x1a1c09380230056 0xc9c1948b950d46 0x96c1b6837117ce 0x165c21985b2823f)) (q (w 0x11cc209414b8b26 0x164a0cdc5f513ce 0x1cc4337857704ee 0x24404b86750cd6) (w 0x8a612d82c7059a 0x98e166836b037d 0x164a148c1191aa5 0x954500436b8aee))))) (q (q (q (q (w 0xe8e146828f04b2 0x25ec1c1812f0f49 0x43c079817d06e2 0xb2a239c1cf039a) (w 0x332417a4475810a 0xbd61948a010cea 0xb1a23ac2dd08e9 0xca41d6822905be)) (q (w 0x265c3998959064e 0x195c32a86db124e 0x8a612d81e707b6 0x28242ec853d1479) (w 0xbb408f88c90a9e 0x265c399891b058e 0x96c36d86df124e 0x223c1148657118e))) (q (q (w 0x47e4608807117e 0xbb4114cb811191 0x140e1ec84c185ba 0x47c4cb83ad12b1) (w 0x195c46385030db6 0x96c43c88cd1362 0x3174464411f9092 0x20bc25f811e8a07)) (q (w 0x27ea08fc86100a6 0x47e08f88610caa 0x96c64c832112b1 0x155636589588643) (w 0x1764464832113f5 0x231c2a986670bae 0x233432b8655074e 0xed4029882f1092)))) (q (q (q (w 0x218408f83b90f8a 0x186c465432190f2 0xee419086551a36 0x218443c811f076a) (w 0x5a423487e4823f 0xf241e588090f8a 0x16ac2814321878a 0xb2c2ca82dd0b52)) (q (w 0x1f92281c0230056 0x58c08781b303a2 0xf1402b41b3810a 0x16762f688c880af) (w 0x16ce16e82e30451 0x1f943c0820b08e5 0x21e0428091010e 0x21c50082e90451))) (q (q (w 0xb1c01182dd0b66 0x201c460888f059a 0x3172114c25b119a 0x16a42d588c90626) (w 0x15dc01588188b77 0x1f522f6c5930b2a 0x232402b88090bb2 0x18622ddc5ab0b76)) (q (w 0x13f437585ef8e9e 0x164c32086450aee 0x23241868c5c8be7 0x16ee2d485ab0b76) (w 0x1a1e48d8a950be5 0x8a612d822906e1 0x265c49d87570be5 0x1a1c35b82290d9a)))))))) (q (q (q (q (q (q (q (w 0xc9c12d88c7119a 0x1f9453384728453 0x21c2d98a01012e 0x223c16682c7010a) (w 0x23341c088071182 0x106406288ac8d0f 0x10664308657118e 0x30a402b84d512f5)) (q (w 0x1f945338af707d6 0x19cc02a8087037e 0x15cc2bb872f0832 0x2a5433e85930b2a) (w 0x223c34386b70d76 0xebc194825b100e 0xe0c3d2836906ee 0x232c2dd83ad0452))) (q (q (w 0x47c32b8655118e 0x2184029882f117e 0x2d8a1b4c849119a 0x24ec16385930b66) (w 0xe041b486cd0d72 0x230419383ad0452 0x212412d88bf100e 0x232c2dd8053105e)) (q (w 0x218432b88c70caa 0x1e02114c11f119a 0xc8404787e51a16 0x9c16e841b1726) (w 0x223c1d982cd058e 0x14c42ea4321900e 0x1f9430982070396 0x17b406b8119066a)))) (q (q (q (w 0x231c403888f021e 0x96c2c985731196 0xda6029882f1092 0xda420c80e90ce5) (w 0xc84145828f0762 0x1cc437686ef094a 0x13f419d834d0e5e 0x15dc30a84ff195a)) (q (w 0x190432285f30ae6 0x1b4c3ab85930b2a 0x1b244cb86b91276 0x201c447836d0d9a) (w 0x20bc424825b117e 0x195446585bb00a6 0x23344308657118e 0xeca074c229023e))) (q (q (w 0x1b4433f83730366 0x1cc42bb85930e76 0xb3416385b31a52 0x96c46388071182) (w 0x5b434481268367 0xac2bb85ed0e5e 0xdcc2c985951a2a 0x1b4c33c8a950766)) (q (w 0x223c0d986b50d6e 0xae1c1825b100e 0x299c239847507dd 0x1b441b982910fca) (w 0x15dc2c9873b0d7a 0xa34694866f0e62 0xde41c0802b051e 0x16ec11480e906ee))))) (q (q (q (q (w 0x201c460888f04b6 0x47c029882f1092 0x232c32b88c7119a 0x2ed2015c8610caa) (w 0x3a64178085013a 0x218432a802b13f5 0xb1a015c861097e 0xdaa093c2a9051a)) (q (w 0x6ce2fc85c70b76 0x4643f28207039d 0x357c2ce4119821e 0x1f1449385530e8a) (w 0xaa415683bb024e 0x1ee42f94127876a 0x1b344cb893b0eae 0x8c339422986da))) (q (q (w 0xdcc04280870232 0x1cec35e86d1059a 0x1e9411e87310366 0xe0c1bc83811a52) (w 0x96c2dd81270452 0x212440388c1111e 0x20bc4fd88cb118e 0xe9c08f88bf00a6)) (q (w 0x195432b802b0752 0x1954465835f10c2 0x140c1b8402b90c2 0x249c4cb873305ea) (w 0x1acc36d828f051a 0x223c46384c107b2 0x21e12d88071182 0x202208cc82b0fc9)))) (q (q (q (w 0xc3418980570faa 0x66a02bc5d91702 0x21c2da411f89a2 0x21e32b86551196) (w 0x20bc424825b0b69 0x218432a88cb00a6 0x13040438c84824f 0x1552043c657118e)) (q (w 0x49c04383a70752 0x130442488cd1362 0x218432b88c710f2 0x19545068053105e) (w 0x252c164408790c2 0x1f1404582ef1a12 0x88410d87810f4a 0x359c32241278446))) (q (q (w 0x1a7c07482628337 0x13c40cd875f0d7a 0x21241d681270ad6 0x23242a48053105e) (w 0x231c32a88cb00ae 0x21c6a488cd0cae 0x6d202bc8610056 0x8843c087a50116)) (q (w 0x15c2b681d30446 0x1524029882f1092 0xac0438d49119a 0x2adc3f2405390c2) (w 0x2124466838300a6 0x21c4b687a50a92 0x195446586270056 0xc242fa402b90c2)))))) (q (q (q (q (q (w 0x15e1ab866280a7 0x15a043c3030501 0x1954508405786b6 0xac1b2886101d3) (w 0x66e3738b38824f 0x2e020d9c28712c9 0x154c33341b585ba 0x98e29e86608453)) (q (w 0x325a140c5bd0825 0x2a92143c5ab07aa 0x295c2b3428d8ab6 0x87c2b6428f958a) (w 0xab610689248523 0xb2217ac07b0355 0xf6a190c2eb011e 0xdfc3dd434d86fe))) (q (q (w 0xda6361832e86bf 0x28d21b5c5ad1081 0x1a440b743bb85d6 0x252c166416f800a) (w 0x278220cc1bd07ab 0x242c0dd441b8116 0xfcc1fb84e488e7 0x129616c845488eb)) (q (w 0xda611880e306d1 0xdee1bd82f307bd 0x12fe09189a70b91 0x23f21e0c6d70781) (w 0x105c51244c18926 0x24c04c816e89fb 0x140e3888c0289ff 0x158a298c3e505ad)))) (q (q (q (w 0x13d4564455589ea 0x22ec24a878c8b3b 0x128427a88fe8b67 0x1b1c1b745b58ac6) (w 0xdf408b8a588b77 0x287c5c587988b7b 0x287c546879c8bdb 0x20ac08b87928be7)) (q (w 0x2740de468789b6 0xb62348c1150d13 0x33ea359c30104be 0x57235ac2510022) (w 0x17644ad46b7873a 0xc3c18a81468d87 0xd041b446c79702 0x22dc32988ba8d93))) (q (q (w 0x1b2e4748aa88ca7 0x1b363c7837f0ee9 0x2d3a369c49311fd 0x174a36bc0730b9a) (w 0x9c41e046dd88c2 0x1652153c343054e 0xdfc3b143c19222 0xf3c67146e189ea)) (q (w 0x160c2c0863e8dcf 0x1bae03d81a68b07 0x352376c04d0199 0x544e346ef82aa) (w 0x19543fd472d8016 0x195445d473d8e12 0x1bae1e786ea8e8b 0x3400980170e79))))) (q (q (q (q (w 0x41c1e681a48e7b 0x1fec32b872a8e9f 0x1d8e29e8b3c8ea7 0xdca3c0c46508a1) (w 0x7ec3b647a593fe 0x130445d47b983e6 0x1f96249886c8f8b 0x1912403c12b0de9)) (q (w 0x562404c37f09ea 0x165a40cc4d109b2 0x2940e3481d882e 0x20be38681c7825e) (w 0x22f21afc35f0fa5 0x1f3a424c84706fe 0x5438f48918926 0x217a456c0110016))) (q (q (w 0xf345ac48c18fca 0x5cc57448c3879e 0x2c00a870c918b 0x7cc3e148cd8022) (w 0x244e64d85f49223 0xf4448ec2b519c1 0x25ee24988ba9247 0x21624cdc1db0f7d)) (q (w 0xabc35a49ab8caa 0x26fe0ed87bc9363 0xa8c437865711f1 0x271e1e48ce691f3) (w 0x30c24f0c1690375 0x22da4f3cc6f0cae 0x279c4f7c85f0cae 0x21b43eb887093cf)))) (q (q (q (w 0xf1467647d790d2 0xf142ba49f98792 0x195c47d49ff8792 0x195c3ed4a0590e2) (w 0x7943b64a098fda 0x195c4284a0b83b6 0xf145d74a0d907e 0x286632b8862941f)) (q (w 0x2f0c3b74a1f91aa 0x2743ed4a259416 0x2f944364a3590be 0x29260ed8ada947b) (w 0x2322525c58919ad 0x75c3e34a4d9812 0xb2c4a581be94af 0x31ea4a5c09d02d2))) (q (q (w 0x1e7252dc24b0c3e 0x1e4a530c1e703c2 0x33e2532c1e703f2 0x7940f0876b0616) (w 0x7840ed879094cf 0x1e4c0f687b4951b 0x17645bf4a8d951a 0x233647288cc9553)) (q (w 0x21b2557c6570f35 0x195447e4ab78cae 0x105c4784ac990da 0x2ba6280887095af) (w 0x2c3642c86571105 0x1cb2587c30b1a15 0x7dc3b64b4f8f0a 0x2c3a2c3c5870f22))))))) (q (q (q (q (q (q (w 0x2ba43cd4b0f8792 0x2d8e04581bc95d3 0x1ec2000c001094d 0x1e4a5bfc79b0caa) (w 0x1daa5c5c1e503ee 0x2e2e5c5876f03c2 0x2e563d181ed0f85 0x2ebe3d781ed0f9d)) (q (w 0x42a5cacb950926 0x2ed60d081a709b2 0x2daa5e1c3c30d95 0x85c55d4bdd88b6) (w 0x2d461e58b509577 0x1f145f2c6551181 0x2ade55b88f697cf 0x1d5c34f871114dd))) (q (q (w 0x199430a8aa70ebe 0x92c4e34a6f822a 0x30262ec8cd6938f 0x271e31b89c7144e) (w 0x23ba60ec4151581 0x158a62ec8690cae 0x85c401426384c6 0x2cce34f8b329007)) (q (w 0x27ba5b0c61516c1 0x20b463d4c5f8926 0x29e41e48b6c905b 0x6925b6c3c90bbe) (w 0x19544804c6f842e 0x1e14292872c98f7 0xc72396c1e51416 0x124c45a431d8572)))) (q (q (q (w 0x282e63d88708f0b 0x2f9a63dc6330c5a 0x18f416189c7018a 0x18cc31b8a2718f6) (w 0x1f6a5f3c63311f2 0x8dc2ea4c7b9942 0x25764ae82c8990b 0x28da456c7c91159)) (q (w 0x32cc4634c958906 0x1e6c27b88609933 0x2f7e04f8bde9943 0x20e2657c13f1655) (w 0xf1c4e74cb382f6 0x89e113878c939f 0x2f62481c2c31205 0xd943434bd98266))) (q (q (w 0x2db61258b6c8d0f 0x2002664c1ff1a6d 0xd419b4801880e 0x299e5338a60866f) (w 0xe8a671c24b19cd 0x29ec5b743a38462 0x8c61188a0096df 0x2b921a3c583068d)) (q (w 0x332c08f4a018402 0x33961f285f4823f 0x4e609f8139046d 0x1b2a159c2b30d69) (w 0xe2435acb590caa 0x195c6364ce78716 0xe245364c6d98b2 0x33e632a886299eb))))) (q (q (q (q (w 0x2f9c1078cfb91b2 0x345632b88d49a13 0x1faa684c6331a11 0x13ec3b54cf399e6) (w 0x349632a87da9a37 0x34263198d0918f5 0x28b2147c549051d 0x2f9c67d4d27882a)) (q (w 0x34a632a877697cf 0x2d5c2704d2f8f1a 0x10c438886d10d2 0x24b445d4b578caa) (w 0x125c69cc4a31a6f 0x2d5c48088fd1646 0x6f434c891b0e26 0x19543cd4b23822a))) (q (q (w 0x2dfc0458b229a77 0x18dc1ae85491a5e 0x2f9c1118221138e 0x34240e982c311f2) (w 0x2abe55787ac938f 0x271e3168633138d 0x1db2591c04310c1 0x2b743c94d0983ba)) (q (w 0x1fbc0ea87ce95bb 0xa442a38cbe9a7b 0x350e1e183e6997f 0x342656e81d51a11) (w 0x18cc4e3892517cd 0x11d623a888e938f 0x2f9e46384fb0f59 0x267a6a2c925143d)))) (q (q (q (w 0x1d1c4944d498a92 0x31dc46c4747992e 0x31de09a83749253 0x325e43084f510c5) (w 0x27526a5cba70e11 0x295c3f34d4d811a 0x115252bca250f06 0xf1c4d649c7938e)) (q (w 0x34f669e87ae935b 0x14ca6a7c1d50f8d 0x22c4ae4d51895e 0x355632b87889aa7) (w 0x23c24e3c639138d 0x7a43b74cd199a2 0x2b766848add0f6a 0x314e629865514e9))) (q (q (w 0x82c47c8d41146d 0x34261078cfb138e 0x33d41f782ff0d69 0x18cc4e38cb51a12) (w 0x34263198d089ab3 0x2d6432a86330d95 0xe2c68489af1ab7 0xe264e38d590712)) (q (w 0xbfc12f8c9305a5 0x1c4c5ab88ba8717 0x275434c84171236 0x278c5db8085037a) (w 0x2dfc08a830504be 0x324e32a886896af 0x2edc5268b5711e6 0x32b463d86b504be)))))) (q (q (q (q (q (w 0xc141f483c5060a 0x23e45b681d3044a 0x33ea112c9c70712 0x2d44526cd2f18a6) (w 0x2145164225844a 0x2db4673822496af 0x1954436422591f2 0x89410e8a4c98a7)) (q (w 0x232427a88d6844b 0x19544384a4d91fe 0x13d413f8c9699cf 0x1d1a13fccfb1416) (w 0x152430a86670bae 0xf9616e83e5158a 0x30411f85491a69 0x97c4f18cb7066e))) (q (q (w 0x219c1f483c5185a 0xf8c537425f90ba 0x97a19bc1d306ee 0x88c32a886907ca) (w 0x2b1c0db8d3884bf 0x23cc43787d102d2 0x74c08a833704be 0x34bc1108b7f0436)) (q (w 0x2b242a48c7b0446 0xe244e38a0b06ba 0x6de11288f916da 0x2dfc50584fb06b9) (w 0x6de1128221036e 0x2f9a112cc9710e1 0x97e5918a050cae 0xfba0dbc633036d)))) (q (q (q (w 0x32c46ad433785fe 0x271c0db89af19ea 0xe2648d8346836f 0xe2a0dbc639036d) (w 0x332c6558c2d1702 0x6dc4e38307189e 0xe2e1e48d20836f 0xf9a0dbc637036d)) (q (w 0x28469943e38622 0x1e541c3889a87cb 0xfa637b87ff0e1a 0x271e5308a650fb9) (w 0x318a4f1c1f70ef1 0x1e6a537cc3f03f6 0x2b8a5f3c85903f2 0x28c58d4ae38156))) (q (q (w 0x318e5e98bd0987f 0x1db2403c131100d 0x14e429e855316b6 0x32ae3bb877f08ba) (w 0x14e4251853d1615 0x157c3754b0b8a76 0x32c60678d1d009e 0x195c4418c3f17f5)) (q (w 0x32de42c84a10ef2 0x2a4c2b189b7024d 0x23e4251853d082a 0x30fc29d853908fe) (w 0x1f0a23fc45d0146 0x14e429e855316b6 0x217c32b88b708c2 0x12842498cab08fe))))) (q (q (q (q (w 0x1d1442f447f85da 0x13d431c81268e8b 0x11fe22a847f136f 0x14f42a989db1381) (w 0x6dc23f8cb69957 0x4c0518cb088ff 0x1efc5fd8cb180f2 0x2ad44e387dd03b6)) (q (w 0x74c43f84a10ef2 0x335455a876a97f7 0x1fa46588c16996f 0x32dc4e384710f6a) (w 0x7cc0fd81e703f2 0x2fee0e9856117f6 0x2ad44f1c9e30f39 0x11fa60bc1d319aa))) (q (q (w 0x356a23fc1b717f6 0x90e11f82410486 0x18cc5138bdd11f1 0x195431988ba97f7) (w 0x124c5fd8cb190be 0x201c0e5447f88fe 0x221a403c7950dea 0x32de42c86550c66)) (q (w 0x1efc09881ed0f39 0x1a40e98173039e 0x266e4cd87dc99ab 0x1c424984811961) (w 0x1b7a038c47f00d2 0x2d6c1ee853f0712 0x222c3e186550772 0xe262d58bfb10be)))) (q (q (q (w 0x5dc2a989950485 0x124c24c849d0712 0x24b43c2424385da 0x1bdc62e8cab01f6) (w 0x26dc22a82ed0486 0x6dc23f8cb700e2 0x5cc098879080e3 0xe260bc87b48487)) (q (w 0xe240348243039d 0x5d40bd871e8713 0x1bd40bb87b4936f 0x79c0fc8389136e) (w 0x32dc03881d303e6 0x23f2038c1b708fe 0xe2643686550c66 0x134008407180e2))) (q (q (w 0x26de14d8ae688ff 0x34ba573c63311f1 0x12040578b5b8942 0x195442f4bfb88b6) (w 0x32c624987449957 0x1c4573863317f6 0x7cc0f387b480e3 0x14da4cdc99b17f7)) (q (w 0x79c3f54cf58aa6 0x7e44034d099102 0x1ffc0f386f4900f 0x1c603883889a3b) (w 0x1f4a1a9c3530351 0x18cc5054d218aa6 0x2044209407180e2 0x28ec1588ce29023)))))))))) (q (q (q (q (q (q (w 0xac46044d339812 0xb746b24d399476 0x35661da853d1382 0x13321aac3551741) (w 0x572266ca43167a 0x21da221c43f0886 0x2d0423e4ba1988e 0x1c469988f89ab7)) (q (w 0x133429b4d5d944e 0x3fc0958b7e899b 0x246c3218361070e 0x1c8c30a8b0714f2) (w 0x14ac6ac85630cc6 0x32dc266853d0a9a 0x26dc2e7827f046e 0x18e447c85d91476))) (q (q (w 0x15840db8a271aba 0x15d207fca7b00e2 0x3fa095c241047e 0x265464240ff8c66) (w 0x199c0bb83d0899b 0xff42978237167a 0x34cc51585cf178e 0x289c47c85d91476)) (q (w 0x18cc07f8071036e 0x7ec0fc876a81ff 0x305c0988ab50a57 0x201c3ff413183a6) (w 0x6b441c81cb0262 0x7e4121413183a6 0x1a466a81cf03e6 0x7cc38f424383a6)))) (q (q (q (w 0x4c412187ff02ea 0x221a098c1d31966 0x6dc121c8590caa 0x201c0f38c7a900f) (w 0x18cc0db80ff0262 0x1efc0f8877881ff 0xf4433241318f72 0x74c49247b99622)) (q (w 0x16141268a4a900f 0x292e05e8c629073 0x19b222cc4590a65 0xbb44c54a798166) (w 0x2cc58d498b9292 0x116622c8ad0956b 0x25fa588c6bd0599 0x462274caa109d2))) (q (q (w 0x7bc3b541198d0e 0x2cae0a08b2a8d0f 0x27a455084af12fd 0x1e8a5e3c505133e) (w 0x7d43b64c1789f6 0x1a1c3c84c6383d6 0x1e1c24b88f08d0f 0x2d560be8b54990b)) (q (w 0x33c06982b70105 0x33564a98726996f 0x5340a781010081 0xa841228bb08083) (w 0x3c40854bb19436 0x2f4e5e98b6a8217 0x5640af83590219 0x1a1e63186869ab3))))) (q (q (q (q (w 0x318e3cd81eb0f79 0x1db26aec5f31081 0x1fba6afc1e303b2 0x227c3f34d619876) (w 0xf8244fcb8b0f4e 0x79c4414b8b8e5a 0x7ec3bf4d6391aa 0x1e226b2c8af10ee)) (q (w 0x358c3f64d6783f6 0x35ae18487789ad3 0x1efc3ce81d50fb9 0x35be0ef87909adb) (w 0x35c644181f90f59 0x35ce026831101a9 0x24326bac49310c5 0x23526bbcd110226))) (q (q (w 0x7d43c14d679ace 0xdc2295c52b0f4e 0x35ba12bc38104ae 0xa742e94d6f83b2) (w 0x35e624988da853b 0x235219bc397066d 0x7643f34d719ae2 0x35ee4cd887b0f8e)) (q (w 0x170a6bec30905b1 0xc245c04d7f8bb2 0x360e17683d89b03 0x278e29589e310f5) (w 0x2212488c91110ed 0x7ac3da494d929a 0x35b66b68d6f0f26 0x1dd26b7c50f0add)))) (q (q (q (w 0x2d626c2c78704b6 0x30c26c3c30f062a 0x33243ca4c318612 0x217c6ba886c9b13) (w 0x362e1ce81609aeb 0x2daa6c6c1130d11 0x96c4294b6b8ae6 0x54c0d04d8f91e2)) (q (w 0x26764ce86889b23 0x24626c9c20d0add 0x1dba6cac08d05ee 0x22ba3b7c7b503de) (w 0x7cc46b49119222 0x79c3ec4d978f9e 0xe0c4ce4d999096 0x82c5e64d9b8226))) (q (q (w 0x82c518820b146e 0x26f64de8d7e979b 0x2bea485c90b1a1d 0x17645df4afb870e) (w 0x1dbe6af876e977f 0xdc416e808505a1 0x1a7c36883df037a 0x193428d42d18dca)) (q (w 0x20ac08c87d88c9b 0x20ae12d87a48233 0x29ea4d0c9a109c9 0xd41364d0f9322) (w 0x9b604681bc806b 0x23626afc4970f19 0x2b8c22a4d7f8926 0x23417b89709b3b)))))) (q (q (q (w 0x5a42398bd49b3f 0x368e63a88d89b43 0x1ba26d2c97b11b1 0x2f3a262c4c501b2) (w 0x37402e802904e2 0x6f40dd82cb0592 0xf741a1869f0d7a 0x6e2014c6e507be)) (q (w 0x176088814d01b2 0x30140e581710e11 0x2e0447c40d9918a 0x29404f870881bb) (w 0x65e0cb80ce8223 0x1f440fd80d90f19 0x1fc40fc87b103e6 0x1c22138c1d303ce))) (q (w 0x9c4094812f1992 0x1fc43d887d10f1a 0x79c0fc81f303f6 0xd0e31488f284e3) (w 0x33241a880b30b65 0x6e983a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,71946493676246668789299004826024402958),(21,14362787926),(26,1035927981128999055),(29,896316391606640786),(32,209530010094338696736556621852831749666599765115322385),(33,1116976276444995642),(41,132506990272657),(43,15839207605),(46,708186330525489717430808944659),(48,126033247002113479417102347),(51,111611974123661),(56,9150666050926625734753),(58,16616688715103144019930474951534026758),(59,136905372827849),(63,39216972464638634777536187064275566730),(67,132503567720617),(95,6420237140058287759494),(98,129207784562862),(108,599211341913680402922005995634),(110,16242319536),(112,103375628089503363965288518),(116,5771845686),(117,66801121396443998319747208),(127,9150620989088540336225),(130,120958897037493),(132,16712081601),(133,954879131560116373),(136,8928940284290255675506),(140,963870386419859479),(143,1085489020795371696),(147,1753174),(149,8633950023789625557126),(152,864776900026572833),(156,7158160953350030549130),(161,963870386419859607),(162,963870386017198219),(163,1026919683100868776),(164,136905506914492),(165,891425031574052344718489354278),(183,163425615864559321056148537350),(195,123709823361177),(196,151046518514938761147261861910),(201,121508115734677),(203,66799055198962212339302536),(205,616566986052672832370374148290),(207,2941263),(209,544755278406032920444406988938),(217,132506923180201),(218,16175161393),(219,16644579511),(227,5903674260600472608903),(274,1117015867252219962),(275,8929151952371149299727),(276,15839232157),(280,2028404386284037923462673126735878),(282,873790147602374790),(283,873792345753075846),(284,1974501),(285,124804368777350),(286,14905419600110310195234),(287,873791246241448070),(288,873793445264703622),(289,16241918016),(296,107214464712872),(299,11437526317883373985814),(302,10847144907794660253702),(303,1117021364810874969),(305,12987606835949485096992),(309,1035927981531660455),(310,10551893412126692392977),(312,1089933788496535585),(314,25942769225122153478127861994331950864809295323162),(317,8486322025257252348046),(319,1117025763528982617),(320,72846377841457033391915177),(323,7627097171416228316220263823319101),(326,15100797085),(327,1117025763595878580),(328,123709823328401),(329,10994736881380184383498),(330,72844938756707060769087634),(334,8707921659765693186186),(335,128654538801323),(336,128654404575370),(337,1917043),(339,247606446115904219445924741148),(341,6715331001493094449206),(342,15100797073),(345,1067478468093370536),(349,7600927853163855601718),(352,1089984369185931377),(360,8782716688776668839248514517295126),(376,123616834470152191827386402),(378,66497856833787026402869393),(398,8855504605810728960144),(399,1080969475564880016),(400,11142189240628413808657),(405,72846451592393535088066716),(407,11289920815357093109778),(410,100067639189650),(411,869290946692645017),(412,963853886832238615),(417,136905438937190),(418,819734304602578998),(419,7626485626920758319577906935300162),(422,11806461178467179749408),(423,869294795654430866),(424,720663362090942603),(425,66497856869826268782346380),(426,14765433011),(430,16242098262),(431,9150404801458388541468),(433,31435871654542306642878486),(436,282270278373146871828672757766),(437,708159737625585710627062800398),(445,11806208971389213605905),(452,16107626608),(453,106114483224721),(454,869296444452053046),(455,55314591967526261657600136),(464,9039751374564666638488),(465,247607957310063223079140941863),(477,96718529974000387191210001),(480,31435871654537908059422734),(490,1292558934397468686),(491,13872964974300141256760),(496,1008905284121591904),(497,7121289990348245041297),(498,1058442681200550027),(500,326709291443578763060133405436107263696928),(509,47153494062834282639663137),(511,1103514963975757970),(513,14794739153262386675778),(520,14295728282),(524,14206428078128464511811598),(525,14508844000472858901004305),(526,12027736546106405347334),(531,127008023109774),(533,127007485706375),(534,1035947225669820618),(545,7416487435122425118868),(546,10335526995),(552,1486246156249423882),(553,1089994819244777677),(554,1425454),(556,1053963273178300555),(561,1053955576194228362),(564,869291496448450713),(565,1008919578443644982),(566,1026942225639629000),(568,1008911880251637793),(569,1445673074652561422),(570,188030850195478),(575,68915413320603656676008073),(580,123314603015258981706301506),(594,96768164479022),(595,1522279351851835410),(602,1089988771796639890),(607,26296202859679909463449626),(608,1090003058870198351),(610,16617236399593237087901235419493253126),(613,1089992620221554834),(614,71032730821583759226257542),(618,55616823422433217888854151),(619,134705946730703),(628,8670996659068152242370),(630,869295894964723857),(636,122408203798455938494070850),(638,108202661326189092844003375),(639,1602473784304346536324238242103311),(641,15237406969485557424159),(643,9187505488733838868674),(644,8412692696941886718105),(648,9187505488733100589209),(652,86446313615642172389064735),(653,9187505493132019597506),(656,1089992070465749194),(658,106115020071065),(660,819754099772031030),(661,1008889889078911009),(664,7121294489000137203854),(666,1013425378637856907),(673,30226576963107594317611036),(679,4464548965583463874585),(682,12987052816778924843040),(687,1026942224498704541),(690,129207381893308),(698,128654941454504),(699,194621209395299),(701,5030641769895663112414069523923122),(702,1859799),(703,15705358563),(705,206716307021912),(707,702645114417979425),(716,132506923622627),(718,10588976087196683132960),(719,128106460790951),(726,10551929453568162258958),(728,13282160193960348811304),(729,1089984369185931361),(730,871584749912597875665628561425),(733,1589801458478759958),(734,26296534923593984359268377),(736,8855486620551492485288),(737,9150670557827942875336),(738,1117024664621359272),(740,10551929453568162258970),(749,132506923630797),(755,1080994218401956012),(757,1042470036902331519248535846944),(758,1116992773347090489),(759,1801504180029521972),(761,1116998270905163831),(765,931039112868091513011654033446),(768,7626953570371634206016490371997718),(779,13872496542212319518776),(780,1675403390463148084),(786,1117027414004367540),(805,963857191876902935),(806,75264524628598618993664194),(809,133056612122702),(812,224308023345210),(821,14351864145614343323654),(822,13892698251),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3449143),(829,1400676665629884454),(830,3514655),(831,3547451),(832,1860017436120989718),(833,2271889873848535090615370251567138),(834,14794739135668052885538),(835,702645114417717281),(836,10551893420373096783894),(837,3449113),(838,3514649),(839,3547417),(840,86441406191725022686732313),(841,3416349),(842,3383583),(846,9150593972441799458873),(847,3547423),(848,2271889873848535144671761798807592),(849,3187043),(850,3187015),(851,14352026281799475060742),(852,120956950569102),(853,3186987),(856,3219795),(857,824254950418817166),(858,133052987965608),(859,75263602025642968384438408),(860,3481903),(862,3547439),(863,3186995),(865,72846451146479989051293728),(866,3055923),(867,8892389114796842573969),(868,289712426013869455805281026054),(869,1089970077414260850),(870,9150404794861318774800),(872,3547447),(873,1117024657037074511),(874,13872496542762075086873),(875,130305953980587),(876,80273610948675),(878,129758144053387),(880,299610809352780439751368302624),(882,3547457),(883,132505916514461),(884,73145878858442069913640993),(885,8117346603139205382289),(886,53198971783200660266270860),(887,55919313131750608111542412),(888,14942313105852063088706),(889,13208413754460270772262),(890,711649014735487006),(891,1035908187906162790),(894,3383631),(896,3481935),(897,3514703),(899,3187027),(900,1089951383434608754),(902,1080944184179867760),(904,3383639),(905,3449175),(907,3514711),(909,2810167),(910,132506923622601),(911,702641815480746012),(914,3514721),(915,1116972981198831736),(917,1053922586415644778),(918,477896845173195353846318374943),(921,3383655),(922,133606502310101),(923,968384981230633102),(926,1982659),(929,2040035),(930,16242032718),(931,36574286196933771584536624),(932,3481969),(933,1085473625417785504),(935,8117382631936224346265),(936,222109201236019),(937,128652659474566),(938,1859767),(940,36574286124867380446691360),(941,136355885244595),(944,133605428265141),(945,132506923212893),(946,68917073730254814762475673),(947,11806208973589243494429),(948,23879015370781403396653070),(951,711654512695713825),(952,132506923311249),(953,133605428011155),(960,181426532737034),(962,1035941171577012321),(970,684627416971264024),(971,1117025764669882573),(978,16624574905800796888285198),(987,4464634531228745654297),(988,1098999268243832988),(994,1090003065044353121),(1002,133606502006965),(1003,113648177709826064551198776),(1010,131947905540154),(1018,134156593627341),(1019,819735405792378934),(1021,80273610948666),(1023,864771402066083904),(1024,126458200187085),(1025,106114483200145),(1026,927821796849270862),(1027,1843233),(1028,113643491624268673533354039),(1030,1008886590141939808),(1032,74962293182703809685160130),(1034,36573843362462369484898329),(1036,8154420235271450837128),(1038,13208332681419566997542),(1040,123616539322239865447612450),(1042,132506923507913),(1045,31131869222130632009891854),(1046,1099010266178748593),(1047,4868174493749455839422537333293168),(1048,113812943659143),(1049,11437508310082001494038),(1050,5903674262249538740366),(1051,7121262966551994310710),(1052,15772459182),(1054,58337349238422802915295372),(1060,9150512902143969075257),(1096,1080949678986092572),(1099,1445722007819452472),(1101,299615645461891771489036132384),(1103,1008893188151312417),(1110,810742502202245148),(1120,131955220553786),(1121,103915124400186),(1126,1080962878159519856),(1135,1035926881885814886),(1137,1053941280395296874),(1148,1982698),(1153,1080969473349263407),(1154,1117005965339533409),(1155,1117024664017289336),(1156,11142049619144025038865),(1157,10588940040805330313248),(1158,1445673074652561430),(1159,68917073748269213271957657),(1160,8265069192108703334433),(1161,8892393592006714204190),(1162,9150621011627119288416),(1163,4464580488031405129753),(1164,19647110820264355939139598),(1165,3449209),(1166,16174784685),(1167,1445722008624889912),(1168,36574286156377732283760672),(1169,1085473075997606044),(1170,1843360),(1171,3383599),(1172,1090003066252558450),(1173,2892063),(1174,129207381934287),(1175,1026944423119298713),(1176,36573843430029008950460454),(1177,1080990364070625377),(1178,1080950781651984414),(1179,788217906391629963),(1180,9150548930945954291766),(1181,3481959),(1182,127008023109834),(1183,129208120107209),(1184,13892804747),(1185,14765645963),(1186,11142297321521979711530),(1187,846764701547470988),(1188,11806425149669892284448),(1189,195612359634028520365793452054),(1190,8855301932278463569979),(1191,13892698183),(1192,846837432704650965130858979350),(1193,932333094467477639),(1194,8412728729038313152706),(1195,1013406134097330321),(1196,11437526296992653131814),(1197,72846488039968136470396960),(1198,14508844018487257410519054),(1199,10551974489564368805902),(1200,1013416029701980302),(1201,121508920557632),(1202,16175161576),(1203,914316493377355804),(1204,132506923385002),(1205,123709823656089),(1206,15101075609),(1207,132506923581642),(1208,19647258394216945615552526),(1209,103914385440826),(1210,968361891486441614),(1211,968361891486449817),(1212,932341340871843994),(1213,1089984367172657249),(1214,1090000317541171405),(1215,129207717478605),(1216,86322065752122),(1217,716158662817660986),(1218,1026944423119028377),(1219,1026944424931295426),(1220,120959232483488),(1221,34154552733070276633559054),(1222,67705712620638843091951633),(1223,8264857495984155508782),(1224,107212988186779),(1225,29319845722916825407553565),(1226,1802435),(1227,3383607),(1228,36574286084320138514333728),(1229,864778000343506977),(1230,195611453197918226425913270294),(1231,1876188),(1232,1292580927314640918),(1233,26599578080260235488083990),(1234,3088727),(1235,1292563883072307222),(1236,1292563332980850710),(1237,12885844032),(1238,869290946961080477),(1239,106114617548960),(1240,1026919682966642856),(1241,125359158264002),(1242,9150593984536427307062),(1243,129207784300683),(1244,932341891634380959),(1245,14315123807345938333762),(1246,9150670557278186832060),(1247,702614872076328991),(1248,29319845722916825407553568),(1249,7084265876919165763648),(1250,932341340804694166),(1251,864778000075071521),(1252,19647258394225192422604814),(1253,118208238706835),(1254,2941271),(1255,1085473624679514269),(1256,132504104575136),(1257,1049465171377447046),(1258,26599578080260235488075790),(1259,129757137608861),(1260,120960373612683),(1261,1035913683047817277),(1262,1089956879381569597),(1263,120960373383315),(1264,10551803340134145040398),(1265,1008911879848984609),(1266,1035914786183626779),(1267,128656686055521),(1268,614091408168631960482851913922),(1269,129206173802669),(1270,931027632500050764523907579929),(1271,15705161806),(1272,11806208971939372072977),(1273,10335445067),(1274,716158662750707862),(1275,1695939),(1276,124807523311784),(1277,7651246166),(1278,113809588076679),(1279,128655814009000),(1280,106113543676046),(1281,2028404384168011861222355525255174),(1282,16644915320),(1283,644057631560024080),(1284,15704768542),(1285,16644980856),(1286,15704965174),(1287,106115020095641),(1288,7651115062),(1289,19647258394225192691040270),(1290,113810661818503),(1291,1008893738108371040),(1292,15033262176),(1293,1053938531213361290),(1294,62569069276470813786333327),(1295,15705309280),(1296,15101034613),(1297,932339692342485135),(1298,711654512695975969),(1299,16242229475),(1300,932333094467453063),(1301,129207784136843),(1302,129206509420686),(1303,15772278926),(1304,1080987069696835662),(1305,299601136617913825975664427040),(1306,927828388549615631),(1307,131955220938849),(1308,13872496541113814548536),(1309,132506923581610),(1310,1080943079298834479),(1311,932356185352691847),(1312,11806907063417927303200),(1313,134156593750236),(1314,1080987066475610142),(1315,7084261359569871495198),(1316,10551974491763392094230),(1317,7637740263871517638790),(1318,9150666047630171045977),(1319,606661953990305974191867232288),(1320,1026936177319018690),(1321,14764630043),(1322,1053955573241077907),(1323,1008893188419747873),(1324,19647258430258388293386262),(1325,1094506666551378101),(1326,15839494325),(1327,120958024523918),(1328,864774697848676383),(1329,96218677321870),(1330,711652310518341665),(1331,54408192786748712834834463),(1332,289712427268365160154757873716),(1333,133606502269139),(1334,106115221594272),(1335,58034896418080613427060769),(1336,58336906516558436010918024),(1337,132506990731465),(1338,1090003058870198289),(1339,16175136817),(1340,13892837515),(1341,1597594),(1342,282280555201983913344918634514),(1343,13208954253485764526150),(1344,1013416029702013078),(1345,1843416),(1346,720663361620656174),(1347,129206710821018),(1348,1080959577744744497),(1349,1080943079768596527),(1350,711654513232846881),(1351,15101239507),(1352,950371132476932238),(1353,133605092835482),(1354,3449191),(1355,716156463526002742),(1356,8412710712439907877058),(1357,113813010899103),(1358,864770300876283968),(1359,87421241942158),(1360,8412728726839155589314),(1361,864795044385005724),(1362,123709823377565),(1363,13872496542762007986201),(1364,1085496718316282025),(1365,1058442130840871051),(1366,932356186829086879),(1367,15704719384),(1368,106115020226720),(1369,74960522106096258303393944),(1370,129206509101195),(1371,16108044400),(1372,8412728719690920632473),(1373,869295894763380881),(1374,15839469781),(1375,15772262554),(1376,15772278982),(1377,12986944727638752886809),(1378,16376406204),(1379,26599578134303431016529942),(1380,16242311280),(1381,14094540954),(1382,10551929440923711389721),(1383,123709823656081),(1384,1053963273178300620),(1385,16926990841650492131688462),(1386,26599578134303431016529945),(1387,8855473044873370263623),(1388,8412728726838417309849),(1389,10551803340134145040406),(1390,711654513233231905),(1391,129207784546506),(1392,129207784562893),(1393,788217356233130129),(1394,87971601817742),(1395,1917111),(1396,1116976276981882938),(1397,1396214294534086678),(1398,16926990841650492131721238),(1399,26599578134303431016497166),(1400,123709823656093),(1401,26599578080272879938953242),(1402,15772434637),(1403,106115221414045),(1404,129207381631133),(1405,10588976069602349154329),(1406,123709554892945),(1407,123709554942105),(1408,15772278919),(1409,15101296673),(1410,15101296729),(1411,136355885252787),(1412,13208413754460270772294),(1413,61056435924611024069853206),(1414,15705047104),(1415,106114483216529),(1416,1950084479993561102),(1417,11437373169657520209951),(1418,12618009843415447429145),(1419,36573843362462369485094944),(1420,806232304901111955),(1421,129206508961931),(1422,15101239456),(1423,9003074082841747325122),(1424,7158129430352400441490),(1425,1117010365533331514),(1426,931027631725287513428106608672),(1427,1020159314553834893220843552800),(1428,103673506144330821719752736),(1429,968361891486376071),(1430,108211921663782136115421254),(1431,927841585306451985),(1432,10551929440373620023313),(1433,1950143852950315030),(1434,10551785325185745502233),(1435,14764564507),(1436,9187541523577433555138),(1437,14764630091),(1438,132506923532469),(1439,1117025764334338260),(1440,132506990485703),(1441,129757137477805),(1442,12618036865563303231567),(1443,1117025764334338265),(1444,11806353092076122865689),(1445,1085473625686147217),(1446,132506721984657),(1447,810742502202146832),(1448,106115221397649),(1449,14352192925980401221638),(1450,129207381516427),(1451,129206509420559),(1452,98967590600762),(1453,133050571563105),(1454,123709823836361),(1455,1085496717913694368),(1456,132503769030773),(1457,10551749296938616537105),(1458,932332544577454225),(1459,129207180632271),(1460,8671005661869159080130),(1461,1058456974784544867),(1462,1117025764267008173),(1463,1026931779137937562),(1464,7121262956105425625142),(1465,129207784562827),(1466,127007486197961),(1467,129208120172751),(1468,8892389114799325806786),(1469,1117015867454570701),(1470,103916064104594),(1471,16241590296),(1472,16175161520),(1473,819734304602726454),(1474,927841586380546102),(1475,1080963972637048849),(1476,1080987069697146934),(1477,4543737650481146651058823999266847),(1478,869290946491195534),(1479,1080977172481187894),(1480,86871888846983),(1481,123615100291544634567647238),(1482,8855364982675931406369),(1483,106114214731921),(1484,1090000317876617386),(1485,87421443268750),(1486,932356186829086859),(1487,8486322025257252274310),(1488,8486466157489234174016),(1489,990891984317841462),(1490,896312544523829383),(1491,14765605011),(1492,113812742463647),(1493,1585388571379564576),(1494,932341341341606023),(1495,8855139800492855271457),(1496,70729503071348494047494282),(1497,15100805277),(1498,465519862336850895076083253388),(1499,932341891634348177),(1500,1008923974476701785),(1501,36574175471422335722389542),(1502,932325396946477086),(1503,132506923311279),(1504,8892393599154479521930),(1505,73147133381172415805235314),(1506,1026936177184751770),(1507,614089292179476720212740997314),(1508,67707778714526292569571424),(1509,1053938531213467790),(1510,8855446074959766757535),(1512,7158124910807975280774),(1513,71032730763036967358947466),(1514,11806208973588706598929),(1515,968361891486474387),(1516,968361341193633816),(1517,65289410746611903719719060),(1518,1058470171138965642),(1519,87971601719435),(1520,8707854100274127143068),(1521,129207784562858),(1522,131955220701281),(1523,864774697848881185),(1524,1445686270402904102),(1525,116009148244110),(1526,13557293213),(1527,73753330487602236186132664),(1528,8486511180284925698087),(1529,8966144552701491953818),(1530,127007485845639),(1531,79172421148730),(1532,113259362263098),(1533,711654509541597217),(1534,1080987069697228864),(1535,927828394320977935),(1536,26599578134316075467399194),(1537,12617969311018801094687),(1538,87421443252359),(1539,1080987069696950302),(1540,1085496717980582060),(1541,1080990361252012111),(1542,927828395126538267),(1543,1080950782457413659),(1544,160949132097932079029763121166),(1545,67706930240854047609593887),(1546,26296202859679909463449614),(1547,7600743172038122463310),(1548,1080977170870575134),(1549,827016490278240978391219650574),(1550,15772278855),(1551,8929021365024385925136),(1552,9150620988537844391975),(1553,132506721837201),(1554,788217906391597191),(1555,788217906391621767),(1556,87971601784979),(1557,131946697408529),(1558,8412526042313250930856),(1559,8855094756801476567119),(1560,8892127876875826094138),(1561,113259362132026),(1562,113257281757242),(1563,927828392240463889),(1564,810742502202261534),(1565,711647913545687070),(1566,864790096045736000),(1567,129206508986507),(1568,1008911874949382161),(1569,1008911879311581248),(1570,972895730300797075),(1571,8486466149785069477952),(1572,101716571013289),(1573,15101149331),(1574,123159127916602),(1575,16174669997),(1576,129207784300717),(1577,16107069552),(1578,1013397337601654926),(1579,79172421296186),(1580,131951059804218),(1581,131955220938810),(1582,15705358438),(1583,128656685801569),(1584,8412728725738905682080),(1585,702645109116059681),(1586,1080977173152276544),(1587,131956429406352),(1588,1053957775351300234),(1589,788217356300238983),(1590,131957099987041),(1591,66498041368780108440174737),(1592,1116971880478941263),(1593,1117015866715799672),(1594,1089950282312196193),(1595,6789226075724599992455),(1596,7600878270131204579382),(1597,16241639454),(1598,927825092631789585),(1599,6494015110253986848910),(1600,55617118610871343442477204),(1601,6494042137350382952583),(1602,1080990364070625359),(1603,96768768532615),(1604,8892141388779454971934),(1605,129207381500043),(1606,15101263905),(1607,752189109372567687),(1608,1013431425616298014),(1609,15435980902),(1610,1080972771884908641),(1611,1008923972396064826),(1612,8634085150470546735193),(1613,8892141388778314014750),(1614,123709555220625),(1615,914317596245057682),(1616,963853889651286074),(1617,1099003666827329724),(1618,134156593750204),(1619,134155184021661),(1620,74959009283906837427200087),(1621,13825368142),(1622,1117015867252736089),(1623,824246703410520199),(1624,133054732312673),(1625,100616052662419),(1626,106115221545133),(1627,61661120461090940959932552),(1628,1008919576833032222),(1629,7121294485151041167390),(1630,66497856829283426775498896),(1631,8412728714191080464529),(1632,127004197142558),(1633,123709823377553),(1634,15906463915),(1635,96768768458791),(1636,87421711687819),(1637,16175112368),(1638,824246703410618515),(1639,113810930253963),(1640,1080990368231719014),(1641,7121168378859754864656),(1642,614080827300387933460003635320),(1643,1062978719843729580),(1644,113811198763143),(1645,9150639029324163661929),(1646,4624869764775942602002249773301894),(1647,1116991675178483832),(1648,16174678189),(1649,1117025764669620397),(1650,1085497265521926305),(1651,16643981427),(1652,68917073748281861346967709),(1653,1117005965339533329),(1654,124806650757288),(1655,9187505493132220924098),(1656,1085463728873529489),(1657,8486430102296889712670),(1658,14094147738),(1659,11437499272096421175318),(1660,15033327712),(1661,16242180192),(1662,927840490828922958),(1663,8486430115490425069607),(1664,133594555342871),(1665,15101264029),(1666,100949106358957323512569887),(1667,11437373169657520111647),(1668,8486367051903113371681),(1669,869298093987979409),(1670,720663361889624199),(1671,13087522972),(1672,11806208974138932191257),(1673,11437247068317056942099),(1674,128657893621819),(1675,8265069139324829949967),(1676,23878056036510077672480790),(1677,5608458783280471924752),(1678,58034269170230913495998497),(1679,869298093920878737),(1680,136354273886236),(1681,11806461196059701379097),(1682,10604142622),(1683,129206508961863),(1684,9664618512),(1685,15772278799),(1686,129206509232273),(1687,16241524752),(1688,788217906391629969),(1689,9150675064176684843182),(1690,129207381909651),(1691,8929282598548227899470),(1692,1085496717980704942),(1693,10201489432),(1694,8855148809893817745441),(1695,8892366571509669814442),(1696,129206509232287),(1697,7121271974300937879709),(1698,15704784992),(1699,15101075613),(1700,1876193),(1701,8929215034653381017714),(1702,217903743965704379781087436817),(1703,8264843959342521901081),(1704,133605428486346),(1705,14508844018487257410519057),(1706,128652524609552),(1707,1085496718316142761),(1708,534854175943384603354314457224),(1709,1085497266461556937),(1710,9150449851754151936057),(1711,1089950282312196175),(1712,1080950781651836958),(1713,8634085138372831223839),(1714,8265069192107898028065),(1715,8634085111984552419361),(1716,8634085138376321482785),(1717,8892195431974982647824),(1718,864778000343957537),(1719,123709487841433),(1720,8634085138375918829601),(1721,7121204408760111603852),(1722,131956429406266),(1723,19647258425742143007178777),(1724,1117015860944183375),(1725,1008911880251736097),(1726,1085463728604979342),(1727,1089994262777307215),(1728,132506923163793),(1729,11806425149670160793647),(1730,8486322008206566809616),(1731,1085466478122246202),(1732,48060594291948071934803992),(1733,75263602025646816876462216),(1734,86441110935733452277014553),(1735,8855473083357954695207),(1736,465521373494125413362618785932),(1737,123709554942097),(1738,279798327561762279809043578897),(1739,8855446047466539458593),(1740,8264961087019841667105),(1741,299605367821352953635194265625),(1742,716156463458951214),(1743,279798327561780294207553060881),(1744,160950038533970314825782403086),(1745,1089994264790581361),(1746,1089994268951330929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231609781290e11 0xf0c0ca8a710d95 0x4445724a71878e 0x1ec40fb878d03a6) (w 0x13025e7c6e9118a 0xf2c5b288bb1696 0x7dc3c68bcf01e6 0x74c37488c50f62)) (q (w 0x1b2a374c271110e 0x3441858311141e 0x231404f81cd00ca 0x7b40f887b10f1a) (w 0x221c0e986e90fa2 0xc44365406584e2 0x54c08380cd1576 0xe4436540cd82a2))) (q (q (w 0x1b2c1c88b5081a3 0x5463e8807b0622 0xf9c374c39701a1 0x29c4067807b02a2) (w 0x5e43848033005e 0x1e343d8888701e6 0x31fc36541518fa2 0x1ec37483e70786)) (q (w 0xf0c2a98c6e94e3 0x29c418886cb020e 0x1bb2538c7d100f6 0xf1c1e186cb0622) (w 0x1f4453880cd0342 0xf0e37483ee819b 0xc4436581071079 0x2aea1e1c3c3018e)))) (q (q (q (w 0xf0c03d83c71b22 0x1e343e88151019a 0x7840f281db0f62 0x221c0e980650fe2) (w 0x1bbc0d0406584e2 0xc2c03d83c71576 0x41c6b986ca819b 0x1345e14151819a)) (q (w 0x1ba40a881570342 0xf8c3654151819a 0x1ba4083819d0787 0x32c6a186ca833b) (w 0x5440ce8157009a 0x1e343e880cd0dd2 0x72c3f881e503b6 0x194138888703a6))) (q (q (w 0x13429286ca8197 0xf0a066c6e902ae 0x1ba40668191020e 0x76c3c687d11006) (w 0x9c444381d303ca 0x16ca066c0cb00ca 0x5c406c87090172 0x44206cc1cf00d2)) (q (w 0x1f440f8878d02f6 0x3343f881cf01b2 0x32e03281d30196 0x72c0b88111039d) (w 0x7b43f8878d0fa2 0x32c3d881e103ee 0x2362032c1d300ca 0xb2a032c065100e))))) (q (q (q (q (w 0x64c0ac40cb8746 0x243c2b640cd8ad6 0x2b3457d888681b3 0x240446583b50796) (w 0x14542828ac50f62 0x22ec6bf84d30a2e 0x1fc4521845b11fa 0x33d40b1817511f2)) (q (w 0x19445388e914a2 0x41e26484d30816 0x6a40d281ff0101 0x23a45508d7e82a3) (w 0x2a946bf419d914e 0x115c45d8b7911fa 0x23a447c8bed08b6 0x2de42604271914e))) (q (q (w 0x116c22b88bb0787 0x236445388e911f2 0x27b4326890087c7 0x246c36d82c111fa) (w 0x22ec13686990d2a 0x1e3427888a711d2 0x290455344c1822a 0x1a6434a891b0db6)) (q (w 0x128c67a44c9870e 0x2ca459884e102c6 0x146c48083870992 0x1ec408a84c108a6) (w 0x86c10a878d110e 0x232c1f1856d0432 0x1fc42788065114e 0x2d1a1f1c8e904e2)))) (q (q (q (w 0x23a4550850d08de 0xf0c23144c1914e 0x6f404284831176 0x10fc26088d900ca) (w 0x229c474846f0826 0x246c36d8b248787 0x2c9a269c6990d2a 0x44c50845158db6)) (q (w 0xe1c26983c30c9b 0x9c43f884f100ca 0x1ec4083890109b6 0x23a45a3846f0a12) (w 0x13121e1c3e3114e 0x5340a7801d00b2 0x1a7c347895f0372 0x190c3ac875f08ce))) (q (q (w 0x215430a83830226 0x221c1e581b70cca 0x142421787b10786 0x24045a3846f0826) (w 0x229447388a711d2 0x41c27880651036 0x130446c82710fe2 0x115c47c427187c6)) (q (w 0x229c47482710a0e 0x67445d427187c6 0xf7c15383dc833b 0x1a5435c86db0596) (w 0x2740dd895d0d36 0x2b044bd42a785da 0x23f4560819c8787 0x67645388e916f2)))))) (q (q (q (q (q (w 0x17742b2819508ed 0x148429c84e7033a 0x41c13888f90a66 0x41c64588f8820f) (w 0x12a456f8412820f 0x23a445389b30a66 0x124c2b388d8833b 0x1864362832e84e3)) (q (w 0x11de2a48d7e87c7 0x2b02260c2070395 0xbbc48444d3887e 0x141e4a784e289cf) (w 0x2202284c0ff1111 0x26840df45658c5e 0x176c2db88108d8b 0x25922dbc409081a))) (q (q (w 0x35ac41342818502 0x1ba61ab86648bb7 0x1bb6008800b19b9 0xa7c15080b5199d) (w 0x184c3aa857a853f 0x17b62f68d5c8af7 0x15aa348c1df0d21 0x2b42377c55b0406)) (q (w 0x11ea408c5e10bb2 0x1c4c38084e51676 0x16b409186990d36 0x66e2ec819a904f) (w 0x23e241ec44d08f5 0x243e2ec89098c4e 0x243c4afc0771671 0x18a411c862b1002)))) (q (q (q (w 0x66c329490f93ee 0x1982520c8b3111a 0x1dc52048119022 0x243c3a185d90c4e) (w 0x1dc313865280ef 0x18ac2904077921e 0x243e0ef8d768ca7 0x1382424c84910ed)) (q (w 0x2b32520c4fb022a 0x2740df4a5183be 0x11c09a838e94e3 0x193c1ad839e871f) (w 0x63c01981588c9f 0x2b4602280d501a6 0x17aa56fc03301a5 0xb4a2f5c6990d2a))) (q (q (w 0x261201ac2d7006a 0x87c4c242d78412 0x2bee28e8afc843f 0xa1e30a85d7050d) (w 0x36213bc2770d05 0x16a449040d9842a 0x17c62fa85f105ba 0x1a0e42b8a39109d)) (q (w 0x248636d875713d9 0x137c25d85fd01c1 0x123c24445fd8e1e 0x123e32a88548913) (w 0x2eb450d49ed8c5e 0x2bf66a080bd000e 0x2f45cf85a505b5 0x16940398bb08b4b))))) (q (q (q (q (w 0x2bf405e84830902 0x166e2cd89d28b4b 0x169605e8a2f0b49 0x74c10485ed0ecd) (w 0x2bf62a486a893a7 0x9ec0a280730e6d 0x5f40e681d10412 0x20fc4f68afd0fee)) (q (w 0x14dc2e68a6a80e7 0x19542a488550a72 0xe416d883f1436 0x9ee039800703a2) (w 0x215420b862f109d 0x13c432a84e30e6f 0x1b6c2a487110ad6 0x1eec41f83b907ba))) (q (q (w 0x1694423884103d6 0xac13d81c1021e 0xb7409787990282 0xaec3dd8073190e) (w 0x1ce03985a5190e 0x189c49c85ed0d05 0x246c42a86310c5e 0xbdc5ea86df0caa)) (q (w 0x2f820e0c841107e 0x70442985d9167a 0x28343dd854914be 0x25844ab877518aa) (w 0x5ec3fb407380e6 0x70603980b70162 0x47e2b7811f0ad9 0x137a13dc655107d)))) (q (q (q (w 0x1bf4388847b13e6 0x189c4e989390db6 0x213c20b865510aa 0xac10788410412) (w 0xaee042884713da 0x3a615d84db01d1 0x14da15dc4e91505 0x3a441f44e98a92)) (q (w 0x1eec03981c1124a 0x72a039c28d0b4a 0x2a5c0e540e98556 0x1dd46c088528383) (w 0x211c50684950926 0x1ce039884b0b4a 0x126e24d849f1375 0x1204241843f08d9))) (q (q (w 0x127e3978b2c88db 0x14da2d2c50b178d 0x6da341c533193e 0x24341ed41b78c5a) (w 0x1fde236856e8e5f 0x2436438837f10b1 0x1fde05687f71985 0x906120823f0635)) (q (w 0x21543f880650b59 0x24e6530887a8637 0x25863b583830f1d 0x129a4e9ca2f11f1) (w 0x27b627184e5096e 0x28ec60482af1701 0x297e49f89b293e7 0x2512530c2bf0ccd))))))) (q (q (q (q (q (q (w 0x1b9435e83dd0752 0x48c21388ca94d7 0x117c14d85d4884f 0x25741d58a1288bf) (w 0xec423983dc92bb 0x11ce04e895d0752 0x354509c0630105 0x8fa57ec04d01a6)) (q (w 0x116c4a18037174e 0x11ca592cac1145e 0xea44854b2785da 0xea6176895d0376) (w 0x1932485cb790acd 0x10941e1464d89b6 0x229c47484a90826 0x23642ec88fd0bba))) (q (q (w 0x22ea1e1c1070ad6 0x9fc60044a984e2 0x18d45cc4b319196 0x154c2998ba707fe) (w 0x2cc442a4b3b91f2 0x175451386290c6e 0x19940c5856b0786 0x19447c85d31676)) (q (w 0x58c5f687f1020e 0x128c5d387090a72 0x2cc21e1c5530a66 0x18dc0c588550ad6) (w 0x41c03286290cca 0x1ec2598c1630aa6 0x18ec13f838f15aa 0x11c6c5438f9196)))) (q (q (q (w 0x18b442a890f0f62 0xacc443856b071e 0xed41e583cd0316 0x19447486650cc2) (w 0x133c1e18163020e 0x128c1ff8b31096a 0x2fb43f887090a66 0xe3e2a98539174e)) (q (w 0x23f42548a1d0909 0x6742e784250bb2 0x14e40838995144e 0xe3c57c8ba70e12) (w 0x18d447c83c30aa6 0xc5435a438f871e 0x236459e8b810b66 0x2be4138856711fa))) (q (q (w 0x41c1c7845b1176 0x2c72083c55311f2 0x361c5c042718432 0x33ec249886d167a) (w 0x9c62a988f904e2 0x125c67d890b10d9 0x104c1388d2f092a 0x219c2a9899511f2)) (q (w 0x2bd42be852084e3 0x19921c7c40d08ae 0x217c26b8b251186 0x23e41c7841304e2) (w 0x9c62a9899510ce 0x2e021e1c4c914a1 0x195413841b38366 0x98416a4271820e))))) (q (q (q (q (w 0xffe2498cfa85ab 0x12a629c845b1869 0x2194153896510d9 0x2dfa153c85f0ff2) (w 0x18b40b0883f121e 0x198459f86490c8e 0x6440c5804b18f6 0x102c0b1898102ea)) (q (w 0x25cc1da855304e2 0x12e08386551186 0x12d20c5c90f107d 0x102c00481918c56) (w 0xc045c087e4899f 0x133c11f80f10346 0x2cfc2df82a708aa 0x102c20489950302))) (q (q (w 0x116c42f8cf51186 0x79c47c804b0a72 0x154c138856d19f6 0x68e083865512e6) (w 0x20fa0c5c6b30315 0x135e48782a78c5a 0x2dfc02885110d6d 0x133c11f80f709ae)) (q (w 0x26540d18199167e 0x9c4205840910ce 0x33d44618973076a 0x41c32a85530096) (w 0x3dc078815c8333 0x14441ce862b096a 0x146205840900a2 0x1a5419684ff0379)))) (q (q (q (w 0x44c1be86db14b2 0x3c60ef86551a22 0x2cfc0288b7f054e 0x19543fc885b10ce) (w 0x26540c081990816 0x230c4b983b504e2 0x14e422d885f19ea 0x195447c85530096)) (q (w 0x102c0c84051820e 0x33ec5c08a368323 0x335c2e882cf03fe 0x1d0c35481cb0dde) (w 0x2cfc0c880f70c8e 0x116c2058af90cc2 0x14463d88f90a72 0x154c138804b19ea))) (q (q (w 0x1460ba81508097 0x199a0a8c4a911f1 0x217a025c5530096 0x5444c084931602) (w 0x154c0c38cfb11f2 0x195447c85d910da 0x30d20c3c04b020e 0x31e1f380c713a6)) (q (w 0x124c0dd8d2b10bd 0x21641c381918bd6 0x32f40d58163018e 0x154c47c8af9034a) (w 0x2dfc0f08ae91416 0xe1c0b18190818f 0x2ba450588f902a2 0x14463d8b7f03c2)))))) (q (q (q (q (q (w 0x85c5ad41518812 0x21b4063815110b2 0xd6c08386550bb2 0x18941b0805118f6) (w 0x102c57c804b0cba 0x154c138840911f2 0x18d443040c7830e 0x1a5448d8acd0fae)) (q (w 0xf7c0b186db0dbe 0x216417b81a9070e 0x74c10d8d2f0102 0x31c67d856d0432) (w 0x14463d818716fe 0x1024505862506c2 0x154c138840b15f2 0x195447c85d910da))) (q (q (w 0x12c32e8615020e 0x154c4ca8cee80a3 0x194a040c40910ce 0x33ec61a840b08b6) (w 0x154c13880510102 0x23e402585d910da 0x150a028c1070caa 0x2ba42a7861708ce)) (q (w 0x246c32a885b10ca 0x282c1c383db0dbe 0x33ea040cb7f03be 0x604315808116ba) (w 0x3c441f4081885e 0x115434a86b3159a 0xf740428a350db6 0x6b43fc885b12e2)))) (q (q (q (w 0x31e32a885f03be 0x216c04284ff0315 0x344415340f18ff2 0x1a5426486db1416) (w 0x8fc06b80f1037a 0xb7417684551906 0x217c6cf8d2f018e 0x1484325845b0b9a)) (q (w 0x230c0ef808106ba 0x26540c083b512e6 0x21b4138840b0aa6 0x195447c804b0bb2) (w 0x61c5bf81ad020e 0x14602885530cca 0x116c42f8aa507fd 0x21b40288c7b17da))) (q (q (w 0x41c32a804b0bb2 0x3042025c8f90aa6 0xdfc519405186fa 0x56c2238a988103) (w 0x14744f440c782ae 0x18543ac40f18a2e 0x17fc30187b6820f 0x56e0c6819682a3)) (q (w 0x61e39d875f0bf5 0x16b20c5c21d01a9 0x367a0c6c1231342 0x7843d5419183c6) (w 0x24e20cbc7eb11a6 0x271c3d387e703be 0x68e1838cca8333 0x22320d2c30b07dd))))) (q (q (q (q (w 0x45c27141a993ee 0x73a11fc4f7042f 0x9c605e897901e6 0x214a153c59f0bed) (w 0x186c416432d96e2 0x111e0b48d5286c3 0x12a60428a2f17fd 0x1e5a267c91f1291)) (q (w 0x2fa44a444d78aa2 0x14463158c9889ff 0x2a9a28bc417104d 0xf6a2cfc6991236) (w 0x11520c2c14d030a 0xbdc3a345bf84ca 0xace2c482b28bf7 0x49c27a8d150449))) (q (q (w 0x216c0b746178c7a 0x740c187f902df 0x53c0a683ab00b2 0x1a3c1ed81bd00ba) (w 0x138438c86e50d3e 0x17608a81df158e 0x49a0c1c3c514b5 0x33d46bd461b8c62)) (q (w 0x358c0f38a188c8f 0x35543bb4649961a 0x194e59b847a8c97 0x15ea32ec5e3156d) (w 0x23e430e84ab0c62 0x140e25185028957 0x301430ecbdf0ea5 0x1ef432b87cc8d67)))) (q (q (q (w 0x1ace61486b28d6f 0x7c432581ed155e 0x1d1e0e981db1412 0x1e5e188839707cd) (w 0x2aec0c581550355 0x1e5c2ba830b057e 0xf2c33386650c3e 0x118a0d5c55311f2)) (q (w 0x1f603e807916ca 0xc54052809f0481 0x1f406a80cf0602 0x1bac3a78575009a) (w 0x1924504817517da 0x1dcc2b081d30356 0x1adc2a9899511f2 0x54c0e540d58e8e))) (q (q (w 0x2bdc4c48175197a 0x7945868a090796 0x74c06a864b03f6 0x3563a386b70aa6) (w 0x19940a4835b1565 0x2c3450483cb15ee 0x35455781f903c2 0x23e43a386b70aa6)) (q (w 0x74c5738d4503a6 0x1f740eb877881ab 0x1e5a0a4c76f0f7e 0x276422c4153843a) (w 0x1460ef80508357 0xa020efc2390b85 0x103c2db42398492 0x94612886ec8483)))))))) (q (q (q (q (q (q (q (w 0x9da140c1d91b41 0x84456842778b02 0x3c628f80f08423 0x1020c2c1eb0309) (w 0x2b4240404183d2 0x3fe31e80fe857f 0x902185c1e31b29 0x14342d24241880e)) (q (w 0x103e318802a880f 0x163c2d884930839 0x1a9425380e706e6 0x100c4dd873f0e16) (w 0x158c2a084b90de2 0xe44005441d8866 0x943644433872e 0x1646838b130c86))) (q (q (w 0x147e31788f888b3 0x150620b808d0319 0xf8a2c0c12f18d5 0xdbc1a084c701b6) (w 0x45c1c186d5029a 0x1c64368868f09f6 0x27d21f1c7110eae 0x2eac50f44c782ea)) (q (w 0x18542d2cac50cca 0x57427885b18c86 0x16de0978009021a 0x2fb40d3807d00cd) (w 0x1f60ba855303fa 0x118a0d3c2450b6e 0x57c2b680b916f6 0x154c0fe8bed0392)))) (q (q (q (w 0x1c940d383d102ea 0xf7c36f86e31236 0x1c1e982dd0506 0x69e1228a05025e) (w 0x2e405289e7143d 0x154c0fe81c90ada 0x4bc1e983d102ea 0x91403e45b7848a)) (q (w 0x2e424a89ee80fb 0x2bf421f864b007e 0x249450f8b7b0a46 0x135413e8245025e) (w 0x34255812f02b2 0xb5605b82d484fb 0x1b8c48d87250b61 0xb5422a83bb0dbe))) (q (q (w 0x82410286170c96 0x16dc03e810d04fa 0x35412282a1034e 0x342558009000e) (w 0x2b9c5068a0506fe 0x1fc250865c80fb 0x192c086815d16f6 0x82410281fd143e)) (q (w 0xb0c0978009000e 0x154c530894680ff 0x2403f8157021a 0x1854131407f825e) (w 0x8242788643143e 0x55c0ae891b0e4a 0xf6c08686df0dc6 0x69e1da83cf057a))))) (q (q (q (q (w 0x313c20b8bbb156d 0x94c13489ef18ba 0x148c221803f1752 0x3154086861702ba) (w 0x2426d80b7098e 0x190a131ca05025e 0x814278831f16c2 0x251a0aec15702ba)) (q (w 0x246c0ae810d03fa 0xb7415b83df0dbe 0x69c131845500fe 0x35403e839f0aea) (w 0x4bc00483d309b6 0x28141bf800d0956 0x2ada03ecae7141a 0x1fd450f807f8942))) (q (q (w 0x26cc3218615163e 0x185a086c6df1236 0x2ada0aec4f115fe 0xf7c22a82f7052a) (w 0x104c2f2810d0776 0x11c3258575049a 0x1f40188049008a 0x34255800901aa)) (q (w 0x5745738a0d06fe 0xf6a018c4db140a 0x30141da864b021a 0x26cc47c861f0cd2) (w 0x2492023c24f001a 0x2fd44f7407d8412 0x43644d849318ba 0x115457183231641)))) (q (q (q (w 0x14e403e8a1f021a 0x1fd455b804708de 0xf4c06a89b30826 0xdfc097800d0012) (w 0x93c1238ae7141a 0x92c15088f90c3e 0x18bc62e4047800e 0x2ca426f8417021b)) (q (w 0x69e47c84db02ba 0xefc3fc841704ed 0xf7c3b384df0c8a 0x1b94388891b07b6) (w 0x98e39487210e46 0x1adc0d3865f0b4a 0x20c44f7846317da 0x57400385e70bd2))) (q (q (w 0x187c19d824b09b6 0x69e217840911f2 0x1adc50f82630ac5 0x27bc1e6853d0a92) (w 0x17a441886630cc2 0x10bc47c861f0676 0xb744dc845484c7 0x1d42134c3df1292)) (q (w 0x130c233827d8de2 0x160c321856307e6 0x246c392895909be 0x1b7c37189970e22) (w 0xfc12982690db6 0x287c62f80b90846 0x69c1318ab700fa 0x128c023842f0092)))))) (q (q (q (q (q (w 0x92c30f82a10af6 0x12ac1bf815d0062 0x136c06a88f9140a 0x340038ae7141a) (w 0x1a12018c909025e 0xcbc37286c106f6 0xefc1dc875f10ca 0x1adc5538999077a)) (q (w 0x8b407381750c2a 0xdc41b785370af6 0x13844cb864b0946 0x152459485151986) (w 0x45c06a88f90bf2 0x2b9c5068aaf06fa 0x242412f800d140a 0x1ada023c4db0062))) (q (q (w 0x1a3c29b818502ea 0x1d7c251853d0dca 0x45c55387b70eb2 0xe9c1b7404986fa) (w 0xf8c37286d107b6 0x15ec25184e10e32 0x11c50f80490c2a 0xdf44848a0504be)) (q (w 0x340188aaf022e 0x136c06a88f90bf2 0x1bc2018cae7141a 0x130c21c823d10b6) (w 0x9bc1d3833f08ce 0x160c3218645045a 0x1d5c1b8836f0ac6 0x1c6438886d10e42)))) (q (q (q (w 0x11e15484f509c2 0x1fec024cb530cdd 0x12439540e78ff2 0x12607386571026) (w 0xbcc1728d9d0c95 0x2fb403681c881cf 0x1fec35b817903fa 0x21920aec3b7077a)) (q (w 0xf7a0c2c8e10cae 0x1c6437283db008e 0x11e27a837f09c2 0x69e44e865710b5) (w 0x10c423384c314d1 0x1c9426f86430ac6 0x1b7c37187111236 0x1220fec4f50db6))) (q (q (w 0xf6c1ef82a901ce 0x61447c85f903fa 0x163c0864049834e 0x246c1b684df0c8a) (w 0x1b7c1a089970e22 0x5741ed89990db6 0x4740928aaf0092 0x12cc023810f022e)) (q (w 0x13d41bf88f90946 0x15ec20086128093 0x1adc1dc87fa81cf 0x6ac29b817502f6) (w 0x18544cc87590a7a 0x23e427a804901ce 0xdfc01884db01aa 0x1265738a0d140a))))) (q (q (q (q (w 0x6ac30f817b0255 0x265447c80e70a6e 0x2ca4270410d8a92 0x2abc12f81170257) (w 0x152408684a300fa 0x28141bf8049143e 0x2b9c50684db01aa 0xc647c86270062)) (q (w 0xdbc261843904f9 0x28141c187b70c8a 0x1d5c2b184671212 0x1c6438886d10e42) (w 0x69c0c280d5162a 0x13dc5738a0d022e 0x10d406d8a7c8093 0x53c0a6836f047e))) (q (q (w 0x1d5c34786d10e22 0x190c23384b90ebe 0x39c1c186150eb2 0x35447c85f9140a) (w 0x45c0d3818509b6 0x128c27b8ae7141a 0x23e4024862700fb 0xe5c1c885748093)) (q (w 0x27fc189807e81b7 0x1fa086c3eb07de 0x192c08680db13a2 0x12455782070d66) (w 0x249203fc031161a 0x1fc50f810d841e 0x31b2018c031161a 0xfbc4ff83110626)))) (q (q (q (w 0x1b44589407f87d6 0x2b5438c83e3075e 0x23e42fc807d1806 0x28245738a0d01aa) (w 0x20b20aec63d0062 0x27441f6853d020e 0xe5c06d89ff1312 0x287c06a815d155e)) (q (w 0xfb206dc377124a 0x4241cc89ff06c2 0x13d406d410791f2 0x249450f8107140a) (w 0x1fe4928a1f00fe 0x97206dc4f50eb1 0x18fc325858f0116 0x185410e86af06e6))) (q (q (w 0x39c557867306d2 0x1f401383790702 0x59422c87f90946 0x2b6c60184e302ce) (w 0x1c4448d85c90b5a 0x1c84391869f0da2 0x281427a85630e52 0x154c50f86b71212)) (q (w 0x23e42fc853d0a92 0x69c03f84db01aa 0x28340188a090246 0x420e407d95ce) (w 0x126c383864304f2 0x300c27185630a7e 0x19e438987210c7e 0x146434c86951236))))))) (q (q (q (q (q (q (w 0x874109864b0d6e 0x69c0c288f90bf2 0x126a000c4f50246 0x158c044853f0cd6) (w 0x1fe434f87210b5a 0x59c0b287190e22 0x48c56384e102d2 0x39c30a80008113)) (q (w 0x192c35b80890946 0x124557821d0426 0x136c06a88f909ea 0x6145738a0d00fe) (w 0x28140188a09034e 0x167a000c07d1212 0x23e407385190c2a 0xc450484db01aa))) (q (q (w 0x287c1108aaf0706 0x2424502807f0002 0x1265738a0d00fa 0x2b1c270816907c5) (w 0x97c35b80490946 0x287c110821b155e 0x48c4848a050002 0x2b9c03f8a0d1412)) (q (w 0x136c06a88f90bf2 0x13ec02e40018062 0x1524582812a8093 0x3542518047143e) (w 0xdfc0188a090246 0x45868ae7141a 0x13c45418616808f 0xcfc501405d89b6)))) (q (q (q (w 0x39402c8027045a 0x300c27182a904de 0x17242d6837106de 0x1a7c368871107be) (w 0x190c3af87570dca 0x39c30a805d1332 0x23e431e837f008e 0x69c0c284db01aa)) (q (w 0x28240918001161a 0x65738a0d0062 0x23e400086271409 0x9e52387d88003) (w 0xef402c802506d1 0x16b42e48d071626 0x1b9434f86d107b6 0x2b9c000840e804b))) (q (q (w 0xf143b0400191f2 0x2d3c0468c388063 0x1760318bb4808f 0x1e9a03ecbe710c5) (w 0x51a03fca8d1a9e 0xa241cf408986aa 0x1e6c1c388708117 0x39610989ac81ab)) (q (w 0x1fca01ac2970069 0x243441f4027804e 0x51e68b87e6820f 0x5763f7809d1171) (w 0x29620b2c61f194d 0x265c28a416786fe 0x14ea0d5c95906fe 0x295a11ec5390996))))) (q (q (q (q (w 0x98e44f825f8a4a 0x9a62e782b30ba9 0x9be0be817b0ffd 0x2a4213cca151435) (w 0x9f605e848119b2 0x2f451780bd04f1 0x2a1c07a800084f3 0x9e413787ff138a)) (q (w 0x2fac13e87fe84f3 0x9e653c8279017a 0x1faa13ecad71171 0x20fa144c84f0246) (w 0x124c5644295891e 0x2de428d8cfb0553 0x1d141fe874315ea 0x1ad2159c8f908b6))) (q (q (w 0xade1278249049a 0x21b415ec51b07fd 0x173c2ec8af510ba 0x23e43a182b70566) (w 0x229c15e88fc85ab 0x10b215ec2d50caa 0xadc159862b0c52 0xb5415e874485ab)) (q (w 0xacc57a85cf0bb2 0xace15b88f90e86 0x23e42a98c8b0095 0x23e42a8838e857b) (w 0x2dfc507885885ab 0x19543de81ed03e6 0xb9615e81d300ca 0x11042498ac10e89)))) (q (q (q (w 0x138218fc8f905e7 0xd744378ca10c06 0xe9c5a488868677 0x1c441b7833b19ee) (w 0x1ca439086e50da2 0xe545bf81171586 0xc7c32883770726 0x328c652853d1592)) (q (w 0x1cf415b88f90cca 0xacc31682950c46 0xb96172862b06ba 0x1d1403b845b0b81) (w 0x1de314824711f2 0x1dc15485b90335 0x23e417283570ca2 0xacc311873d056e))) (q (q (w 0x2a0c67d40778e86 0x1de15980770337 0x32c2154c2b31505 0x177c35a82e5964a) (w 0xadc47c89b31672 0x2b2403b873d05aa 0x33ec17982a919f6 0xaa656488f90552)) (q (w 0x2b24179c54907fd 0xac43338745063f 0x23e403b86b50bbe 0xac43a18bdc8563) (w 0x1dc35a8299052e 0x159c1ff429791f2 0x1d1456482b3063e 0x177c14b85d308b6)))))) (q (q (q (q (q (w 0x1de47c80770d6a 0x116c3a284930335 0xb9447c419b91f2 0x159c67d42978e7a) (w 0x19546314297852e 0x2b2214cc2bd00ca 0xa5e03b82b3052e 0xdbc270860313b9)) (q (w 0x1b9436887111692 0x13dc56187290e42 0x33ec315835d022e 0xa6414b853d0a92) (w 0xe741cc8b7f0486 0x18b414a82bd06ee 0x66c2e7407780ee 0x1482121c8f90cb6))) (q (q (w 0x18843a182430336 0xaa403b862b0ca2 0x257a03bc2b31592 0xb5439e80770bb2) (w 0xf4203bc8f9056e 0x7bc3c1419b8aa6 0x4c609887c710f6 0x90e0e9833708e1)) (q (w 0xa56022820502b1 0xf6a03bc62700ed 0x31e414441fd83fa 0x33cc27084df1806) (w 0xe1c3f9428989be 0x10dc13a42978f26 0xa6627a861a84eb 0x2e02121c243113d)))) (q (q (q (w 0x189433142a99912 0xd640ac42b18c62 0x11c67e42b382be 0xb9650980d2808f) (w 0x21d218fc3250001 0x248219dc7c103b2 0xf2c559434189f6 0x1cd411c4357836e)) (q (w 0xc0c6ab42398bb2 0xd862e2856e86bb 0x158a1bdc35b0dd1 0x1c841ee83db04ea) (w 0x1a5c34a86930db6 0x87c46d42758772 0x7bc0f987b30f1e 0xe3e47688ab03d6))) (q (q (w 0xe5646d81fb0f1d 0xe6620083fd0ba9 0x2bfa1cec11d1a25 0x7cc3ce439f95b2) (w 0x2e7a1dbc7910f4e 0xeee05e82db142a 0x2de21dec4070acd 0x134c20943cf89ae)) (q (w 0x10ec26243d196ce 0x2e040d9831887c7 0x12cc0bd8a868633 0x2e821ffc8771386) (w 0x124c23d88850e3a 0x189c444440788f2 0x1c8420ec555081f 0x108e26d84070dfa))))) (q (q (q (q (w 0x1c1412d828b1621 0x196c20388810ba2 0x26cc30986310c5e 0x2212216c87f10ea) (w 0x21fc19984930d8e 0x101c0cf84fc8667 0x15e4440863110f2 0x18cc420842d0ae6)) (q (w 0x14ec22689b30666 0x1ffc13784550966 0x310c052809f0156 0x21ec042887510fe) (w 0x258a199c3ff033f 0x103a199c3330ac2 0x13c42b3887b09ea 0x11ec37f8713168a))) (q (q (w 0x128c3178881188e 0xccc29c8537089a 0xcce1ff8879010a 0xcca0cfc549033d) (w 0x15b462043338c62 0x70c052819f0ef2 0x67e1ff833304de 0x2b020e1c2dd1825)) (q (w 0x14f420e4333806e 0x18cc42043ff8a66 0x128c20ec18d080f 0x1154682844d07fe) (w 0x1c8424a8779014e 0x6ec34d86950e02 0x21e40cf87dd010a 0x18c45d088771102)))) (q (q (q (w 0x158a1ffc3330c5e 0x1a7c39081bd09ba 0x14f423d87050dfa 0x128c29d8537089a) (w 0x2141ff8163083a 0x21dc43c819f0fba 0xccc31786311742 0x1a7c319836a87ff)) (q (w 0x14ec226847b0e0a 0xdae3188879010a 0xdac0b18af3080d 0x1f74042841d0946) (w 0x2cb2216c63110f2 0x112c4dd85a90d46 0x14cc2328437130e 0x1a643b48a95089a))) (q (q (w 0x12dc1b581bd02c6 0x17e404284a309ba 0x21f443a887f0b8e 0x21e43ee802d10e6) (w 0x10b4278887b1102 0x21dc3188ba107fe 0xdc317819f0666 0x2141998ba1083a)) (q (w 0x18c443c819f0fba 0x14746ac43338c5e 0x15142a589871ada 0xdae0e9887510fe) (w 0x1a7c3808653037d 0xffe27187190e2a 0x10b60e9836b0ad9 0x13d41ff8123080d))))))))) (q (q (q (q (q (q (q (q (w 0x21dc43d8879081e 0x1f7423880a91742 0xb43178631085a 0x67c04280090066) (w 0x10b46bd85530666 0xcc016819f0666 0x5dc3ff43338012 0xccc67a83ff80d2)) (q (w 0x96c0e182ca880f 0x28402786bd08aa 0x139423881990e32 0x18c0428123031a) (w 0x210403b85088143 0x1f741998ba10142 0x28643d858d09b6 0x70e56084150839))) (q (q (w 0x152c05080a308e2 0x1ffc0368c8b16de 0xffc20384a30966 0x1f74199887f010a) (w 0x5240e140a1833e 0x67c3ee80850146 0x1b429d84a30142 0x5a43c087688387)) (q (w 0x101e027898687ff 0xffc0a48d7b06d6 0x4843ce86750df6 0x1b1408781150236) (w 0x21cc43a887f02d2 0x21643df87dd0ffa 0x128c0e188771742 0x154036853b0a72)))) (q (q (q (w 0x67c2e38085001e 0x156050858d09b6 0x258c4d9899b0845 0x14ec43b853d089a) (w 0x1ffc2598a870a6e 0x21d443f808500aa 0x156050819f0666 0x14f44b185551111)) (q (w 0x1c845d3811b80ee 0x27843b48695089a 0x101c0ac412190b2 0x35b44bf8ad90ad2) (w 0x30409081d31af6 0x21fc04288771742 0x163426d87dd10ea 0x261a060c7ff0f7e))) (q (q (w 0x2b044bf8ad917b6 0x21fc0e98d7b1ada 0x46a090c92d10ea 0x4844f086950e42) (w 0x3cc42c80c1125a 0x1a43ff84b301da 0x2843df805502c6 0x67c3ee8333010a)) (q (w 0x18c443c40558aca 0x25a4481405580aa 0x1b6036806b0146 0x74c0988ae508e1) (w 0x5d46868ae48143 0x46e10c8bb28183 0x1ec2090cb0115cd 0x5663f888cb14a2))))) (q (q (q (q (w 0x27f2044c99f0111 0x216c01440338066 0xb241d5822f10ca 0x1a7c0dd86bd1382) (w 0xea2014c5630e52 0x218c4ae819f8762 0x29320e1c8d70fce 0x24d40148225033e)) (q (w 0x11540428a890386 0x21c44ae87f28053 0xb2435d87250aaa 0x9241268574833f) (w 0xa764f5829c845f 0x2522199ca6308a9 0xdae1c384fb112e 0x3fa0d4c1a9046d))) (q (q (w 0x15244d98cfb127e 0x1cf422d8237174e 0x48447c82b71416 0x1caa1ffc63300ee) (w 0x8ec3fd865717c6 0x103e3928554880f 0x17545d38a5f144d 0x18cc47c82b708b6)) (q (w 0x4841ff8407002e 0x1a431a823c856f 0x289c22e800f145e 0xffe15b88f916e6) (w 0x4198875b0f71 0x14e40bc80691636 0x117403b81b70a66 0x287c5ba80fe82f3)))) (q (q (q (w 0x48450289b30a92 0x5e422e801300ee 0x67a090c2b707fe 0x17643b781c30052) (w 0x1dc2a9854900da 0x2cc05180850a7a 0x1ac2e980b508aa 0x154318812708ba)) (q (w 0x6dc0bc8121145e 0x15d2014c3ff056e 0x92412685890b9e 0x1174014824f0b0a) (w 0x3cc5434029856e 0x7643e4406b81ee 0x2e42036c87f0fd2 0x2f7c38f4121827e))) (q (q (w 0x5e62108986827f 0x67e2b789550ad9 0x5ce0b9809f0391 0x620e1c1330981) (w 0x4ec0a08bd903ee 0xcd45be8352856f 0x5ce0ff81728663 0x34c21a8c20106a1)) (q (w 0xc1c6154353841a 0x1e9c48b88da87ff 0xc1c69f441d9096 0x173c2308bc08847) (w 0x18ac5b685d91476 0x28ba216c8f90afa 0x124c45d8be31446 0x12843c6857d11f2)))))) (q (q (q (q (q (w 0x23e42168b6d11fa 0x12f40a6442f8c56 0x2c438440418082 0x2a1c47c4435816e) (w 0x96c1a18900886f 0x19e41b783730706 0x21540898b350d32 0xe0c4d34439836e)) (q (w 0x68221dc113166a 0x44c4a541a186b2 0x83c3c687f105de 0xbbe0db88550446) (w 0x16ca1accc290e11 0x23e424988fd0ee2 0x229c497443f88f2 0x249446c445991d2))) (q (q (w 0xe8c21c4463887e 0x239c45282ef09ce 0x5a43c681b710aa 0x1fc44f0869b0d72) (w 0x86c3e88065041e 0xbbe23c8223044e 0x1a6c35c80cb088d 0x10452040cb93c2)) (q (w 0x184480844f09f6 0x27ec11880750c52 0x964162836711e6 0x44c0b4881b04b6) (w 0x1a64389868b0d2e 0xb9c193832913c2 0x239c03280cb05c2 0x52c1a14041914a)))) (q (q (q (w 0x15dc0208d9b1202 0xb8433b87310e82 0x10e419380cb05ce 0x239c452881b0b8e) (w 0x2a540b481b710aa 0x23e403289e10d32 0x89c3f887d105de 0x88c107821b0f1a)) (q (w 0x236422c87b108c6 0x21bc41d8479087e 0x289c2d08ac08083 0x10445d88f9018a) (w 0x18631a88ca8083 0x352a03ac90109ea 0x22ec580894308b6 0x158c065c4930a7a))) (q (q (w 0x252437188f90e4a 0x221c1c381f91076 0x352a0a5c5010082 0x290a10dc45b1602) (w 0x23e429e85d9149e 0x18541da8ca484b3 0x9643ac854f058b 0x14040a588fd11f2)) (q (w 0x221c3d881f9070e 0x1854652414b8082 0xf7a12cc3b511f2 0x18b442a42e1836a) (w 0xa44bd42e786fa 0x1dc48042ef90aa 0x24020a5c14b064f 0x1ec4173c38705ce))))) (q (q (q (q (w 0x86a1a1c041110e 0x96c55a88f302f2 0x21402882cb0fe2 0xa45178ac110aa) (w 0x52c46c88a711d2 0x27c436d892705d6 0x221c3d881f50686 0x5e63c6883b0082)) (q (w 0x138432284bb0d41 0x232c27d86d5022e 0x23cc31486351202 0x239c452825504b6) (w 0x1b7c48d86db0e22 0x10444381f513e2 0x175212ac78d1076 0x1d544798417107a))) (q (q (w 0x95442a86371422 0x124416482cb0516 0x22ec16082270916 0x1b6c49386fd02f2) (w 0xbac0fa834313e2 0x104443883b0f1a 0x13ec36141798f62 0xd9431689011422)) (q (w 0x7d63d88041110e 0x21546c682ad0fe1 0xf7c36d869503ea 0x23643d88041110e) (w 0x7d641d81790296 0x232a113c20d0fed 0x246442a81150c72 0x15b4236808500a2)))) (q (q (q (w 0x1fc444380650ade 0x17da113c8e9044e 0x2b044c380c90882 0x236447488a7145e) (w 0x89c10d81790296 0x1940fa88bb187e 0x23640bc80410f62 0x232a0fac1b50296)) (q (w 0x1a5434886890c9a 0x7d447e89490db6 0x221c3d880651076 0x2cac38442278082) (w 0x14da12acbdf1396 0x5ec0e580f705e6 0x73c0178cb6855b 0xab4088870915ca))) (q (q (w 0x8345ef825512fa 0x23f40bc82270fe2 0xbe0a588d903ea 0xafc04280510fe1) (w 0xa422d8a2f10aa 0x23f4176802f1176 0x221c3d8883b03ea 0x1ec417381790082)) (q (w 0xbe47c8041110e 0x229c2b380f111f1 0x1462a4802f11d2 0x109c52441119afe) (w 0xdfc03a80850bd6 0x5a44808a270752 0x20ec4378077018a 0x221c028806511b2))))))) (q (q (q (q (q (q (w 0xa442a88f90082 0x1f4203ac1111176 0x215203ac075057a 0x10844d941118c6e) (w 0x86c56088a711d2 0x25ba0a5c8f9187e 0x23e422d814b144e 0x34ca0a5c07511fa)) (q (w 0x23f447c8a270c7a 0x13d4271417980ea 0x9dc32041f5882e 0xf7c12c833f05be) (w 0x206c1bf8ad307b6 0x163404e807511fa 0x1b6c34c891b02f2 0x20ec3448695091a))) (q (q (w 0x1940a588bb11b2 0x444020888700a2 0x48c4fd407582f2 0x163403a863710aa) (w 0xc6203ac32702f2 0x52e2ec8b811686 0x116c58080bf12d1 0x128447e85b3145e)) (q (w 0x1e340d6805111b2 0x338a03ac8f900ea 0xd6205fc319123a 0xbc1028c0517be) (w 0x2fa017c0750fe2 0x52c4b289b30b72 0xbc3c688f914ea 0x14446c88a711d2)))) (q (q (q (w 0xaf44ee402f8082 0xfac4d780d08083 0x1460178207066e 0x128446c80f115fd) (w 0x23f43c688a711d2 0x34666489dc80eb 0x221c03a8ae3118a 0x1461da802f00a2)) (q (w 0x344025c04b13b9 0xed40178d1f110e 0x2a6c1b08da480eb 0xb6c2e585cd0b4e) (w 0xec0a080390c76 0x23f401784350e12 0x9c416040d1836e 0x34647e802f01a2))) (q (q (w 0x3440e780bd0581 0xe8436586630726 0xfac1f689af0506 0xbc0258887036e) (w 0x14403a88fd076a 0x28ac2d18a268097 0xbc0258aab126e 0x80c0ff8da28097)) (q (w 0x14602588fd13ba 0x221c105820f1b45 0x12e47e804b00a2 0x7600e83a506d1) (w 0x2a1a028c0bb0855 0x300c2e484a302c6 0x1641a4801c80eb 0x17240a6814f06de))))) (q (q (q (q (w 0x1a7c34786d10636 0x21540918065114a 0x84353401d8fe2 0x18640a783710e9a) (w 0xd2c25d868b0cf2 0x191432186990b5e 0x1d7c03a8c0309c6 0x13ec1c1801d0e32)) (q (w 0x48c032802f0586 0x221a010c7f110aa 0x2614497821513ba 0x1e3203ac8a711d2) (w 0x1d446c84a11a5a 0xdfc1854075805e 0x87c3c6896d110e 0x1d445d849311b2))) (q (q (w 0x240445388e90246 0x1fc447e81110c52 0x236203ac0610096 0x1d7c2498aa71442) (w 0x8427d801d1176 0x6dc42a89fb0706 0x104443401d876a 0x240403a87b1003a)) (q (w 0x12c47e858d0c52 0x25b421788d8803b 0x240431d843b0f62 0x1dc1d583a70fa2) (w 0x6dc42a886f057a 0x12c3f88041110e 0xc2447e4021803a 0xdc2025c5b30926)))) (q (q (q (w 0x1ac435640758706 0x22ec23b853681a3 0x2362078c0f701e6 0x221c3f88493021a) (w 0x843e883db15b6 0x19f436d88f9057a 0x43c03286cf132e 0x22ec1c185e910de)) (q (w 0x129c068825c8223 0x53c270810304e6 0x18ec27d858d029a 0x1c2400d81411196) (w 0x1c5c0dc87f11556 0xbc161868d0cfa 0x3461298901021e 0x83c0a184eb0d05))) (q (q (w 0x1b8c1ed8887124a 0x841d787d101a2 0x21bc03288f9057a 0x35fc2a487b10bd2) (w 0xca41b880f106ca 0x43c45d811106de 0x21bc48087b10706 0xb64153848281a3)) (q (w 0x44627d821681e3 0x21405e81bb0fe1 0x2b042d94143805e 0x15244d988d91682) (w 0xbf418186cb167a 0x23e42ec80dd0612 0x52e01788a711d2 0x124c45d814313a5)))))) (q (q (q (q (q (w 0x154c46c87d104ea 0x229440d853d0a92 0x221c0a588fd11ce 0x5e605789d28287) (w 0x83446584c902b1 0x249416a8aa10f62 0x124c46c8567043e 0x229c47481791176)) (q (w 0x221c0a588fd005e 0xc8c0a180771202 0xa3c63341438296 0x23e42e9807708b6) (w 0xabc15a82fb0572 0x52c01781430496 0xbc18089288287 0xa3c15e8aa282b3))) (q (q (w 0x91c0a5807702b2 0x52c53a41438286 0xbc0a183d3183e 0xf442b3415991b2) (w 0x229c47482d50a92 0xc140a588fd0582 0x50c0ac802f11f2 0x56610983368287)) (q (w 0x3fa102c63701fd 0x17da10bc26504ce 0x10b451f8ac10b36 0x86e47c845b005e) (w 0x86c47e817918e9 0x5e606e87c5005e 0x15f4560841f0339 0x23e424988bb08b6)))) (q (q (q (w 0x67406e88fc833b 0x7f41bf82ee833b 0x86e03288e7114a 0x86c251843712f5) (w 0x85c63b8204844f 0x348c1bf87b110aa 0x816032802f0ece 0x1554249853d1a6d)) (q (w 0x2c82123c8f900ca 0xc9407c83b30516 0x1ca4372867f040a 0x23f410d84a3048e) (w 0xbc453816301ba 0xaf43e8886f0082 0x10411380771202 0x91a06ec0771202))) (q (q (w 0x7f437184a30e4a 0x229406e837707b6 0x2404020806511ce 0x32c2aa40dd80ee) (w 0xe141ed86e30e4a 0x24045c088fd01ba 0x23e4032804100ee 0x6744658179110e)) (q (w 0x11e4025802e8083 0x2ec242404b8082 0x50a065c45b0852 0x21bc020806502d2) (w 0x1fc2020c2bd0fa2 0x12c45d80411a82 0x141a020c02f11f2 0xb02025c6990e26))))) (q (q (q (q (w 0x18a44f440dd92ae 0x103420488a711d2 0x3720a1c04111b2 0x229c474839f01a2) (w 0x34602088d9005e 0x37648783af0b79 0x37444382231abd 0x37602088d900ca)) (q (w 0x8843c68191110d 0x23a406e87b1043e 0x48c02088d9114e 0x22ec06887f10ada) (w 0x10446c854910de 0x2dcc2d08b9c81a3 0x14422d8c4b0e12 0x18dc00e885501a2))) (q (q (w 0x236401781430c52 0x52c47e80610082 0xbe38789ec803b 0x18ea00ec01d11f1) (w 0x229c47480770576 0x10446c8365003a 0x2094541405191f2 0x18431681de80c3)) (q (w 0x16ac40a40d18bb2 0x13c43d888fd0042 0x159c56c80d11202 0x23e42a48af50c5a) (w 0x236403288a711d2 0x7451388f30082 0x14442a81b7110e 0x860ee826c803b)))) (q (q (q (w 0x27a2020c05d0399 0x142c31887a10f52 0x2a0c557850d0a0a 0x17631888f880a3) (w 0x17644128abd0a4d 0x346317801c80cb 0x33245958bd70f29 0x50e0a2817281bb)) (q (w 0x5166578ccd1b11 0x33d20a5c6270039 0x50c060879501ee 0x74c0e5852b028a) (w 0xedc3d38a6502ea 0x29941db80dd07a6 0x1e9c0e983d30a56 0x516318801c8287))) (q (q (w 0x19941ad831114cd 0x154c1e58b5107da 0x1e9c06e879303a6 0x3760a1879d03a6) (w 0x28043ca80b318f9 0x227c3b580c11396 0x50c3ce87a701ba 0x272c3ca40dd83a6)) (q (w 0x2a342c38bdf1656 0x3763d381d301ba 0x5ce3ba808d108d 0x5e63c7808d1179) (w 0x6763c785b511b5 0x234c46b85ab0839 0x14da0fec8db17e2 0xd5419a80f901fa)))))))) (q (q (q (q (q (q (w 0x142102c0010a92 0x88c3b6421b8226 0x91e2a48994844f 0x7210dc21b0671) (w 0x21d410f42558c0a 0x35ec6b6814900da 0x74c3f08cbe84b3 0x35b46bd814900da)) (q (w 0x97419d8cbe84bb 0x35b40a4806d03a6 0x1cb461c406d9af6 0x97666d88f68293) (w 0x72133c4af0039 0x187c00e42738c66 0xa2e2bc801c84ef 0x72147c60f0039))) (q (q (w 0x17e425a42a78c16 0xabe259801c855b 0x7215cc6110039 0x17e431d42bb8c1a) (w 0xb06303801c857f 0x72164c6090039 0x17e451342d99526 0xb9e2fc8b3e85bf)) (q (w 0x72175c5f90a41 0x2fcc00e42ef8ee6 0xbf62fc8ce285e7 0x114a188cd010039) (w 0x17e45b643198bf2 0xc9e2fc8d328637 0x7213fc5f904fd 0x39c00e43399aa2)))) (q (q (q (w 0x8f62fc823c81cf 0x7216ac5f905a9 0xc400e42398472 0x5960b2801c8063) (w 0x7215ec5f90579 0x17e439e42998532 0x15602a801c8677 0xf3a05fc5f9017d)) (q (w 0x1f5400e43438bf2 0x760c1801c8693 0x4c20c1c6cd0ef1 0xa6c5cf417182e2) (w 0x6fa003c0070162 0x88410d43599352 0x1f340ed87ec86b7 0x3a654b80e886c3))) (q (q (w 0xbd61e582f50719 0xa8a0e2c1c508d9 0x1544175436787a2 0x1dd2175c40d08ae) (w 0x4343ec437d843e 0x83c10485ec870b 0x7b42a987ba870f 0xe4c2a4884a8727)) (q (w 0xf1441b43938f32 0x2c3c1c684ed07d6 0x212c2ab8ab88743 0x21341d0877503e2) (w 0xe961c981d3108a 0x7bc1bec37d1095 0xece422884d03e6 0x21340ed81d706f9))))) (q (q (q (q (w 0xe943ec437d908a 0xe4c1d9884106fa 0xe344e88b86874b 0x7ec3ec884115ee) (w 0x212c1c981d303ca 0xede1d287bb0ab6 0x56e0e380a502b5 0x7240678079152d)) (q (w 0xf3c04f81c0879f 0x157c027815b0556 0x62a0adc84d108a 0xe3441b807b80f6) (w 0x21041e583eb0722 0x1dd4027815b1b32 0x1eec2af855b076e 0x21144268393074a))) (q (q (w 0x55403d415b83a6 0xe4417a838d106e 0x366442083cb07d6 0x213410f815b03a6) (w 0xa0c327407b908a 0x2a5c14a81570cca 0x1e4155818f032a 0xe8406980cf079e)) (q (w 0x27c05280e880f3 0x1d3c294407980f2 0x11402682ab0dd6 0x56c0e9807b00f2) (w 0x21041d087d8809b 0x1343dd83b306fa 0x7b45d1404d83a6 0x1e640ad81d30f76)))) (q (q (q (w 0x41441b4079809a 0x1ee1e58af71a16 0x21040fc8cc31095 0x1343cc815b00f6) (w 0x7845d1407980f2 0x1343cc80790fb2 0x15c2026c15b03a6 0x7943cc884b0eca)) (q (w 0x211442687d903ba 0x1343ba815b03a6 0x1e644c4838c80f3 0x2bdc2b6884b03ee) (w 0x1343ba815b03a6 0x7ec5d1407980f2 0x56c0e980791082 0x2e8a03cc04d0eea))) (q (q (w 0x1dd403c87bb03e2 0x1360e9815b009a 0x1f6203cc54b1605 0x24b45f684a30092) (w 0x21042f6820508b6 0xac3cc885715e2 0x9ec0a2407b8a96 0x27543ec407b80f6)) (q (w 0xac39b802b009a 0xce204fc27b09e2 0x213404f8aa108ae 0x1e64506827b108a) (w 0x1ec146854b108e 0x23414687d8813f 0x211c08d8775013e 0x2ecc10a8d0300f6)))))) (q (q (q (w 0x36a03dc27b0296 0x27e4388863020e 0x36c42484950305 0x21ec34e85f0819f) (w 0x15fc5608c73019e 0x5140158b4114e6 0xad409886630c2a 0xd942fa830f061a)) (q (w 0x15242a9853d0bc6 0x2c32067c24d1366 0x281450f80db06fe 0x4c451d86630c2a) (w 0xc3c18689b1056a 0x178c12682450496 0x17d42a485530a7a 0x33c2f183650056))) (w 0xcf828a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(2,14647012050793696149510),(3,8671005642625087955083),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1080992566382862450),(16,10551893411576533925905),(18,589388002770738417019819339684221330645021),(19,9150449851754554531870),(20,1695927),(21,14362787926),(23,123323051687096784127180818),(24,120959232548978),(25,13892771975),(26,71032878224385271357874344),(29,896316391606640786),(32,3813538712263556332951467646402699),(33,1116976276444995642),(35,62266321312731443424788495),(36,36573216146142265327476761),(37,10589363421503380185110),(38,12214255649),(40,123709487775768),(41,132506990272657),(42,1058451475145834560),(43,15839207605),(46,1917143),(48,132506923573449),(50,9150670557277314531480),(51,111611974123661),(53,129206509035667),(54,105563720744993),(56,9150666050926625734753),(57,100067303481398),(58,11437526291493953937430),(59,249),(60,15100780577),(61,123707273224246),(62,1008911879848280097),(63,8264852999535111446559),(64,36572404367797585294180384),(67,132503567720617),(68,120958292951208),(69,9150634504838647824564),(79,5030592236878368594315243938070560),(80,1008911879312097313),(95,74962293205202014062116979),(96,87971601817735),(98,129207784562862),(99,4624936620792319960538468557439124),(101,1058464123825021063),(102,557138306314228841378277933192),(103,74962293142152718723203127),(104,1892466),(106,1116976274834145337),(108,1026944423119003801),(109,36574286124867380379582496),(110,1008924524231794712),(112,103375628089503363965288518),(114,869290946961055897),(115,74962403881174953736159346),(117,66801121396443998319747208),(120,8892262988718240293006),(127,1035928528602734689),(131,1116998272918437945),(132,16712081601),(133,954879131560116373),(134,15101075615),(136,12618117929805699014681),(140,963870386419859479),(141,15100780689),(143,1085491218274975904),(144,824244504118878343),(147,1753174),(149,4462429720892452689616495507144726),(152,1008911880117420065),(156,7158160953350030549130),(159,48362899551842422576168988),(161,1008889883777048600),(162,1761394),(163,8265069173412978876431),(164,3914950763908924189811467533164577),(165,2039922),(168,4464630027627306311705),(169,869298093518168209),(172,869290946692620441),(174,8855364983772758269967),(178,120958427046002),(179,36572404390318332344270870),(183,17530678889124769464139782),(184,67706930164301101020610593),(185,7600878292668978028559),(188,9150512881256066441231),(193,9150449851753615007760),(194,1917029),(195,130568453148416927244681254),(196,151046518514938761147261861910),(197,7121235930108675588232),(198,26297162157928485549760526),(200,34155069282443883503075345),(201,121508115734677),(203,8486511167094544711713),(204,1008911880251703329),(205,995401083450196140),(206,7140022271288687504652877993533472),(207,1026944424528593056),(208,56826339632434347766923404),(209,132506520658095),(210,869295894763405457),(211,1916995),(212,770195809891303502),(213,544730190538530384676735205408),(217,16175161513),(218,16175161393),(219,1581239),(225,968380033428308121),(226,68916926156309371844518039),(227,5903674260600472608903),(239,1117025214578606280),(250,103367622153040725921095702),(254,5030631862445970836595770831593519),(258,15705317558),(264,65288488220254285113467015),(267,824254950284402785),(269,1013393482733314071),(271,1026944423118971025),(274,1117015867252219962),(275,8301904116418535981072),(276,15839232157),(279,15705350324),(280,2028404386284037923462673126735878),(282,873790147602374790),(283,873792345753075846),(284,72846451614918130630205554),(285,124804368777350),(286,963881381267652723),(287,12618009843414642122777),(288,1117025214511292585),(289,8264929567876005888033),(291,1843395),(296,8412526041763293757582),(298,16443531378),(299,11437526317883373985814),(300,864778000343236641),(302,9150666053128802877545),(303,67706967156870089911959585),(305,8265010639266368323617),(307,14430134386),(308,1058470170803470504),(309,1035927981531660455),(310,10551893412126692392977),(311,864778550032515136),(312,932341340871843987),(313,1499250),(314,390660774542806199975480254115423709274138),(315,16443154546),(316,932350687727312960),(317,12214755382),(318,8855473096552094556231),(319,1117015867252432985),(320,19647221500728248306376718),(323,7627097208897392872371151748735037),(324,846820507706706249576388157522),(325,129208120270962),(326,15100797085),(327,15235440754),(328,123709823328401),(329,10994736881380184383498),(331,9150296712868308394014),(332,66528104685657),(334,8707921659766699835530),(335,128656753393835),(336,128654404575370),(337,1917043),(339,134705409843314),(340,8892389088408227790878),(342,963886882650996851),(343,14161174642),(344,9150648028283725643956),(345,7969808679346279465096),(347,64985629549024475609833505),(348,14161436786),(349,134704335839346),(350,1286259),(351,1117019165787865203),(352,16443400306),(354,132506922688573),(356,16443138162),(360,8782716688776668839248514517295126),(362,1679475),(363,1026944423119020185),(364,118211057238130),(367,15436898419),(368,11807001703881288122400),(370,505132735110898818910633697416),(371,1117022464725647475),(373,129206979240051),(375,120956816351346),(376,123616834470152191827386402),(377,8412634141899722276978),(382,1117025211356913779),(389,34155069282441684479819793),(392,62676055351319),(396,1013427577795747955),(397,1117021913157574771),(398,8855504605810728960144),(399,1916979),(400,11142189240628413808657),(403,9150670557277918183539),(405,72846451592393535088066716),(406,8855306450175031238710),(407,11289920815357093109778),(408,66497635499878090183688332),(409,93469830922286),(410,100067639189650),(411,869290946692645017),(413,1597555),(416,124528251295933721028591641),(417,74962293205221808157507699),(418,819734304602578998),(419,7626485626920758319577906935300162),(420,129754990026866),(422,11806461178467179749408),(423,869294795654430866),(424,869282149794168971),(425,1013406134097363089),(426,14765433011),(427,9150454354254805311640),(428,16624574865262352122691598),(429,8301904116411758010391),(430,1085496718316134569),(431,9150404801458388541468),(432,8633787881006215995425),(433,31435871654542306642878486),(435,8412692692543840206963),(436,282270278373146871828672757766),(437,299615645498780756036223762457),(445,14765465781),(450,1013416031244697630),(451,9150598470542459920441),(452,16107626608),(453,106114483224721),(455,1116958682647896093),(458,9150593946049359388705),(460,15772180650),(462,11437373171306787553299),(463,8412728719690920353945),(465,247607957310063223079140941863),(468,279794096099992167325771186190),(477,8486434619096563007647),(478,1058469622255902914),(480,31435871654537908059422734),(481,544730190501636883883657216025),(488,8670996654669434552514),(490,1292558934397468686),(491,13872964974300141256760),(496,1008905284121591904),(497,16617236399591422518548664261655207942),(498,1058442681200550027),(500,326709291443578763060133405436107263696928),(509,47153494062834282639663137),(511,7121240445798501007377),(513,14794739153262386675778),(515,932338591153078406),(519,15827851404130195791904),(520,14295728282),(524,14206428078128464511811598),(525,14508844000472858901004305),(529,8892366577557386420394),(537,8412584594056007590023),(545,7416487435122425118868),(546,10335526995),(552,1486246156249423882),(554,1425454),(559,1058470171138973835),(564,869291496448450713),(565,1008919578443644982),(568,1008911880251637793),(569,23878683279857277890461727),(570,188030850195478),(575,68915413320603656676008073),(580,15053052125886106165314),(591,122114716163302961300955206),(594,96768164479022),(596,1058432783514722319),(607,26296202859679909463449626),(608,869282149592932502),(611,87421711753366),(612,86748544669725463517855769),(614,71032730821583759226257542),(615,299616552525263421529146122272),(618,55616823422433217888854151),(628,15101214874),(636,122408203798455938494070850),(638,108202661326189092844003375),(639,279794095989347741577211330592),(641,15237960912789815353375),(648,9187532514175665127513),(650,124527476532683174983434272),(651,544724750335511681091605094414),(655,1917159),(658,106115020071065),(660,819754099772031030),(661,1008889889078911009),(664,7121294489000137203854),(666,1013425378637856907),(672,255041945254986797511415685137),(673,30226576963107594317611036),(682,12987052816778924843040),(687,1026942224498704541),(699,194621209395299),(704,788217356300263559),(707,702645114417979425),(716,132506923622627),(718,10588976087196683132960),(726,10551929453568162258958),(733,1589801458478759958),(734,26296534923593984359268377),(735,100616522227758),(740,10551929453568162258970),(749,8892195431967533416464),(758,1116998272919207993),(759,1801504180029521972),(761,1116998270905163831),(765,299616552525281456820524163089),(766,15054083459546891345990),(768,7626953570371634206016490371997718),(779,1053965472469295193),(782,8633796889857422925958),(803,8265087206507347656737),(812,224308023345210),(821,14351864145614343323654),(822,13892698251),(823,14315123789751604543522),(824,2312442300355490579888528234397714),(826,15089733908562725388294),(828,3449143),(829,1400676665629884454),(832,1860017436120989718),(833,990907377346904210),(835,702645114417717281),(836,10551893420373096783894),(837,3449113),(838,3514649),(842,3383583),(846,9150593972441799458873),(847,3547423),(852,120956950569102),(853,3186987),(859,15704752156),(860,3481903),(862,3547439),(863,3186995),(866,26297162157915291007500302),(870,9150404794861318774800),(872,3547447),(873,1117024657037074511),(874,13872496542762075086873),(875,130305953980587),(876,80273610948675),(878,129758144053387),(880,299610809352780439751368302624),(882,3547457),(883,132505916514461),(885,8117346603139205382289),(887,123709554942109),(889,13208413754460270772262),(890,711649014735487006),(891,1035908187906162790),(894,3383631),(896,3481935),(897,3514703),(899,3187027),(902,1080944184179867760),(904,3383639),(905,3449175),(907,3514711),(909,2810167),(911,702641815480746012),(914,3514721),(915,1116972981198831736),(918,477896845173195353846318374943),(919,19647258430245742634549270),(921,3383655),(932,3481969),(933,1085473625417785504),(935,8117382631936224346265),(937,128652659474566),(940,36574286124867380446691360),(945,132506923212893),(947,11806208973589243494429),(952,132506923311249),(962,1035941171577012321),(978,16624574905800796888285198),(1003,113648177709826064551198776),(1021,80273610948666),(1023,864771402066083904),(1024,126458200187085),(1025,106114483200145),(1026,927821796849270862),(1027,1843233),(1028,113643491624268673533354039),(1030,1008886590141939808),(1032,1099010814995218638),(1036,8154420235271450837128),(1038,13208332681419566997542),(1040,123616539322239865447612450),(1045,31131869222130632009891854),(1047,4868174493749455839422537333293168),(1049,11437508310082001494038),(1050,5903674262249538740366),(1052,15772459182),(1060,9150512907648506642489),(1096,1080949678986092572),(1101,299615645461891771489036132384),(1103,1008893188151312417),(1110,810742502202245148),(1120,131955220553786),(1126,1080962878159519856),(1135,1035926881885814886),(1137,1053941280395296874),(1154,1117005965339533409),(1155,1117024664017289336),(1156,2040042),(1160,8265069192108703334433),(1161,8892393592006714204190),(1162,9150621011627119288416),(1163,4464580488031405129753),(1165,3449209),(1166,16174784685),(1169,1085473075997606044),(1170,1843360),(1171,3383599),(1173,2892063),(1174,129207381934287),(1176,36573843430029008950460454),(1177,1080990364070625377),(1178,1080950781651984414),(1181,3481959),(1182,127008023109834),(1184,13892804747),(1186,11142297321521979711530),(1188,11806425149669892284448),(1190,8855301932278463569979),(1191,13892698183),(1192,846837432704650965130858979350),(1193,932333094467477639),(1194,8412728729038313152706),(1195,1013406134097330321),(1196,11437526296992653131814),(1197,72846488039968136470396960),(1200,9150269686871960772624),(1202,16175161576),(1203,914316493377355804),(1205,123709823656089),(1206,15101075609),(1207,132506923581642),(1208,19647258394216945615552526),(1210,968361891486441614),(1211,968361891486449817),(1212,932341340871843994),(1216,86322065752122),(1217,716158662817660986),(1218,1026944423119028377),(1219,1026944424931295426),(1220,120959232483488),(1221,34154552733070276633559054),(1222,67705712620638843091951633),(1223,8264857495984155508782),(1224,107212988186779),(1225,29319845722916825407553565),(1226,1802435),(1227,3383607),(1228,36574286084320138514333728),(1230,195611453197918226425913270294),(1231,1876188),(1233,26599578080260235488083990),(1234,3088727),(1237,12885844032),(1238,869290946961080477),(1239,106114617548960),(1241,125359158264002),(1242,9150593984536427307062),(1243,129207784300683),(1245,14315123807345938333762),(1246,9150670557278186832060),(1247,702614872076328991),(1252,19647258394225192422604814),(1253,118208238706835),(1254,2941271),(1255,1085473624679514269),(1256,132504104575136),(1258,26599578080260235488075790),(1259,129757137608861),(1261,1035913683047817277),(1263,120960373383315),(1265,1008911879848984609),(1266,1035914786183626779),(1267,128656686055521),(1270,103375628089502813068115986),(1271,15705161806),(1273,132506923581614),(1276,124807523311784),(1280,106113543676046),(1282,16644915320),(1283,644057631560024080),(1284,15704768542),(1286,15704965174),(1287,106115020095641),(1291,1008893738108371040),(1295,15705309280),(1298,711654512695975969),(1300,932333094467453063),(1302,129206509420686),(1303,15772278926),(1304,1080987069696835662),(1306,927828388549615631),(1308,13872496541113814548536),(1309,132506923581610),(1310,1080943079298834479),(1312,12618117929806504124441),(1313,134156593750236),(1314,1080987066475610142),(1316,10551974491763392094230),(1317,7637740263871517638790),(1320,10551929459065653248025),(1321,14764630043),(1322,1053955573241077907),(1323,1008893188419747873),(1324,19647258430258388293386262),(1326,15839494325),(1333,1072087206259336866963938205728),(1334,106115221594272),(1335,58034896418080613427060769),(1336,10551893420373029634070),(1337,132506990731465),(1339,16175136817),(1341,1597594),(1343,13208954253485764526150),(1344,1013416029702013078),(1345,1843416),(1346,720663361620656174),(1347,129206710821018),(1349,1080943079768596527),(1350,711654513232846881),(1351,15101239507),(1354,3449191),(1357,113813010899103),(1358,864770300876283968),(1359,87421241942158),(1360,8412728726839155589314),(1364,1085496718316282025),(1366,932356186829086879),(1367,15704719384),(1368,106115020226720),(1370,129206509101195),(1371,16108044400),(1372,8412728719690920632473),(1375,15772262554),(1376,15772278982),(1378,16376406204),(1379,26599578134303431016529942),(1381,14094540954),(1383,123709823656081),(1389,10551803340134145040406),(1390,711654513233231905),(1391,6493974572909001244807),(1392,129207784562893),(1397,1396214294534086678),(1398,16926990841650492131721238),(1399,26599578134303431016497166),(1401,26599578080272879938953242),(1403,106115221414045),(1404,129207381631133),(1405,123708548259985),(1407,123709554942105),(1408,15772278919),(1409,15101296673),(1411,136355885252787),(1412,13208413754460270772294),(1413,61056435924611024069853206),(1414,15705047104),(1415,106114483216529),(1419,36573843362462369485094944),(1420,806232304901111955),(1425,1117010365533331514),(1427,34155069282443334821085215),(1428,103673506144330821719752736),(1429,968361891486376071),(1431,927841585306451985),(1433,1950143852950315030),(1438,132506923532469),(1440,132506990485703),(1442,12618036865563303231567),(1445,1085473625686147217),(1446,132506721984657),(1447,810742502202146832),(1450,129207381516427),(1451,129206509420559),(1452,98967590600762),(1455,1085496717913694368),(1457,10551749296938616537105),(1460,8671005661869159080130),(1461,1058456974784544867),(1465,129207784562827),(1466,127007486197961),(1467,129208120172751),(1468,8892389114799325806786),(1472,16175161520),(1473,819734304602726454),(1474,927841586380546102),(1476,1080987069697146934),(1477,4543737650481146651058823999266847),(1478,869290946491195534),(1479,1080977172481187894),(1480,86871888846983),(1481,123615100291544634567647238),(1482,8855364982675931406369),(1483,106114214731921),(1485,87421443268750),(1487,8486322025257252274310),(1488,8486466157489234174016),(1490,896312544523829383),(1491,14765605011),(1492,113812742463647),(1495,8855139800492855271457),(1499,932341891634348177),(1500,1008923974476701785),(1502,932325396946477086),(1503,132506923311279),(1506,1026936177184751770),(1508,67707778714526292569571424),(1509,1053938531213467790),(1510,8855446074959766757535),(1512,7158124910807975280774),(1513,71032730763036967358947466),(1515,968361891486474387),(1516,968361341193633816),(1519,87971601719435),(1522,131955220701281),(1526,13557293213),(1527,73753330487602236186132664),(1528,8486511180284925698087),(1531,79172421148730),(1532,113259362263098),(1533,711654509541597217),(1534,1080987069697228864),(1537,12617969311018801094687),(1538,87421443252359),(1539,1080987069696950302),(1540,1085496717980582060),(1541,1080990361252012111),(1542,927828395126538267),(1543,1080950782457413659),(1546,26296202859679909463449614),(1547,7600743172038122463310),(1548,1080977170870575134),(1549,827016490278240978391219650574),(1550,15772278855),(1552,9150620988537844391975),(1553,132506721837201),(1554,788217906391597191),(1555,788217906391621767),(1556,87971601784979),(1558,8412526042313250930856),(1559,8855094756801476567119),(1560,8892127876875826094138),(1561,113259362132026),(1563,927828392240463889),(1564,810742502202261534),(1565,711647913545687070),(1566,864790096045736000),(1570,972895730300797075),(1572,101716571013289),(1574,123159127916602),(1575,16174669997),(1576,129207784300717),(1577,16107069552),(1578,1013397337601654926),(1579,79172421296186),(1580,131951059804218),(1581,131955220938810),(1582,15705358438),(1584,8412728725738905682080),(1585,702645109116059681),(1586,1080977173152276544),(1587,131956429406352),(1588,1053957775351300234),(1591,66498041368780108440174737),(1592,1116971880478941263),(1600,55617118610871343442477204),(1602,1080990364070625359),(1603,96768768532615),(1604,8892141388779454971934),(1605,129207381500043),(1606,15101263905),(1607,752189109372567687),(1608,1013431425616298014),(1609,15435980902),(1610,1080972771884908641),(1611,1008923972396064826),(1613,8892141388778314014750),(1614,123709555220625),(1618,134156593750204),(1620,74959009283906837427200087),(1621,13825368142),(1622,1117015867252736089),(1623,824246703410520199),(1625,100616052662419),(1626,106115221545133),(1628,1008919576833032222),(1629,7121294485151041167390),(1632,127004197142558),(1633,123709823377553),(1634,15906463915),(1635,96768768458791),(1640,1080990368231719014),(1641,7121168378859754864656),(1642,614080827300387933460003635320),(1647,1116991675178483832),(1648,16174678189),(1650,1085497265521926305),(1651,16643981427),(1652,68917073748281861346967709),(1653,1117005965339533329),(1654,124806650757288),(1656,1085463728873529489),(1658,14094147738),(1660,15033327712),(1662,927840490828922958),(1663,8486430115490425069607),(1668,8486367051903113371681),(1671,13087522972),(1676,23878056036510077672480790),(1677,5608458783280471924752),(1678,58034269170230913495998497),(1679,869298093920878737),(1680,136354273886236),(1682,10604142622),(1683,129206508961863),(1684,9664618512),(1685,15772278799),(1686,129206509232273),(1688,788217906391629969),(1690,129207381909651),(1692,1085496717980704942),(1693,10201489432),(1694,8855148809893817745441),(1696,129206509232287),(1699,15101075613),(1700,1876193),(1702,217903743965704379781087436817),(1707,1085496718316142761),(1709,1085497266461556937),(1712,1080950781651836958),(1714,8265069192107898028065),(1715,8634085111984552419361),(1716,8634085138376321482785),(1719,123709487841433),(1720,8634085138375918829601),(1722,131956429406266),(1724,1117015860944183375),(1725,1008911880251736097),(1726,1085463728604979342),(1729,11806425149670160793647),(1730,8486322008206566809616),(1731,1085466478122246202),(1735,8855473083357954695207),(1737,123709554942097),(1739,8855446047466539458593),(1741,299605367821352953635194265625),(1742,716156463458951214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c20280d103bd 0x247433340cf8bc6 0x33e0a585e3019e 0x33c03b891d05f9) (w 0x22241c787d281d3 0x5561ca8888820b 0x21643de81f310c5 0x1f040f587a082b7)) (q (w 0x98c238418f90ea 0x1fa40ed87c8832b 0x13c0c541c191a2 0x15340c5c3170826) (w 0x3c00b808304c7 0xc5c2f085f4852b 0x70414a807e8557 0x1340748a570556))) (q (q (w 0xa562a98d7b036e 0xa543f382631519 0x3a40e082ab0106 0x35ec52b81b7009a) (w 0x98e00b800f0aa6 0xa56219804502c1 0xad61c883970021 0xf9c0b083c508fd)) (q (w 0x136414a86f5056a 0x13c172416189a2 0x2a340b084130316 0x70413187e10fce) (w 0x74c52b82ab062e 0x35ec0db804d01d2 0x58615a83ee809f 0xa5640681db0e3d)))) (q (q (q (w 0x1140c58adf1031 0x5840418295001a 0x134074804f00fe 0x7040db83170556) (w 0x98c0e98d7b14ae 0x20340f28018809f 0x13e2a9804e8107 0x2f220b0c3371871)) (q (w 0x2a343f3418b8276 0x7b432a87bc8383 0x98e2a48cf90aa6 0x2cac5ef89cb1019) (w 0x98e1318d3a852b 0xaae1cb839107c1 0xad65a781f11159 0x55c0e286551865))) (q (q (w 0x319a0abc1d30326 0x73409483fb0166 0xc4c07581570982 0xad412484d5050a) (w 0xfac1f783c9078a 0x295c67c826303a6 0x7c43bb40eb8262 0xc6c15141578f7a)) (q (w 0xe5c1cd8391056a 0x98c0988cf901d6 0xf141f040eb8a92 0x64e68f89af066e) (w 0x234c44081f30f95 0x7c62748646838b 0x2134422821f0689 0x21042398822850b))))) (q (q (q (q (w 0x1dd416e83170612 0x124c42984951702 0xcaa15ac83f009a 0x17642a4866719c2) (w 0x5cc420828105ba 0x261410f82210eea 0x46423c884d108a 0x1ec3dd8145035a)) (q (w 0xa144294173907e 0x46415a884b02e6 0x20320b9c145035a 0x2c605880b714de) (w 0xa060bd817d0ff5 0x22cc24981a311c9 0x8bc134845b1072 0x23441248585049e))) (q (q (w 0x934127819b1a92 0x267c2c4858b0cc6 0x26442a589948337 0x66c123821e8347) (w 0x92668e880c845f 0x1384126c9a50c89 0x1fb45b18788849f 0x20e04186f4850b)) (q (w 0xad63ed81e10f35 0xb9600083550669 0x51217ac0b306a1 0xe5c3a542fd857a) (w 0x66c0728c2c8637 0xce60cd89b28657 0x521a2c19b1541 0x66c00840158336)))) (q (q (q (w 0x2e0cd800a8023 0x157a1a8c19b16f1 0x66c17943558336 0xdf60cd8bc485e7) (w 0x2ae21c6c19b1859 0x66c4aa438f8336 0xe560cd89868727 0x9421cdc19b19d1)) (q (w 0x66c06c42518336 0xe860cd8c6081b3 0x87a16bc19b05ad 0x66c063421f8336) (w 0xe960cd8432818f 0xf421cfc19b073d 0x66c1a143b38336 0x67e0cd819e8687))) (q (q (w 0x1d20cdc19b06cd 0xf8c0a74075822e 0xaa21b3c467029a 0x158c49a853d167a) (w 0x14940b042a989ea 0x11d2072c21301ca 0xcaa0b0c88f0246 0x56618381590a4a)) (q (w 0x342170c37f05c1 0x1b62195c85b0caa 0xce13881cf0066 0xca1dbc0bd03a6) (w 0xf7c4394033817a 0x16a42fb82dd060e 0x1c4437287570c8a 0xfcc27a84df0e32)))))) (q (q (q (q (q (w 0x1c441a043cf87ee 0x83c3cf88730222 0xcc1e788930412 0x1c0a588a9076e) (w 0xce195836507e6 0xfdc1f98d2b0319 0x224c183811e8683 0x1dec0f181e510e6)) (q (w 0xd040e98a2f015e 0x223c1f880330fbe 0x16a4611877a8067 0x24ec23d8591011a) (w 0x48c23a87150e02 0x223c1fc83f507e6 0x29fa08fc32b1132 0x11d40f1c7151276))) (q (q (w 0xcac44c83f907e6 0xfe41f981e28683 0x13d40a588a883c7 0x29fa1dbcc551126) (w 0x21423d86ff152a 0x137c1fc83f5076e 0x1e7c1f983f703c6 0x1f7c1a0810f022e)) (q (w 0x223c019888b023e 0x19540a2832b1132 0x195442d403390b6 0xeb40da82c6823f) (w 0x1af4368836d10b6 0xfcc1fc85970e76 0x2264019882904b6 0x2efc43940338656)))) (q (q (q (w 0xcc03b88a906fe 0xdfc03b88a8836b 0x23c3b8877a83c7 0x23e1fa83f308f6) (w 0x116c23e8b4103bd 0x21cc2ec808f1116 0x1ce438181e300ee 0x6d4414825b0b2e)) (q (w 0x22641fc83f30066 0x512019c1a70656 0x2bfc449408f8caa 0x13c427a87df0f3e) (w 0xfcc26f81610222 0x3120b0c88f07ee 0x27340b041a78516 0xfcc03b88a91612))) (q (q (w 0x226401988a107f2 0xce195811f028a 0x47c01982731085 0x1e6c10f8cf88067) (w 0x8d46928a510926 0x1a7c19d865502c6 0x165424b8d290e76 0x339c2d58253082e)) (q (w 0x2904692411f80ee 0x13a41a9879b0946 0x339c19d8655043e 0x124c67c416180ee) (w 0x34a408f8161036b 0x165439c8717092e 0x339c09385ab082e 0x1dc65588590c72))))) (q (q (q (q (w 0x6dc32a825304ca 0x31240648322823f 0xb9c66282db05a6 0x3dc25680fd06ea) (w 0x1524274856d174e 0x17a432a87fb036a 0x3266558077036e 0x13a431c8a8f0559)) (q (w 0x125c69440098012 0xaf40908b9112ae 0x2665581b50012 0x2fe410f83c30f35) (w 0x15243de8d2503b2 0x6d40b1898102f6 0x49c00487fb0192 0x21646738c510c72))) (q (q (w 0x195403b833b1956 0x163416f89b7036e 0x19d40174009823e 0xa8c004886c805f) (w 0x32664980290caa 0x246c33c88330c81 0x158c2ff85ba81ef 0xe0c08981e10eb2)) (q (w 0x47e2978a5c81fb 0x48629c8ba702fd 0x14f467c850101f9 0x13a413d87db1a76) (w 0x4f409d812d0a6e 0x339c3fd84b101e6 0xb62079c65500ee 0x91401a40fd88b6)))) (q (q (q (w 0x26c04a866a806b 0x7fc41a409b8066 0x8cc40e880e825b 0x18dc13d413d845a) (w 0x15242aa88d682c3 0x264017417f8a7a 0x24b445c827d0126 0x1c4c39088ff02fe)) (q (w 0x1a6434a800100ee 0x51446481230b92 0x3e40b1881701ae 0x214c0bd87ef01f6) (w 0xbe0198c530712 0x5fc49685171171 0x24c0a288c88127 0x1c84000807711fe))) (q (q (w 0x58c01781bb0d2a 0x5ec3f780fb01f2 0x314c1c4885311e2 0x235c10f878a805f) (w 0x1fbc69e81db03ae 0x5c01780938f9e 0x314c068817702f6 0x2661578cf5005f)) (q (w 0x1f3c049859d15b5 0x14f400b88d70132 0x21b4157802f0a6e 0x23243f7812311fe) (w 0xabc01784e9028a 0x2145cd87ae8127 0x34413e8c1b047e 0x14ec2268ab7150e))))))) (q (q (q (q (q (q (w 0x514464802f055e 0x155439087110dfa 0xabc01785370a7a 0x235c04988ff1192) (w 0x26603b8853028a 0x33d42a48baf11ad 0xabc01785371852 0x262049c1d30126)) (q (w 0xbc1b2809309d2 0x9cc4298077055e 0xe44466402f98a6 0x7fc6984093872e) (w 0x3ee12d80748133 0x5fe2b7839b0ad9 0x120dac03309f1 0xcc33a40058066))) (q (q (w 0x78e019854283af 0x26ea116c0330805 0xcc5c9423f8066 0xa2e019834684cb) (w 0xe8a118c0330461 0xcc1b442ad8066 0xb4e0198488858f 0x9d2012c0330049)) (q (w 0xcc1b342758066 0x2d605a870c8067 0x1fe0e081ad00fd 0xe7a0e0c1b7069d) (w 0x18ac15842db848e 0x10600780408563 0x14e42a4855314ad 0x19b405180b308ba)))) (q (q (q (w 0x25ac2a3838e8147 0xa3e1478b7285cf 0x24f416f8b730545 0x11f2191c45d05b2) (w 0x2834504818d082a 0x28c33680b3010a 0x128c01483230056 0x8f4147845d0a76)) (q (w 0x117400783230a76 0x34d426640a39282 0x2e9c051823b0146 0x63613385368167) (w 0x35f2133c37f0c01 0x152459e40a7814e 0x13842228562851f 0x1b6c37187110e4a))) (q (q (w 0x22f41c187a28647 0x2c0422d80b28657 0xd1e6478a4a8683 0x273c292831b0291) (w 0x5262b0889f03a6 0x14944d68337169d 0x4b6094812c8637 0xd3e42c81e70fb5)) (q (w 0x22aa134cced04d1 0x30ba1b3c0ff0c5a 0x68c53d436992de 0x8ec1b487528347) (w 0x91c11b436987fa 0xdb41b4880c86db 0x343a0d4c1a9046e 0x44211bc9950aa6))))) (q (q (q (q (w 0x1b7213ec7af04fa 0x44c576429b8536 0xbe423843698706 0xc0412142fb85f6) (w 0x289439680e48487 0xcdc1f6830505f6 0x11415940e583a6 0x26fc3ed42fb826e)) (q (w 0x74c5a58c1886db 0xf2c0f08561113e 0x272c09f4375951a 0xd5a09fc5871656) (w 0x98c1bdcaf706f6 0x4fc0a2837503a6 0x98e0f681d306ea 0x15840e9813f00fd))) (q (q (w 0x2b4500413f83da 0x6415b8a2886eb 0x74c5eb82f506ea 0x28b402e401983ee) (w 0x7de5de86f50852 0x28242588177150d 0x98c09f801903c2 0x5dc05181f682ef)) (q (w 0x640f08561113e 0x37403b8263027e 0x1443d340198ac2 0x18c0d0804081bb) (w 0x2bdc0e581cd0316 0x640e981750796 0x7a414a87828083 0x3740e980410f8e)))) (q (q (q (w 0x23c14040418032 0x4fe0e98b2b00c7 0x4ec0bbc08f0ff5 0x2cac020813f1502) (w 0x4ee0e98bdf03a6 0x10602081d3033d 0x1043be81e90f81 0xbf409d801901ba)) (q (w 0x1f840ee877c8083 0x142c6488ace8277 0x1f041ca413f993a 0x10403f813f03aa) (w 0x4fe17e801901ba 0x2b3a0c5c50b1939 0xbf403f818b027e 0x15641d0413f8082))) (q (q (w 0x6406e813b03a6 0x10409f889f15ba 0x10409f889f0ada 0x74c6b7801983a6) (w 0x30e40ed83e08083 0xe5c1c580dd915a 0xbf4020801903a6 0x4ec0e981a48277)) (q (w 0x302455482de8277 0x62e1b088d4827f 0x6409d8b9701b9 0x29b209dc2fd0082) (w 0x6409d839103a6 0x64020825f0277 0xe5c5c58cba833f 0x6861f68a57078e)))))) (q (q (q (q (q (w 0x295c186814907c1 0x74c0d083ee8293 0x67c09d80410032 0x52618981488343) (w 0x4600580110105 0x4ec0cf81490341 0x23c43140838082 0xc7411441498082)) (q (w 0x74c1f583ed072e 0xf2c0a480e50106 0x64020813b14ae 0x20e0d484068083) (w 0x5423483971901 0x254c04140e581da 0x20e0e1897500d2 0xe940058af709a9))) (q (q (w 0x4cc07280830186 0x20e0e1897500d2 0xc7415840c39312 0xf244e8855d07da) (w 0x30c04180eb048a 0x74c00c8041141e 0x351c4c64083828a 0x2d3c57b81590126)) (q (w 0x24e50789af066e 0x24c1fd810d142d 0x20c4d78c2701ca 0x70c4ba80690266) (w 0x74c00c8041141e 0x2c3c07281768107 0x4cc50780831656 0x70c0e9897500d2)))) (q (q (q (w 0x33200cc0190082 0x50426340418a1e 0x1a600c80a50262 0x5040e5802d0082) (w 0x143c034404183a6 0x5040e980410566 0x7ec469402d805a 0x73a020c8810f0e)) (q (w 0xb60a081d3005a 0x13bc2b5852d0395 0x341c940698282 0x644f181d30ada) (w 0x29401b89e300d2 0x73c016801903a6 0x22a016c14103a6 0xbec0af844b0c56))) (q (q (w 0x1142898639084a 0x35ec238813706aa 0x3400c81d30332 0xe4c2b74037805a) (w 0x2c0c00681d3006e 0x6417e8d7a806f 0x234a016c02d006e 0xd3c43140379a12)) (q (w 0x14d434387fe80d3 0x32341a283931986 0xa340c789cb005a 0x640e981cb0266) (w 0x15b2031c02d00c6 0x18e03181d30a5a 0x1c7c0f58bd90395 0x20e0e989cb005a))))) (q (q (q (q (w 0x20c4bb8bdf0d0d 0x2f7c3bc408383a6 0x1ffc4bb805103d2 0xb400c80830f7e) (w 0x18c14681d31396 0x1466788454805b 0x18e3de81d90fb5 0x56a041c30908a9)) (q (w 0x640a282bd0caa 0x18c4d5402d805a 0x514031c2bd0caa 0x2c6200cc019005a) (w 0x74c016c1c102f6 0x2e5c471408b8002 0x1e243d688030a4a 0x1fb40c581e503c2))) (q (q (w 0xb92049c5610116 0x30430e40a585de 0x359c0f987cd1852 0x24c4418d691ae2) (w 0x702049c1d30ac2 0x30610380011852 0x1600286f908a1 0x14f415181b70149)) (q (w 0x44ef82e48187 0x1c4c29e84e10946 0x30c3e68a490d32 0x174463812310d6) (w 0x3043f681b710a2 0x13d40a588fa8187 0x17446380c3019b 0x120c45b40c38546)))) (q (q (q (w 0x23ba072c415082e 0x16b404280e501a2 0x1ca434f82a309c6 0x24c2b187210e22) (w 0x6dc42881230186 0x17446380c10fda 0x17446382a3019a 0x23ec2b085108183)) (q (w 0x30e06087ad0a02 0x18543688aeb01cd 0x3362b180db0e52 0x16a412e83070bed) (w 0xdbc4cb87570c8a 0x30c0a288c7022e 0x1eb448488fb0706 0xa8c0db88510182))) (q (q (w 0xa8c0688001064a 0xe0c18f8aec8187 0x7c01940db8226 0x1c840a783710ac6) (w 0x1a6434a868b0cf2 0x31ba00fc5010706 0x33d42a984110216 0x5b400f82850796)) (q (w 0x238440980db02c6 0x23ec06184550126 0x1fb408987cd1212 0x3043d681b710a2) (w 0x8041ab401f90d6 0x1f340608909003e 0xa8c2a98030803f 0x7e3e6801f0067)))))))) (q (q (q (q (q (q (q (w 0x214408b805d118d 0x17606087ad036e 0x10f4233822d0bdd 0x1b5432281030202) (w 0x1d5c0a6814f0ac6 0x1b3c4cb868d0e4a 0x4151832506de 0x174061c5010706)) (q (w 0x1eb448488fb003e 0x23840db88510182 0x154c3e3401f8126 0x306340851480bb) (w 0x19e4389826709c1 0x20c5c040db9236 0x384383823e81cb 0x6dc17c803481c3))) (q (q (w 0x4600a8010806b 0x5606685030e41 0x33613b83cd1949 0x39e0918173108d) (w 0xf741ed82f70305 0x15dc0eb873081d7 0x40e29e8a5c8203 0x1b6c3bb869504d9)) (q (w 0x22f417088468217 0xdfc25f411390ee 0x1b9c0b28cec8267 0x4ee3738c3c826f) (w 0x58205ac0bb0169 0x1954626414186ca 0x361c6ab8b588293 0x3a45398339167a)))) (q (q (q (w 0x20fc0a6c85d0bb2 0x35d432a81490282 0xd020a0c0d10caa 0x14f41a041498672) (w 0x9ec09180da829f 0x49c27a85550e46 0xd0422d853d127a 0x50431b8ce719f2)) (q (w 0x50606889ab01a2 0x48c170814d0215 0x339c093885f107e 0x159a085c6370c6a) (w 0x195408541598686 0x6b40d183bc8217 0xda20b0c1410a92 0x1e6c095815114a6))) (q (q (w 0x1ddc091822f0086 0x41c09185490616 0x195442f886d107e 0x42c6738161024e) (w 0x10e06881410c6e 0x116c1a08b750729 0x6b40a081a30086 0x35ea021c0d11356)) (q (w 0x6b4031410b8aa6 0x218a021c0d10086 0xa8a095c8710aaa 0x14f409541418086) (w 0x1a5425187210d06 0x5860d681bd15de 0x49a0a0c14101a1 0x542aa4173828a))))) (q (q (q (q (w 0x2e0200ac12309ea 0xc9c42f88631862 0x19540a0817785be 0x116c4b741838546) (w 0x60e0c1814105be 0x58c0b48d210a71 0x60e0c182a28317 0x23020c7cd2b0375)) (q (w 0x34b43bb419f8306 0x21b40cf80c50942 0x60e0a0818305be 0x2d601780b5145d) (w 0xa8c67c86550305 0x67e1d98a828307 0x18414789231379 0x86c36b82d080c3))) (q (q (w 0x244db827b0242 0x1f5c267875f08aa 0xaf432a82df01aa 0xcec15182d5033e) (w 0x324c62985ab035a 0x152433286150cce 0x68610f8bf68013 0x67c42f83b50012)) (q (w 0x195419d82a305aa 0x246c1eb400998a6 0x6962d583db0dbe 0x240d281a101a9) (w 0x67c42f806118a6 0x324c2a4833b05aa 0x339c1518655057a 0x30f2004c1830282)))) (q (q (q (w 0x244d540d58606 0x60e12082388013 0xed433382870cc9 0x13a467a87c68343) (w 0x1762a4805c8387 0x9ca0e6c1b3026d 0xaec29b41e98012 0x541da853d0cca)) (q (w 0xc8c170834d0002 0x159a0f5c12309ea 0x15241028abf06a2 0x21c453d81eb10c6) (w 0x1ef20f5c83f024e 0x1d7c251802519ea 0x48c27a8809049e 0x2bec2a08776804b))) (q (q (w 0x124179885f0f36 0x128c29c8abf08b6 0x218c2748549040a 0x7ac43685ab004a) (w 0x49c0f4883f020e 0x5044388869028a 0x960b18a7b0012 0x290c33382a71a71)) (q (w 0x224460640498bb2 0x48c0b941eb835a 0xd7c3dd8a5903e7 0xc24023897083ef) (w 0x12407382dd0606 0x49c172845b1702 0x14e40c686e705de 0x6b42a98cf502ca)))))) (q (q (q (q (q (w 0x8a61178d78808f 0x22f43d981910f1e 0x215c22d85bd0246 0x2e3a0c8ca0511fe) (w 0xa2438c86e5069a 0xdfc58b422d89ea 0x8b422d885104ba 0x1ec425422d89ea)) (q (w 0xb9422d80e702ce 0x128c0938191045a 0x11c29c818d05de 0x7a40fb855319ea) (w 0x195c0b483af0756 0x5040d68163004a 0x11040ef40258012 0x1cba023c5d912ca))) (q (q (w 0x13cc16941678312 0x9d43e9418983ae 0x15242a9869d0323 0x48c28b81670a7a) (w 0x940dd8145024e 0x23d440f88eb0012 0x7a442b88710282 0x14e029845483af)) (q (w 0x17640eb809d02f2 0x1820ebc479140a 0x213c0fa884b00f6 0x1c4c23c82e101ce) (w 0x1b6c0a281270d32 0x7de0a080090d2a 0x283450f812303e9 0x49c0fb820518ba)))) (q (q (q (w 0x50434c8713028a 0x39c0b941f78012 0x8e623c8009045b 0x8e4120c1f31419) (w 0x240eb81f70372 0x2b020ebc1e9004a 0x281445e81f7808e 0x44e0fb81128473)) (q (w 0x450683250265 0x8e40a281270226 0x39a089c1410012 0x4ce0a28127145e) (w 0x6e40dd80850482 0x75c08986db0d2a 0x44e0f480250012 0x125c2f982290d99))) (q (q (w 0x21c447f885702ce 0x6ee012811303d2 0x59a0ebc1f51815 0x7de431884b0d3a) (w 0x1e640d0829101d5 0xbc2075c84f10a6 0x21944368659067e 0xd340b384bf07be)) (q (w 0x152426480eb06fe 0x4f40dd81d703ee 0x1c4c54a87490db6 0x1a6434d86951236) (w 0x51409380e70372 0x7a4012814108f2 0x3ae2e381130012 0x23ac29e85530321))))) (q (q (q (q (w 0x349c362413d903e 0x2cc1d484550176 0x2ce49684a308b6 0x13940c8c0851a4d) (w 0x2ce49684a30166 0x2cc2a4813d11b5 0x48c2e486990e26 0x215c45e8145024e)) (q (w 0x59a09ec87111fe 0x211c42f884901ce 0xd2c17841a18012 0x19643eb834d07be) (w 0x1fe441f810710da 0x1b6c34c891b10ca 0x155442541bb8d2a 0x214c059853d0a92))) (q (q (w 0x1a5439086990e26 0xdfc0b340b38372 0x5040dc81bb0166 0x1552059c5c70012) (w 0x20040cf414f829e 0x1ca434f818e82cf 0x59c425818f829e 0x49c0d080b30246)) (q (w 0x504075813d028a 0x2411b81e9004a 0x49a059c113035a 0x514192837f097e) (w 0x2cc5028001141a 0x96004802503d2 0x11ec232805f0009 0x3340d98cde800b)))) (q (q (q (w 0x2ce6ad814880bf 0x2ca075c4f512b5 0x1c9a059c45b0bb2 0x2a1c51782af0176) (w 0x58c58541138146 0x1b9c06a413d8372 0x2e0467a85530092 0x58c0b487bf019a)) (q (w 0x7d40b940d590b2 0x4cc0dc86990e26 0x220444480d503d2 0x21ec00480550282) (w 0x21ec632802510ee 0x15451740d5804a 0x9400480d50267 0xa3c09d806081ab))) (q (q (w 0x50443a81830a92 0x4ee06a8009004a 0x1e743bc84fb1a99 0x15b43df82150432) (w 0x13ec4d1414982d2 0x1de4117879d022a 0x49c5d08149092e 0x21dc42c8549028a)) (q (w 0x3540a088890012 0x4cc012813b110a 0x9458680250012 0x2c240578b6a8013) (w 0x9623e8481082a 0x1c3c37f871313d9 0x6c40b58265000a 0x640938417035e))))))) (q (q (q (q (q (q (w 0xf0409a8bf0800b 0xa0c22a815f013a 0x7c410882dd0602 0x138c27284f10946) (w 0x11c40cc804503a6 0x49c0d68037082e 0x90c06940d58032 0x6fc538808508aa)) (q (w 0x74c06a87190d3e 0x6b42388199008a 0x49c13980e6808b 0x22bc00280450032) (w 0x218c32b880b006e 0xbbc64582490036 0xf840d988d7122a 0x76402e816515f2))) (q (q (w 0x6b40318a1f00da 0xd040a0800903ce 0x79c0ec8a1f00ba 0x1600488070012) (w 0x1b9c0b281b31879 0x18c5868c650aa6 0x1443d81ad04b2 0x4cc586401b8012)) (q (w 0x240d6801b00c6 0x1e412c401b800a 0x6c0d68009000a 0xd12004c077000b) (w 0x195442e8a8305aa 0x15b411187768037 0xe0c60a808d006f 0x15244b6879b02a2)))) (q (q (q (w 0x49c32a887110be 0x3440db827b0036 0x34a200dccf900ee 0xa8c4608495029a) (w 0x32ac00d80458caa 0x84c18d401b81a2 0x6c13d40638ed6 0x49a00dc0d1036e)) (q (w 0xa8a036c1230c6a 0x67a03cc01b16ee 0xcec67c82a30632 0x356495813c81a7) (w 0xa8c13f845b029e 0x34c00d40e799ce 0x158407340d380f2 0x1b403c812701a6))) (q (q (w 0x6dc13d80770036 0x7e32b801e8037 0x401980d70669 0x16404b845b02de) (w 0x6dc2d685c9027a 0x1b60c087f90246 0x12e4218846703c5 0x1c8460184e30256)) (q (w 0x1b434c86950e26 0x158409381230302 0x277c000406d90ca 0x53c0b084a30a7a) (w 0x1c840428c030256 0x1a6434a804b0e26 0x12e43885610246 0x287a00dc01b01a1))))) (q (q (q (q (w 0x13d406a401f803e 0x22f203cc45b029e 0x23468d40d3982e 0x2a44c040d582f2) (w 0x218c15e836c8153 0x4206bc655035a 0xbfc18282f9032a 0x6a073c1d307de)) (q (w 0xc141c640d781ae 0x26b429283370022 0x19546ba401183a6 0x1ddc08d87bc822b) (w 0xb9c3cd81dd03aa 0x6c32a80d710ba 0x24e04988d48037 0x6c41d783b10f49))) (q (q (w 0x35e00c81270246 0xd640df83ad07a9 0x6e00d80d0826b 0x8c209dc55313ad) (w 0x2e7a09ec2e905c6 0x33f20a0c485174a 0x3f43c24149866e 0x44e089890482bf)) (q (w 0xf2c0b0c2c10cc9 0x5be2a98cf502cb 0x1dc089807903d6 0x303a089c12702c6) (w 0x49c091811302de 0x7c0b181ad028a 0x70a089c1690caa 0x58c3e3805d02ca)))) (q (q (q (w 0x44c0b787ba82cb 0x6dc0b1816902ca 0x58449641138caa 0x6720b0c5530796) (w 0x484240853d015e 0x2414051845b02c2 0xa2a0b7c127035a 0x127445a84b90b56)) (q (w 0x75c2aa8ac70932 0x1dc0b784f500f2 0x22e20b7c01b024e 0x23c447f80b503ea) (w 0x246c389872102de 0x48c2e486990d2a 0x1dc00d8145024e 0x2ee410e8192816b))) (q (q (w 0x125c20b87831346 0x5e660e8af282df 0x2ee456082ab0885 0xabc54380ed02f2) (w 0x28bc05d880d00d6 0x116c0b081210672 0x48c0b788af0146 0x235c46d8145024e)) (q (w 0x6b405a889511a6 0x2d603b801b006a 0x215c093818f171d 0x44c05a884b028a) (w 0x7c0db865500ee 0x2ee09e8944816b 0x23c2076c2330201 0x259a080c82b02be)))))) (q (q (q (q (q (w 0xb64080809d0aa6 0x75a080c5c7031a 0x1a6447a88b50e26 0x19ea089c5ad1056) (w 0x22f407683730b56 0x25c0ae88b519fe 0x44e0d68113013a 0x44c22d80790315)) (q (w 0x58c03b8101024e 0xec40f983af02d2 0x171c32a816d02d6 0x21451781468203) (w 0x404469882b0227 0x6b41d783b103e6 0x19540f941018caa 0x22d445880ba827b))) (q (q (w 0x25c048815d075a 0x2ee09a8373013a 0x2ec61081d719fd 0x1a643898679035a) (w 0x2ee0dc869b0d72 0x30842cb81910269 0x31403c857311ea 0x115404781270176)) (q (w 0x6e434c8a9500ee 0x24419480ec8177 0x4d41b98593012e 0x234c46b8bf1122a) (w 0x19e454a80bb0caa 0x40409e81b90d32 0x115400f85c7036e 0x24603b801b016a)))) (q (q (q (w 0x53c39087330049 0x2e14012c0a308b6 0x51409384a10eea 0x213c425885310ae) (w 0x6dc32a80770122 0x295a048c01f0036 0xe5c03f406380c6 0x39c55883cb071a)) (q (w 0x2d618281d31a3e 0x7c0d6803500c6 0x2440f081e50036 0x2ee0a988de80c7) (w 0x154c1e586eb0e9e 0x20ac6c2819713ca 0x794031845501ae 0x48c0e9801b035a))) (q (q (w 0x6dc0268019024e 0xebc04881b102c6 0x19540b481650762 0x227c0088a5680c7) (w 0x6c0d68035016a 0x36142548134816b 0x49c091801b035a 0x18c0db804d0032)) (q (w 0x79400f80b508aa 0x2be405d40d78122 0x1f2c2a983cb0062 0x2ee00d81ad032e) (w 0x2be40a9800b1009 0xf2c1778c8b0062 0x28bc3d187c30aa6 0x96c09a8085013a))))) (q (q (q (q (w 0x76c0f080d70176 0x13400c81270246 0x2d422a8063036e 0x2e00f80910caa) (w 0x2c5f881130269 0x48c03180b508aa 0x24400c8127009a 0x6c0d681b7003e)) (q (w 0xc605780f08017 0x2c1838b81003d 0x27e41a48cec80c7 0x27cc5c08313061a) (w 0x18c32a80918bb2 0xb1a005c00b003e 0x25c1b98371067a 0xdb202cc05904b6))) (q (q (w 0x18e43182b50022 0x1fec0cd841f1889 0x4840658ae10672 0xb7c15e845f08b6) (w 0x49c0a2809790ba 0x6c0d6810f0246 0x27600581b7107e 0x49c04b80cb01e5)) (q (w 0x6b416f845f00f2 0x5ca04bc07710e2 0x218c04e809700f2 0x6c005807710e2) (w 0x2c43188c1012f 0x2141508530813b 0x6f465a80c717de 0x12c5578377160e)))) (q (q (q (w 0x1adc29e80c3002a 0x33d429b8c690816 0x3e4091837d1596 0x3c15780f501de) (w 0x51419a8127044a 0x2741518001003a 0x6dc41f886510ba 0x2c03b887110c6)) (q (w 0xb7c06288c0802b 0x2c00d801510c6 0x31204ec00b0622 0x2ccc39d40af85be) (w 0x15cc093859301fa 0x6f203cc0c500f2 0x1a7c36881b900b2 0x218c057807880b3))) (q (q (w 0x115412d807710e2 0x274460807990d2 0x21c443685ab10c6 0x6dc41f801500ee) (w 0x27600d800b10d2 0x16429e87290255 0xabc07c81230a6e 0x740a28335024e)) (q (w 0x115404e82a30002 0x20fc00d8869002a 0x5603b81b70016 0x7600581ad00c5) (w 0x105454380a91459 0x1c5c27084e30946 0x3142b985930e72 0x7422a825b00c7))))))))) (q (q (q (q (q (q (q (q (w 0x6c434886d0b56 0x48c03b822510e2 0x6dc41f8019024e 0x541b681e50eee) (w 0x230400581ad10c6 0xcd200ec00b10c6 0x4019855305de 0x541b682bd003a)) (q (w 0x2c43181ad036e 0x6dc0f9883e802b 0x6c04b80af0016 0x1ddc53b841a803b) (w 0x7403c85a9169a 0x21a404b845504b6 0x2c0db883f0036 0x2efc193401d802a))) (q (q (w 0xc44019c07705be 0x1e600580150036 0xcba04bcbbf0029 0x1afc1b982930006) (w 0x1a6433786790d56 0x106415283790702 0x28d468c899d0d12 0xcc04b845504b6)) (q (w 0x6b400e885f00f2 0x6c43487f910ca 0x1dc43881b7107e 0xe2e380150016) (w 0x96c5a685a900c5 0x760db883f08aa 0xa94071833d0ce1 0x29c412b837306e2)))) (q (q (q (w 0x1a7c36882cd0596 0x28d40fa87190d7a 0x115412d801d10be 0x8940918777057a) (w 0x7941b682b50022 0x6b40018019024e 0x6c43487f910ca 0x21c443181b7107e)) (q (w 0xe00a800b00ee 0x2542008c1b70845 0x16403687190096 0x21a414f801108aa) (w 0x89400a80e910c6 0x514093812300ee 0x20fc00d80030546 0x331a008c1b70016))) (q (q (w 0x6f41b98455010a 0x1c6434f86d100b2 0x217c4f381f5062e 0x21c443188690022) (w 0x4192801500ee 0xa8c0a281270246 0x2c41f801b0006 0x13c0524011836e)) (q (w 0xc151801106da 0x6dc0058863002a 0x35bc0934003835a 0xc091821b06b6) (w 0x67a005c1b7107e 0x30744ea401185aa 0xe3c042879b1646 0x49c03b8801145e))))) (q (q (q (q (w 0x217400d8011028a 0x8401b40118006 0x34ec1c180f70d32 0x20fc001854912da) (w 0x2c03b8871036e 0x2d641ff8ab0802b 0x88410f83370eee 0x44200ec85d0006)) (q (w 0xce1c18021849a 0x49c438879b1646 0x5140938417003a 0x20fc00d8869006a) (w 0x1e6a00ec077036e 0x34646cd8a3d043e 0x5400e845504b6 0x16ac005801110be))) (q (q (w 0x20fc436807710e2 0x6c0db885d10d2 0xe3c08c400b8006 0x6c0db81451002) (w 0x8b40d680030346 0x5140b34011836e 0x2c32a801b002b 0x760d680030346)) (q (w 0xa01bc08f0015 0x234113404b9a8e 0x279402e85170ada 0x158400d8169181a) (w 0x12e02581ad0006 0x6b400181a305cd 0xcac0698a3880b3 0x17645c88b5117a)))) (q (q (q (w 0x105c28b80d51345 0x15244928223190a 0x6e434c891b00ba 0xdc093804b00b2) (w 0x195400880770036 0xde00e80030016 0x125c2788c9d0ee9 0x49c0b484171346)) (q (w 0x1ec42381450f76 0x7401b884f10a6 0x44001801b036e 0x562005c00b0caa) (w 0x2c00185490676 0x1942b3401180ee 0xb9c00dc1450a92 0x4403b800b0006))) (q (q (w 0x10041fe896e8023 0xa005c00b0022 0x81400581d3124a 0x292a001c1b70006) (w 0x9c4556803b025e 0x2e23c8455150a 0x460bd806b0395 0x28a405c803b1459)) (q (w 0x314008823b12a6 0x6dc22d800b0586 0xd1c5e5400b8146 0x1bc4bc80bd04e2) (w 0x292a008c9790776 0x291200ec271000e 0x2cc09387ef004a 0x349466081450fd6)))))) (q (q (q (q (q (w 0x1dc0018a090fe6 0x2c0168000806f 0xb401b87e6805b 0x21c1c6402d8006) (w 0xc9c18383ef1562 0xb45f240378212 0x3a401b403b99f2 0x12e0018d24806f)) (q (w 0xde16f80370075 0x306201dc0ab1719 0x11465540598006 0xde67c802d006e) (w 0x3c0be84610479 0x1160168c06801f 0x11201bc0370545 0x27e465240458006))) (q (q (w 0x30245c082550626 0xdc02280cf177e 0x1765078148808b 0x245c51882530075) (w 0x16ac01a805d0f46 0x17645c88bd116a 0x2c3c5cb8a0f19f9 0x128448b877f0f46)) (q (w 0x49c02e845519fe 0x22e445e85ab028a 0x1e2a02ec1b7116a 0x309401c84950076) (w 0x1c249802f0e1a 0x1b4407d4039836e 0x301413e87af0e32 0x23c46338bdf0e1a)))) (q (q (q (w 0xe422a8493005e 0x11402e8145024e 0x174369802d006e 0xe60168037008a) (w 0x319c5878b9707c1 0x2ee4019405d941e 0x49c20b805d0f4e 0x22bc46d8915028a)) (q (w 0xb401c88d711a6 0x34403b8045006e 0x2efc0484033806e 0xce01b80330073) (w 0x124c6028bdf0e19 0x704000403798ce 0xc504404594aa 0xb4019804500c7))) (q (q (w 0x1160db80728067 0x6dc019802d1711 0x14a402b83ea805b 0x114193813f13f2) (w 0x4244e885d90072 0xb40db80030fb2 0x6dc0198a0d0066 0x4c0d48398805b)) (q (w 0x7a019c017001a 0xff442e81a90baa 0x10040068013002e 0x2a6c0624017805a) (w 0x82c32a8c58808b 0x11202bc0170096 0x15c67c404588b6 0x874103893480af))))) (q (q (q (q (w 0x49a035c0170006 0x1fac5228145004a 0xc3f78cc10fe6 0x10541b1845480db) (w 0x2b046a085ab022e 0x12843c789610ed6 0xbc580870c80df 0x49c4998ab500de)) (q (w 0x1b410580d1028a 0x52c02b801700d6 0x2f3402c806b80ae 0x28ba02cc06b002e) (w 0x51409381fd131e 0x125c518406b88f2 0x1e0c10381b700d6 0x235c00187e70416))) (q (q (w 0x5c02c807701a2 0x166031805780ae 0x82c02b801f18ad 0x15c55b801700b2) (w 0x16402b8a1e80b3 0x1665df89f280af 0x3292035cd251981 0x16416f825519ca)) (q (w 0x5c02b806d8bb2 0x1662cc805880df 0x18c037c05700de 0x51408b812680c7) (w 0x281435b8aaf0186 0x15c08482a3030a 0x18c100820700de 0x1b450f4063802e)))) (q (q (q (w 0x1b402c8a1e80db 0x5e00b805700c6 0x358202bc14516d1 0x1f8400a4059843e) (w 0x334c6928c370006 0xc3f78561124a 0x2f4a00ac1b7040a 0x4e200801307fa)) (q (w 0x18e07d85ab0f5d 0x1152036c5ab04f9 0x19540c1406f860a 0x1f6c074828f1872) (w 0x2d7c0ef40798006 0x1e62ec8079041e 0x9aa042c00300d5 0x98422a40878586))) (q (q (w 0x23e05b8454811b 0x1152048c30308a9 0x2f422a40978156 0x2a61678454813b) (w 0x1152055cb9f08a9 0x2f4422a40b59752 0x2ee6138454816f 0x115205ecc4f08a9)) (q (w 0xe3422a40c39912 0x32e6438454818f 0x27ca062c2c30189 0xf9422a40cf8586) (w 0x35668f845481a7 0x115206bcd3108a9 0x1cc22a40e384a2 0x39e5db845480e7))))))) (q (q (q (q (q (q (w 0x1152077c58108a9 0xb0c05f40f184f2 0x3ce1dd8454817f 0x115207ac35308a9) (w 0x1c22a40f7842e 0x2c60588454800f 0x115207cc2a908a9 0x26422a40c98192)) (q (w 0x3ee14d84548133 0xa72053c0a708a9 0xd422a40fd8586 0x4066a08454806b) (w 0x69a084c35d08a9 0xb0c05741138586 0x1261618048815f 0x1152018c03108a9))) (q (q (w 0x7422a403b8076 0x4660a08454803b 0x49a008c01108a9 0xe2c13441218032) (w 0x1fc5128a0f172e 0x12c22d81d302c2 0x306400b80030fce 0x372025c0030fce)) (q (w 0x13c09d8a5d0366 0x12c00b80e90bb2 0x7e00187db003e 0x7c00b81d30015) (w 0x2341e280c68017 0xec06a806f046a 0x5c0e98c6701ae 0x154c1bd403b803e)))) (q (q (q (w 0xd4019803a8097 0xdc67e40358016 0x30a45078b9700ba 0x12c5ca4037961e) (w 0x6dc01b81fd03a6 0x7c00b812103a6 0x2e01a800b18ce 0x640db82bf0071)) (q (w 0x2e03b800b002e 0xd600f808b002d 0x30143fd400b8016 0x1ef40f68d3b1852) (w 0x195415e8cf902ae 0x5c00c81d3001e 0xd400f800b01a2 0xb4059832c8017))) (q (q (w 0xc3ec804d108a 0x212c597800b036e 0x2114016820b0eea 0x214400187d9009a) (w 0x20fc32b800b036e 0x52005c1b70016 0x1dc042800b00f2 0x3c086800a801f)) (q (w 0x3c123800a801f 0xe1400581b7040a 0xe00581b70006 0x42c1778bbd145d) (w 0x1c940a78bfb08e2 0x51401588090eba 0xc3ee87e706ca 0x1fbc69287eb0b56))))) (q (q (q (q (w 0x306400180050fe6 0x2e00180050fce 0x3e00180051a49 0x5606680c31701) (w 0x244a00bc7e10165 0x1f9c5fd8471019a 0xaa00fc5d90fba 0x1f9c072814501f2)) (q (w 0x7c17086e30e4a 0x1f741b2800b001e 0xb600180050fe6 0x5142b984fd0055) (w 0x1b6c399802d019e 0x1f741b2801f05c2 0x2c00780170fc6 0xc00287f30fd6))) (q (q (w 0x3e16f80448017 0x73c01e81ff1929 0xf7c16e80cb094a 0xb7425240178db6) (w 0x3c005401f84a6 0xb60018bfc801f 0x45201ac09718cd 0xcc0594037801e)) (q (w 0xdc00781768073 0x94015400f8caa 0x12843bb8025828a 0x21c41b28863001e) (w 0x2ec00e403790d2 0xc01b81d300fa 0x89200ec00b06ca 0x41c42c889b028a)))) (q (q (q (w 0xde438800306ca 0x325c503894f1261 0x96c01b801903f6 0x216408385ab003a) (w 0x218c434886d10e2 0x3c001800506ca 0xc099401d88f2 0x404005403b801e)) (q (w 0x5140a7802a807b 0xd944a486e30e4a 0x2e4517404586fe 0x11401780a30e1a) (w 0xf401d800b001e 0x2fc4695898a808b 0xdfc1b2804511ae 0x24c2022c03d0076))) (q (q (w 0x16ac12d80ad1a4e 0x116c5f681c50262 0x2fb2025c37f0006 0x13d40258d9708b6) (w 0x1b941ec404b8242 0x1f1c2c983b90e76 0x116c0628bed0ae6 0x235c5f8891505da)) (q (w 0xf4022804b11a6 0x74005836506fe 0x2d5c4e440458076 0x1f4c2cb83b9082a) (w 0x31439d8bed0ae6 0x23fc1768a6b08b6 0x50c0968cd48097 0x4140fc8ab5015a)))))) (q (q (q (q (q (w 0x308402581d302aa 0x11446d88f5007a 0xd94001801d0076 0x7c1ef401d8016) (w 0xe9c37286d112b2 0x13d44048b170ebe 0xdfc1b281450056 0x1e142d58035003f)) (q (w 0x74007802d1182 0xee458b40358016 0x2e6c1578cad0386 0x8201dc0b7142e) (w 0x8645f87a7195a 0x8404b8c050075 0x51445f841718ce 0x218c46988af122a))) (q (q (w 0xcc016837f006a 0x3c00e8365000e 0x1d9c3e740358016 0x1c6438886e5002e) (w 0xac6338c0500da 0x1c34047801f028a 0x21b446b802f11e2 0x3c016837f006a)) (q (w 0x2c1b28007003a 0x30a405880b6802f 0xc0fc81430176 0x36740b8401f83a6) (w 0x2ec40681290396 0x22bc48a84170042 0xdfc00f88d311ae 0x74c00c8121005a)))) (q (q (q (w 0x1c00e8003002e 0x241c019800b06ca 0xeb427f4017803a 0xbb412d8037128a) (w 0x664a486db124e 0x5c00e800f0f0a 0x18c38d827c803f 0x24c46338c0511e2)) (q (w 0xa640a2802b082e 0x23c4017837f0e1a 0x8645c83651b1e 0xb644a686e10055) (w 0x2d54230853d0aa6 0x7c436802102fa 0xb41bf800b0006 0xd9400b801d001e))) (q (q (w 0x234c00c88d6803f 0x3c016837f003e 0x256200fc017003a 0x217c6c18021874e) (w 0x1d7c20b86e50da2 0x16ac12d88091262 0x1bda01ac4f506fe 0x5d45aa82ef038e)) (q (w 0xc02081c50aa6 0x2d54417403b83a6 0x365c3c5855302ea 0x50c01d8035005e) (w 0x74c00581fb03f2 0x5c00f8121005a 0x622017c00f003a 0x24c408e8125012a))))) (q (q (q (q (w 0xbb420b83630782 0x235c5f888af122a 0xbc40588cf11a6 0x7c090802d06fe) (w 0x241c00b801d06ca 0x11c05a4017803a 0x12542ed8b80803b 0x7e001887b10ee)) (q (w 0x256c0da85a9093d 0x1e0c20b848b12ca 0x3ac46788d3115e 0xb8407286db0e66) (w 0x171c01e801f06fe 0x5c0a2802b0bb2 0x28200fc365001e 0x7c007805500a6))) (q (q (w 0xb600180170bb2 0x14ac0508c290161 0x7c0e9802d00a6 0x2c00b85d90006) (w 0x17640298c70803f 0x7c46d801d117a 0x8fa00ec0170016 0x2d142aa809b0972)) (q (w 0x121c24682cb073a 0x1af436887170e4a 0x13f427a873b0e72 0x2e0416e81450056) (w 0x21ec12d803910ee 0x1ff443e88811112 0x3c1b2800310b2 0x5c00e80cf0ae6)))) (q (q (q (w 0xb601c8016803f 0x22ba017c00f0289 0xac07588d309fa 0x1b6c399802d005e) (w 0x17641b282e106fe 0x5c00e80cf0ae6 0x1cec27e402f803e 0x51416e802b14d6)) (q (w 0x23d401c88bd1702 0xd9400f802f10e2 0x740678573001e 0x112401f401f802e) (w 0x11c0ef808704de 0x2e0418a81c912ca 0x7d43bc810f00aa 0x13f439c8717092a))) (q (q (w 0x222443d803910ee 0x2c1b280031102 0x33c2b985d9001e 0x4840e98017003a) (w 0xc5467e402f803e 0xd64888d65019a 0x1d5c1ec82c50c85 0x13f439d87330dca)) (q (w 0x48407482dd006a 0x50c01d8b8106fe 0x48400181f909ea 0xf6201ac0cf0ae6) (w 0xb7437286d10042 0x22bc27e8b810e76 0xd443188d317e2 0x2c1b2837f005a)))))))) (q (q (q (q (q (q (w 0x740678573001e 0xbc00f8121002e 0x2c02f81048017 0x3c00b80e9003e) (w 0x1c44070400b8006 0x1b844cc86db0986 0x30ea007c37f069a 0x6941dc87b50236)) (q (w 0x18200bc5490fde 0x59c3f18017002a 0x1f6c0058d25028a 0x9c3ee87eb0fc2) (w 0x201c1b28003000a 0x4dc03040158016 0x1f8c00b80cf0306 0x34942a4814502ce))) (q (q (w 0x1f743f087db0016 0x1fac00a8365004e 0x2c4038003000a 0x5fc06c8064802b) (w 0x138a00ec6ef0406 0x13c408785ed049a 0x7e2b581cf0176 0x1e7408884fb0499)) (q (w 0x1ffc00f8209070e 0x1540158ba10d52 0x16ac2a4814501e2 0xc44088851356) (w 0x540058365000e 0x7e0808014800f 0x17ea010c9250015 0x1db430a85d709f6)))) (q (q (q (w 0xee456286670f22 0x9e2a481a5076a 0x1ebc13e84fb1651 0x316c1bf8549004e) (w 0x19540a2802b19a2 0x84104820d18b6 0xd941468007003e 0x1e72003c00b002a)) (q (w 0x514015891705ae 0x22144d5825b0b56 0xd9400188751102 0x860578056803f) (w 0x37c43680ed0de5 0xdc41d6802300b6 0x96c4a280810596 0x1b6c3998997124e))) (q (q (w 0x2a0a011c37f07be 0x61a009c0130042 0x314c2d589490dca 0x2ca413e802a8043) (w 0x87c2a4814509e2 0xbb454588a31b26 0xd9412d80210046 0x4c00f837f0b8e)) (q (w 0x16f415683208043 0x8343d5878700ea 0x249c4cb89250412 0xa3436d802b13b6) (w 0x324c45a8949028a 0x8443488dd11e2 0x1c00f837f0026 0x1e005801506ca))))) (q (q (q (q (w 0xcc009c01d00c1 0x540058003000e 0x318a003c00b100e 0xb5432a82bd05b6) (w 0x25140808cea802b 0xbdc36d83ad124e 0x1e3c1dc87670b7a 0x8341c387d30f66)) (q (w 0xa3401581d30412 0x23fc6738145124a 0x2224438800b06ca 0x23d400180050fe6) (w 0x1fcc4558013000e 0xc002800b000e 0x260c04c400780ee 0x56c0fd80bb0eee))) (q (q (w 0xc431885900fa 0x20c018400b83a6 0x10c08087da8027 0x45400386550006) (w 0xc0218d24803b 0x18d4003401f800e 0x54408b80c08043 0xbac16d8d3b1646)) (q (w 0x21c442c81070a92 0x84015801d0006 0x8632a801f06ca 0x3d2011c6550015) (w 0x2ec0f787770502 0x216415e8c630f7a 0x840e9801f0006 0xaa00ec655003a)))) (q (q (q (w 0xd942ec863501d6 0x218c4388859020e 0x74001800706ca 0x7e00f80230caa) (w 0x3a4084828f16b1 0x195400f801d000e 0x116c49e802a803b 0x218c249885f029e)) (q (w 0x7e371872510e2 0xac591811701b5 0xb5416d8d3b077a 0x252436f801f0a92) (w 0x21c442c810710da 0x10c00e8d2506ca 0x7e32a8003000e 0x56a010c0031355))) (q (q (w 0x195400f8003057a 0x1c0218d25002a 0x7e010801f0006 0xc003814d017d) (w 0xcc00f8655003a 0x740688006803b 0x199c5aa80fc803b 0x7e2ee855108ae)) (q (w 0x1e00e8629000d 0x2e001800b00d1 0x230200ec0070545 0x256416e825301ce) (w 0x1d7c37286d107be 0x128401587771012 0x7462e85ab028a 0xc94502886d10b2)))))) (q (q (q (w 0xd9408380070002 0x218c068800300ee 0xd941024021803a 0x84013c0070047) (w 0xdc06888688043 0x1dc00e886d0042 0x1d3c19a4021804e 0x42a9817505de)) (q (w 0x56c0e9800706ca 0x8400e806900fa 0x8600380230006 0xee435b81750131) (w 0x128430b8789162e 0x97404981450032 0x195c62e8a0906fe 0x2c345028a1f156e))) (w 0x1400e8021000e 0x198006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,193),(2,16644571167),(3,1925175),(4,1572895),(5,123149195001889),(7,11053877410920335007326181234097105513538140954656),(8,70730646882074902276595758),(9,1085481321864765486),(10,1013397335050821665),(11,326708459986402705682990765125021647241246),(12,1117024664420089911),(13,9150670557277850894450),(14,942135),(15,129206374883375),(18,39050271285623861987792078172167348256),(19,1843255),(20,1695927),(21,14362787926),(36,8892389110400875905071),(38,12214255649),(40,1085460979356147758),(44,72543851085496119177371678),(48,74962293205222908205990044),(51,111611974123661),(53,15503441950),(56,9150666050926625734753),(57,100066228879406),(59,249),(61,123707273224246),(65,132503030603822),(68,120958292951208),(72,132503030800430),(73,128657893703713),(75,87420906364974),(76,716158662750642222),(78,113810124955694),(79,5030592236878368594315243938070560),(82,1053963271298850930),(83,1085458779393286190),(84,97318255845422),(85,8486322022506594091054),(89,132506923425986),(94,16174653486),(100,1080990366687977518),(103,132506923581487),(104,1892466),(105,1058442679187234862),(108,123708078530713),(113,810742502202130478),(116,16174653495),(119,716157013416009774),(121,8486434619096227373102),(123,824250549150687278),(125,129758143799342),(127,1035928528602734689),(129,15839174749),(131,1116998272918437945),(137,1058472919917543471),(140,69520872489714884996612142),(141,15100780689),(143,129755996659867),(147,1753174),(149,106394622720004827216560160),(156,7158160953350030549130),(162,1761394),(173,1008911880116715553),(194,1917029),(210,4564086891013086884118777821593632),(212,94018043199622),(213,544730190538530384676735205408),(217,16175161513),(230,8892389114249770934386),(258,15705317558),(271,123708078497937),(274,1117015867252219962),(291,1843395),(313,1499250),(317,12214755382),(326,15100797085),(331,9150296712868308394014),(332,66528104685657),(335,128656753393835),(337,1917043),(348,14161436786),(356,16443138162),(365,123708749635737),(367,15436898419),(370,128657625890962),(375,120956816351346),(408,66497635499878090183688332),(409,93469830922286),(410,100067639189650),(435,1035935128960942177),(437,299615645498780756036223762457),(451,9150598470542459920441),(500,326709291443578763060133405436107263696928),(519,15827851404130195791904),(565,1008919578443644982),(594,96768164479022),(655,1917159),(735,100616522227758),(766,15054083459546891345990),(779,1053965472469295193),(859,15704752156),(880,299610809352780439751368302624),(882,3547457),(904,3383639),(915,1116972981198831736),(945,132506923212893),(1023,864771402066083904),(1027,1843233),(1032,1099010814995218638),(1040,123616539322239865447612450),(1165,3449209),(1170,1843360),(1196,11437526296992653131814),(1207,132506923581642),(1225,29319845722916825407553565),(1242,9150593984536427307062),(1271,15705161806),(1282,16644915320),(1284,15704768542),(1286,15704965174),(1295,15705309280),(1309,132506923581610),(1358,864770300876283968),(1359,87421241942158),(1414,15705047104),(1427,34155069282443334821085215),(1472,16175161520),(1473,819734304602726454),(1479,1080977172481187894),(1519,87971601719435),(1522,131955220701281),(1526,13557293213),(1539,1080987069696950302),(1581,131955220938810),(1582,15705358438),(1587,131956429406352),(1613,8892141388778314014750),(1620,74959009283906837427200087),(1623,824246703410520199),(1625,100616052662419),(1628,1008919576833032222),(1654,124806650757288),(1660,15033327712),(1682,10604142622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xcc419a824b00cd 0x5d45f682ef0132 0x34400c40218aa6 0x2c3200cc077003a) (w 0x62011c003000e 0x145044019804e 0x3ba013c0070006 0x2ac08c80890a5e)) (q (w 0x4c14f83330456 0xd94001809d0022 0x4600c80e9000e 0xf7c2fe88210c89) (w 0xd2c37287111236 0x1ca43908723077e 0x14f409586e1013e 0x4442f8811082e))) (q (q (w 0xb2415c80210f7a 0x218c43482250002 0x1fe44328871020e 0x34401180070006) (w 0x7401381450056 0x3ca008c3650032 0x3a40038365053e 0x2009c01901a2)) (q (w 0x9c00383650042 0x12340074019803a 0x1adc20b83b9090e 0x61462e861713de) (w 0xd940158007143e 0x1c0088019140a 0x4c0a280d10046 0x24a007c01d004e)))) (q (q (q (w 0x1c007800b0cae 0x2e1b28007040a 0xa8c1b285530149 0x14f4207400f800e) (w 0x185c4ac81ab0d9e 0x31740a2825b0056 0x287c005802306ca 0x1c00083250546)) (q (w 0x4003851e8003 0x56a000c007140a 0x24c001800f0cae 0x1c1028001000e) (w 0x9ec000c07706ca 0x2e0018008800f 0x400580730fb1 0x4506400b8052))) (q (q (w 0xc00487d8801f 0x212c0128b828013 0x460008857009a 0xdac00882db0f31) (w 0x1c0a2801f024e 0x215c3ec884f0b56 0x4420804d10a6 0xa40058003000a)) (q (w 0x32a41f44011801e 0x4601480108027 0x442280b31419 0x44a008c0290022) (w 0xa4008800b000e 0x2e03b8029001e 0x2c0018005180d 0x260008008801f))))) (q (q (q (q (w 0x2e3a008c00b17c9 0x33e200cc00b0002 0x9cc00c40118022 0x2c63340198022) (w 0x64139884a803b 0x1a008c0110002 0x2c62d40198192 0x9cc004401f8caa)) (q (w 0x403940218032 0x6401082730047 0x215c1c381a48033 0x2403b8549124a) (w 0x1ec3dd83b9109e 0x214c0018841107e 0xa5a004c0110002 0x1f743f1801700b2))) (q (q (w 0x143f987eb0fb6 0x1dc00580110006 0x1f84593888c802f 0x5c43a885d1146) (w 0x5e00c800b0006 0x32cc5ef8caf0ffd 0x221443b8a9d041a 0x4a010c00b0006)) (q (w 0x32bc3938127043e 0x8346598bdf0c72 0x6400480170006 0x24139801f0022) (w 0x26008824700ee 0x24000827b01a1 0x201c004c0090c6e 0x33e4139400f801e)))) (q (q (q (w 0x3c0e98caf00e2 0x740008009009a 0x4010804c8023 0x5400440138012) (w 0x9cc00780110026 0x18dc0008009009a 0x1dc0008009009a 0x3e07b80a68013)) (q (w 0x28242a981cd019d 0x1f9c07f800f1a4a 0x1f643f980090236 0x1ac00180050002) (w 0x32e2007c003000a 0x4600180050016 0x364692801b1411 0x1400780090022))) (q (q (w 0x1d8c4c9400f8006 0x1f9c00882991936 0x28245c0806105ba 0xee43f980091a4a) (w 0x1f6c3ee800f0f6a 0x140358003000a 0x6a2002c0770006 0x1440698139153e)) (q (w 0x25c25280070b7e 0xa8c0048083000a 0x2c000846a801f 0x38c08f81d08023) (w 0x2e0405481390122 0x17644b78a3b01f6 0xb7c0048005017a 0x3e151800f0022)))))) (q (q (q (w 0x3c16f80cf0011 0x18dc003400f8546 0x184151400f801e 0x4e14680048023) (w 0xc00986370021 0x1dc0078009000e 0x3e0118004800f 0x14dc177804905c9)) (q (w 0x1400481750aa6 0x264a002c00f000e 0xb741878ced0206 0x2e042ec80cf0366) (w 0x26d424a8775141a 0x2c4238009028a 0x1eec1dc884b001e 0x20fc0018841000a))) (q (q (w 0x2832002c0070002 0x1403d800900c2 0x9ca001c0010006 0x342001c003000e) (w 0xe03b8003000e 0x4422800d06cd 0x18dc00188950006 0x91c0018001108a)) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h40 h59 h61 h93 h95 h109 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,Z806,(R u98 (R u65 Z1695 65) 98),Z2922⟩,⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1000 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3341⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,Z1214,Z2242,Z3684⟩,⟨Z671,Z1403,(R u34 (R u18 Z2557 18) 34),Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R u1 Z92 1),(R u1 Z92 1)⟩,Z822,Z1778,(R u126 Z3003 126)⟩,⟨⟨Z329,Z4095,Z329,Z329⟩,(R Z1074 u93 93),(R u40 Z2031 40),Z3488⟩,⟨Z530,Z1233,Z2269,Z3758⟩,⟨Z718,Z1443,(R u123 Z2634 123),Z3927⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R u82 Z902 82),(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z348,Z4116,Z348,Z348⟩,Z1126,(R u34 Z2132 34),Z3559⟩,⟨Z556,(R u18 Z1297 18),Z2344,Z3800⟩,⟨Z751,(R Z1525 u62 62),Z2696,Z3948⟩⟩,⟨⟨⟨Z218,(R Z4054 u93 93),Z218,Z218⟩,Z949,(R u109 Z1898 109),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1185,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨Z617,(R u82 Z1334 82),Z2435,Z3866⟩,⟨Z784,Z1643,(R u126 Z2793 126),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R u98 Z1735 98),(R u123 Z2942 123)⟩,⟨⟨Z305,Z4077,Z305,Z305⟩,(R u82 Z1011 82),(R u40 Z2014 40),Z3428⟩,⟨(R Z507 u66 66),Z1218,Z2253,Z3699⟩,⟨Z695,Z1421,(R u98 (R u82 Z2586 82) 98),Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4020,(R u1 Z102 1),(R u1 Z102 1)⟩,Z827,Z1790,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z333,Z4099,Z333,Z333⟩,(R u18 Z1087 18),(R u109 Z2091 109),Z3496⟩,⟨Z539,Z1247,Z2274,Z3764⟩,⟨Z722,(R u61 Z1456 61),Z2647,Z3933⟩⟩,⟨⟨⟨Z176,Z4039,Z176,Z176⟩,(R u82 Z909 82),(R u98 Z1841 98),(R u123 Z3101 123)⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3574⟩,⟨Z564,(R u18 Z1305 18),(R u126 (R u109 Z2358 109) 126),Z3829⟩,⟨(R Z772 u111 111),(R u126 Z1541 126),Z2732,Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4059 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,Z962,(R u40 (R u34 Z1917 34) 40),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,Z1189,(R u123 Z2199 123),Z3632⟩,⟨Z621,Z1344,(R (R Z2483 u104 104) u111 111),Z3881⟩,⟨Z788,(R (R Z1654 u95 95) u128 128),Z2859,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,Z814,(R u98 Z1742 98),(R u123 Z2954 123)⟩,⟨⟨Z314,Z4082,Z314,Z314⟩,Z1038,(R u40 Z2018 40),Z3445⟩,⟨Z513,Z1225,Z2257,Z3716⟩,⟨Z703,Z1432,(R (R Z2615 u55 55) u59 59),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4025,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1800 34) 40),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z340,Z4106,Z340,Z340⟩,(R u82 Z1107 82),(R u109 Z2103 109),Z3517⟩,⟨Z544,Z1265,(R u109 Z2320 109),Z3774⟩,⟨Z726,(R u61 Z1467 61),Z2670,Z3937⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,(R u82 (R Z916 u66 66) 82),(R Z1877 u45 45),(R Z3123 u128 128)⟩,⟨⟨(R Z403 u104 104),Z4134,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3579⟩,⟨Z593,(R u82 Z1319 82),(R u126 (R u109 Z2363 109) 126),Z3848⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1547 u93 93),(R (R Z2748 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4063 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z972 18),(R u98 Z1938 98),Z3324⟩,⟨⟨(R u65 Z441 65),Z4154,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,Z2223,Z3639⟩,⟨Z645,(R (R Z1366 u31 31) u59 59),(R (R Z2487 u104 104) u128 128),Z3899⟩,⟨Z792,Z1659,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4010,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z818,Z1765,(R Z2990 u62 62)⟩,⟨⟨Z318,Z4091,Z318,Z318⟩,Z1059,(R u40 Z2025 40),Z3463⟩,⟨Z524,Z1229,Z2265,Z3724⟩,⟨Z709,Z1438,(R u123 Z2622 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1811 34) 40),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z344,Z4110,Z344,Z344⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3540⟩,⟨Z550,(R Z1287 u93 93),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3791⟩,⟨(R (R Z747 u31 31) u47 47),Z1503,Z2690,Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4050 u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,Z934,(R u109 Z1887 109),(R (R u61 (R Z3149 u45 45) 61) u62 62)⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3613⟩,⟨Z613,(R u82 Z1328 82),Z2370,Z3860⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R u126 Z2781 126),Z3964⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,(R u18 Z985 18),Z1958,Z3333⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1210,Z2231,Z3665⟩,⟨(R u109 Z653 109),Z1398,Z2525,Z3903⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),Z2912,(R Z3985 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,Z807,(R u34 (R Z1729 u2 2) 34),(R u61 Z2931 61)⟩,⟨⟨(R Z298 u66 66),Z4074,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1007 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3363⟩,⟨Z472,Z1215,Z2245,Z3686⟩,⟨Z677,Z1404,(R u34 (R u18 Z2561 18) 34),Z3909⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4017,(R u1 Z99 1),(R u1 Z99 1)⟩,Z823,Z1779,(R u126 Z3004 126)⟩,⟨⟨Z330,Z4096,Z330,Z330⟩,(R Z1075 u93 93),Z2064,Z3489⟩,⟨Z531,Z1234,Z2270,Z3760⟩,⟨Z719,Z1444,(R u123 Z2635 123),Z3928⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u82 Z903 82),(R u98 Z1829 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z349,Z4117,Z349,Z349⟩,Z1129,(R u34 Z2134 34),Z3560⟩,⟨Z561,(R u18 Z1299 18),(R (R Z2354 u45 45) u62 62),Z3823⟩,⟨Z752,Z1538,Z2697,Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,Z950,Z1901,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1186,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z618,Z1337,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z785,Z1644,(R u126 Z2794 126),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R u98 Z1736 98),Z2946⟩,⟨⟨Z308,Z4079,Z308,Z308⟩,Z1023,(R u40 Z2015 40),Z3434⟩,⟨(R Z509 u66 66),Z1222,Z2254,Z3703⟩,⟨Z700,Z1425,(R u98 (R u82 Z2587 82) 98),Z3914⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4021,(R u1 Z103 1),(R u1 Z103 1)⟩,Z829,Z1791,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R u18 Z1088 18),(R u109 Z2096 109),Z3498⟩,⟨Z541,Z1248,(R u109 Z2307 109),Z3765⟩,⟨Z723,(R u61 Z1457 61),Z2652,Z3934⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,(R u82 Z910 82),(R Z1850 u104 104),(R u123 Z3106 123)⟩,⟨⟨Z391,Z4121,Z391,Z391⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3575⟩,⟨Z565,(R u18 Z1306 18),(R u109 Z2359 109),Z3830⟩,⟨(R (R Z773 u95 95) u111 111),(R u126 Z1542 126),Z2733,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,Z965,(R u40 (R u34 Z1918 34) 40),Z3317⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R u123 Z2212 123),Z3633⟩,⟨Z630,Z1355,(R (R Z2484 u111 111) u128 128),Z3895⟩,⟨Z789,(R (R Z1655 u95 95) u128 128),(R u40 Z2878 40),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4007,(R u65 Z30 65),(R u65 Z30 65)⟩,Z815,(R u98 (R Z1745 u66 66) 98),(R Z2963 u125 125)⟩,⟨⟨Z315,Z4085,Z315,Z315⟩,Z1048,(R u40 Z2019 40),Z3452⟩,⟨Z518,Z1226,Z2258,Z3719⟩,⟨Z704,Z1433,(R (R Z2616 u55 55) u59 59),Z3919⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z341,Z4107,Z341,Z341⟩,(R u82 Z1109 82),(R u109 Z2109 109),Z3536⟩,⟨Z545,Z1271,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3784⟩,⟨Z735,(R Z1468 u31 31),Z2673,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4046,(R Z190 u66 66),(R Z190 u66 66)⟩,Z917,(R u109 Z1880 109),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z404 u104 104),Z4135,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3591⟩,⟨Z594,(R u82 Z1322 82),(R u126 (R u109 Z2365 109) 126),Z3849⟩,⟨Z777,Z1606,(R (R Z2750 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z973 18),(R u98 Z1948 98),Z3325⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,Z2226,Z3641⟩,⟨Z646,(R (R Z1367 u31 31) u59 59),Z2488,Z3900⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z819,Z1768,(R u126 Z2992 126)⟩,⟨⟨Z319,Z4092,Z319,Z319⟩,Z1065,(R u40 Z2026 40),Z3464⟩,⟨Z525,Z1230,Z2266,Z3726⟩,⟨Z713,Z1439,(R u123 Z2628 123),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1812 34) 40),(R u123 Z3068 123)⟩,⟨⟨Z345,Z4111,Z345,Z345⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3542⟩,⟨Z551,Z1288,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3792⟩,⟨(R (R Z748 u31 31) u47 47),Z1508,Z2691,Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4051 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,Z935,(R u109 Z1892 109),(R u126 Z3220 126)⟩,⟨⟨(R u1 Z414 1),Z4139,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1181 u95 95) u119 119),Z2170,Z3614⟩,⟨Z614,(R u82 Z1329 82),(R u126 Z2371 126),Z3861⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),Z2782,(R Z3965 u93 93)⟩⟩,⟨⟨⟨Z287,Z4070,Z287,Z287⟩,(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),Z3335⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,Z2233,Z3670⟩,⟨(R u109 Z657 109),Z1399,Z2537,Z3904⟩,⟨Z797,(R u98 (R u65 Z1689 65) 98),(R u61 Z2917 61),(R Z3986 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3994,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,(R u98 Z1730 98),(R u123 Z2940 123)⟩,⟨⟨Z300,Z4075,Z300,Z300⟩,(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3403⟩,⟨Z486,Z1216,Z2250,Z3688⟩,⟨Z690,Z1407,(R u98 (R u82 Z2577 82) 98),Z3911⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4018 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,Z825,Z1781,Z3015⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,(R u18 Z1077 18),(R Z2085 u45 45),Z3493⟩,⟨Z532,Z1235,Z2272,Z3762⟩,⟨Z720,Z1453,(R u123 Z2640 123),Z3929⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,(R u82 Z906 82),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u40 Z357 40),Z4118,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1130,(R u34 Z2135 34),Z3561⟩,⟨Z562,(R u18 Z1302 18),(R u109 Z2356 109),Z3826⟩,⟨Z761,(R u126 Z1539 126),Z2699,Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z960,(R u40 (R u34 Z1906 34) 40),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1187,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z619,Z1341,Z2474,Z3872⟩,⟨Z786,Z1646,(R u126 Z2799 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z812,(R u98 Z1739 98),Z2948⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,Z1025,(R u40 Z2016 40),Z3437⟩,⟨(R Z510 u66 66),Z1223,Z2255,Z3704⟩,⟨Z701,Z1426,Z2594,Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4022,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),Z1796,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R u18 Z1094 18),(R u109 Z2097 109),Z3500⟩,⟨Z542,Z1251,(R u109 Z2309 109),Z3771⟩,⟨Z724,(R u61 Z1465 61),Z2656,Z3935⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,(R u82 Z912 82),Z1852,Z3111⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3577⟩,⟨Z588,(R u18 Z1308 18),(R u126 (R u109 Z2361 109) 126),Z3842⟩,⟨(R (R Z774 u95 95) u111 111),(R u126 Z1545 126),Z2736,Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4061 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,Z967,(R u98 Z1936 98),Z3318⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,(R u123 Z2216 123),Z3635⟩,⟨Z632,(R (R Z1363 u31 31) u59 59),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3896⟩,⟨Z790,(R (R Z1656 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z816,Z1746,Z2965⟩,⟨⟨Z316,Z4086,Z316,Z316⟩,Z1052,(R u40 Z2020 40),Z3460⟩,⟨Z519,Z1227,Z2261,Z3721⟩,⟨Z705,Z1436,(R (R Z2619 u55 55) u59 59),Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z342,Z4108,Z342,Z342⟩,(R u82 Z1113 82),Z2114,Z3538⟩,⟨Z546,(R Z1282 u93 93),(R (R u109 Z2324 109) u111 111),Z3787⟩,⟨(R Z745 u31 31),Z1500,Z2679,Z3940⟩⟩,⟨⟨⟨Z194,Z4047,Z194,Z194⟩,Z922,Z1881,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z405 u104 104),Z4136,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1178 u119 119),(R u98 Z2158 98),Z3596⟩,⟨Z605,(R u82 Z1323 82),(R u126 Z2367 126),Z3854⟩,⟨Z778,Z1617,(R (R Z2752 u119 119) u125 125),Z3962⟩⟩,⟨⟨⟨Z249,Z4066,Z249,Z249⟩,(R u18 Z981 18),(R u98 Z1950 98),Z3327⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,Z2229,Z3642⟩,⟨(R u109 Z648 109),(R Z1388 u95 95),Z2499,Z3901⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,Z820,Z1769,(R u126 Z2997 126)⟩,⟨⟨Z320,Z4093,Z320,Z320⟩,(R Z1070 u93 93),(R u40 Z2028 40),Z3465⟩,⟨Z528,Z1231,Z2267,Z3745⟩,⟨Z714,Z1440,(R u123 Z2629 123),Z3925⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z3071⟩,⟨⟨Z346,Z4112,Z346,Z346⟩,(R u82 Z1120 82),(R u34 Z2126 34),Z3543⟩,⟨Z554,(R u18 Z1290 18),Z2329,Z3794⟩,⟨(R (R Z749 u31 31) u47 47),Z1512,Z2692,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4052 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,(R u109 Z1893 109),(R u126 Z3221 126)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2174,Z3615⟩,⟨Z615,(R u82 Z1331 82),(R u126 Z2374 126),Z3863⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),(R u126 Z2787 126),Z3966⟩⟩,⟨⟨⟨Z288,Z4071,Z288,Z288⟩,(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3337⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1212,Z2235,Z3680⟩,⟨(R u109 Z659 109),Z1400,Z2538,Z3905⟩,⟨Z804,(R u98 (R u65 Z1692 65) 98),(R u61 Z2918 61),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3995,(R u65 Z24 65),(R u65 Z24 65)⟩,Z809,(R u98 Z1731 98),(R u123 Z2941 123)⟩,⟨⟨Z303,Z4076,Z303,Z303⟩,(R u82 Z1009 82),(R u40 Z2013 40),Z3422⟩,⟨Z497,Z1217,Z2252,Z3697⟩,⟨Z694,Z1413,(R u98 (R u82 Z2583 82) 98),Z3912⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4019,(R u1 Z101 1),(R u1 Z101 1)⟩,Z826,Z1789,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z332,Z4098,Z332,Z332⟩,(R u18 Z1081 18),(R Z2089 u45 45),Z3495⟩,⟨Z534,Z1236,Z2273,Z3763⟩,⟨Z721,(R u61 Z1454 61),(R Z2643 u119 119),Z3931⟩⟩,⟨⟨⟨Z175,Z4038,Z175,Z175⟩,(R u82 Z907 82),(R u98 Z1840 98),(R u123 Z3100 123)⟩,⟨⟨Z382,Z4119,Z382,Z382⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3572⟩,⟨Z563,(R u18 Z1303 18),(R u109 Z2357 109),Z3828⟩,⟨(R Z771 u95 95),Z1540,Z2700,Z3952⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4058 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,Z961,(R u40 (R u34 Z1916 34) 40),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1188,Z2198,Z3620⟩,⟨Z620,Z1343,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3875⟩,⟨Z787,(R Z1653 u95 95),Z2802,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4005,(R u65 Z28 65),(R u65 Z28 65)⟩,Z813,(R u98 Z1740 98),(R u123 Z2952 123)⟩,⟨⟨Z310,Z4081,Z310,Z310⟩,Z1037,(R u40 Z2017 40),Z3439⟩,⟨Z512,Z1224,Z2256,Z3706⟩,⟨Z702,Z1428,Z2604,Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),Z1799,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z336,Z4105,Z336,Z336⟩,(R u82 Z1103 82),(R u109 Z2102 109),Z3505⟩,⟨Z543,Z1260,(R u109 Z2311 109),Z3773⟩,⟨Z725,(R u61 Z1466 61),Z2665,Z3936⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,(R u82 Z914 82),Z1856,Z3113⟩,⟨⟨(R Z401 u104 104),Z4133,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1158,(R u98 Z2152 98),Z3578⟩,⟨Z590,(R u82 Z1316 82),(R u109 Z2362 109),Z3847⟩,⟨(R (R Z775 u95 95) u111 111),(R u126 Z1546 126),(R (R Z2747 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4062 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z971 18),(R u98 Z1937 98),Z3321⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1192,(R Z2218 u111 111),Z3637⟩,⟨(R Z643 u45 45),(R (R Z1364 u31 31) u59 59),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3897⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),Z2898,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,Z817,Z1763,Z2968⟩,⟨⟨Z317,Z4090,Z317,Z317⟩,Z1053,(R u40 Z2021 40),Z3462⟩,⟨Z522,Z1228,Z2262,Z3722⟩,⟨Z706,Z1437,(R (R Z2620 u55 55) u59 59),Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1810 34) 40),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z343,Z4109,Z343,Z343⟩,(R u82 Z1114 82),(R u34 Z2119 34),Z3539⟩,⟨Z547,(R Z1286 u93 93),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3789⟩,⟨(R Z746 u47 47),Z1501,Z2680,Z3942⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,Z926,(R u109 Z1886 109),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3602⟩,⟨Z612,(R u82 Z1325 82),(R u126 Z2369 126),Z3858⟩,⟨Z779,(R Z1627 u31 31),Z2753,Z3963⟩⟩,⟨⟨⟨Z261,Z4067,Z261,Z261⟩,(R u18 Z983 18),(R Z1955 u104 104),Z3328⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,Z2230,Z3649⟩,⟨(R u109 Z651 109),Z1394,Z2513,(R Z3902 u93 93)⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,Z821,Z1777,(R u126 Z2998 126)⟩,⟨⟨Z328,Z4094,Z328,Z328⟩,(R Z1071 u93 93),(R u40 Z2029 40),Z3467⟩,⟨Z529,Z1232,Z2268,Z3756⟩,⟨Z716,Z1442,Z2630,Z3926⟩⟩,⟨⟨⟨Z139,(R Z4034 u93 93),Z139,Z139⟩,(R u82 Z901 82),(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z347,Z4115,Z347,Z347⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3553⟩,⟨Z555,(R u18 Z1293 18),Z2342,Z3799⟩,⟨(R (R Z750 u31 31) u47 47),Z1514,Z2693,Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4053 u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,Z948,Z1894,(R u126 Z3223 126)⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1184,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z616,(R u82 Z1332 82),(R u126 Z2375 126),Z3864⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R u126 Z2788 126),Z3967⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4072,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z999 82),(R (R Z2006 u104 104) u111 111),Z3339⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1213,Z2240,Z3683⟩,⟨(R Z665 u93 93),Z1401,(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z805,(R u98 (R u65 Z1694 65) 98),(R u61 Z2919 61),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
