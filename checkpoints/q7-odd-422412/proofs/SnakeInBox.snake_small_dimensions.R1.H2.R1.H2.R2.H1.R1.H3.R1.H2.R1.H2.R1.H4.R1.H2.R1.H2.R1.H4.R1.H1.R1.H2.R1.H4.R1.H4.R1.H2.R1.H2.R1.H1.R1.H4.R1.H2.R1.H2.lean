import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849681) (lf 127008761233574) (lf 10603487262)) (node (lf 12013707411) (lf 66524816023593) (lf 2007157) (lf 136351656640566)) (node (lf 33537051025429) (lf 680003) (lf 3309867) (lf 136355683172466)) (node (lf 7046897705) (lf 63227757748243) (lf 3441009) (lf 7046897705))) (node (node (lf 11208417415) (lf 63225878470707) (lf 1925227) (lf 11677319203)) (node (lf 30238650327059) (lf 9150449853405433594024) (lf 136905574121688) (lf 12885729344)) (node (lf 35736342732825) (lf 15503777927) (lf 3277117) (lf 35736342732825)) (node (lf 90068884478223274941366282) (lf 118211661586583) (lf 3416479) (lf 90068884478223274941366282))) (node (node (lf 614411) (lf 4094107701) (lf 13429720636300764741676) (lf 15704342563)) (node (lf 118209782145171) (lf 35738222026781) (lf 3195139) (lf 13825253454)) (node (lf 811043) (lf 1044953874766020744) (lf 3440975) (lf 811043)) (node (lf 4094042157) (lf 14564384921) (lf 133050571571216) (lf 4094042157))) (node (node (lf 5301854215) (lf 1396146674501730326) (lf 132506990543024) (lf 126455514972206)) (node (lf 7969822186296669536392) (lf 1532063) (lf 3391773) (lf 16107044960)) (node (lf 88858040197222780681601030) (lf 13960339658) (lf 3514795) (lf 88858040197222780681601030)) (node (lf 11879702699) (lf 133056612294818) (lf 136349643374616) (lf 11879702699)))) (node (node (node (lf 1204363) (lf 106114751733905) (lf 13282160193960349040680) (lf 102265185058846)) (node (lf 14161207443) (lf 136901614297269) (lf 16712114419) (lf 117660227125306)) (node (lf 2080595991) (lf 1630279) (lf 3506479) (lf 2080595991)) (node (lf 15637749927) (lf 133605092909203) (lf 3539313) (lf 15637749927))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 7181459499) (lf 12482723875)) (node (lf 47832447049751) (lf 4094124059) (lf 1121530463204868280) (lf 133053792796736)) (node (lf 53330676293661) (lf 127008023044231) (lf 3440961) (lf 53330676293661)) (node (lf 129205167038635) (lf 118761685827734) (lf 86871082516496) (lf 129205167038635))) (node (node (lf 13624369291) (lf 12416622771) (lf 16175177901) (lf 16241279011)) (node (lf 7895918115861830975622) (lf 12953559227) (lf 3293443) (lf 133054732320846)) (node (lf 1859747) (lf 13893197963) (lf 3277139) (lf 1859747)) (node (lf 12684992683) (lf 1728667) (lf 10939990040) (lf 12684992683))) (node (node (lf 936836693155217544) (lf 12416639143) (lf 7852679267) (lf 136351119769646)) (node (lf 17044376608787) (lf 864793395251757214) (lf 3490079) (lf 16107044965)) (node (lf 127005875314855) (lf 53331750412365) (lf 3342691) (lf 127005875314855)) (node (lf 1450033) (lf 958565) (lf 12214255644) (lf 1450033)))) (node (node (node (lf 1105927) (lf 7084346957107568115856) (lf 132506789404841) (lf 117658348077086)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 136355885498548) (lf 128655343566906)) (node (lf 18144022470681) (lf 56630687883271) (lf 3326259) (lf 18144022470681)) (node (lf 12416524425) (lf 5973385237) (lf 3375481) (lf 12416524425))) (node (node (lf 92919001391241) (lf 133602945163411) (lf 129207851638955) (lf 1335363)) (node (lf 100615582834835) (lf 12685107379) (lf 207815348928570) (lf 786499)) (node (lf 53330676293649) (lf 1908935) (lf 3547567) (lf 53330676293649)) (node (lf 129205167022219) (lf 66526426882133) (lf 105562780467216) (lf 129205167022219))) (node (node (lf 11543879818) (lf 12685090997) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 1253401) (lf 12953559213) (lf 3482023) (lf 126458199326806)) (node (lf 1417379) (lf 7315497035) (lf 3473751) (lf 1417379)) (node (lf 11879686285) (lf 193520556769312) (lf 105563317338136) (lf 11879686285))) (node (node (lf 7674638256168252833928) (lf 35737953558581) (lf 7718330419) (lf 113261912113206)) (node (lf 32437673615371) (lf 1441187618913452064) (lf 3227941) (lf 131956831289446)) (node (lf 127005875298439) (lf 62127843434513) (lf 3506535) (lf 127005875298439)) (node (lf 62125695688745) (lf 1612345848116297766) (lf 13825064988) (lf 62125695688745)))) (node (node (node (lf 581639) (lf 1466419) (lf 136905372803241) (lf 128653464518686)) (node (lf 47830433718291) (lf 136902151184553) (lf 1693419988130267192) (lf 12885450816)) (node (lf 35736342749209) (lf 15503843527) (lf 3506487) (lf 35736342749209)) (node (lf 1400875) (lf 1540279456911474758) (lf 3539321) (lf 1400875))) (node (node (lf 106507) (lf 1482805) (lf 1062978719843958954) (lf 14362632278)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1941693) (lf 16241279043)) (node (lf 105563922088080) (lf 1712265) (lf 3342663) (lf 105563922088080)) (node (lf 1417261) (lf 53332287332377) (lf 9664462864) (lf 1417261))) (node (node (lf 3154370571) (lf 1499191) (lf 132507057856721) (lf 113261375242286)) (node (lf 119307817394325) (lf 1581231) (lf 3424537) (lf 136353804124246)) (node (lf 1482925) (lf 5436465223) (lf 3375457) (lf 1482925)) (node (lf 8707709976289488486540) (lf 106994141370980030466244642) (lf 126454038577176) (lf 8707709976289488486540))) (node (node (lf 5570224147) (lf 66524816023607) (lf 134156727894226) (lf 126456051843126)) (node (lf 12550660251) (lf 12953526449) (lf 3162407) (lf 133056611369066)) (node (lf 3288670247) (lf 132505178595473) (lf 3244397) (lf 3288670247)) (node (lf 62126769446957) (lf 127558852821190) (lf 15704342556) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 1908841) (lf 10940039198)) (node (lf 14161191059) (lf 66524816023577) (lf 66528306159701) (lf 105565599039546)) (node (lf 10478020867438799962132) (lf 811075) (lf 3359023) (lf 10478020867438799962132)) (node (lf 11879653543) (lf 12470512450370236071954) (lf 3457393) (lf 11879653543))) (node (node (lf 13355901063) (lf 63225610002451) (lf 7315742819) (lf 11678277678)) (node (lf 47830836371475) (lf 1531963) (lf 136905574121656) (lf 126456722931776)) (node (lf 53328528777241) (lf 127008023109831) (lf 3350935) (lf 53328528777241)) (node (lf 90068884532266470469812234) (lf 118761685926086) (lf 3383707) (lf 90068884532266470469812234))) (node (node (lf 11476770955) (lf 7852204085) (lf 16175177963) (lf 15704809578)) (node (lf 118208171532423) (lf 35738221977629) (lf 3227907) (lf 126457662455886)) (node (lf 1368227) (lf 1663051) (lf 3457359) (lf 1368227)) (node (lf 7315267629) (lf 136903762043033) (lf 136349106503696) (lf 7315267629))) (node (node (lf 5301985287) (lf 1396146124410372118) (lf 132506722107568) (lf 128654538260526)) (node (lf 7969822190145161576584) (lf 1499311) (lf 3359007) (lf 16241279072)) (node (lf 88859811084653856798556166) (lf 13960339654) (lf 3539297) (lf 88859811084653856798556166)) (node (lf 11879702695) (lf 827491) (lf 10603446300) (lf 11879702695)))) (node (node (node (lf 1335435) (lf 132504104607913) (lf 13282196222757368004648) (lf 105563719991326)) (node (lf 12013756563) (lf 101717107875993) (lf 136905641320629) (lf 12483035194)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 3522863) (lf 1288047087694594070)) (node (lf 12416589993) (lf 16309182611) (lf 3309941) (lf 12416589993))) (node (node (lf 9731907719) (lf 133603213615283) (lf 130307900334283) (lf 12483584058)) (node (lf 47832446984199) (lf 3959840811) (lf 942187) (lf 136352327729216)) (node (lf 35736342700049) (lf 1035945575865442438) (lf 3473729) (lf 35736342700049)) (node (lf 129204227498123) (lf 118211594469526) (lf 95667175669776) (lf 129204227498123))) (node (node (lf 13624500363) (lf 12685058227) (lf 131957302050988) (lf 16241680498)) (node (lf 7896026205551489900690) (lf 12685107381) (lf 3326211) (lf 136353267253326)) (node (lf 434221) (lf 129206509461643) (lf 3342675) (lf 434221)) (node (lf 11611234445) (lf 1663131) (lf 95667712540696) (lf 11611234445))) (node (node (lf 936845489248239752) (lf 12282290327) (lf 7852679251) (lf 102266795671606)) (node (lf 17044376608779) (lf 1581121) (lf 3522847) (lf 16241279077)) (node (lf 127004935774343) (lf 62127843434573) (lf 3359079) (lf 127004935774343)) (node (lf 35737416622125) (lf 1892455) (lf 12482723868) (lf 35737416622125)))) (node (node (node (lf 73735) (lf 8855301943827497320616) (lf 16712016103) (lf 10603986974)) (node (lf 12080816274) (lf 136902151184565) (lf 2039929) (lf 131953878499386)) (node (lf 18144022470673) (lf 12027664488512300269574) (lf 3359031) (lf 18144022470673)) (node (lf 15637881001) (lf 7852433429) (lf 3424633) (lf 15637881001))) (node (node (lf 10268844169) (lf 133603213598867) (lf 129758144512202) (lf 13825064995)) (node (lf 118207768879251) (lf 12685107371) (lf 2007277) (lf 15435874371)) (node (lf 88521357598865) (lf 1630345) (lf 3178821) (lf 88521357598865)) (node (lf 6862972516324592599178) (lf 66526963769431) (lf 9664225296) (lf 6862972516324592599178))) (node (node (lf 3154370577) (lf 12416622741) (lf 1657386792527921200) (lf 102266258800686)) (node (lf 84628054252200188107210772) (lf 864795044787683500) (lf 3514795) (lf 128657222615126)) (node (lf 1482915) (lf 7315529805) (lf 3490135) (lf 1482915)) (node (lf 15906250925) (lf 193520556703776) (lf 113259898847256) (lf 15906250925))) (node (node (lf 1204243) (lf 66524279136309) (lf 7718199347) (lf 117659958689846)) (node (lf 10404224881745549475850) (lf 1441187618913386528) (lf 3260709) (lf 133056342933606)) (node (lf 6715398561535624495238) (lf 62128917192721) (lf 3539303) (lf 6715398561535624495238)) (node (lf 35737416622097) (lf 1612345848116068390) (lf 14362001436) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 16175145129) (lf 131951999451166)) (node (lf 30238650343447) (lf 136902151184537) (lf 1693419988130136120) (lf 113262583201856)) (node (lf 53328528793625) (lf 13893165191) (lf 3522871) (lf 53328528793625)) (node (lf 32438747504683) (lf 1540279456911474710) (lf 3187075) (lf 32438747504683))) (node (node (lf 2885787659) (lf 3825639475) (lf 129207784521898) (lf 786467)) (node (lf 118207768879239) (lf 1548349) (lf 16376496316) (lf 16643981379)) (node (lf 319523) (lf 1908953) (lf 3244363) (lf 319523)) (node (lf 4094009387) (lf 66526426865689) (lf 126453501706256) (lf 4094009387))) (node (node (lf 5301854219) (lf 31339772698647) (lf 132507057856689) (lf 117659421818926)) (node (lf 6789122479188201341064) (lf 1581215) (lf 3490073) (lf 827488)) (node (lf 98967590600866) (lf 1504246261309063238) (lf 3440993) (lf 98967590600866)) (node (lf 1433647) (lf 133606435250403) (lf 128653061865496) (lf 1433647))) (node (node (lf 3422773267) (lf 66524279136297) (lf 134156727894194) (lf 128655075131446)) (node (lf 12550627475) (lf 869298094524989600) (lf 3211559) (lf 136355146301546)) (node (lf 3825606697) (lf 16174948497) (lf 3342701) (lf 3825606697)) (node (lf 62126769446953) (lf 127558852821158) (lf 16107044892) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 66528037642343) (lf 95668115193886)) (node (lf 10403111059) (lf 94298575369917379513745432) (lf 66528306159669) (lf 12482797626)) (node (lf 10478020867438799962124) (lf 696397) (lf 3440943) (lf 10478020867438799962124)) (node (lf 12416524455) (lf 16309215443) (lf 3482023) (lf 12416524455))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 7315742795) (lf 12214255651)) (node (lf 47832446984211) (lf 4094124083) (lf 136905573990584) (lf 128655746220096)) (node (lf 35736342732817) (lf 118211393151111) (lf 3375425) (lf 35736342732817)) (node (lf 129204361732267) (lf 972895731106496662) (lf 83572547584016) (lf 129204361732267))) (node (node (lf 13624254603) (lf 4094074901) (lf 132507057873069) (lf 16107044899)) (node (lf 118209782145159) (lf 35738221912093) (lf 3260675) (lf 128656685744206)) (node (lf 1400995) (lf 12175328511995280900106) (lf 3490127) (lf 1400995)) (node (lf 7315365933) (lf 16711884953) (lf 10200776728) (lf 7315365933))) (node (node (lf 5301985311) (lf 12416639155) (lf 1085497268139327664) (lf 131953073193006)) (node (lf 7969822190145161560200) (lf 1499295) (lf 3440927) (lf 16643981408)) (node (lf 127005338443943) (lf 13893189830) (lf 3228003) (lf 127005338443943)) (node (lf 11745452199) (lf 860261) (lf 1335324) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 136905372803303) (lf 10603749406)) (node (lf 14161240211) (lf 136901614297257) (lf 16443662517) (lf 12483076154)) (node (lf 87971601793174) (lf 47834057990151) (lf 3277107) (lf 87971601793174)) (node (lf 11879653513) (lf 133055269986450) (lf 3342709) (lf 11879653513))) (node (node (lf 92919001325703) (lf 133602810945683) (lf 130307900334251) (lf 12885426211)) (node (lf 84023517438318590189256710) (lf 3959840795) (lf 942139) (lf 13825065027)) (node (lf 53328528744465) (lf 1712327) (lf 3506497) (lf 53328528744465)) (node (lf 129205167055019) (lf 1777753) (lf 100065222246416) (lf 129205167055019))) (node (node (lf 95117487743115) (lf 12148170901) (lf 1974385) (lf 16643981347)) (node (lf 7896026205551489900678) (lf 12685107373) (lf 3350935) (lf 14362083414)) (node (lf 10773348927599370633250) (lf 15772246155) (lf 3359063) (lf 10773348927599370633250)) (node (lf 15906218155) (lf 14094516378) (lf 100065759117336) (lf 15906218155))) (node (node (lf 936845490254913676) (lf 828762948696850582) (lf 7852679219) (lf 105565330604086)) (node (lf 32437673631771) (lf 35738222010417) (lf 3178789) (lf 16643981413)) (node (lf 127005875364007) (lf 62128917192783) (lf 3424615) (lf 127005875364007)) (node (lf 62125695688749) (lf 57731273252903) (lf 12885426204) (lf 62125695688749)))) (node (node (node (lf 188423) (lf 8855301943827497320592) (lf 136904835915945) (lf 10604027934)) (node (lf 1237015) (lf 136901614280857) (lf 66527500640313) (lf 133053390143546)) (node (lf 35736342749213) (lf 12027736546106338197510) (lf 3424567) (lf 35736342749213)) (node (lf 15637749897) (lf 1761367) (lf 3449251) (lf 15637749897))) (node (node (lf 11342651529) (lf 6863008549520194945170) (lf 129758144512170) (lf 13825761358)) (node (lf 87421443301511) (lf 12550824107) (lf 16443613373) (lf 15704342595)) (node (lf 106113677861009) (lf 1777873) (lf 3342661) (lf 106113677861009)) (node (lf 8633859947400709554314) (lf 53332287348761) (lf 113259361976336) (lf 8633859947400709554314))) (node (node (lf 5301854225) (lf 16443187381) (lf 1657386792527724592) (lf 105564793733166)) (node (lf 84628054252200188107210760) (lf 1581243) (lf 3547567) (lf 131955757547606)) (node (lf 1417385) (lf 5436448781) (lf 3539287) (lf 1417385)) (node (lf 12684992653) (lf 1585320401054597152) (lf 117657945423896) (lf 12684992653))) (node (node (lf 1812111379) (lf 35737953558569) (lf 134706483716307) (lf 12214599734)) (node (lf 10671579283) (lf 1441187618644951072) (lf 3309861) (lf 136354877866086)) (node (lf 8486322024707362447522) (lf 16174948559) (lf 3211625) (lf 8486322024707362447522)) (node (lf 62126769446959) (lf 1612345298024710182) (lf 786460) (lf 62126769446959)))) (node (node (node (lf 10134560903) (lf 63225610018867) (lf 16712016041) (lf 133051511095326)) (node (lf 47830836387863) (lf 136901614182553) (lf 1693419987324829752) (lf 117660629778496)) (node (lf 53328528793617) (lf 15503909063) (lf 3211577) (lf 53328528793617)) (node (lf 58827026571307) (lf 1540279456911376406) (lf 3219847) (lf 58827026571307))) (node (node (lf 221195) (lf 4094074931) (lf 1941613) (lf 1335392)) (node (lf 118209782161559) (lf 35738222026805) (lf 3162371) (lf 117661569302606)) (node (lf 352291) (lf 1777801) (lf 3342667) (lf 352291)) (node (lf 3020251149) (lf 66526963769369) (lf 128652524994576) (lf 3020251149))) (node (node (lf 5301985291) (lf 1396146674501828646) (lf 132506990739664) (lf 11677728814)) (node (lf 7969714099905612644488) (lf 1532087) (lf 3522841) (lf 15435874400)) (node (lf 1368103) (lf 114363102478534) (lf 3473761) (lf 1368103)) (node (lf 3154468903) (lf 128658297348258) (lf 131951596797976) (lf 3154468903))) (node (node (lf 5570256915) (lf 66524279136281) (lf 134156727763122) (lf 131953610063926)) (node (lf 12550627467) (lf 581699) (lf 3309863) (lf 133057014022256)) (node (lf 3288670217) (lf 1728595) (lf 3285391) (lf 3288670217)) (node (lf 62126769446929) (lf 1044962122311188646) (lf 16241279004) (lf 62126769446929))))) (node (node (node (node (lf 1335431) (lf 132503030833297) (lf 66528037642281) (lf 100066161770526)) (node (lf 12013723795) (lf 101717107974297) (lf 13724904574675183108148) (lf 113262180548666)) (node (lf 1302559) (lf 1459221260487196738) (lf 3457327) (lf 1302559)) (node (lf 11342766217) (lf 14430134419) (lf 3506545) (lf 11342766217))) (node (node (lf 891803995751907463) (lf 92487031319405306755432466) (lf 7315742763) (lf 12215148598)) (node (lf 30238650327047) (lf 4094124075) (lf 136904768684216) (lf 131954281152576)) (node (lf 53328528777233) (lf 127007486173319) (lf 3408193) (lf 53328528777233)) (node (lf 102815948431499) (lf 118761685926038) (lf 9663905808) (lf 102815948431499))) (node (node (lf 11476885643) (lf 7852236853) (lf 15906726061) (lf 16107462768)) (node (lf 6715326495144419672198) (lf 11658617006051033448476) (lf 3285391) (lf 131955220676686)) (node (lf 1466531) (lf 15772278987) (lf 3539279) (lf 1466531)) (node (lf 11879686315) (lf 1728715) (lf 86871619387416) (lf 11879686315))) (node (node (lf 792721505079361672) (lf 101717107957911) (lf 1990771) (lf 133052584837166)) (node (lf 1269787) (lf 1433759) (lf 3473695) (lf 15704342629)) (node (lf 100616656707719) (lf 1712209) (lf 3309923) (lf 100616656707719)) (node (lf 96768768688294) (lf 893029) (lf 11677319196) (lf 96768768688294)))) (node (node (node (lf 89070240874630) (lf 132504104607889) (lf 16175145191) (lf 113260301500446)) (node (lf 14161436819) (lf 136901614297241) (lf 16712114357) (lf 126456320278586)) (node (lf 1318945) (lf 56630151012359) (lf 3309875) (lf 1318945)) (node (lf 15637815465) (lf 7852433491) (lf 3252619) (lf 15637815465))) (node (node (lf 10268778631) (lf 133603213631667) (lf 130307900137643) (lf 12886237248)) (node (lf 87421443301523) (lf 11584825526706189451290) (lf 876603) (lf 14362001475)) (node (lf 53330676293657) (lf 1777863) (lf 3522881) (lf 53330676293657)) (node (lf 129204361715851) (lf 53332287348821) (lf 102264245534736) (lf 129204361715851))) (node (node (lf 9664831626) (lf 16443154611) (lf 62129454063665) (lf 16644333688)) (node (lf 7896026205551422750854) (lf 12953559221) (lf 3449251) (lf 14362124374)) (node (lf 1384611) (lf 128656686538890) (lf 3424599) (lf 1384611)) (node (lf 12685025453) (lf 193520556769360) (lf 102264782405656) (lf 12685025453))) (node (node (lf 936845490254913672) (lf 1515577) (lf 64329148424243) (lf 12214362166)) (node (lf 32437673615379) (lf 1441187618913452080) (lf 3195173) (lf 128658296356966)) (node (lf 127005338427527) (lf 53331750412305) (lf 3457383) (lf 127005338427527)) (node (lf 35737416622121) (lf 1612345848116297798) (lf 548892) (lf 35737416622121)))) (node (node (node (lf 319495) (lf 8855301943827497287824) (lf 16712081641) (lf 126454441230366)) (node (lf 17044108140563) (lf 106115288604825) (lf 1693419988130267224) (lf 136351925076026)) (node (lf 53328528793629) (lf 14430101703) (lf 3473719) (lf 53328528793629)) (node (lf 8560118009301034123400) (lf 48934106488855) (lf 3506553) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 8929043885775664726162) (lf 129758144315562) (lf 14362001443)) (node (lf 118208171548823) (lf 12550824091) (lf 2007229) (lf 16107044931)) (node (lf 105563922088088) (lf 1908945) (lf 3211591) (lf 105563922088088)) (node (lf 8633913991695749628042) (lf 66526426882073) (lf 117657408552976) (lf 8633913991695749628042))) (node (node (lf 5301985297) (lf 12685058197) (lf 1657386792259289136) (lf 11677491246)) (node (lf 101715094462601) (lf 1581239) (lf 3162391) (lf 133055269191766)) (node (lf 1482921) (lf 1695823) (lf 3318163) (lf 1482921)) (node (lf 15906349229) (lf 1859683) (lf 10201333784) (lf 15906349229))) (node (node (lf 3422724115) (lf 35737953558553) (lf 133605898215603) (lf 12214640694)) (node (lf 10671579275) (lf 12953559225) (lf 3326245) (lf 131957099724906)) (node (lf 8486285992611741450374) (lf 14027448465) (lf 3342697) (lf 8486285992611741450374)) (node (lf 62125695688721) (lf 128108608643239) (lf 15435874332) (lf 62125695688721)))) (node (node (node (lf 11208302727) (lf 32439284424723) (lf 1117024664621465768) (lf 136350046027806)) (node (lf 47832447000599) (lf 7084382990303170461848) (lf 136905641238713) (lf 12885688384)) (node (lf 53330676293663) (lf 14430036103) (lf 3359035) (lf 53330676293663)) (node (lf 58827026554891) (lf 1540278906820018198) (lf 3244411) (lf 58827026554891))) (node (node (lf 352267) (lf 7852171315) (lf 62129722712109) (lf 15436374118)) (node (lf 118208171532435) (lf 35738222026797) (lf 3187075) (lf 13825212494)) (node (lf 417827) (lf 1908873) (lf 3359055) (lf 417827)) (node (lf 7315234859) (lf 16711885015) (lf 131951059927056) (lf 7315234859))) (node (node (lf 3154370567) (lf 1396146674501828630) (lf 132506990739632) (lf 11677769774)) (node (lf 7969822190145161576596) (lf 1532079) (lf 3244315) (lf 15704342624)) (node (lf 56628540203047) (lf 114363102478534) (lf 3490145) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 133056343859362) (lf 133051108442136) (lf 1360113478899417126))) (node (node (lf 10134659219) (lf 66524816023605) (lf 133605831098546) (lf 133053121708086)) (node (lf 837756402512576650) (lf 614467) (lf 3162411) (lf 136355548954736)) (node (lf 7046832169) (lf 47834460741651) (lf 3375473) (lf 7046832169)) (node (lf 132503030849709) (lf 127558852591782) (lf 16643981340) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1102381c3850745 0x7f432a43e787ce 0x7d42d8470583ee 0xd6a382c7050b56) (w 0xd9c1b0470786da 0xd9419683608e13 0x16ee02985ba8e17 0x138a386c5a30ad5)) (q (w 0x1c3e29284e38b46 0x101437247118216 0x168c29247138dba 0x1b841de85dc8e2b) (w 0x135429747178dfe 0x164a38cc2f50a5f 0x1c76294871b8b2a 0xfe238fc2f50932))) (q (q (w 0xcdc1b1472187b6 0x1c962d185028e47 0x164e2c985950ab5 0x1ca624d872787aa) (w 0x125a395c11f07a9 0x138c2ac472d880a 0x1cc62d185908e5f 0x1642399c5a30ab1)) (q (w 0x1cb41f787358e1a 0x168c28f4737880a 0x1ce6268856e8a3f 0x140a2ddc5bb0c2d) (w 0x1cc428945038e2a 0x1cc619283648e2b 0x15fa39dc33506c5 0x1354275473d8b46)))) (q (q (q (w 0x13c42c7857889d7 0x77a220c14d0882 0xd9c1b144f182be 0x1d06392857e8e7f) (w 0x17ea3a1c1f505e9 0xc241b147458582 0x1d261bb835c8e8f 0x115a3a5c0bb0751)) (q (w 0x15fc17a83d5092a 0x3a24ac5250ab2 0x9723a6c1470466 0x101c229474f84f2) (w 0xcd41d4475183e2 0x92411a4753865a 0x7240e684ba8eab 0x1d6628f85248eaf))) (q (q (w 0x17e23adc44308b9 0xfea3aec5f1068e 0xf0c253416d82da 0x1d7e244847c8787) (w 0x12823b0c4430865 0xb643024763882e 0x18e4007476585b6 0x1da62b0855e8ecf)) (q (w 0x1db61e9876b8a5a 0x16142a1476f85e6 0x15162b085448a87 0xf4a28ac4cf0a29) (w 0x18bc00745858e5e 0x18f631e800e8c5f 0xd72315c62b001d 0x1dac17947718646))))) (q (q (q (q (w 0x141e26885068ee7 0x9823bac5a30a25 0x1c7424d47778e2a 0x1dee3ba85248ef3) (w 0x134c28c477d84c2 0x1e0627482610eff 0x13942a7c5950a9d 0x15323c2c39d0f07)) (q (w 0x145427247878b46 0x189e313800e8f13 0x1b6226ac4d50a15 0x142e34e867304f2) (w 0x19d433983b30d01 0x1e363c385588f17 0x1b92269c4d309d1 0x13a633a869f04f2))) (q (q (w 0x13cc11384c70a19 0x18e631c815a898f 0x13da3c7c533060d 0xe72266c14d099a) (w 0x122425244f78a9a 0x1e461c383a68a9b 0x10d23c9c48908f5 0x3d4007479587b6)) (q (w 0x1e662d1853e8f2f 0xc5c1b1479b8ab2 0x1e7e2b683f28f3b 0x1e7a3d0c4890941) (w 0x95c04944cf899e 0x1e8e2ca85408f3f 0x1e9634782c10bed 0x1e9e2fe82c10d29)))) (q (q (q (w 0x3a3d4c40507e5 0x18d400747ab8c46 0x1eb612680928c6b 0x5da3d7c32d08c5) (w 0x62423141778286 0xcdc22f47b18306 0x3b42fb47b388c2 0x118a3dac68f0c2e)) (q (w 0x160a3dbc3350676 0xecc33447b989a2 0x75c21b47bb8cb6 0xc9c1b141d78392) (w 0x1efe0f982f48f7b 0xa823e0c32506c5 0x5d23e1c15502b2 0xc9401347c5830a))) (q (q (w 0x30c05f800e8f8f 0x1f2e2cd84bc8f93 0x1f360a6800109da 0x12620cfc19d033e) (w 0x120c24d47cf8806 0x1f461de849a8907 0x12f625f84bd0001 0x12fe13087150939)) (q (w 0x1f4e13b82790bc1 0x19520bac14302e9 0x1f5e32887d584f2 0x1f423ecc27d0935) (w 0xef439387d184fa 0x1f760af83f48fb7 0x145a1efc14907bd 0xd1c1b247df89a2)))))) (q (q (q (q (q (w 0x1f8e13c82f48fc3 0x10d23f2c4050939 0x1cf429f47e78886 0x1346268852a8a7f) (w 0x1cf60c1818d0f8d 0xbd4268c4d10b05 0x1f1e13c860a8b07 0x1fa607d83870799)) (q (w 0xbc43f5c77b04bd 0xf0405983a48fdb 0x1fc602985b88fdf 0xd8a2b7c7df0add) (w 0x103c22e47df86ea 0x1fd61a383cc8fe7 0xd8a3fbc27d0d55 0xe141e647f98632))) (q (q (w 0x1ff62ca856c8ff7 0x12623ffc32306c9 0x941d547778eee 0x15c34d48018042) (w 0x201619283aa9007 0xb9433648078c5e 0x85c0aa82149013 0x85e1e3835e842b)) (q (w 0x202e1f9856f04c1 0xf32406c249053d 0xcbc1b1480f869a 0x17262e4800e9023) (w 0x14ca409c51504bd 0x14ce18380010f96 0x1f2e10d821f0f99 0x11ea0a7c14f001d)))) (q (q (q (w 0x100c251481587ae 0x1dce3b983d0902f 0x161a40cc37307a9 0xe141d345878ac2) (w 0x1d2e1e0874a9037 0x203e255880f0cc5 0xf4240ec34706b9 0x64c252481f876a)) (q (w 0xcbc1d348218942 0x1dec17a48238756 0x131e263814c904b 0x1bf2413c23f08da) (w 0xe6a414c4ad070a 0xf423c1c10b0f06 0xcb41ff482b8e5e 0xf6c23c482d866e))) (q (q (w 0x20c63bc82f0905f 0xf52419c40d08c5 0x20de1ce88358f1a 0x42a41cc72f07a9) (w 0x1c9c24e483b81da 0xeaa393c405077a 0x161c2af483d8646 0x161e3cd835a8abf)) (q (w 0x1dfc2a9483f87aa 0x21063c4825e8eff 0x114241cc8390215 0x1e14085484386da) (w 0x60c0bb47858152 0x211e08d85ca908b 0x16aa27bc5a309ed 0x157c22845a380d6))))) (q (q (q (q (w 0xc1e29a83069093 0x144a29ac0bd0b95 0x97c1e885138e66 0x21363b286549097) (w 0x19543eb811f1095 0x4bc41b484f8ca2 0x15842a94851813e 0x214e17086048aa7)) (q (w 0xe9a28dc5310a35 0xd7242ac3a30046 0xd8432c485786ce 0x11442af83ce90b3) (w 0x217614684a690b7 0x196242fc36d08a9 0x2a4085486186c6 0x219620283ee90c7))) (q (q (w 0x219e2ad854f0735 0x10541fd8185094d 0x21ae132847a90d3 0x1054436c16907f5) (w 0x21c6193840090df 0xd82439c40d0941 0x211c30248758696 0x3c3e480b3108f)) (q (w 0xb8432946238c46 0x21de3c683ce8f93 0x164c24b4879873a 0x12ec24083cf10f7) (w 0x46c097884c90fb 0xe9c05985ca90ff 0x1942440c3ad077a 0x3f41e6488385ba)))) (q (q (q (w 0x221e1688654910b 0x1992444c0a904bd 0x14d2445c66110ca 0x14d632a87d70506) (w 0x222c38387a30ad9 0x1ccc2b5456d8cca 0x1cce05486508ad7 0xe8a3d1c30b0e0d)) (q (w 0x103422e488d8646 0x224613b82f4911f 0xf72040c0810f59 0x50c0b943dd8292) (w 0xf860a483e082e7 0x6ca11bc147046d 0x5140da41b3828a 0x8d60a38234836b))) (q (q (w 0x1d520dbc145036d 0x50c3e24755828e 0x68609e81a08f5b 0x121a204c3e50811) (w 0xbfc1a2448787d2 0x68e09e81a2868b 0x89a205c3e50815 0x4fc1124227827e)) (q (w 0x58609d8160844b 0x58a1c1c3010705 0xbf418a41638276 0xc4e17e8312862b) (w 0x1e5a1ecc14107b1 0xfa441347978c9e 0x67e09e819e87d3 0x23e2c3b510a1))))))) (q (q (q (q (q (q (w 0x132c00044c98992 0x130626080008997 0x2261c4c30001 0x13b40a64001898a) (w 0x13b6277814c898b 0x532277c4f30299 0x167c258414d89ea 0x13862d084e08963)) (q (w 0x136a26cc59509b1 0x14c426e44db8ac2 0x135e2cd84d689bb 0x13fa279c59b09f1) (w 0x167426044f58b36 0x13b62ce84ec8983 0x130a27cc58f0ac9 0x15f400044c38b1e))) (q (q (w 0x13be2be84ee8003 0x1442264c5570991 0x148c26544ff8a46 0x50e0a1800e8997) (w 0x3a0a9c153001d 0x51400741498292 0x51e0a3800e828b 0x3a0a8c151001d)) (q (w 0x180c00745118c62 0x14c631f800e8a47 0x3a2abc64b001d 0x179400745618c8e) (w 0x15f6327800e8acb 0x56a007c643001d 0x2c0ad4007800e 0x36006815a8017)))) (q (q (q (w 0x56e1f1830307b1 0x1d521ecc13f07d1 0x1c0a3426784ce 0xb0417843e38016) (w 0x163e268845487d3 0x27c30282e50ca1 0x13242874595813a 0xbd438e849c8b37)) (q (w 0x11740f484030b3b 0x1c3d5459f88c2 0xffa2d0c00b001a 0x180e20185e582ba) (w 0x1cca318c2191029 0x194a31fc76505ae 0x2743c1464385ba 0x192e184835a8c8f))) (q (q (w 0x193e14982990b41 0xd6a387c70f05e1 0xe8a29fc4510a7e 0x2541d4464b8c96) (w 0x1cce04f839a8e3b 0x102240ac43d08a1 0xe722bac4ed0aea 0x12ac33147478e8e)) (q (w 0x97c237849a904f 0x1fbc05d87aa88df 0xbd426884568fdf 0x224e18583ee90a3) (w 0xe6244ac1290ee5 0x60420448978f1a 0x226643f83d08813 0x101c22b817b0931))))) (q (q (q (q (w 0x226e20783f8880f 0x2f40b9489d863a 0x22761ed889c913f 0x2286198832d08b9) (w 0xc3618680150739 0xeac32a853505e9 0x22961ed84329147 0x125c24e8243090d)) (q (w 0x8a4246847a914f 0x10400a84ca9153 0x1e41c148ab86b6 0x2132456c399073a) (w 0x152a426c1170252 0xe7403c83831156 0x103c39040798732 0x22c619087aa915f))) (q (q (w 0x102624b84090935 0x22ce1ad80410689 0x188c06180bb108d 0x211e42685e68c47) (w 0x16aa45ac4cd0aed 0xdbc087804300d2 0xc841e783d10f56 0x153c2ad8333065a)) (q (w 0xe2c1e383990876 0x22de18483db06fa 0x117245cc40f0eb5 0x1dac1e848bb8966) (w 0xffa45fc2f1117b 0xc74207882304d6 0xffc0c1889e84d7 0x103c3d9874b0752)))) (q (q (q (w 0xe9244fc443063a 0xf1c45087ef8fde 0x227c1ef8433069a 0xdc25e489f8886) (w 0x230e18e83a29183 0xe6a462c0bd1035 0x146c3c3825f08e6 0xd9c1ea85630ab2)) (q (w 0x1814054811f0b3e 0xb8432a87d70ca2 0x194c22182d505ba 0x231e2558663095a) (w 0x12b432980fd101d 0x23262568642901f 0x11b420185e50e9d 0x19443eb849b093a))) (q (q (w 0xb5432a88c90bcb 0x156c38d85630a36 0x12b432988c9879e 0x232e463866506da) (w 0xd0c1e680fb1161 0x203c46583090e0e 0x194c1e785590f32 0x231c332836d095a)) (q (w 0xb8439586049163 0x232e2cb872b8ed2 0x19a416e85e50ca9 0x199c256865305aa) (w 0xc2443b83988bcb 0x232c39585190bca 0x19941b688b106fa 0x19a432d87bb118e)))))) (q (q (q (q (q (w 0x12b432982d50caa 0x11ac39645e58cce 0x156c3c3871b0732 0x19941b683cf0ab2) (w 0x1794330830b118e 0x199c3dd865b0cd2 0x1cae455853c8bcb 0xd9c1b688b90cc9)) (q (w 0x5c4190840090ef 0x22c61ed82310f56 0x22e6200833107f5 0x6cc002815502e5) (w 0xd3445882b5046a 0x93c25988a50f2a 0xf6c45c847f08f2 0x19941b6885a9163))) (q (q (w 0x1c84457843d0806 0x22c41e388b7114a 0x22be2f287bb0cb6 0x218a45bc2dd0fad) (w 0x3e430281171056 0x89c13148cb81ce 0x126c203827302c6 0x13f41c1838f0812)) (q (w 0x13242a585770a1a 0x3a41ac84cb0002 0x42c1cd830d073a 0x146c3c387b90e36) (w 0x15642ae855b09d6 0x45c05483d10ac6 0xd3c01b82e10c0a 0xb7432888cb079a)))) (q (q (q (w 0x19a41ab86210cae 0xfac23387bb0cb6 0x179c25786530bca 0xf42186c8af0cc6) (w 0x4a4054835990ce 0xb5417086550c0a 0xc341be82dd0ca2 0x198c25786530bce)) (q (w 0xc363dd865b115e 0x195408b82c10ee5 0xb9416b81e90c0a 0x1cb2203c4430f66) (w 0x1c6c03c8399071e 0x15642ad87990f0e 0x1026185836d079e 0x190c25784070cc5))) (q (q (w 0xd9c41f44078bce 0x1f5c302811f0b3e 0x143616a82e10caa 0x15de0548219109d) (w 0x12ea41fc2c11129 0x82c2d0848d059e 0x7a441f8655040a 0x12bc33184430f66)) (q (w 0xc2c221850c909f 0x195c31084090cca 0x15dc302450d8ca6 0x194416a82e108fe) (w 0xf341a1850d07ba 0x179c42786531196 0x102433284070ca2 0x1794233830d0cc2))))) (q (q (q (q (w 0x1884334865b0f76 0x211c1e844078cae 0xdf41cc854f0ab6 0xc34330830b080e) (w 0xeaa186c7bb0cb6 0x582203c309012a 0xca41d4440989e6 0x15de45083a28a1b)) (q (w 0x198c4278443075a 0x17962568667095e 0x16341f38305114d 0x5ec12184cd0af6) (w 0x115c396849d0386 0x15742ad87b90e36 0x211e20283cf10b6 0x45c2c2c5850215))) (q (q (w 0x25405b860501da 0xeb41de83a70b96 0x1794332836d108e 0xe1445886610bce) (w 0x12b425786670cc6 0x167a2f2c6210cbe 0xe9432a8535109a 0x1d6c2d5833b041e)) (q (w 0x22843d9836706de 0xb5445143a58886 0xcd419d875a909f 0x14bc426884e90cf) (w 0x22841d283cf0ac6 0x198c22187b303d2 0x23221d2c6670956 0xf1c21983df10ee)))) (q (q (q (w 0x19a42f28653074a 0x198c22188a10bce 0xef418686670956 0x19a4433889f0b96) (w 0x199c2558663061a 0xb243ea8160874b 0xc3c262887d09e6 0xfc40e1843d02f6)) (q (w 0x115c228849d1116 0x1cb42028469090a 0x188432f88c90cc2 0x1cb20b0c66506da) (w 0xc74445866108d2 0x1ee438d81610612 0x15642ae855b0e1a 0x19941b68161879e))) (q (q (w 0xc7c44087aa861f 0xeb41de85cb0fde 0x199a187c80f061e 0x586332836d02c2) (w 0x146c242c21904bd 0x12e42b182b909e7 0x1944094843707a6 0x2f429a86550362)) (q (w 0xea416a87ab012a 0xb5432a45358e96 0x10e23f7c1290fab 0xf7c0d88405102a) (w 0xc7c18e87ab0cc2 0xf4c2ae87b90a6a 0xeb41de85cb0fde 0xe1c1e383c902c2)))))))) (q (q (q (q (q (q (q (w 0xe94332836d061e 0x199c25586630bce 0x19a418685e50ca6 0x110c433857682c3) (w 0x194413e825e861f 0x11f21d2c219045e 0x158c28d83a51176 0x2542e5887f07a2)) (q (w 0xeac1e083350676 0x12cc45045358746 0xc3c18e83dd08f2 0xeb429a4577870a) (w 0xe1433485770746 0x12043ed88828a6b 0x48c28d83a508fa 0x2541e785cb0ac6))) (q (q (w 0xe8c1d583ad0782 0x108c2b643a586da 0x197c423885b084a 0x1984202836d0c42) (w 0x108c33144258cca 0xd0c1a6856d0a7e 0x22043d580fd0ff6 0xc743308405084a)) (q (w 0x179c1d28309063e 0xe1429a866506da 0x1794329816108ce 0x11ea0b0c30d0cd2) (w 0x1eaa186c48d0456 0x24a1d2c0bb0166 0x1fe07180e500fe 0x16320b0c1610cb9)))) (q (q (q (w 0x105c3ad4425899a 0x14d61b3836d0cca 0x5ca29fc20f08c1 0x961fd83f9004a) (w 0x199c30284ad0f91 0x129c13480248adb 0xe7a134c3fb10d2 0xfe21c0c3810146)) (q (w 0xe1c1d145778826 0x17961a687ab063a 0x192a3e4c32f07f1 0xffa325c343078e) (w 0x143419484130042 0xa6c25345e58bca 0x168410286548fb7 0x1ecc0f4818b05ea))) (q (q (w 0x103413447ef84de 0x123c14484a2901f 0x18427d8162902b 0x7e4161826109da) (w 0xbd417880a903f6 0xb5416e86550ca2 0x9bc1f586210cbe 0x14bc3f786650a36)) (q (w 0x45c29a83d30ac6 0x31a27dc1610bce 0xb740d88021074a 0x10dc1d483ff070e) (w 0x196c2f2831d1186 0x128412a84b309f6 0x5840838413094e 0x172c3e28650874b))))) (q (q (q (q (w 0x193c14e828d0caa 0x15403385aa89f7 0x114433245e5826e 0x16823e2c403082e) (w 0x12cc21c81a909f6 0x1f1425084a7091e 0x132c29e88b306a2 0xe041a1805b00c2)) (q (w 0x188432b830b06b6 0x1e1c3cc83a50cc2 0xf4c2ae87b90ab2 0x198c29a85e7022e) (w 0x1442d1438182c2 0x7a40d481b100aa 0x199421e84570872 0x105c19f83370f8a))) (q (q (w 0x179227dc1610806 0x14414e818b0322 0x6a40d885a10c9e 0x129c24784b30872) (w 0x196c32584fb0942 0x15743cc87b90702 0x179c08b83d30ab2 0x19741d283df0a6a)) (q (w 0x12b4329856d020e 0x58433384ab0cc6 0x46c04e88368703 0x5741318882874b) (w 0xc2c239866107fe 0xe9428d87870736 0x196c2b18559013a 0xcec1df83cf0b96)))) (q (q (q (w 0xeb429a832f078a 0x12ac32986630702 0x58432e856d095a 0x100c1fc43818cce) (w 0x13ee20a885c874b 0x106422f818b094d 0xcbc390456d8886 0x179619883a28b47)) (q (w 0x1192325c38b08fd 0x157c1e9464f840e 0xb4409486548f8b 0x1fbe12885a10bce) (w 0x42a426c40d07b9 0xe142f2484f8136 0xf142ca85ca90ef 0x122c115847c8b2b))) (q (q (w 0x22061df816090fb 0x1e429e83051165 0x2643cc87871156 0xc2c1e788790ab2) (w 0x14d42e585a30cc2 0x220432d83c50676 0x119c31086570842 0xe040b083ad0cba)) (q (w 0x97c05488528133 0x9bc10c822f0ca2 0xdf42ca839a8a6b 0x146c3c3853508fa) (w 0x12241d685630ab2 0x16822cac3bf0cb6 0x172c224820d052a 0x16ac43f845d08c6)))))) (q (q (q (q (q (w 0xd9c1b6836f0cca 0x194c2ca83cf07a2 0x197419d84a3095e 0x5841c08489075a) (w 0x214a04cc0990cc6 0x9bc2534595823e 0xbc444385a08b47 0x12ec15d87ef04a2)) (q (w 0x216c2b1843d0a5e 0xbc22d0c26f079e 0x9bc15d87ef0eda 0x114409487c48b57) (w 0x16ac25d843d0bce 0xed42e5829b0caa 0xdb443b865b0b42 0x100c25288210cba))) (q (q (w 0xe0404c84890942 0x112425d45a182c2 0x179e24487628b57 0x12842d084170cc9) (w 0x5841c080990912 0x58600180c68133 0x21621c0c34706c1 0x26432c83470132)) (q (w 0x168619a8667104e 0x22623e2c1cd0365 0xc641b247ef876a 0x2643f0865890a7) (w 0x1cce1da873290b3 0x26432c834710a5 0x2206333882710ef 0x12cc441c3370941)))) (q (q (q (w 0x209c1a3843306c2 0xf7c33380990cb2 0xc522d0c5a11102 0x6e1cd83990036) (w 0x2162311c6230751 0x220604c86590646 0x26432c831710b1 0x10f4384885a90b3)) (q (w 0x19841ef84050866 0x199442c87bb10ee 0xd1c2d086690cba 0x1d82384c0990cb2) (w 0x19641a3888107be 0x231a42cc7090132 0x1c2442c865b0f76 0x199c2d086690cba))) (q (q (w 0x1c2604c88608b43 0x168633385a1104d 0x188a2c9c59307a1 0x172c1ae83490782) (w 0x16543ea462390fe 0x209e19883628fab 0x220a42cc3670701 0x12241a38361066a)) (q (w 0x223242dc0990cb2 0x21861c283230e76 0xf7443bc38508f1 0x122404c865910c2) (w 0x21862d0866910b6 0x11f429a873b0949 0xe6c1ce837d0612 0xb8432886050152))))) (q (q (q (q (w 0x1224257865305ba 0x158c28d885b0cc6 0x26432c85590f0e 0x12bc3ea86528a6b) (w 0x196c29a83d11103 0x19a442d866310c2 0xd7229ac5a10cba 0xd1c18c8721066e)) (q (w 0x1d3c301849c90b7 0x86411786510fae 0x22dc24d46038caa 0xbd2430c47d0902) (w 0xddc0b887050fae 0xd941a487ab105a 0x1c2430188610716 0x1c6c2b1851b0a5e))) (q (q (w 0xb5432a85950ab6 0x216c33184af0ca6 0x196418c80990cb2 0xd9c3fc45958132) (w 0x26432c8595079e 0x168429a86650cba 0xc2442b88468b2b 0xf744458421068e)) (q (w 0x1cb4240847907ae 0x15642ad870d0e36 0x199423386210cbe 0xc5c31146038cc2) (w 0x180c1e883cf06ce 0x188e04c8659070a 0xfc4262825b0811 0x115c211843f02f6)))) (q (q (q (w 0x188432f884708a2 0xc24188873f080a 0x12741cd83990486 0x1ee438d837d0e5a) (w 0x156c30187870e1a 0x26432c85590aba 0x1994330840508ce 0xd1c257866282f7)) (q (w 0xd9c3ea83610ca6 0x19640bd83d1079e 0x1654311865b0132 0x5ee2d0865d0a6a) (w 0x96e1c480c1074d 0x26432c83310e45 0xeb42d084890942 0x1282188c66902f6))) (q (q (w 0xc5c38144098826 0xc4424987bb0847 0x26432c817b075a 0x158a0bdc5a10cba) (w 0x1fbc32a83118e32 0x172c13782f910fe 0x1edc1e284a303d2 0x62c23142f9882e)) (q (w 0xefc17c865a887f 0x197433485e70912 0x1e7217cc17b0b42 0x92c11a453586ea) (w 0x157631f87468497 0x165604c85350cb1 0x168604c87df0cb1 0xbd43eb84af0c85))))))) (q (q (q (q (q (q (w 0x1d6c3d7866303d2 0x157432a85a10662 0x158c2ac852f0f0e 0x165432d87bb07a2) (w 0x26432c83750926 0x1d6c44086628abb 0xdd42ae87df0662 0x26432c817b05f2)) (q (w 0x157c1ea40998cba 0x1cfa17cc45102f7 0x15761ce83d50612 0xffa2cac17110e1) (w 0xfe20b8c171064e 0x21ec1ea45a18676 0x180e14e84a68b97 0xc642bb4621882a))) (q (q (w 0x188e18d83628aef 0x206431fc55f08ad 0x123c252464386e6 0x197619a84a08ca7) (w 0x50a32fc48d0975 0xea2330c0210112 0xe2c1e64663864a 0xa0c3404665868e)) (q (w 0x1c2639d83a88e0b 0x1943384325864a 0xef414188be8e33 0x1cfe03286508e47) (w 0x1e760f581ef0989 0x1eae0f581ef0299 0x10ea3d7c1e307fd 0xb6c30347bb87be)))) (q (q (q (w 0x109621284868fab 0x16760fa84050b39 0x1cd624e873507e5 0x1f223ebc71b0e59) (w 0x192a3e4c3db0676 0x11ea3f7c6270e9a 0x121a423c22b0916 0x11422c5c23f0b16)) (q (w 0x15141b5835b06a2 0xd46386857f0ae2 0x79a42bc1270bc5 0xd7242dc15d03d2) (w 0x93c11b435d86ea 0xe8c33083a890c3 0x100c0ae84be8cc3 0xbd243dc3f90802))) (q (q (w 0x21c0a3477d8efa 0x11e4127823490ff 0xe1423f488188fe 0x11e4127847e9107) (w 0x6ec3e6424f870a 0x93c11a847e910f 0x9dc3be488b870a 0x10040c481728efb)) (q (w 0x1f14219489987f2 0xcec1ff47c58876 0x228e1918400913f 0x1312453c3470875) (w 0x7d444844f589ea 0x1c2619187089123 0xffa281c50303bd 0xcc41d448af8646))))) (q (q (q (q (w 0x1dd412e48b18676 0x15c2dc48b78a4a 0x231e18e83aa9187 0x19d2464c38d1109) (w 0x57c36e48cb85ca 0x1f7e18d87de919b 0x117244fc319113d 0x111c1f148cf882e)) (q (w 0x1d5412482b5086a 0x10ea468c4a51042 0x11e423d82b5078e 0xcec25148d38912) (w 0x2344469875511ab 0x122423d8479011e 0x15c03285a891a3 0x183c02985b491a7))) (q (q (w 0xdb417c48d791a6 0x2366032861285f3 0xe6a466c8cd0ce9 0x3b42f848db8152) (w 0x10d246ec6870c1e 0x7d434d4445888a 0x1144229836d11bf 0x1e8c267854088a3)) (q (w 0x19430544cf8616 0x132428048e18d36 0x2c003855691c7 0x2c003862a91cb) (w 0x2c29148e7801a 0x12ea474c00d000e 0xdbc1e948eb8922 0x23be2c9849a91db)))) (q (q (q (w 0x1a72478c3db0801 0xfea479c6a30616 0x111c47548f587b6 0x1c341f848f7859a) (w 0x23ee223843491f3 0xdcc36348fd834a 0x110c22f48ff86de 0x240e1c488229203)) (q (w 0x1a1a7c34f0799 0x16f2482c2930532 0x122425d490780ae 0x242e18586709213) (w 0x36a486c05100cd 0x2d4016890f8126 0x21e61da88789223 0x31a489c44b0975))) (q (q (w 0xbba48ac3a710aa 0x235c3024917916e 0x246e0c5845e9233 0x114a48ec36d07a5) (w 0x24860fa891f880a 0xfec1fc832d0f61 0x83447443f98836 0x103422f4923840e)) (q (w 0xdd40ff8918924b 0x249e22487b306f6 0x12ea494c4ad0c39 0x118a495c48f0596) (w 0x116432e492d882e 0x4bc18883d088b3 0x9bc14985c70c16 0x128425183ad078a)))))) (q (q (q (q (q (w 0x116c3098311891e 0x24ac22c892d03d2 0x12cc48d4459891e 0x197620c8821094e) (w 0xcd421fc419087d 0x246c45d84a29237 0x197620c865d066a 0x23a245dc4ab0c39)) (q (w 0x116622c865d8cba 0x116430484891251 0x123c25044599042 0x24be22184ba9237) (w 0x116447484171235 0x118c0f4831088b3 0x116432e83350c26 0x21ac4684311882e))) (q (q (w 0x59445c445987b6 0x12c1ed88e90366 0x694198802482cb 0x8b4118816502aa) (w 0xc84291416587b6 0x59615a804b02ca 0x11fc190838b0a45 0x5961ed804b02ca)) (q (w 0x8b61c5834d0a45 0x11e215ac06b11a5 0xc84116865d8966 0x5961ed8165086a) (w 0x60c47488a90049 0x6bc0218605056a 0x10ec45281cd0c1e 0xccc198832d02ca)))) (q (q (q (w 0x10e1ed88b90632 0x10c291838b0cb9 0xf6c0b288a50642 0x111c3ab87948087) (w 0x11ec114886f11d2 0x5961ed848911a2 0x23a215ac34d0875 0x6bc0d588991152)) (q (w 0xf6c20081890006 0x6ca190c0430e42 0x23c115852302de 0x1976246847908f6) (w 0x10040c481cd11d2 0xc84021872107b6 0x10040ac865c90d7 0xc86190804307b6))) (q (q (w 0x184a32ec92708c1 0x1c942bf845706e6 0x1ac2d481f703be 0x197430d8337067e) (w 0x71c0e581a50c0a 0x664435832111d2 0x10040c4815d0806 0xc86021872107b6)) (q (w 0x13341dd858d090d 0x1d4424e849903da 0x1dd43dc859108a6 0x171c13e825d0a2e) (w 0x76c44c802101c2 0x10040ae86150c02 0x5bc11643bb8c0e 0x92412683bb0c0a))))) (q (q (q (q (w 0x11e423d82190452 0x23a419f8239091a 0x111c30f861b0b42 0x100c23381650886) (w 0x10c39084010312 0xc8421a843d0876 0xedc2e7404387b6 0xedc2e641658d2e)) (q (w 0xedc2eb422d8d02 0xed437243218766 0x1752190c3210bc2 0x171a1ddc6cd077a) (w 0xeec36c4401877a 0xed435e43218642 0x10c30e43bb8ba6 0x145e088884e8087))) (q (q (w 0x2414005800d001d 0x18222f0c2990526 0x19c2302c2dd05ca 0x19fa32ec67d06da) (w 0x4a43b74751895a 0x341f1476f8582 0x162e236858a87c7 0x23da427c3351021)) (q (w 0x55c488486b82b2 0x32c00280cc90df 0x336002886e8197 0x112a391c12f0e45) (w 0xd1c385444b839a 0xfce18583f290df 0x6ca47bc1230bd9 0x10d4482c4330096)))) (q (q (q (w 0x12c0e381b29223 0x102a0d9c795114a 0xdc435f440b916a 0x101438043718b72) (w 0xd2c38548b58de6 0x246e04280c68697 0xe8a493c4910b55 0x13c0ec4931878e)) (q (w 0x2c0068148809f 0x340a14933800e 0x13be2778520926b 0x2152116c22d0ce5) (w 0x3a42654521870a 0xd34442493781d6 0x12462488912910b 0x1e249cc30b0c1d))) (q (q (w 0x27c25f40798616 0x97a25fc27d076e 0xa34499493b8442 0x1c007493d8512) (w 0x51249fc00d0016 0x18d24a0c00d000e 0x250e006800b000e 0x2516361815f0ce1)) (q (w 0x251e25184b508bd 0x2526253833508c5 0x25224a5c20b0832 0x116c2514949882e) (w 0xf44371445b8976 0x116c4a4494d8956 0x1f9c255893e88b7 0x2c00388e5028a))))))))) (q (q (q (q (q (q (q (q (w 0x12242478933001a 0x2524102894b08b6 0xb2425688e688b7 0x24cc1f1879311ca) (w 0x116c16782d1001a 0x252e24484a29293 0x251a4a7c0570b5d 0x116c4a4820b0832)) (q (w 0x12bc16a88e688b7 0xa4c2218449127e 0x17824a3c45b0532 0x1e4c47284ab0fce) (w 0xa644998147028a 0x12ea2f0c45b0526 0x1c2f049498592 0x2c22d82990526))) (q (q (w 0x3422d82930532 0x178622d82990526 0x116c22f849f0b55 0x251c2f082d1040a) (w 0x13e0db804e88b7 0x6de2e080570d91 0x127e25684ab0d21 0x1786054809b0ba9)) (q (w 0x18f2348c15f1015 0x202e005800d000e 0x17842e6809d0ce5 0x239600688e4928f) (w 0x2546340815f0de9 0x208a4a9c0530c3d 0xcec3814955870a 0xcd438149578662)))) (q (q (q (w 0x2a41304959865a 0x77c01f888692b7 0x7d42c18920910f 0x126423483f08b07) (w 0xfc4240863088d3 0x14543fe84990e9e 0x6a447d46318e36 0x257e03286be92bb)) (q (w 0xfc2461c8c30d7d 0x6640ef456f8ade 0x236646c86be92c3 0xbc24b1c1f505e5) (w 0x98a4b2c2770232 0x13fc2c64967843e 0x16360c5821289ff 0x1b4034818d0425))) (q (q (w 0xa5414e8942831b 0x9dc3f588908427 0x14fe221853e92d3 0x16dc4b5c0530c21) (w 0x77c01f81a292db 0x5be0b78870807f 0x21c613d82730999 0xd9c1b683810d79)) (q (w 0x25c63b483d292df 0x16da4b9c3490e15 0x47c366497580aa 0x25e60ae826292ef) (w 0x25ee24582930949 0x24024bec0a70979 0xdcc1e9497f8822 0x1f3e24087ce9303))))) (q (q (q (q (w 0x42a4c1c4af0da5 0x204a4c2c4e3055a 0x204e08584e5054a 0x97a4c3c03300dd) (w 0xd542994985930a 0x28405380390722 0x41408183d307a2 0x138c27087691076)) (q (w 0x3b429285270a5a 0x40e1e284a48073 0xe4178826f0a16 0x18dc36786af0d9a) (w 0x1a7416086110ce6 0x1abc01c86cc86ab 0x142c17886370d9e 0x184433983550912))) (q (q (w 0x1a7434485f30582 0x3b427185168073 0xd54292896486ab 0x18442f985d50582) (w 0x19cc34480390d3a 0xd5625686d68073 0x57412e43918d12 0x88401c86d68a2f)) (q (w 0x238a01cc6730d12 0x20ec0d080a1014e 0x41425781bd0076 0x138c28f84e1055e) (w 0xee07685250a4e 0xd54053c4890205 0x1a74178826f0a16 0x18dc35785f30076)))) (q (q (q (w 0xee30881db0ce6 0xec081c2c10be5 0xb043f6403b8d3a 0x17544a382770be6) (w 0x19cc34480390076 0x18444bb86110d3a 0x242201cc2e70d3a 0x12b436986d7088e)) (q (w 0xb6401c403b895e 0x41603286bc8073 0x2b20dec03905d1 0x563ce84d7002a) (w 0x974130821b043e 0x5fc1f840ad82be 0x12f42b484c502b6 0x77c02c805f0996))) (q (q (w 0x2844be422182be 0x138602b86bc89af 0xaac11081eb03bd 0x1c343a7821b043e) (w 0x12b429287250eea 0x57c08f82f1095e 0x77c39180ac8443 0x57c29287250eea)) (q (w 0x18dc36686af0442 0x110c3d940ad8d9e 0x7a40fa86d50443 0xaac3a7452785de) (w 0x149c29280ad0eea 0x1b6428584af0da6 0x2b6339815f0d3a 0x7d436a84171201)))))) (q (q (q (q (q (w 0x9bc4a5453383d2 0x14941f885270806 0x77c28287250ffa 0x19cc0af82ab0a66) (w 0x12bc36988d107ae 0x1a7405684ad0dae 0x238e34480390cb6 0x9dc2a683c50ba9)) (q (w 0x238c299891704de 0x12bc25686d30dae 0x19cc344815f015a 0x2b634e80390cb6) (w 0x77c13087d10029 0x14a439287750e36 0x120408385270a4a 0x87c155847b037a))) (q (q (w 0x18dc36782190436 0x1b3401c865b0ce6 0x1b4425786d307b6 0x1b6428584ad0dae) (w 0x1d3c344869d015a 0x149c29287750ce6 0x142c36c84af0da6 0x1a2401c865b0d3a)) (q (w 0x6f60ae88b8802b 0x1b4c36b83db002a 0x1b4434484af095a 0xf6c4684015815a) (w 0x12b436986d70437 0x2b43688015095e 0x1a7434481030d12 0x2b641687f2802b)))) (q (q (q (w 0x196c032886f0d79 0x1b4c00a82db0c22 0x5601c8689095e 0xe602f80590991) (w 0x149e2a6833b1295 0x1182299c19b03bd 0xf6c45c48e38886 0x25f64a38610922f)) (q (w 0x16da4c4c0390299 0x135c262498b80ae 0x11e41c58234931b 0x26461728610931f) (w 0x264e144828d0c71 0x26560e381d3086d 0x18e2496c37b1259 0x196a4cbc20d040e))) (q (q (w 0x26424ccc01505c6 0x23b435e4991823e 0x267612884ba9337 0x9544ce499f891a) (w 0x1d9e0588766933b 0x26542db83471335 0x1b5c4cf8639040e 0xbd429684ad0ed2)) (q (w 0x110c13781e90316 0x266e34484430f66 0x18e435e834703ad 0xa1c145836d0976) (w 0xc8422b843d0902 0x167420285830932 0x7d436c80150da2 0x14ac3dc85290e36))))) (q (q (q (q (w 0x1b344cd86d50e86 0xc841e8449984de 0x64c4364287850e 0x5744b087948b07) (w 0x160c31c88b9088e 0xa1c1aa801507b6 0x14b439287690932 0x1b540fa87430a4a)) (q (w 0x54344826f1336 0xcc07042878d9a 0x1494271883b012a 0x1c8c17985f30baa) (w 0xb9415d82570c22 0x54344848d0976 0xf7c48287e684af 0x1ecc10881e904ae))) (q (q (w 0x76c366815702b2 0x110c34e82870db2 0x138212bc99910ce 0x63c2db875b06ea) (w 0x25aa143c639041a 0xa1c10385b705ca 0x110c3d980151332 0xf6c454425784ae)) (q (w 0x12661bd87f2850f 0xd5422181b30f65 0x26640ed868904ae 0x17cc4b7876e8367) (w 0x1b5434481f50d9a 0x6ce0d989990d3a 0x95e36984af0d11 0x103c270c37b08c5)))) (q (q (q (w 0x1a240d989828b07 0xd9c0e788e28367 0x1da42a683d31326 0xbcc3b9852d075a) (w 0x110c00a89090576 0x1eca1aac68906aa 0x260c221835503d2 0x1dca1aac6cd0d12)) (q (w 0x1af22eac54d075a 0x264c0eb891d068e 0x5425686d70baa 0xbcc29687690daa) (w 0x7d436686890576 0x1a740d983550daa 0x175436b486d9332 0x1a244c98103095a))) (q (q (w 0x1a2401d80150d9a 0x21b41aa86d503ea 0xee4cc869d0366 0x260a081c48f1225) (w 0x544c886890076 0x1eaa01dc69d0d9a 0x8c432541b38072 0x175613c85e886ab)) (q (w 0x1f8a2cdc59b044d 0x14c305464b83e6 0x130c26f80f28f57 0x137e1b3806a81e7) (w 0x21b617e8301073d 0x1ee09f807b0b35 0x166e054884110c5 0x1f72163c4ef058d))))))) (q (q (q (q (q (q (w 0x1e1c46d44ef8616 0x241620e84a69083 0x16fa4b0c0530b7d 0x16fe47f85b506da) (w 0x170a47fc51304bd 0x2354252496b80a6 0x25be38c860691ab 0x17324c1c0650d8d)) (q (w 0x1742382c7d30e0a 0x171a3fbc7d30fee 0x26461ca8947013e 0x16c2222c1a90889) (w 0x1942e948039006 0x250600589409327 0x12924ccc0530b81 0x15624cdc48f052a))) (q (q (w 0x8341f1499f91f2 0x8fc03d49a1840e 0x1b1425586c89347 0x16b24d3c065134b) (w 0x186a4d4c5c304f2 0x7d442f49ab80ca 0x148c032863490bf 0x217c2af891c935b)) (q (w 0x24742af8842935f 0xdb431f891c8abf 0x24743b587428c7f 0x1a1c03286089363) (w 0x26d603286869367 0x129a4dbc1331005 0x1dec4ad49b9881a 0x26ee08f82f50ef7)))) (q (q (q (w 0x1b220ecc2bb03b1 0x104423149bd895a 0x270611e807a937f 0x169a4e1c91d0cf9) (w 0x12924e2c1290262 0x1e24e3c2950916 0xfca03cc7990f0e 0xecc24e43f382be)) (q (w 0x17542ff49c984f2 0x19c413c86ca8bab 0x1c00685649397 0x4a42f8400d8016) (w 0x122e24584a2939b 0x1a0a251c1170bd9 0x71c4a049cf895a 0x274608b85ea9283))) (q (q (w 0x274e47384af127d 0x127c34a84af0df1 0x1b5c25586d293ab 0x2766168892693af) (w 0x185a4edc0650c31 0x45c2f849dd80ca 0x278602985bc93bf 0x241e48384af129d)) (q (w 0x253e34384af0d89 0x278e16882cf1265 0x279634b84af0df5 0x279e30c84af0c11) (w 0x47608b811d0b4d 0x19ea2d3c9ab0d8d 0x16a24f4c66b095e 0x17d208ec11d10ae))))) (q (q (q (q (w 0x2a424241138226 0x215e4b0861a890b 0x25862ee812f0d4d 0x27ae08f811b0ba1) (w 0x17124f6c0530b49 0x178a4f7c11b022e 0x48e4f785c70246 0x1b2a4f7c30b0de1)) (q (w 0x18624f8c5d3077a 0xef434b48bb9176 0x27d620286a293e7 0x1c5a4f9c9f30b9d) (w 0xf441e989f106da 0x27e6032869a93ef 0x1e4a3e2c3470f89 0x19436149fb87c6))) (q (q (w 0x27fe25689b493fb 0x280637b84af0d25 0x24424ecc15913b1 0x12bc37749118886) (w 0x1cbc4fb4a038d1e 0x28161e680e70216 0x281e085806511b9 0xc8c23b85a10751)) (q (w 0x3140a445a1907a 0xd9c3b84a098182 0x282e19183a88ee3 0x24d2506c1b10875) (w 0x170a49ac00b000e 0x190a507c6cb00aa 0xed436a41f783ee 0xed434446438bba)))) (q (q (q (w 0x1243854a118b9e 0x170c02b86ca9427 0x264612c8990942b 0x102a4ecc45b13b1) (w 0x564493440b87ca 0x4fe09f87ca924f 0x6d23e5c2071259 0xc2440e492d838e)) (q (w 0x24e649c8616942f 0x16ba50cc4810b55 0x28762e08a1b895a 0x177c50fc4ad0b9d) (w 0x176c25785ce9443 0x289604e883a9447 0x1aba0b2c1650d11 0xedc2ed486d90da))) (q (q (w 0xecc3454a278da6 0xedc2ec46898d12 0xecc3eb4a298da2 0x16e408986128faf) (w 0xb8c04c4113823a 0x28ae08885f4823b 0x19a2516c9dd0d85 0x1822517c6cb00ca)) (q (w 0x12b447249299252 0x12b434748e791ce 0x12b43714a318de6 0x12b43494a338d16) (w 0x1b8251bc6fd146b 0x28e637f86d50766 0x1c0451dc4ad0d2d 0xc2c1b68836947b)))))) (q (q (q (q (q (w 0x29063458687147f 0x12bc3628a3f0dbd 0x1a2434b4a3f9482 0x290602a85ae8d13) (w 0x12bc5134a438d0e 0x1b7a0b2c16513ca 0x29163458a27895e 0x28161c2834d1409)) (q (w 0x1e42523c34d0ff5 0xa0c2ce47918182 0x18bc14185c89493 0x4b609685b09497) (w 0x1c6c3a189f50939 0xf542b1855b0a5e 0x1a0c09785ce93eb 0x293e172861a949b))) (q (q (w 0xe843a44a51823e 0x1692529c349079a 0x10142ce81f70506 0xef44f645bb8b76) (w 0x1d9e05e876693db 0x2382281c50305e5 0xef40fb85b114a6 0x295635185d1080a)) (q (w 0xa0c2e38a531325 0x27c24c9c5bb0b3a 0x171c4f6806514a6 0x294c4fe49ed877a) (w 0x27b42dd89930c2e 0xb5c17280c914aa 0xd62064c0090132 0x264e1e685bb86fa)))) (q (q (q (w 0xd2450183b3147d 0xec1d98993069a 0xb5c04a80c9017a 0x14bc3a140c985ba) (w 0x5ee0bd845693db 0x12bc352834b11c1 0x225c01d4a3f8d06 0xdf418487fb07a2)) (q (w 0x21d41e6835f13aa 0x20fc2f8435f8692 0xdb41af88978d0e 0x10140fa817b06ce) (w 0x26f64de868686bf 0x27541a6863f0e16 0xecc01d83a7070a 0x7d4202835f075a))) (q (q (w 0x1e943b9435f8132 0x1bca3d2c1f50c7f 0xec1d38385095a 0x1a3c3d283ad0766) (w 0x3241728a3f06be 0x32616e809905ae 0x1a92096c12d0ba1 0x128c305435f895e)) (q (w 0x178a3d2c2e50947 0x28fe094811f05ca 0xb5c0648a558f4a 0x1a9433286a88193) (w 0xb9447084af095a 0xb5c31786830132 0x288a52bc0c905ba 0x292c2e98a210cca))))) (q (q (q (q (w 0x12bc1a3893e8ccb 0x53c0a881531326 0x2c43b3862b0c6a 0x50c13640b1812a) (w 0x1f144ea4a4b828e 0x1fd41ee4a5987be 0x2964118838b08fe 0xd0406c806e94b7)) (q (w 0xcc0bb8189108a 0xe2c136832b0122 0x12b436489550462 0x292c52d86870b6a) (w 0xd9c1b686650162 0x7dc0bd826f0506 0x26420281f50b3a 0x1d9c4aa88e68123))) (q (q (w 0x17240a7815102a6 0xecc1de803b0f22 0x24616b8091075a 0xeb41d9825b0075) (w 0x14c425686f30c7e 0xb7416b80910d1e 0x26452b81f50192 0x1a6a048ca57147e)) (q (w 0x2c61b3836d10ea 0xe428e80970509 0x7c40f6814d09da 0x27d40bd88390486) (w 0x1a8434c80b10b96 0x2c635184050c5a 0xef401d88c50ba1 0x182c05883ad0766)))) (q (q (q (w 0x12b435286a901ee 0x39c04c8259095e 0xe9c01d40b18d06 0x1a6a064c3ad0766) (w 0xd9c1b68309103a 0xf5c24085cb0e6e 0x1a94354847f08fa 0x23406484af095a)) (q (w 0x2c4317808b010a 0x1e9435184050d06 0xdb41b088968163 0x7d4202817b06ce) (w 0x26416e80b10092 0x7d431f809105ae 0xb5c04c82dd0162 0x108c50240d98122))) (q (q (w 0x2f42e38a211446 0x10ec4ea4153812a 0x54c1d3838507be 0xeb41d983bd0076) (w 0x12402380f701b2 0x36616b82dd0122 0xf742408a170e6d 0x296423f847d07ae)) (q (w 0x3fc045808d112e 0x5ec1b3836d05ca 0x7d431f81f5080a 0x1d9c2e440ff8132) (w 0x12b42ab4153810a 0x32404683850c56 0xecc1de803b02a6 0x24405880d901fe)))))))) (q (q (q (q (q (q (q (w 0x2c451f82d705ba 0x24616e82d70122 0xe641a5830b0d8d 0xdf41e885590f0e) (w 0x1fec1e6803b1472 0x12b437b86fd069a 0xb7434982d7095e 0x1bda058c0910de2)) (q (w 0x260c34984af0696 0x26405880f70c36 0x26aa058c2dd0122 0xf341a386c705ca) (w 0x12b437b86fd0716 0x3662b08693095e 0x20c413f81b3107d 0x186c2fd84810582))) (q (q (w 0x12b437e80f508fa 0x22c042808d0192 0x2c42b0807301b2 0x191416b86a70132) (w 0xb7434986e90d6e 0x2443538a510122 0x6bc15a409185ae 0x1a9425586a88163)) (q (w 0xf741aa89d481b3 0x54e256868681ff 0x178a048c2e30121 0x128c0bbc129023e) (w 0x1a6c08f860e8313 0x90e17186688367 0x1b2c1b6876f03ea 0x1a5c4f285ff0696)))) (q (q (q (w 0x1e8a12dc6ab05ba 0xd1c365891d0f36 0x28f41c583cd0686 0x96c2be82dd13ca) (w 0x24437a86ff0db2 0x291c51e425b85ae 0x28f2142c2dd13ca 0x15f406082dd12aa)) (q (w 0x96e048825b050a 0xa16171834b145d 0xad636580650485 0xa1607b82850c3d) (w 0x194195c86f0d95 0xa143cb861f0486 0x24412d82dd13ca 0x47c172861e8487))) (q (q (w 0xb5c04886ab0486 0x1f9c0e489268123 0x5143f341c99222 0x211448042438292) (w 0x125c137840304da 0xf442ad871b0936 0x96e22184bb0902 0xa1613688450441)) (q (w 0x7a41a5c4b90f65 0x1722251c2bb0ee6 0x3241e680bd069a 0xecc01d8791077a) (w 0xccc07040c9875a 0x23cc34d44ed865e 0x128e25188e08a3b 0x14c637984ab0ddd))))) (q (q (q (q (w 0x27522e4c0651175 0xf7c04882dd0392 0xdec22e463f85c6 0x1c6c24b8403120e) (w 0x2641d983d10ab6 0x281c1de882a8ccb 0x25405e89e71446 0x199401d895505ca)) (q (w 0x12042598349129e 0xf3423f8479028e 0xb7407f809907ba 0xc2c1ae894e817b) (w 0x15643c383990612 0xb944f3414787a2 0xd244a7866580ca 0xe1401d81470132))) (q (q (w 0xb5c16e8a0306fa 0x53c4e941478122 0xec1d9814702a2 0xb7407f80bd070a) (w 0x18fc454809105ae 0x246205ec2e307ba 0x123404a8a071246 0x8c427584bb04b6)) (q (w 0x1ecc12185630946 0x3243fa834d07a2 0xb7422182d7079a 0x18fc171809905ca) (w 0xb4a064c091017a 0x6ac14284bb133a 0x10dc04a847508ee 0xd341d989930866)))) (q (q (q (w 0xe2c1c282430076 0x110c16e82e30192 0x24416b863f017a 0x3261738098817b) (w 0x10ca07fc2dd13a9 0x3fc0a3c4430796 0x6ae05e809107be 0x96e045808d08fd)) (q (w 0x11d607b806513cd 0x128e00784af0c55 0x128c5098475129d 0x96c05e82dd0132) (w 0xb8c05e81ab07ba 0x11c221843688eb 0x24405e82430092 0xf2c4ca404788ea))) (q (q (w 0xa14110818b1266 0x23412d847d091a 0x244023808b010a 0xb8c0d58475017a) (w 0x4c409785a4808f 0x1a0c25686a88093 0xb5c52a8046817b 0x17b409385b0808f)) (q (w 0x29242e34127938a 0x2446441ab8c36 0xa1616c80988487 0x90a23ac09504bd) (w 0x26444be42438692 0x78c00f81728947 0x118c1ff83410f62 0xb8400a401f881e)))))) (q (q (q (q (q (w 0xf743de81488b4b 0x19a60a188b88c7f 0x1a863de81490f7a 0x1a403781d100a1) (w 0x1be18e870280d3 0x1294410880d08f5 0x1bbe19683a2894b 0x1afa39bc7f70cd9)) (q (w 0x47c35241b38366 0x4c42da47678dbe 0x1862098c6bf0d36 0x44430547918ece) (w 0x17123cbc5ed0ba2 0x30c43f479b8232 0x1fde13e887a8f4b 0x20364b2809b0e21))) (q (q (w 0x1242eb812b0b71 0x4ae03282848093 0x99a415c0650239 0x19404c4267810e) (w 0x1e6e08a879a907f 0x184a422c31f0e95 0x62434f85f5022a 0x1e063c0810a8313)) (q (w 0x186a43dc9b10191 0xbba44bc60f06da 0x122422c48c583ea 0xb04387883a88b3) (w 0x124096869e8e1f 0x1d0c26884508093 0x11464e6869a825b 0x25823a2c7450d4d)))) (q (q (q (w 0x4842f148c986da 0x1e5e3cb879b0b8e 0x174c09788bd1121 0x1afc34d86c70ce2) (w 0x23ce3b4891c8f37 0x19f2318c2790c61 0x290248cc6f102be 0xb7c32849238402)) (q (w 0x19c4170860700ca 0x25960af863092c3 0x1b82228c4510d7d 0x15e24bec5fb0252) (w 0x15e60ad83e709f2 0x260e16f89db0131 0x149a4c8c3d7133d 0x24cc4fd49958316))) (q (q (w 0xbd442d8260933f 0x199a42dc52f0a36 0x128c30349ab80ca 0x9943aa44a3928e) (w 0x251e185839e8eab 0x2624e6c2d70029 0x79c04c49f580a6 0x28160fa80c893f7)) (q (w 0xc1a503c2df0131 0x95414f43078772 0xee63b583d484ab 0x19fa509c9630239) (w 0x3143314a1785ca 0x28be3b682f48cc7 0x74e44781d31065 0x102a0dbc37b036d))))) (q (q (q (q (w 0x1d408541818302 0x272203ac09701a6 0x4a42fe40978806 0x187408b85fc8817) (w 0x102e20586a905b6 0x1b8a419c279142d 0xb8430e440b8816 0xee61b683b8942f)) (q (w 0x1d0a51ec0f50aad 0x275251fc283117a 0x291e1708a4190de 0x158c29788330e85) (w 0x291c364836d07aa 0x20ce33387010816 0xb9433f82791361 0xc9451e4a478816))) (q (q (w 0x291c364810d01ee 0x1b5c2ef80b70266 0x1c0441983b3077a 0x13fc11348338cce) (w 0x21bc3644487890e 0xe0a27fc61d00ca 0xebe1ce839f075e 0x98c4ad823b044d)) (q (w 0x57c1d785550a36 0x20ec34a82dd0cfe 0x19fa1d7c0730c3a 0x15241d780a901fe) (w 0x1cc01c80010a1e 0xd2436b86f30aae 0xc2418b831b0632 0x192435c83630e16)))) (q (q (q (w 0x1642fe84ff0816 0x14c2e0837700be 0xef41e840018c3a 0xcd4197881c875f) (w 0x3ec044834e8a93 0x73c0ea8070947b 0x292e188861e948f 0x19b24fac2df13e9)) (q (w 0x1cda528c5d1013e 0x5b404c47058e0a 0x1cde172867c82db 0x128252ac09301b9) (w 0xb9c4074a578bca 0xf82407c44307c2 0x10643d088690ada 0x19643b687be8adb))) (q (q (w 0x16d435f813103fe 0x74c3e5892506ce 0x15b434d89430892 0x26e41378873091e) (w 0x74c49985768f97 0x15b424787cb06ea 0x12ac47241d390e6 0x112421f848f127e)) (q (w 0x1d6c22e84a70942 0x10fe1ba84170f42 0x1a7c34583e90be9 0x12b416e86868adb) (w 0x10fc3b184890d92 0x16ac16682348f97 0x11ec4cd8213011e 0x153424484a508f2))))))) (q (q (q (q (q (q (w 0x1422252c43f0f96 0x19644a281df12e2 0x1a1c35f8131035a 0x12b40f4836706f6) (w 0x1b240cc8221119e 0x4c622188d10fce 0x1f2c09885e707bd 0x2692098c1d3087e)) (q (w 0x10fc09883dd094a 0x4b432c41d383a6 0x6cc35f82df087a 0x250c16682e10976) (w 0x211c13784030326 0x253c2a687a10912 0x1b1c34d83dd134a 0xf1c21c44a583a6))) (q (q (w 0x64c4a184470eae 0x122423c88d10512 0x183a21cc54d0f42 0x1454130809b05c2) (w 0x25140fa81df0a0a 0x1a1c0cc81ad0cb2 0x10d42e98671095a 0x129c364826f0426)) (q (w 0x1a6c4a1841d10ba 0x1a1c49581d30d8e 0x129421c86c9095a 0x6b40d48434835b) (w 0x10e436484ad0d0e 0x4643be41ad894a 0x24144a145e78136 0x179c2e9899b0426)))) (q (q (q (w 0x19c432c894503ea 0xb8430782dd05be 0x1b2425686870d8e 0x1a6c0e984470872) (w 0x23e20d6c4a5035a 0x114c49e857f128a 0xf5c361843d088e 0x251414783ba8efb)) (q (w 0x255c35f83f107a2 0x14b4228870d0ed2 0x242415d82ef0a4a 0x1b0c34d81f50efa) (w 0x100c13783df07ae 0x19c4242860e8efb 0xb8c173847d0d7a 0x14941e3877512ae))) (q (q (w 0xaec49982ef03ae 0x9bc2448909133a 0x114417a41d78326 0x10f422985890a5e) (w 0x100c137869b03ae 0x12161da899283af 0x178408c86bd0d7e 0x11f430789570792)) (q (w 0x92433882e70ba6 0x10ac499893d0426 0x64c1ef8489088e 0x24cc0ea806a8427) (w 0x16d41098909133a 0x19640eb81e903fa 0x64c19f83370efa 0x6b41ef854d0f42))))) (q (q (q (q (w 0x74c363869b094a 0x75e1ed8438835b 0x1b2425682df0d0d 0xb7c4a7421383ae) (w 0x104c3d042138426 0x1022252c9a50873 0x1dd44444409891e 0x1d0c46385250d7a)) (q (w 0x864430826f010e 0xb7415c84a70ce2 0xf1c30784130366 0x10dc25d82e10796) (w 0x1a6c22382cd0352 0x84c32c81d30d8e 0x75c36484ad0d0e 0x1afa0d9c1ad094a))) (q (q (w 0x1af42e9879b076a 0x129c0c283ff063a 0x250c20a84fb0c42 0x84c32c84090366) (w 0x20320d6c1d3035a 0x7d442841b38232 0x84e25c843683af 0x1182204c9cb0d35)) (q (w 0xb84308441586f2 0x129617589770076 0x129434e82d51399 0x13ee4e6803a894b) (w 0x127417a844f07a9 0x138c38d85250ab2 0x19450345e189ca 0x1df616f80148cb3)))) (q (q (q (w 0x122a3e5c33514a9 0x954253448b8526 0x7d42f342558942 0x217616a8014901b) (w 0xfc12e814b044d 0x1d0c29287250eea 0xc4c1fa414b83ea 0x1eea189c429044f)) (q (w 0x1b4c0a5834708ce 0x140428785370626 0x66405080390982 0x1dd438681df04c2) (w 0x18dc3a185250e4a 0x57c1f584a50d5e 0x19435e805f00b2 0x21bc4eb414b83ea))) (q (q (w 0x56c113442988ce 0x140c292819d0e1a 0x53429b82c512c6 0x19401c84c10ace) (w 0x89e0fa805f00b2 0x8643c9886f07b9 0x42c272851504c6 0x1b5c11380e90142)) (q (w 0x142c13a82710852 0x1b3c34e85f30296 0xa8c25286af0c6e 0x1af4339815f07d6) (w 0x196c2d2861100ca 0x52e00a82d5002a 0x1fe2113c3770701 0x19435e842986ee)))))) (q (q (q (q (q (w 0x18440a586d10cb6 0x196c2d2896d0b4a 0x159e1b683d48297 0x52e00a82df0295) (w 0x15d2081c1590205 0x20b43ad457582fe 0x18e4208897f0306 0x110c25d82cb059a)) (q (w 0x16964cb896c8307 0x52c36a815712fe 0x4c424c89748be7 0xf8422183df10d6) (w 0xdec10882208c6f 0xf8443386370423 0x7a4201871e8c6f 0x117436c850b0d9f))) (q (q (w 0x17cc31b888f08c2 0x184434e81830902 0x196c25282e105aa 0x110c00a83df0efa) (w 0x60e0a586d507c2 0x17ce23086cf08b9 0x123c36c850b0422 0x120434e84a50c72)) (q (w 0x52c36a84430976 0x84600a86390596 0x18de35e837b1315 0x275c2218433068e) (w 0x1df432d814b0daa 0xb5410846bd8306 0x238c3ad81a9031e 0x1df40a586d50fce)))) (q (q (q (w 0x275c35e80150306 0xce409c87ca8307 0x17cc1ba86368423 0xce624084a5096a) (w 0x16dc366876d0c95 0x12942f9836706f6 0x16dc0f484e0896b 0x1386252864b05ea)) (q (w 0x9bc28584191295 0x21740c1814b0daa 0x1b6428584b48b6f 0x11242d589090902) (w 0x52c36a8673059a 0x196c42e869d0306 0x12d22d5c01505be 0x122436c850b0966))) (q (q (w 0x52c36a86730902 0x196c42e869d0306 0x41225ac01505be 0xae40da804b0e16) (w 0xb84308847d0792 0x60c2d582df0cb6 0x5425a84bb0886 0x13b2025c14b0daa)) (q (w 0xffc04089bf0316 0x25425186d1105a 0x97412f815d02be 0x19cc27085250eea) (w 0x1b54170885d0d3a 0x86416f865b0296 0x12c11586390b6e 0x106c2d58183002a))))) (w 0x8ac31c814b0daa 0x16ac0c180150096 0x103 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,86447125258909653349965871),(3,98967590600839),(5,98967590600843),(6,98967590600732),(7,1053922586415644778),(10,117660227911766),(13,103375185313602399407587406),(15,8892371093803142529206),(18,8560329705972183711912),(28,14942159963120948469778),(29,117660630597718),(31,747805852612901954708832616486),(33,1058472916629209118),(35,9150620989088540336225),(36,105563317993505),(37,963873686565568598),(39,4787228079226556281432398797865098),(52,936836693155201160),(55,133606166692055),(58,708186330525489717430808944659),(60,68623707732133345900019043124610875426),(61,282270278373146871828672757766),(63,7969822201140747640968),(64,963873686565101654),(72,9150666050926625734753),(75,113647623771502378138214455),(76,1425454),(83,136905506619545),(86,132506990731430),(88,129207784300683),(94,133053793386560),(100,1302574),(101,963870386419859607),(102,6789163015433742393479),(108,133056612008000),(121,163425615864559321056148537350),(127,16242262199),(129,1121528264315601077),(137,10604380193),(142,1499182),(145,86871619936289),(147,105562780737569),(149,12952657951),(150,34231515393912578560979619022712987680),(152,9187564045424666345550),(159,2028404386284037923462673126735878),(161,91819019944070),(162,94018043199622),(163,132506923581595),(164,124804368777350),(165,117659958911062),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,113262180851790),(173,194621209395299),(176,6715326495144419672203),(177,10847144907794660253702),(178,9150639020532969963609),(182,1044962122311065646),(183,1040455772629491847),(184,1044962121035997319),(185,819750800968704134),(186,1035927981531660455),(187,86867928686625),(189,34155991763778153507848224),(192,36271648864092855810228258),(193,133055269748822),(196,12886196257),(198,594274090083935937877033230476),(207,2170465435547780508135207559380998),(208,10994736874783114616842),(209,10994736881380184383498),(213,39880044870635198900265773264640671774),(214,1121515068297052238),(217,2398346975798534291481),(218,1053937981860438154),(219,8929309614098409734191),(222,15503999015),(228,74962330125735402235445422),(233,1121528812863488078),(235,34155991687204313848209440),(236,8707655931444491026493),(251,34155991763778151293124625),(264,517516971502169976507489992848),(265,129206173802666),(266,1080969475564880016),(267,116012437070022),(269,1121529913650503862),(272,16175161520),(274,11289920813158069854226),(275,15772278929),(278,9150548930945954291766),(282,837769598330101906),(283,1089971177462849682),(289,1089988771460898955),(293,851282596369686674),(295,133605831139509),(298,75264192533143952200892568),(299,128657223270486),(301,133605830647955),(307,102266997989527),(308,9187523510829668040878),(309,1085494518219423927),(322,1581102),(323,1094503917570941109),(346,1117005969567449119),(355,247606446115881701997610811420),(380,34156139369260888915304480),(387,123314123386405014953541657),(390,133605830910133),(391,132506923491538),(392,1121528809910419486),(393,7261909807355478171035316573749254),(394,1468229558850871302),(400,136353804386393),(402,118211392749703),(405,136355213410382),(412,4969787104678099570784939274600495),(418,1486246156249423882),(421,16174784688),(423,1053957775351300234),(424,13245271208861257801798),(426,133605830877331),(428,3579064714901120614422),(430,132505044336838),(431,128655745876027),(440,927820695659610193),(448,15772287183),(449,1522279351851835410),(456,133055269781590),(466,127008761233513),(471,1585333595797717017),(476,11843318655411645177888),(477,7896134288640320413774),(481,1121523864993988761),(492,4316799350066922192914),(494,15705358563),(495,16242229475),(496,16242262243),(497,98968060395688),(499,1639370194860736556),(500,11806208973589243494429),(505,108202698242195238399959087),(508,132506655146153),(512,5829855740962542395422),(515,118211593429015),(516,9150512907648506642489),(517,16241279009),(522,1085497266461343889),(529,133605160050895),(530,289712427268365146958739079202),(532,15503843473),(540,136905507004632),(543,136905372664015),(544,269902968788123804504984715298),(546,1085496717980688557),(549,131957302050987),(552,113262583201825),(556,1121529913650503865),(557,16712081601),(564,931039112868091513011654033446),(567,7626953570371634206016490371997718),(570,1396198901371297842),(577,13872496542212319518776),(578,61056435924610470622994454),(579,35365286459710967164330002),(581,1121529913448865973),(584,74962330121231250302075052),(586,1020099166546597742856454406176),(588,132506990731409),(591,15704998003),(593,963870386419859479),(594,14362001441),(600,217710953578554),(606,14351864145614343323654),(607,4464580488031405129753),(608,14499438098204019736582),(609,14647012050793696149510),(610,14315123789751604543522),(611,2312442300355490579888528234397714),(612,14942159955973048975366),(613,15089733908562725388294),(614,15089887040847405711394),(615,279805884750272098667825020966),(616,3023169),(617,3514655),(618,3547439),(619,117570471175457090184601610),(620,3449113),(621,3514649),(622,3547417),(623,792713258406576209),(625,3383583),(628,1116998272918749241),(629,3547423),(630,896317491185369236),(631,108202661326189092844003375),(632,11142297321521979711530),(633,1950157048700657686),(634,11031603344631304355874),(635,1860035030454681622),(636,3252579),(637,14362820694),(639,1090000313044058159),(641,19647258394225192691089440),(643,3481903),(646,1040450275608019079),(648,80273610948675),(649,2892087),(650,3449143),(651,1396207697464320050),(653,3547447),(654,8486466157489234174016),(655,3383611),(656,133605160050823),(657,711649014735487006),(659,16712097976),(663,3547457),(664,133056612319334),(665,11142099159290017587238),(666,16174997711),(671,1085496716772778129),(673,3481935),(674,3514703),(676,15772360911),(678,136905506881720),(679,3449175),(681,3514711),(683,1089951383434608754),(686,871613158451873708387380494358),(687,4169450606599229530144),(688,1080944184179867760),(690,80273610948636),(691,12987016787981637378080),(693,2941281),(694,11806781000563592462368),(695,1400676665629884454),(698,277330306866276245183316459554),(699,136904701657295),(700,4206348599445921824812),(702,1116972981198831736),(705,132506654736529),(706,3579028655864109285398),(707,1589814654229102662),(709,222109201236019),(710,8855301948225745174700),(711,1445717610041311280),(713,207264452116512),(714,1040455772629557383),(717,26296202859679909463449626),(718,299615645461891771489036132384),(719,596758433233301074223644999712),(720,8966158069548157657238),(721,136904768684089),(722,72845676648990205773791279),(723,1080977170870698031),(725,117659959402582),(731,963870387157516345),(733,7784962896653636075542),(735,1080977169931051089),(740,1089999763287957551),(741,36574286156395326617550880),(746,1116992767508553756),(752,710614156725252678529719926816),(754,128107601912018),(755,2398324453952576544793),(761,596758433233301089616807788576),(769,1121523865060974745),(770,12281397278),(784,1121523315305160857),(785,13960339591),(787,819735405792378934),(789,837749804301860922),(791,864771402066083904),(792,1042418959786412277015595376678),(794,927821796849270862),(796,963869287847886934),(798,80273610948704),(799,8634098657974585278602),(801,8855401009271242760281),(803,26599578134303431016529945),(805,96718529974000387191210001),(807,8892393620597372199057),(809,136903694680245),(812,12550004767),(814,8855364996965891448886),(815,133606502006965),(816,972895730300936330),(817,972895730905047175),(818,1053944579667648559),(820,1040455768535548038),(836,1117010367815032890),(840,31435871654542306642878486),(848,1040445877024604298),(887,118761685926097),(897,133605160050886),(898,1116998272919207993),(899,12322934001327489499206),(900,127008023109782),(901,1695946),(902,3383655),(903,19647221536757595215470614),(904,1445673074652561430),(905,1117019159009239136),(906,3088695),(907,1117024659184681049),(908,927841582420713503),(909,3449209),(910,118761685827607),(912,1094503917638443206),(913,544988885588344857),(914,3383599),(915,299615645461932312132019552281),(916,36574286124865180886564896),(917,6775144348107096136484854834585618),(918,13872496542763753201752),(919,2892063),(920,118211393175687),(921,12618009843415447429145),(922,36573843430029008950460454),(923,131952066560054),(924,3481959),(925,14564319430),(926,7933032294136094572679),(927,819750794995089439),(928,3023151),(929,11806425149669892284448),(930,1080969471201878075),(931,12618509808945186136086),(932,113813011087505),(933,118210788794503),(934,1094477525801844870),(935,11437526296992653131814),(936,133053121257526),(937,14430118038),(938,102266997989522),(939,16375980203),(940,2629947),(941,132506923630800),(942,111607544397852),(943,136905506832562),(944,132506923581642),(945,136905574195416),(946,12952387614),(947,1053947873034772511),(948,3514721),(949,2892097),(950,176478126473248),(951,3579028674007930372125),(952,1040449725315760209),(953,3579064702805016444960),(954,3383607),(955,36574286156372784414244886),(956,1445722008624758840),(957,11843201539279130247199),(959,2810167),(960,16926990787607296603275286),(961,26599578134303431016529942),(962,26599578080272879938953242),(963,3383639),(964,2547999),(965,1117010367546597430),(966,2892119),(967,1747451636638908482),(968,1053947876525031457),(969,136905506963634),(970,1094504467595583658),(971,105563720712225),(972,3383631),(973,594273485621062148359516176431),(974,117269494144196338226946082),(975,12684796050),(976,136905507012824),(977,100949475365906288218857546),(978,968372336846889098),(979,1089973372055986237),(980,13208413754460270542886),(981,864777994169081873),(982,1035929631336022183),(983,1044962120431968431),(984,132505111175335),(985,16175169712),(986,1035930179480633371),(987,16175014064),(988,3481969),(990,127007553347719),(991,11806208971939372072977),(992,118211460325511),(993,1116998273120780461),(994,8670987641971212140682),(995,7084261359569871495198),(996,133606435250393),(998,2028404384168011861222355525255174),(999,1693488165703065656),(1000,13872496542762679066649),(1001,1116976274834137143),(1002,106115086336030),(1003,127243907148985244444270679),(1004,13872496542762075086873),(1005,1121523865061171353),(1006,13208332681418425950255),(1007,16174932103),(1008,15772278982),(1009,11806461178466844147744),(1010,13872496541113814548536),(1011,132506923581610),(1012,118211057508499),(1013,1445686270402904086),(1014,19647258430258388293386262),(1015,73450582312183234219262006),(1016,79171280035871),(1017,132506990731472),(1018,129206710821018),(1019,571996609764109550677863374870),(1020,15503851727),(1021,133605092835482),(1022,3449191),(1023,127008023109834),(1024,118211594215559),(1025,927847086018789423),(1026,968389382498336903),(1027,532377693136060106355676102720),(1028,105563787100214),(1029,98967590600800),(1030,34154552728566677006180377),(1031,75264561580640159376539807),(1032,14564327631),(1033,151046518514938761147261861910),(1034,136904768413877),(1035,136905573728361),(1036,12987016787981636993041),(1037,133605160050838),(1038,129206576603334),(1039,1585320400987095065),(1040,136905573990569),(1041,14430126230),(1042,1400655221998616608),(1043,15638069455),(1044,1080982122229792827),(1045,12281569311),(1046,15503859878),(1047,1099011915513651410),(1048,36574286084320138514333728),(1049,5030636797278768260128403947790401),(1050,1544788004408262688),(1051,29319698144468883111936022),(1052,29319698112917294823981078),(1053,10551803340134145040406),(1054,1040449725517127830),(1055,11677589535),(1056,15237406969485557424159),(1057,13577312604388730871887),(1058,14429659271),(1059,1121529913046163637),(1060,1589832798117363792),(1061,29319698004843549425926166),(1062,1121528814071783651),(1063,1777871),(1064,34155991687204313848217632),(1065,15503843530),(1066,118761685926023),(1067,1080950781652107311),(1068,15772278865),(1069,1072108970797933207916078432278),(1070,117660697673814),(1071,111225344855148633803726895),(1072,1103514961828012178),(1073,10551929453568162258970),(1074,13208413754460270772294),(1075,16175161561),(1078,188030850195478),(1079,1925327),(1080,123617129618052973334986786),(1081,1121530463808970968),(1082,129206576603275),(1083,134156727894231),(1084,3579060207452397182998),(1085,48058970730734766980005920),(1086,1121529911972421813),(1087,98416425255046),(1088,8966135548799832473746),(1089,133605831139506),(1090,129206710657163),(1091,3367548648892260790728930442054176270729756678),(1092,11437373169657520209951),(1093,8966135551548611543186),(1094,1040450275608510671),(1095,1121528814205984976),(1096,96718234826095207838384153),(1097,13208337187768711700559),(1098,3579064702805016444957),(1099,8855364983771751915550),(1100,8523413684433464967302),(1101,132506655146182),(1102,1094507216374653143),(1103,127008157327526),(1104,16175169735),(1105,1040455773166624934),(1106,1094504467595583690),(1107,129207784562858),(1108,133605830877365),(1109,8296332496021207130562548075782162),(1110,103375628089503363965288518),(1111,1044962121573064870),(1112,15638126742),(1113,100957481266335730660638790),(1114,9150675058121249792105),(1115,1445686270402904102),(1116,15503999142),(1117,133056611729438),(1118,176478126538784),(1119,3579064702805016510496),(1120,14352192925980401221638),(1121,113259362123823),(1122,11806425149670160793647),(1123,127008023134358),(1124,72542633411202530060918817),(1125,10671095862),(1126,1035927976296177703),(1127,136905372827856),(1128,1121529913650462902),(1129,86871082917935),(1130,16712106168),(1131,113260302041135),(1132,113260301647919),(1133,12617969311018801094687),(1134,927843788423544859),(1135,7600923311624432263215),(1136,927847086958313519),(1137,132506923434160),(1138,1089970077414260850),(1139,1089973376486047912),(1140,810742502202261534),(1141,1117025764334076084),(1142,1585320400450224145),(1143,4464634536726706454560),(1144,1094503917571063974),(1145,1932106369059119136),(1146,1094503917638443174),(1147,864744459064320025),(1149,129207784284330),(1150,129207784300717),(1151,1589801458478759958),(1152,132506923630768),(1153,133605092409491),(1154,136903694680233),(1155,1053944577050402863),(1156,136905507045564),(1157,7600878270131204579382),(1158,6494028621052332032136),(1159,55617229250799540561395848),(1160,8892389113697733558444),(1161,1099010266178748588),(1162,65289927304997658451706002),(1163,133606435250342),(1164,8855473083357954695207),(1165,6715326496793754263686),(1166,1585329197751590944),(1167,13577348635934797389872),(1168,111225640025577860217970735),(1169,72844643617810174343331871),(1170,1121528814205984944),(1171,1117025764669620397),(1172,133053390503966),(1173,136905036882101),(1174,1053939631262097546),(1175,134156593750204),(1176,118761685868742),(1177,124806650757288),(1178,98967590600871),(1179,123615100178952994481725446),(1180,8486430102296889712670),(1181,11437499272096421175318),(1183,1053941280395296874),(1184,98967926169768),(1186,8486430115490425069607),(1187,12618036865013211848726),(1188,134156257861819),(1189,136905507012792),(1190,1585400116922744864),(1191,128656686399566),(1192,9150620988537844391975),(1193,1116979577059926033),(1194,16309215382),(1195,16309362903),(1196,16309215441),(1197,11437373169657520111647),(1198,129207784399021),(1199,113256140496927),(1200,113262248509494),(1201,11806425149670160719904),(1202,1042418959786412277015595376687),(1203,11437247068317056942099),(1204,279794095952431733781381193750),(1205,1116971880478531615),(1206,963857191340261423),(1207,927841589400092719),(1209,1695883),(1212,1396207697397170198),(1213,1121529912375124149),(1214,131948912058401),(1216,1585329197751205905),(1217,1053945127745962063),(1218,1022632166377712273343293677590),(1219,936845490254979217),(1220,2028404384168122559704495900844050),(1222,16616688722534411402086030355577626634),(1223,73753441132027985081565363),(1224,1589895470011703334),(1225,61056435924611024069853206),(1226,136905506562217),(1228,1089950282311655455),(1229,136903694655641),(1230,15839207605),(1231,1121529909959033000),(1232,1085466478256726161),(1233,289712426013869455805281026054),(1234,133056612122702),(1235,1089999766508920863),(1236,9150404794861318774800),(1237,1089966774986334239),(1238,7600770207383070752815),(1239,34156139337725794375295008),(1240,34155733428283682287116320),(1241,927843788423381039),(1242,927843781712404511),(1243,62266763985044668414427183),(1244,1121528813870317752),(1245,240186664156269352916145717279),(1246,133054732910670),(1247,1085494517749383337),(1248,282270278483854357868694290438),(1249,106394327382951211756339232),(1250,79171347292193),(1251,1121529912375025817),(1252,113643491624268673533354039),(1255,105565599457344),(1256,837722860897443871),(1257,1053944579467083944),(1258,16242262202),(1259,133056612188246),(1260,133057081778349),(1261,1053929181337477167),(1262,1035914782559559727),(1263,927794854787031071),(1264,1053921484755820575),(1265,124807523311784),(1266,136355146842232),(1267,128655343992862),(1268,128655344189494),(1269,864774697848676383),(1270,15975389310328250949664),(1271,8855473044873370263623),(1272,9150512885652569923662),(1273,9150422813660022513722),(1274,12549611537),(1275,106394622792125097779666976),(1276,927847080649941023),(1277,96768433111086),(1278,1035941170838364191),(1279,927843785537609759),(1280,131957100331120),(1281,128658297012326),(1282,87418758242353),(1283,1531950),(1284,1022435325195247754),(1285,1040450275608486038),(1286,1058470170803527819),(1287,1117005966950203423),(1288,7896044216647773003834),(1289,11806740428032691372064),(1290,1117005966950203439),(1291,133053457252382),(1292,132503769030773),(1293,102264246001680),(1294,133053390389264),(1295,102264782872600),(1296,133053390454808),(1297,128655343943704),(1298,86441406101644783734988825),(1299,15704260667),(1300,8486466127797655748697),(1301,52778772979737),(1302,1035941174596911151),(1303,3579028674007729045536),(1304,133056343523430),(1305,16241868896),(1306,131953878524016),(1307,133057014612080),(1308,1117024663345430617),(1309,136351925076083),(1310,8634004070833780318346),(1311,299615645240530842603917410329),(1312,16242041018),(1313,927843787483856927),(1314,15704997984),(1315,7674696810111240904840),(1316,299615645461891771488432029721),(1317,1085462078800461854),(1318,7084387477404552478753),(1319,131953677172766),(1320,7084369463005371957271),(1321,7933032281490502852747),(1323,1121530462131118290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252c3d0818b0f6d 0x20436c81058832 0x1b54025822b0c72 0x16ac00a81830296) (w 0xf742c1896c8097 0x1b5423d85a51202 0x196c17081830296 0x5416582b105be)) (q (w 0x259436840818096 0xce404084030822 0xbc429481050db2 0xaec16586390b6e) (w 0xb7c32d85ab0096 0x19cc252885d0d3a 0x540c1814b0daa 0x12e43286a2802b))) (q (q (w 0x20634087e50cf1 0xe641c7846b1159 0x1cac459414b8a96 0x1e41cc830506fe) (w 0x156425787990f0e 0x1f320c1c30b07aa 0x5f400981c1048a 0x35417a807501a6)) (q (w 0x1c44178417d85e2 0x1a5c13c8682848b 0x1c0413c87428673 0x1a7a1bfc67f0d52) (w 0x2224309441993d6 0x12d60fa81de88d7 0x2752098c8670261 0x26042e044e18702)))) (q (q (q (w 0x14b43b486e31066 0x26420586fd06fe 0xb6c35482e505ce 0x1e9c391450b8926) (w 0x1aa41d480b70bbe 0x110c17088a105b6 0x1efc2e045a58a16 0x167c2b1837b0a5e)) (q (w 0x169436b83b307a2 0xb9c04c840b0886 0x1aa4172867f04f2 0xb844ea850b05b6) (w 0xb844ea45a58dc6 0xcd4221859e8b57 0xb9433f82790816 0xeb428582db0d52))) (q (q (w 0x16aa285c5ab0b4a 0x71c11045a590ce 0x27542d5c7e71222 0x16de17382e107be) (w 0x103440781b708b9 0x16940e983570b6e 0x1c0416d82e70132 0x134442f41b78a16)) (q (w 0x1da448e86e289a3 0x1e9c4b1850b8a5a 0x102c0db86fd0b4b 0x1aa4173809905c2) (w 0xd9c3b745b785b6 0x1b8c18c85fd103a 0x7d42db86c90d2a 0x26417081b70dfa))))) (q (q (q (q (w 0x275416d86a905ce 0xa9c27845b785c2 0x18de29784d505e6 0xf4c364836709c1) (w 0x18dc3718563123a 0x102c0db86fd03ea 0xb6c35482e10d2a 0xb9c04c85b70de6)) (q (w 0x1b5a0dbc2e50cfe 0x16de04a80a90e12 0x2284110840f0f5d 0xdd427046398886) (w 0x196e032892889c3 0x275416c84ff0ccd 0x18e433344ff836e 0x27540db892900ca))) (q (q (w 0x2752270c4e10d92 0x78448846398442 0xf7c3f38639038e 0x21d20e3c9d509c2) (w 0x19436487c506ee 0x6dc4948667042a 0x13860e384ff13aa 0x9d402d898d0215)) (q (w 0xbd415482bf057a 0x162429784eb05e6 0xdb437142bd88aa 0x10f436482bd0c73) (w 0x10ec21a867f068e 0x7a427081e105c6 0x102c37586b90c92 0x13fc35481b71252)))) (q (q (q (w 0x1a544ea81c70dfa 0x138631c86c883c3 0x1b5c13083bf0e39 0xd6c18583ed0612) (w 0x1dd43cc86f3116a 0xbd4201852507f6 0x239a1fdc40b10a2 0xf1432984a7083a)) (q (w 0x9dc13c85df0e02 0x6940f283fb04de 0x192415e843d086a 0x71c37e86eb0d72) (w 0x199c171867f13aa 0x24a427f86a900ca 0xfee34a840b036e 0xd0c219843d0579))) (q (q (w 0xb8c33f84e107f6 0x1ae432480650cce 0x6dc494840b0dd6 0x71c37e84ff0d52) (w 0xaf6364869513aa 0x1b40358033026d 0x13fc0db806d80a2 0x275447e80b103c2)) (q (w 0x7d433381fd0b82 0x1aa40e386fd057a 0x2a42c241e189fe 0xcb41d180ed0dae) (w 0xcd41e386e30bfa 0x78449483670816 0x212215ec695036e 0x20b425083d3116a)))))) (q (q (q (q (q (w 0xcd425986e3066e 0x10ec21981e5087a 0x6dc12c82e9057a 0x71c37e84ff0816) (w 0x7860f0836713aa 0x78433f82e31355 0x21bc0db89290d92 0x14040d041e193aa)) (q (w 0x28409f84c9055e 0x147c085805b00c2 0x6940f341a189c6 0x188425388e507ee) (w 0x9e41d687010ca6 0x156417883d504de 0x1b8c1b681a10a4a 0x1ae432481b30bbe))) (q (q (w 0x199c1ef840b0dd6 0x6860fd81f903d2 0x6ce27f87a70d51 0x6cc0d080ed0bf9) (w 0x19fc0f089d5095e 0x1b24032866705c6 0x1aa40e386fd1482 0x1a540db892909fe)) (q (w 0x102c28582f28343 0x13ac04a810a83c3 0x6840d981e083cb 0x71c37e8a410d92) (w 0xe6a0d0c4ff0d52 0x6dc30e41b3906a 0x71e2688962836f 0x3820f0c02f01c1)))) (q (q (q (w 0xf0c1c680890106 0x107401a83c5053a 0x9e4412874e806b 0x36c19e80de8107) (w 0x7e61b6872681bf 0x149423987870e65 0x1a4215ec89112d2 0xcbc25343c3880a)) (q (w 0xfee13b826087ef 0x11b424d44358136 0x53a268c8890766 0x166423444e1870e) (w 0x4d403844698ae6 0x106608c841889ff 0x140630d81f50c15 0x1b1a285c6430dc1))) (q (q (w 0xdc4370451f91be 0x27c1ce43718b7e 0x27522fec3b50b7f 0xb54354461d85be) (w 0x18e630e883e8c43 0x26941ba882708c5 0x190e4ea8a170c72 0x179c0af83190a61)) (q (w 0xd8c06c82dd0cfe 0x14c2e08379041e 0x2644ea8639134a 0x18e630e864303d2) (w 0x14c44eb815f1375 0x1c0413c8319062e 0x74a339c61d0132 0x19fc33981d3878a))))) (q (q (q (q (w 0x1b8c1b180d905ba 0x26942e08379041e 0x2644ea806500a6 0x177c30e864303d2) (w 0x116c0e943798c72 0x25341d986e283a7 0x27541bc8a168c73 0x190e07e855686f3)) (q (w 0x1cb2339c13700e1 0xddc1b146958766 0x14c4d285c10636 0x285c4ea8a0700ca) (w 0x3ec32145c193aa 0x1af645b87428c87 0x57c13187890001 0x275c37185310152))) (q (q (w 0x21fc1a788230aee 0x190c1f08219011e 0xb8445d85c10aae 0x6e44c4400193aa) (w 0x67a2bbc27104ea 0xae415d850300be 0x9d41388577036a 0x1be437586b90c92)) (q (w 0x76c4ea86430816 0x19fc1bc86fd03ea 0x17042ab807301fe 0x256c29b83128aef) (w 0x1dd438684c109e2 0x19402c805f0e4a 0x57c2bb87430a4a 0x102c37c86b90c92)))) (q (q (q (w 0x19fc1bc86fd03ea 0x17042ab807301fe 0x26942db82608627 0x1d0c29280650eea) (w 0x102c1bc86fd0aee 0x14c40de80ff0cfe 0xb8445d80010626 0x275407f867f07c2)) (q (w 0x104c19782688003 0x69c15c42699132 0x107430141a7859a 0x177c1e2899b0016) (w 0x1bf417088bb101a 0x4134853102be 0x17040ed89d506f2 0xc4e07f867f07c2))) (q (q (w 0xc4c0ac8237034d 0x170432180010012 0x13c2000c0ff13aa 0x69e0fa8921084e) (w 0x1be418e863913ad 0x17041f088990816 0x14c4296876903b6 0x1c9429587b9034e)) (q (w 0xbac205837f0a4a 0x3fc33f80010e02 0x188437c83790dfa 0x64ea8a0713aa) (w 0x118a0d3c3b307a1 0xecc1ea43138402 0xb418d802686f3 0x14c421486c486ff))))))) (q (q (q (q (q (q (w 0x14c0af80650b7a 0x1dd417088bb086a 0xbc4292861d0132 0xaec07f867b04ee) (w 0x17e416480d90242 0x10d600084ab13aa 0x57c29888a3134d 0x2a43a7801502ba)) (q (w 0x11b429287ed0eea 0xf8408a883105e2 0x19ec13c85f90576 0x36400084ab01fe) (w 0x22ea2abc9d50592 0x2642ab857785c2 0x275437d82df13aa 0x236a2abc0010956))) (q (q (w 0x17222dbc88908e6 0x27540e9809905c2 0x425584350bb6 0x1dca0e9c61d0aae) (w 0x2640e986f703ea 0x36415d81290c3a 0x12ac4ea85f90592 0x425586df0002)) (q (w 0x17e409486de83a7 0x26402985768aaf 0xf4a2bbc9d50c3a 0x1b1439e805109be) (w 0x42c0078065012a 0x26407380fb01fa 0xb2406c85570c3a 0xb2c166893f0062)))) (q (q (q (w 0x12ac21a85db13aa 0xc5c4d344df8002 0x13822e0c61d0132 0x2ec03286c514a6) (w 0x137c2e083a30752 0x15dc2de82e11176 0x149429684e30ed2 0x9e41d982f1002a)) (q (w 0x26407f867b0576 0xeb42ab861d0dbe 0x24fc21a85db03a6 0xb2406c82cb059a) (w 0x36600084ab13aa 0xa7420e84b70951 0x74c1d680d90df6 0xb3449f84350bb6))) (q (q (w 0x425589d50596 0x12ac4c189d481b3 0x276a0e9c9a50002 0x275416f809905c2) (w 0xb264d280010956 0x27820e9c2e103a5 0x188c04c88bb06ee 0x275416482df05c2)) (q (w 0xd02164c0010956 0x6e449f841d07ee 0x16f40a6803306ee 0x22ec08180530072) (w 0x1bec17083c5087e 0x9d413882790bb6 0x1904373826f04ee 0x36407f867b0d6a))))) (q (q (q (q (w 0x2754121800f00e6 0x26400084ab0592 0x134413486fa81b3 0x57c3ba871b0a62) (w 0xbd44dd85250a52 0x4a407f867b07c2 0x425585f90dbe 0x105207fc0990592)) (q (w 0x7d403686f70892 0x16f41bb80ff03d2 0x275c17588bb00a6 0x425589d50486) (w 0xb8416f80d90132 0x1cec498406d93aa 0x74c03683170e16 0xb54352406d93aa))) (q (q (w 0x425589d500da 0x1b61af86828003 0xec1d98a270d11 0x207c2b640d98926) (w 0x18a434280f281ff 0xf40e9c0130202 0x1d406a80d30552 0x14bc27584dd05e2)) (q (w 0x4643c1839b0aaa 0x18a40794243813a 0xaa401e80130202 0x42c03a80d501a6) (w 0x20c42cc84eb09ba 0x120424489e50936 0x90c1be830108fa 0x279c08c8001013a)))) (q (q (q (w 0x74a009c2dd05ca 0x35406980370552 0x208c04a8a090216 0x166427584dd00ea) (w 0x12244f2849b1062 0x220c1c2847d0902 0x1b408c80130076 0x288c17289e70002)) (q (w 0xf7204ec26f05ba 0x220c38180d5863a 0xf720e9c00101e7 0x5943c987a10826) (w 0xb5c04e83ad03a6 0x204ec2dd0002 0x9a604e82438a4e 0x594009c2830025))) (q (q (w 0x1b44f28a2304ae 0xb2616e826905ae 0xb8c04c87431401 0x120424d85990a5e) (w 0xe140e9847d075a 0x1b408c82830592 0x413489e505ae 0xb7451182e513ce)) (q (w 0xe1413583dc84d3 0x4009803b1106 0xb7451182eb04d2 0xeb40e981648027) (w 0xb5c036403b85ba 0xb744f2803b0026 0x252c42687928027 0x404e82690026)))))) (q (q (q (q (q (w 0x414780a68027 0x12bc345403b8026 0x2760368767023e 0x74e2d784af0b79) (w 0x1944a782698852 0x279c164c3dd00a6 0x26416e82e506bf 0xb7433243a985c6)) (q (w 0x125a1f0c2e30132 0x28021d2c591074a 0x14c0e943f78892 0x4e221ac377082b) (w 0x9bc06f84ed0e92 0x3641e3809311de 0x2541f0894f148a 0xd544f2801305ca))) (q (q (w 0x120416e88831152 0x41d4847f08f6 0x26206fc03b05ae 0xf844a74139886a) (w 0xb7417289e70272 0x188c0a1413985c6 0x126c1a4826f04da 0x1e1c07385911326)) (q (w 0x291406c839b0f06 0x279c09c83e1129e 0x12041aa89e505ca 0x95c23f837d08f6) (w 0xb7400083a91106 0x4e606f803b05ae 0x279452287f9008d 0xcc40b641438172)))) (q (q (q (w 0xe6c3c383a500ca 0x253c52280d9008e 0xb5c12b89e50286 0x3640d941438172) (w 0x50c1b38257148a 0x279c16b80df0272 0xec4f2801305ca 0x11ec24082dd1106)) (q (w 0x41d4847f06fa 0x4c16b809c8027 0x4e16e82e513ce 0x210201dc2db13cd) (w 0x12bc2fc409d86fa 0x45c01d40df8bd6 0x37c01dc12900da 0x82414b82fa8273))) (q (q (w 0x4e609c8a448287 0x4e417082d50311 0x6ce244847882db 0x50a068c0d10831) (w 0x4445124143826a 0x8260048a3c8223 0x4c2136c3e50ae9 0xbac096413188b6)) (q (w 0xe961de8a3e825b 0x268a023c493008d 0x256c444849b002e 0x1dc24343a9807a) (w 0x34c12f823f0726 0xedc04f827d0fb2 0x16442aa851b09ba 0xf44522423f8f0e))))) (q (q (q (q (w 0x2d419780268727 0x2d406e80cd030a 0x14b43b48392819b 0x74c17380990c96) (w 0x24c066813301b2 0x279400282eb02da 0xfda066c01313d2 0x14b43b4804f1032)) (q (w 0x291406c81d30c96 0x279400182eb0266 0x2d4002890f03b6 0x1da41d68392809f) (w 0xbc4049852d01c2 0x286424d43e18576 0x38409983ad042a 0x14a438d809301b6))) (q (q (w 0x26402781e905ea 0xa844e983e105ce 0xbac1ca816d019a 0x279413c80b5000a) (w 0xbc00982e113d2 0x18a4185826c809f 0xfa41cc849d058a 0x1e1c38d82f105ea)) (q (w 0x158c2ac855b0a5e 0x1f7c4a780df0726 0x322066c239089a 0x280452288bd0e86) (w 0x123423e837d019a 0x279413c80d9009e 0x27a41ca816d0002 0x13e17582e10026)))) (q (q (q (w 0xf544a783670c7d 0x1d0c29687690ace 0x21ca066c0050006 0x29a06dc489078a) (w 0x2640b680cd04de 0xf7406d8a0105ce 0x10e2066c0010f26 0x291406680db875a)) (q (w 0x4027879307ba 0x15641c9404f85c2 0xed439980cd8f0e 0x29141be89e91446) (w 0x5b4000848908fa 0x38600982e1009e 0x97a10ac27711dd 0x14bc28d82f1054a))) (q (q (w 0xdf41cd8555047e 0x291410a848108fa 0x9dc07089e502ca 0x119c0278a23013e) (w 0x27a41ca816d0002 0xd62027c01305c2 0x230426240e18766 0x8e6314862b042b)) (q (w 0x12bc3208215001d 0x7bc06442158472 0xa8616180de8473 0xd6637384af0d19) (w 0x1ad41c9c4af0d09 0xf961d988bc87c3 0xbd40e082390429 0xf841ac83e505e2)))))))) (q (q (q (q (q (q (q (w 0x85415088be842b 0xe2c07080a50156 0xecc13c800106fa 0x8e624088ee842b) (w 0x41d9821508fa 0x279413c804f02da 0x291400982e113d2 0xf1c4c9421585c2)) (q (w 0xf145228a23013e 0x3dc20987a1075a 0x11f41ee838b0292 0x13c10a87930912) (w 0x4c4f4816d0002 0x9f411c404f85c2 0x5b400089e508fa 0xdf41da801313d2))) (q (q (w 0x13c16d806c842b 0xb2404c404f85c2 0x146c44442a185b2 0x191c2aa823f055a) (w 0x4233821511b6 0x279c00989e902da 0x11f2164c493009e 0xecc0b680010b76)) (q (w 0x2a40b683b30472 0x4c4f4804f13ce 0x121211cc26f148a 0x11f451183c9078e) (w 0x8e44f284890536 0x279c52280a90002 0x5b400989e9009e 0x4150847a8473)))) (q (q (q (w 0x1052150c04f13ce 0x80c20a43e98286 0x12dc17d83e913a6 0xb6404c8001091a) (w 0x9f416443e993ce 0xecc15083e91446 0x291411c824313ca 0xb54027801313d2)) (q (w 0xb261d988ee8543 0x58a11cc2d50471 0x125c0e983ed00a6 0x120409a84fd04c6) (w 0x11f451184c900f6 0x85400c827304f6 0x3a41d4862906fa 0x20ec46d839d01d6))) (q (q (w 0x146c3c3871b10c6 0x158c2ac855b09d6 0x90c4f283b307a2 0x119c52280df0472) (w 0xf84150816d0002 0x27a402789e70152 0x29120b1c01305aa 0x2a40b6837d01c2)) (q (w 0x4c4f4804f13ce 0xe540b180d881c3 0x4ec11e87cc842b 0x5e403e803d0032) (w 0x97c46d839d0382 0x1e1c17a886304c2 0x164429784eb0a36 0x854418849b0b32))))) (q (q (q (q (w 0x9e4070847d0902 0xf841ac816d0002 0x279c054816300da 0x38600989e9009e) (w 0x36c05480cd0735 0x122423e83dd06fa 0x279c07089e50f26 0x5b4009800113d2)) (q (w 0xb2c49940cd809e 0x112c15c40db859a 0x103406d89090792 0x12243d0882107ba) (w 0x38606680010f26 0x188c10ac37712d5 0x19436589730afa 0x430f838b140e))) (q (q (w 0x5ca11cc0cd009e 0x6d408283ff0006 0xb7c3ab844b065e 0x4c48483c90572) (w 0xf7407084130912 0x41600080cd0f26 0x36c0c2832f07fd 0xf74209894b020a)) (q (w 0x411c879301c2 0x204436540e1819a 0xcd416f809900ca 0x65a082c0010ebe) (w 0x1964066402d805a 0x3843af804f0c3e 0x8541b141978002 0x1b2c18c82df0132)))) (q (q (q (w 0x33423f83dd032e 0x3843af804f0c3e 0xb2430940e18002 0x6d63e38606832f) (w 0x9b20cbc065032d 0xbd424e82c3058a 0x156c297871b05e2 0xecc0d389b10ac6)) (q (w 0x182c30086130bc6 0x85650383eb00ca 0x65a11cc0a9128d 0xb7c23d80990902) (w 0x5b4000821507ba 0x3840668163009e 0x65c32c81b4832f 0x3340b1804f0026))) (q (q (w 0x159c309419781c2 0x3344fa85b0842b 0x1e1c3a3423d82c6 0x69c1bb83b30ab2) (w 0x2a4070816d0d3e 0x65c34d80130cda 0x19f211ec23d02c6 0xffc22f815d096a)) (q (w 0x100c0cc892d0132 0x125c15c82df0632 0x120425b84b307ba 0xd241e5847d08fe) (w 0x8f40668001078e 0x156c38d856309aa 0x1e2c0b68675034e 0x65c33883950926)))))) (q (q (q (q (q (w 0x19c438580e10026 0xea2121c1970026 0x264c2aa86b10a36 0xf241e388db0f06) (w 0x126c240847d06fa 0xa8c0b6800108ce 0x90c13c80a9019a 0x2702136c0e1047a)) (q (w 0x21b41ce803d0032 0x1e1c17888631112 0x164429784eb0a36 0x4233826d0b32) (w 0x334151839502da 0x8f412182790152 0x5c03d426d81c2 0x256c44482c3007a))) (q (q (w 0x13ac28d82f110c6 0x1fc404c40178a5e 0x11fc1ee82df0852 0x334000870b078e) (w 0x9b6070826d0766 0x17c40d380170ac5 0x9e413686ad0d7e 0x4233823d0486)) (q (w 0x38406682a302da 0x158c0d34017832e 0x90e070816d047b 0x2941f683d90e9d) (w 0x52c1be839b0036 0x1204266847d0a72 0x1c6c24e849b02fe 0x69c2ac855b0f0e)))) (q (q (q (w 0x33415180010586 0x65c30a86010c0e 0xbd40e0851b0766 0x182c121852f05e2) (w 0x58c0708017036a 0x184c0b68013009e 0x5e02780170bc6 0x6e240838508f9)) (q (w 0x5c00a85910936 0x220a027c0010026 0x5c00a800107ba 0xe1446340cd8026) (w 0x138c0858095019a 0x5c00a816d009e 0x2552027c0010026 0x38608580cd812a))) (q (q (w 0x5b4160801b1061 0x40098017002a 0x5c07980148037 0xeb4079c0010026) (w 0xf04079404f809e 0x4c00b80150e0a 0x171a0a5c2eb0926 0x131c03b80d30782)) (q (w 0xeb4130825f02f2 0x1854300851b09ba 0x119c1708607019a 0x34c03b84c6819b) (w 0x98412f8a2302f2 0x18a44aa8095016e 0x3344f4835913ce 0x14bc26e851b05ea))))) (q (q (q (q (w 0x20c42cc82c3058a 0xeb4240801b0936 0x119c1c280f308fa 0x4c00b801502da) (w 0x6e0a5804f0002 0x178a027c2e101bd 0x126c2cc84eb01c2 0x3cc23e83ad0902)) (q (w 0x5c00a816d070a 0x13c0a580010026 0xddc3e0401b8036 0xf0438288ee809f) (w 0x124c0b682d50d3e 0x120407983ad0036 0x5c00a838508fa 0xd7a03bc0010026))) (q (q (w 0x1b416c809905b6 0x5400d888300ee 0x6e0008013002e 0x3cc17081050c3d) (w 0x541c2875f13ca 0x1de0008013002e 0x1ec41ff401b8036 0xbc2070c411019b)) (q (w 0xb54069869f0202 0x17d42eb852f09ba 0x126c4778599148a 0x2541d6807702da) (w 0x3cc00d83c112aa 0x541c2847d0902 0x6e0008013002e 0xb544f4827d1445)))) (q (q (q (w 0x1d7c1e0801b0e0a 0x541c280f300ee 0x4e0008013002e 0x175a00dca4d0d15) (w 0x1ea03bc1231456 0x6d430f40d38476 0x40619c866a81e7 0x19f435382790dfd)) (q (w 0x17440fc86a6820b 0x1a7c34d86a30d56 0x58e0c880268297 0x5b630b81ab0c3d) (w 0x29220bcc1fd145d 0x1b1c2e986cb13e2 0x8cc23e417f8d86 0xc2c1cc41978716))) (q (q (w 0x7e61c683cc8357 0x7f607b80f50c5d 0x185a121c9ef0d8d 0x19aa136c6790152) (w 0x20fc30242738ea2 0x9ee0d084ad05c6 0x2642db82e71251 0x156415e851b0f0e)) (q (w 0x159c04f82770ac6 0x28cc3498a210036 0xefc43383c50722 0x12b41d680010d06) (w 0x6e13d82730342 0x9ee03282db1251 0x6e00d82d90132 0x400d85491379))))))) (q (q (q (q (q (q (w 0x102c2568a4c8037 0x20744de8a370abe 0x10f451983370662 0x26741498403125e) (w 0x266c32984a104a2 0x946247801b0002 0xf7c00088fb11cd 0x15c0358a1c8527)) (q (w 0x26414989410396 0x207447389bd11fa 0xcc419f841d07be 0x9440008413066e) (w 0xa4e09489b08397 0x1a0a150c09f10f1 0x1aa2149c5eb0526 0xa4a15ec40b0b4a))) (q (q (w 0xa4e51982bd095a 0x6c253826f04f6 0x2644de81cb146e 0x94447381a504f7) (w 0x696000886f0002 0x69421b834704f5 0x412888e7088e 0x158c48e8a3284f7)) (q (w 0x19841c880a910b6 0x28ca15ec11507fe 0x2a442d85470e0e 0xaf4184831d0722) (w 0xb644948683022a 0x12b42f5827b05ce 0x72c51b801b0342 0xd1c4de834d0686)))) (q (q (q (w 0x239c22381a5086e 0x9ee139800104a2 0x2644de8293146d 0x10dc1a383df11fa) (w 0x239c223827b034a 0xa8215ec00104a2 0x1f6c5108a3306da 0x28dc00d8391057a)) (q (w 0x10dc1a389bd0396 0x9444738447034a 0xa8618482730002 0xe1c1d380bf0cb5) (w 0x6c150831f02a2 0x10dc1a389bd069a 0x23f404c8447034a 0x944473800107be))) (q (q (w 0x1e8c51942a184f6 0x41a389bd0686 0xa6c3a186a8857b 0x27c2388a210816) (w 0x1ff4130825d09de 0x151c2a0852f0a36 0xa844988391057a 0x28c447e809902be)) (q (w 0x6c139827b07be 0x10dc1a389bd146e 0x9444738447034a 0x196a13dc26f0002) (w 0x10dc1a389bd05ca 0x9ec17180990002 0x9444738447034a 0x72c00d84a70002))))) (q (q (q (q (w 0x26f414989fa834b 0x9460008437068e 0x28420bcc37302f1 0xd044de83d1062e) (w 0x14b41b3836d0ed2 0x28cc09782f5145e 0x4dc486427b9442 0x7d404c82e7035e)) (q (w 0x40d084ad04f6 0x28840978179143a 0x12cc12880bd1466 0x72c51b801b0942) (w 0xa6414e818504de 0x6940aa81910316 0x5e600d81cb094e 0x158c29785a305e9))) (q (q (w 0x7a451989c507a6 0x233c3d9836706f6 0x116c22180bd082e 0x6e000801b02f2) (w 0x14bc17a81e90f6d 0x95c097881f0ac6 0xefc0368a451446 0x1e841378867078a)) (q (w 0x105c00d894b08b6 0x1d7c1248932817b 0x281422941798366 0xe7c2858a510946) (w 0x1c342a9857f0732 0x62e18583ef0ae2 0x1b742fb81290abd 0xf5c0c586f10d46)))) (q (q (q (w 0xa2414a81ad11a2 0x20741be899f12f6 0xcdc198817909f6 0x208420189570826) (w 0x6c24487a10a9a 0x174c04f89928317 0x64622886bf0ce2 0x6961e888c9079d)) (q (w 0x1a7c2eb81210ad9 0x14bc2ac81a50bea 0x17620d2c5550f0e 0x6ac1cd8679013e) (w 0x6461e48191034a 0x20540bc837d078e 0x2f400d81570916 0x22c3aa417984de))) (q (q (w 0x6420d2c75f079a 0x234421581a506fa 0x5e44cf828d0532 0x152427d88d504de) (w 0x1f241e283bf0676 0x2f4223818b075a 0x5e621e801b0912 0x1e1c399826513d1)) (q (w 0x62e009881f0ab2 0x99c0c5895509f5 0x291406f803b0026 0x62e00d890902f2) (w 0x9941ff851713d1 0x1e842b1832f0a36 0xf7427d8413103e 0x62c1be81b31046)))))) (q (q (q (q (q (w 0x288c293826f04ce 0x37c01d80130432 0x6c4848179148a 0xe2c1ee81b28077) (w 0xa3c3d082350826 0x40c01d83c5014e 0x242405e81790026 0xa64169403b8036)) (q (w 0x12e44ce801b133e 0x4441728612814f 0x1da41e8868b0bea 0xeb4292852d09c6) (w 0xe72088c3bf09f6 0x14740bcc36d0306 0x15243c386a30d36 0x1a0c316855908b2))) (q (q (w 0x3fc353869900da 0x119c08882f10ada 0x13ec1d6826f0036 0x291c02440ff877e) (w 0x22fc2eb4049821e 0xa7c02480ff0ba2 0xcf4053815505a2 0x2f41d683c5066a)) (q (w 0x12e44ce826f0576 0x26c404c40a78076 0x288c40e82e3035a 0x3fe2ee85d10bae) (w 0xfbc229836b0af1 0x26418581f503ae 0x12bc40e82e3035a 0x1a2c52286e10dba)))) (q (q (q (w 0x1c343dc8769103e 0xbc4292852b0a5a 0x6c3d0840308ce 0x14743c381788223) (w 0xed440e8559035a 0x1a0c31686a3103e 0x1a9c34c869f00da 0xa7c02480ff0222)) (q (w 0x9bc15d80bd08ce 0xcfc19883370826 0x20844cf82d10372 0xec25c899d0912) (w 0x29c3d0895709f6 0x15ac1f740498036 0xf5c0d6851d123a 0x1b435188d1103a))) (q (q (w 0x1e8420186a70d3e 0x1ac1b840ff8036 0xf744c74111903a 0xf4a0bcc01b0026) (w 0x224c36e41118222 0x14b438687690222 0x100c07f82f10a4a 0x23441eb84fb0f42)) (q (w 0x3fe40e81ad0036 0x17d434f81250b71 0x43c5238111824e 0x124147817901fe) (w 0x9bc15d80bd12ae 0xcfc19883370826 0xb440ea81cf0f42 0x12240538821133e))))) (q (q (q (q (w 0xec00d84b9133a 0x12605484fa8077 0x6e00d803b0a4d 0xee353836d0d35) (w 0x22e046808b0ebd 0xe6446d890b04d9 0x2361cc89390736 0xeb41d9852109f5)) (q (w 0x2f62568608814f 0x1bea07fc22d0101 0x496352867b0fc6 0x376071825301b9) (w 0x4a093c4891041 0xb0434d41798432 0x49c4cf418b8be2 0x6960fa84548323))) (q (q (w 0x13120dcc1290dc9 0x9c413a879d0a66 0x75605289668397 0x75e000822b0025) (w 0x5ca116c3db04b5 0x78c1c2880104d6 0x103c3db83ff0f62 0x17420f1c335063a)) (q (w 0x8d62e285d70252 0x1a0a090c1210be9 0x3441d7425185be 0x146c49d825084a7) (w 0x158c12942518136 0x1c1433686ab04a2 0xe42c542518ba2 0x1d412f87d10906)))) (q (q (q (w 0x13ac26e851b0e36 0x26412985630ab6 0x1a64068809b04a2 0x1aac2e883bd0c5a) (w 0x18ba068c7050cda 0xe62128c0b30176 0xb7400d42538766 0xb5c172879684af)) (q (w 0xbc40f481d884b7 0xb940c441d985ea 0xdd41b0426585ae 0x24c0f04267868e) (w 0x64c00280b90676 0x4c114822f13a6 0x198c0b241938002 0x1c6c24e8165875a))) (q (q (w 0xa0c08c87430a52 0xb944f381931446 0x279416b806d0806 0x8bc3ef8a0104ae) (w 0x5920c9c0010026 0x4009822f04ae 0x59412d859c82cb 0xb5c0368a230506)) (q (w 0x8bc500825713ca 0x96e3ef80010026 0x280c12d828b0059 0xb8c04c819302e2) (w 0x8a411789d302ce 0xdfa016c0010026 0x47205cc1670172 0x5c450180b904b6))))))))) (q (q (q (q (q (q (q (q (w 0x8a44e9802d031e 0xb60008013045e 0x127408c89ed0b31 0x5c4172840313ce) (w 0x594141825b1406 0x279416b806d1446 0x2643ef8a0104ae 0x4009822f05c6)) (q (w 0x165419b863e8173 0x466002800302e2 0x59618d802f0681 0xd9c52280d902f5) (w 0x594500806d03ea 0xb8c04c82d70cc6 0x280c2028155083e 0x280412b89e50232))) (q (q (w 0xb405c82650fbe 0xb60008013045e 0x1a520b2c3c708f1 0x13ec0b284810b26) (w 0x280c1b083c1148a 0x1f7c500825713ca 0x4c11780b904ca 0xf74000802d075a)) (q (w 0x5ec52240b98232 0xb41d680b906ce 0x464501840504ca 0x2804171809903ea) (w 0x4c117806d13ca 0x1f7c12b82d70002 0x2e60fa817a805b 0x2016c86f0059)))) (q (q (q (w 0x21bc009411990de 0xb40a281190462 0x12bc453800e82cb 0x10da007c1490c56) (w 0xe2c1a3847d0966 0x59400782310026 0x46608c802d05ba 0x11a0b2c7870731)) (q (w 0xb44f28a4510a6 0x4641a482dd0036 0xee43a1402d90de 0x92c25b847c8233) (w 0x22641d0888082cf 0x175c25f86e482e3 0xb7c0d0418f8cea 0x6863fa80008327))) (q (q (w 0x26ac36482270001 0xc2c1d9839c8453 0x199c1148998845f 0xd4c22041b7836e) (w 0x64e0c981b68453 0x16fa0dbc27d04c1 0xdb43b6424b876e 0x153c2ac855c84af)) (q (w 0x195212dc4e509c6 0x1c12132c2d705c6 0x23c40c9426b85aa 0x9ee468819284db) (w 0x63a141c8830325 0x233436e86e1080a 0xb6c30c418f8dca 0xa2e23f81928513))))) (q (q (q (q (w 0x2412146c75f0325 0xefc329428f877e 0x4c3a680008527 0x64a14ac009000a) (w 0x12c35342999206 0xa763ca81928097 0x24ba150c2d50035 0x100430f42bd8902)) (q (w 0xbae1c2819285a7 0x64a115c22b0325 0x11ec0c94317891a 0xcbe23e8192863f) (w 0x64a19cc3db0325 0x11dc0c9433b8e9a 0x8de23382368683 0x64a1a9c4890325))) (q (q (w 0xe240c943598716 0x8ce119819286bf 0x64a118c2310325 0x119c1ef43618ff6) (w 0xdce44e819286d7 0x64a1bfc7210325 0x1c0c0c94385914a 0xe2e21181928713)) (q (w 0x64a1c6c88b0325 0x211c0c9424f849e 0xe563f781928723 0x64a1d4c7930325) (w 0x21dc0c943af8a42 0xee62338926876b 0x23aa1e5c9090325 0x119c24843d988ce)))) (q (q (q (w 0xf7e4a5819287b7 0x64a1f4c87d0325 0x255c0c943ed9102 0x10064ac819287ef) (w 0x64a205c9550325 0x15340c9430d861a 0xa1e1438192881b 0x64a10dc21b0325)) (q (w 0x16840c94415922e 0x107641781928833 0x28ca20fc46713b1 0xd540c9442388ce) (w 0x72623381c886ab 0x64a037c06f0325 0x26540c944358c62 0x6ce0d981928873))) (q (q (w 0x218221fc7a10325 0x23d40c9444188ce 0xd623380348897 0x7e2000c4670001) (w 0x22c0c941f988ce 0x6460c881928117 0x64a139c46704e5 0x29c0c94127824e)) (q (w 0x65e0cb8192814f 0x64a0f1c1e30325 0x8b40c9444d8a4e 0x11663e48192845b) (w 0x64a0b3c1670325 0x206c0c9417182e2 0x68623381a088b7 0x64a233c65f0325)))))) (q (q (q (q (q (w 0x26a42d84193938e 0x11e63a2869288ef 0xaf223dc2eb069d 0x45c30c42bd8576) (w 0x21bc4b7447d8bf2 0x19c41bb85ac88ff 0x120e303806500a6 0x19d2242c1290ce9)) (q (w 0x121433687d5022e 0x73c1a544858bd2 0x1172243c3cb0697 0x11da244c3f70802) (w 0xb242e5840906de 0x13a42f9448b8766 0x1174201848b0d3e 0x1fcc1ee881d142a))) (q (q (w 0x9e4401445d9142 0x230c04c81110592 0x5422e8375142a 0x26425d84810912) (w 0x8140ff81cf0222 0x112412c87b3040e 0x864170846a88bb 0x149400b8a450eea)) (q (w 0x96434f84e903b2 0x1b417087aa83b3 0x764164827908ee 0x254a0ecc2590132) (w 0x1bec257869705c2 0x12ec24081d90b86 0x74408880990fce 0x8140ff8941039e)))) (q (q (q (w 0x11240aa8159040e 0x112412c80150f66 0x121c224848908ba 0xdec32741118892) (w 0x4222801a839f 0x6a0e8c11106d6 0x14010821105c2 0xcd40ff825502e6)) (q (w 0x7444478925015a 0x73c0aa815904b2 0x44420f8449082e 0x2b41a583b8815b) (w 0x6e42ff40ad8222 0x4a434541118d56 0x226a0dcc6830bd6 0xcc27f41cf9142))) (q (q (w 0x1440e8c20f06f6 0x2b408980770012 0x7660c482d7090a 0x76430981d10245) (w 0xb5c24280ad00a2 0x74600481890226 0x76614882970015 0x184c091837b130d)) (q (w 0x6240878113041e 0x2c0ca80e483ff 0x1e7c16787b708be 0x2e0ec82fb0972) (w 0x65631e81170ac9 0x2c0ca80291219 0x121405681ff00ee 0x62408982d7041e))))) (q (q (q (q (w 0x2262005c1d1021e 0x1da0cac003063a 0x4bc0904077820e 0x48447b869e8243) (w 0x48c3094121846a 0x48403bc07705b6 0xb5408b84228247 0x4bc25685ea825f)) (q (w 0xb5405e812f85aa 0x4a42fb41d18312 0xed20ecc6dd0d46 0x219439683d70902) (w 0xe2403783090cf2 0x12ec043816683ff 0x120421e832f1292 0x1c14202872d05f2))) (q (q (w 0xf0433c80810ce2 0x19f40ff84590a92 0x1c341758823061e 0xf442ad871b0ab2) (w 0x6aa040c681090a 0x1e1c1b68079071e 0xa0c043840a80f3 0x23ba0d5c38d02cf)) (q (w 0xefc340867504d6 0x120424283ad0782 0x7fe1ee81ab076a 0x19f42d689a100d5) (w 0xf4a035c36d06de 0x19d4242806b0b0e 0xc241998671008a 0xebc1c4838b0c4e)))) (q (q (q (w 0xd841a1840103fe 0x6ac1418233049e 0x189c442804587ba 0xbac1df83af00de) (w 0x1ae0d582830466 0x7962b181e51045 0xebc1d6867507a2 0x3f407c83950c0e)) (q (w 0x3e60d582eb090a 0xeb41fe80810089 0xfdc1d788010046 0xbac03586750816) (w 0x22140ca804480d7 0xbac035862705be 0x1160d582830466 0x11602280e701f1))) (q (q (w 0xeb433a808113d1 0x1ae4278961077e 0x270c33a40818716 0x20ec27185590eb6) (w 0x3dc33586070bd2 0x12140428627110a 0x19c422d8095075e 0x1ac04086ef0bca)) (q (w 0x132c18340f985d6 0xf441b4806100b6 0x138c2a1855906b6 0x20ec2f4419589ce) (w 0x19432882df0cd6 0x19bc3128677032a 0x19c404a8309090a 0x1cc1a180810712))))))) (q (q (q (q (q (q (w 0x2fc30380b30b9a 0xd841a680450292 0x1ac1d7845b01f2 0x35402240818cea) (w 0x116040806b0712 0x60c035c01b0f15 0x54242866f0c4a 0x2061b6866b008a)) (q (w 0x9ec2ac878b02c9 0xd141828383123a 0x22ac020853d0a96 0x121433786250e0e) (w 0xdb42108045002a 0x1ac2b340d58672 0x19e406a87990ab2 0x1ae02284850102))) (q (q (w 0x20619c8443039d 0x3561a988670ec5 0x238c2d682010e7d 0x1e2c0c1836706de) (w 0x19f4040867901aa 0x1214337862500d6 0x11400a80a30cd6 0xf1c20e406b8cea)) (q (w 0x172c21e8481070a 0x1a0433a836d05f2 0xe5c242867d0436 0xc2c33c837f0806) (w 0x1ac1848045002a 0xc2c33c837f081e 0x11400a806b0612 0x3561dd86be80d7)))) (q (q (q (w 0x18aa07cc27905e1 0x3e20b2c0f501ee 0x6fc0d1419587ca 0x13c426a84688347) (w 0xf1c1b241ff880a 0x22406782078046 0x34430540cf805a 0x5140a4843a81a3)) (q (w 0x33c1d087e0841f 0x8d616f86848423 0x844067800105d5 0x8461738898819f) (w 0xc241d0839f0029 0x3a127c37d012a 0x33c044814505c2 0x2262a9824e801f))) (q (q (w 0x3e4b98207001d 0x6da067c3bf1229 0x2a438741b7813e 0x2a44364207822a) (w 0x3c505424f8d5e 0xb7c1f04255911a 0x183214bc42104d7 0xe4c167c06505c2)) (q (w 0xa5e35682970132 0x10441ba83190199 0x75c05683e3019b 0xa5c21083e10026) (w 0x94e12986ae852f 0x183217cc4b7065d 0x81c2f7430585ce 0xc8c39d42078d32))))) (q (q (q (q (w 0x238c35a430784aa 0x16cc100837b052e 0xb6434c434580aa 0xd960f482208697) (w 0x1aea1b4c27905ea 0x81c13782791372 0x81e34c82550d5e 0xeb43c283070d5d)) (q (w 0xb7c34280ed040e 0xbf434c85ef022a 0x81e16c83450d5a 0xc8e1a3832306b9) (w 0x1ab414b82670d69 0x81e103865700ca 0xa5c35a8339039d 0x12b414b86b50886))) (q (q (w 0x73c1708684839f 0x16ca0e7c2070c1a 0x1541b384030626 0x150c39c835b07de) (w 0xbf4054886d0aa2 0x1acc357830305fe 0x21bc3568305039e 0x81c200875a840f)) (q (w 0x1aea182c403052f 0x164424e83138036 0xfbc2f2870d075a 0xb7c18282eb052e) (w 0x1acc18182fd040e 0x81e11a84ad039e 0x77a11ac4ad0d09 0x77e34282ab06ca)))) (q (q (q (w 0xd6c14bc86f0d59 0xc1617f82fd06ce 0xc141c082cf0d59 0x9740ef85710a8a) (w 0xfd42b984d50a36 0x195c0af82fd0606 0x77e0e786b3040e 0x15c42a283050701)) (q (w 0xc0c17e815f07ea 0x195a103c1cf0d66 0x195a103c20705be 0x1ab416f82cf859e) (w 0x9e41894207840e 0x81c0ef834b060b 0x15c29f85b28627 0xbfc17e835b06ce))) (q (q (w 0xd1c450835c868b 0x1a6422183450d5a 0xfd42b88545060a 0x81c189865702be) (w 0x1acc18182fd03be 0x81e13581df839e 0x82c35d82790d31 0xdd420d846307be)) (q (w 0xf8c13782cf0d5a 0x75c10c80ad04ba 0xfd42b9851b0026 0x195c1c9815f0956) (w 0x1acc0ef86b5040e 0x73e18182fd039e 0x1a643a182e10311 0x106412941df8d6e)))))) (q (q (q (q (q (w 0xbfc17e87070d5a 0x1ac435d86b70602 0x1e643c3825f012a 0x81e10c81cf0eea) (w 0x9e4103852503bd 0x77e0e786990926 0xf7c21f83c5053d 0xd4c48981550826)) (q (w 0x75c12c81df0d76 0x73c00980010562 0x114c1a9881682ab 0x97421386bb04de) (w 0x146c2bf84f10e9e 0xfd42b9870d09aa 0xbf40aa86b302be 0x1adc34c81f50606))) (q (q (w 0x4c10c8001039e 0xbf43ee41558842 0x19414b41df8606 0x1ad4170860d0cae) (w 0x55616a865702aa 0x1514103c7070d61 0x1acc0ef82538ae2 0xbfc17e81ab0672)) (q (w 0x73c35b865704b2 0x12b40aa83930d6a 0x1ac20efc1550d0a 0xc0417e83990766) (w 0x150c10342978d5e 0x6c35d82970aa2 0x1adc17f82fd03be 0x1ad20efc155039e)))) (q (q (q (w 0x1ab40aa839310de 0x77e16f815583be 0xac61c5854907c2 0x6a167c2e702a9) (w 0x1ce443286bb05be 0xb3c306824f0aa2 0x55418182fd0562 0x93e0e786b70d66)) (q (w 0x93c11ac1df0469 0x1aec1298864849f 0xc0c17f82fd0036 0x1ab40e786b70d66) (w 0x81a0efc1df049e 0x1fd2103c2ff05fa 0x5bc288822d06b2 0x15442a182070d5a))) (q (q (w 0x1aec0d580b1052e 0x96419c82df0036 0x9ac0aa81cf0d6e 0x5560aa81df046a) (w 0x5be19c82df0355 0x73e0aa82e30cdd 0x1ab403282e50c19 0x195c0aa866f005a)) (q (w 0xdec2304155839e 0x26401689fe839f 0x11b447f41df85c6 0x46c103c8ef07a2) (w 0x1e6a08dc27d0136 0x21c42bd422d80ca 0x95c211423587ce 0x273c3ad8a350e86))))) (q (q (q (q (w 0x4043a988b10132 0x54c17382db021e 0x4437810d05ca 0x93e17084ad0036) (w 0x724433850d06d5 0x26c2129c01b0002 0x273c25684230372 0x2640a98253146a)) (q (w 0xb9c16d83250202 0x59400d81070c0a 0x93e25682e1049e 0x26ca129c3c71045) (w 0x404c826b90de 0x27cc08d4297895a 0xe1c3158845143e 0x28ec25688230846))) (q (q (w 0xa5c17182730036 0xac612784ad0c12 0x235c03482d5026d 0xb9e4ee8944859f) (w 0x5b60bf806502d9 0xcd417ec13700d1 0xac16742ff8e96 0x1cc446b8753108a)) (q (w 0x94c16f8099049e 0x94c3f4820f0562 0x83a129c0010562 0x196431a420f8fd2) (w 0x19416942b18a46 0x1bba0b6c17f02da 0xc3c09b818d066a 0xe1c4ae805105aa)))) (q (q (q (w 0x63646b82df0166 0xe8c19a833d00d1 0xdac16a831d026e 0xb7c04c88d7031a) (w 0xd1c15883870166 0xb841298001041e 0x46e1de811a831b 0x9cc3048a1f0846)) (q (w 0x30405f80b3041f 0x12b400d8a3b0c56 0x5b2060c253031a 0xcdc19a858d094e) (w 0x2364167813700ce 0x1e5c470805111ae 0xb5417f4067905a 0x31400283c9122a))) (q (q (w 0x26446b80bb003a 0x8c3f080c305be 0x4de00082530182 0x7417e837b00cd) (w 0x26446b80bb0042 0x8c3f080c305be 0xb54060800104a6 0xb54033416d859a)) (q (w 0x111c2218067859e 0x2ec010801d0186 0xb7c04c80230fc2 0x636060800104a6) (w 0x110403381a90571 0x5b417e84bb06f6 0x74062800505aa 0x26446b80bb0042)))))))) (q (q (q (q (q (q (w 0x8c3f080c305be 0x304000813704a6 0x83c51d401d831a 0x30c05d801d0036) (w 0x12b412980c1018a 0x5740748780803b 0x13140f384d7097a 0x70416181e903f6)) (q (w 0x108c12b80f905ea 0x9cc0a9811500c2 0x1ffc51a89cf0202 0xdac22182d905c6) (w 0xa5c0d780b1086e 0x741a680370c12 0x18a400d8a3b0002 0x55425685eb0d1a))) (q (q (w 0x108c4f982068047 0x287c091827304fa 0x93c05b82e5012a 0x12b400d8a3b0046) (w 0x26bc204812c8047 0xc741ff84030b4e 0xa4c506817306d6 0x92447088d902ae)) (q (w 0xae40e88099046e 0x12e417082df05ba 0xb54437843d0886 0x8c0d880fd086e) (w 0x740018009069a 0xd1c1b0401d8002 0x256c01e80d28047 0x13ac28d886304c6)))) (q (q (q (w 0x1f3c18f403782aa 0x57400983390896 0x1c6c12f82610432 0x116422d40678a2a) (w 0xca417583aa8163 0x18c02e84bc8183 0xc5c20e40d382aa 0x864240831e8247)) (q (w 0x97c3c4810a825b 0x55e0d386e0826f 0x5b604c82e10b4d 0xca4136417385be) (w 0x186a010c0c10042 0x3f42b040c185c2 0x3ec51a418d81f6 0x3d401685a6835f))) (q (q (w 0xa620e0c2e30132 0x55c37f4085810a 0x218c271801b0ab2 0x3ec07380850daa) (w 0x70433e80f50c36 0x45c3704085835e 0x21407dc5fb0c36 0x1c5c477408581ea)) (q (w 0x1bfc13e86ff0dc2 0x120407d801b0bba 0x2fc0598087065e 0x69a043c3590816) (w 0x17ec07d883b0e5e 0x2a437f86930dc2 0x3ee04386d50c36 0x19f435384790329))))) (q (q (q (q (w 0x3ec36a82db0dfe 0x6c33e80870dc2 0xb6c12c86a712fa 0x21e33e801b01f6) (w 0x1b8404883390025 0x8c41aa8005051a 0x5b2043c359010e 0xd6404382df0fea)) (q (w 0x10a442b40fb810a 0xd3c1ee82df0132 0xcec1ac828b01f6 0x2140028009010e) (w 0x126a002c08705c2 0x28d400240098e2a 0xd9c1e986e0810f 0x21bc047801281f7))) (q (q (w 0x5b400280850342 0x432002c08705be 0x2fc05840858266 0x2fe0af81b6810f) (w 0x130a0b6c155033d 0x554265419f82aa 0x7060aa878e835f 0x13020f3c1550979)) (q (w 0x55449b420782aa 0x8c60aa8886841f 0x135a01cc1550071 0x55409f424982aa) (w 0x1ee0aa807a827f 0x60a0bec15502f9 0x55403c418382aa 0x158c279832e80f3)))) (q (q (q (w 0xf408541558902 0x14bc27584dd02fa 0x17741e887d30ac6 0x31405d80cf0cfa) (w 0x1914374840b012a 0xebc1d6800505d6 0xb54353811f020e 0x5ca060c0c10dc2)) (q (w 0x6342b083cd0692 0x30600282eb0182 0x1a2a067c22304c5 0x7020b9c5eb022e) (w 0x1204418418d83ce 0x88e13c846e8383 0x9a127c8e104c9 0x9f42e94027867e))) (q (q (w 0xc6400f42538d96 0xa2e19c83ec84cb 0x47e341811f0c11 0x90e2ee82430495) (w 0xbcc17a82410301 0x8344df41818a4a 0x79e03081e68483 0x92125c9d10c11)) (q (w 0x45c405428d8672 0xe9a006c00d11d2 0x2cc097835f0782 0xcb4038429380ee) (w 0xe8c0a880d7009a 0xf041758855074e 0x80c17d8077025e 0x50c0068293021e)))))) (w 0x4d80ee 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917043),(2,16107331696),(3,98967590600839),(4,1400686012351053880),(5,16174530593),(6,810742502202261537),(7,14161666199),(9,1917106),(10,14362787926),(11,15704932439),(13,2039994),(14,1761395),(15,8892371093803142529206),(16,1058472920454586482),(17,1058464123824849010),(18,8560329705972183711912),(19,1049447575969775751),(22,1695927),(26,1121512317034635379),(27,71946777681972486200700469567958466566),(28,1823983689890258962),(29,8855365002463449587776),(31,747805852612901954708832616486),(33,1058472916629209118),(34,118209714733110),(35,1035928528602734689),(36,963872578529910807),(37,886437612163876186140134916160),(38,532372554500296430583170736159),(39,118211392708743),(51,127247965455200005283831830),(52,936836693155201160),(53,581888040229869106081342677015),(54,128655746875456),(55,127008090284146),(58,708186330525489717430808944659),(59,12953255969),(60,68623768606604394096035633998932336674),(61,34456525915544701768908806),(63,7969822201140747640968),(64,132506923622514),(65,36572404367797585294180384),(66,716157013416132753),(67,8671010164365583343730),(68,1932160251974828183),(69,136899600736370),(70,846820507706706249576388157522),(72,9150666050926625734753),(75,113647623771502378138214455),(76,1425454),(78,15237960912789815353375),(83,6862796847897752903769),(86,16174653495),(88,1058472920454709362),(92,279805884528870633537433624608),(94,102265185525790),(95,93696215596118192817561625),(96,1080982120619196528),(100,1302574),(101,963870386419859607),(102,132506654990505),(103,11437499269896189689875),(104,614076294640216613692354863168),(105,1751943688910815250),(106,963883580156223566),(108,8634040102381926948953),(109,124807254859944),(110,7969808679346279465096),(111,15704997916),(112,1085494517749563561),(121,9150449851754554531870),(124,11806461178467179749408),(125,1585399024256417824),(127,7626800098753644282063944331755574),(128,9150449853955188408377),(129,1121528264315601077),(130,9150666030035837517881),(136,136352327729185),(137,10604380193),(140,279803768576604373966018437152),(141,4464630033124864286745),(142,1499182),(143,7084387480703087362081),(144,12886147105),(145,1058472920119418994),(146,792356587177400500631468638240),(147,136903694557298),(149,12952657951),(150,124252666609715),(151,106110589870111),(152,136905372819534),(155,16926990841650492131721238),(156,15704997921),(159,247605841542286926641138581510),(161,869298093518168209),(162,94018043199622),(163,132506923581595),(164,124804368777350),(165,5030631862445306798845111413702688),(166,14905419600110310195234),(167,92918531571846),(169,113262180851790),(170,106695451740485815003176982),(171,12987588758330063642656),(173,194621209395299),(176,6715326495144419672203),(177,7305743912039919829127),(178,837756952268292154),(179,124259243548786),(182,264949393471234821048244518918),(183,8671010164367127076978),(184,38386042735230309766337391595998986354),(185,102258473967647),(186,1035927981531660455),(187,86867928686625),(188,1916979),(189,34155991763778153507848224),(190,29233222134314316329594321042099601097795785900042),(191,41210936217151951820151936521968410656),(192,8356649894051982899367662915436576),(193,155185875094005305429377127042839549837335),(196,12886196257),(197,927847081589579835),(198,30226244885662377158197254),(199,614090803521047506708350033967),(200,1121515066552057970),(201,1121515066619011186),(202,36573585103541737923993632),(203,134152969150578),(207,1787947744971800582),(208,115462613713011),(209,10994750418568285085706),(210,13577312604387119996975),(211,1585333595798167584),(213,1017931725769457778),(214,1121515068297052238),(215,1841990940500246534),(217,136904365981810),(218,7084369466306188484638),(219,11437526309087280939033),(220,105565598990369),(222,15503999015),(224,74051170959814380025741344),(227,279807093454649707523289243680),(228,74962293205220706565341299),(229,64473683330876377718920003313610309666),(231,132506990280849),(232,10604142625),(233,128655343878160),(234,11437373171306787553299),(235,15705006261),(236,126456722931745),(239,102266863247391),(240,7969822186296669536391),(241,1085494518353682546),(242,13024369705409696751642),(243,14351922692410371620874),(251,34155991763778151293124625),(252,963881381267652723),(254,864778550032515136),(255,20106906193156853304402915175497547814),(259,1769933346462318598),(260,1053955575052951699),(263,15089589791726120427526),(264,8523413684433464844422),(265,129206173802666),(266,106391301806169801298804766),(267,116012437070022),(269,1121525515335155826),(272,16175161520),(273,7626953570371634206016490975977494),(274,11289920813158069854226),(275,15772278929),(276,269902968788146322503121567778),(277,102816485367922),(278,594273485621062148359515922463),(279,103367622153040725921095702),(280,411077715827796721407849408258558233034758),(281,102816350888050),(282,2454441465010640245104871907622946),(283,819754100241612915),(284,103366957998188231465033759),(286,1945621565987807264),(287,849263441162063704976221536281),(288,1085494517749325969),(289,6937178365188563638535128731017271),(290,19647258430245742634549270),(292,14351814606019314769930),(293,837756398619541537),(295,927847088636805184),(296,7932964726946336424000),(297,9150512885651294593079),(298,127008090284239),(299,1445717609303105568),(301,86748064946293707244830742),(306,8892371093803142602934),(307,16175161551),(308,1053969320290762768),(309,1058448177617125423),(310,1058472919313989746),(313,102266796138550),(317,1121525514999611506),(321,124259243802738),(322,1581102),(323,1058472918307479666),(324,128655813328926),(325,71032915243979706371031154),(326,71032952232041246404968562),(327,136903627571369),(330,15705006227),(332,118207567519858),(334,1062978720179241074),(336,2040001),(346,1117005969567449119),(350,132506922688573),(355,247606446115881701997610811420),(356,4464634536726639345696),(371,69520835506141546326384679),(373,14430134386),(380,115461405950066),(387,15503909071),(390,124257364779122),(391,132506923491538),(392,1121528809910419486),(394,1468229558850871302),(395,16443154546),(399,134155586650226),(400,136353804386393),(401,1085496718316462287),(405,136355213410382),(407,134154512908402),(412,129208120270962),(413,842271545871089778),(416,124808731189362),(424,13245271208861257801798),(425,16712114290),(428,14161174642),(432,118211057238130),(434,16175161393),(436,96722957958226299228446752),(437,15436898419),(440,131955220938833),(441,1085496718316462194),(444,12987052816778589241376),(448,15772287183),(452,118761685827698),(456,1121520564580032626),(466,36574175444388092030746649),(468,136904365719666),(471,118761685311602),(474,134155586953330),(481,299615645461810701747874029590),(485,136905036890226),(492,1117022462577901683),(493,74962256307208068395270259),(494,15705358563),(497,98968060395688),(498,1445722007349682208),(500,1121511768487010418),(505,108202698242195238399959087),(507,15638126706),(508,132506655146153),(509,11437274089914821189654),(512,14430118002),(515,118211593429015),(516,9150512907648506642489),(517,14429634674),(518,136903694680178),(522,129208119771250),(526,1099007517198532722),(529,12483190880),(530,289712427268365146958739079202),(532,15503843473),(538,1042382087290659613793833115686),(540,136901077311602),(543,136904768684146),(546,1085496717980688557),(549,1058473471284396146),(550,16711614578),(552,113262583201825),(556,129208120189042),(557,118761685434482),(563,129754990026866),(564,130568453148416927244681254),(570,1396198901371297842),(573,8634044613675988369522),(574,1053929181337624609),(575,1058445978593837103),(577,941352388282204207),(578,12214255649),(586,1020099166546597742856454406176),(588,132506990731409),(591,15704998003),(593,963870386419859479),(594,14362001441),(600,217710953578554),(602,11142342363015744405542),(607,4464580488031405129753),(610,14315123789751604543522),(615,279805884750272098667825020966),(617,3514655),(618,3547439),(620,3449113),(621,3514649),(625,3383583),(628,1116998272918749241),(629,3547423),(631,108202661326189092844003375),(632,11142297321521979711530),(634,11031603344631304355874),(635,1860035030454681622),(636,3252579),(637,14362820694),(640,8855301933373747224606),(641,19647258394225192691089440),(643,3481903),(649,2892087),(650,3449143),(651,1396207697464320050),(653,3547447),(654,8486466157489234174016),(655,8855365002462174257199),(657,711649014735487006),(663,3547457),(666,16174997711),(674,3514703),(679,3449175),(681,3514711),(688,1080944184179867760),(691,12987016787981637378080),(695,1400676665629884454),(705,132506654736529),(706,3579028655864109285398),(709,222109201236019),(711,1445717610041311280),(717,26296202859679909463449626),(718,299615645461891771489036132384),(719,596758433233301074223644999712),(723,1080977170870698031),(725,1085496717980680366),(746,1116992767508553756),(752,710614156725252678529719926816),(755,2398324453952576544793),(766,12618009843414642122777),(785,13960339591),(791,864771402066083904),(795,1072087206259336866963938205728),(805,96718529974000387191210001),(812,12550004767),(814,8855364996965891448886),(820,1040455768535548038),(825,515041091276025262817923924104),(836,1117010367815032890),(840,31435871654542306642878486),(848,1040445877024604298),(862,279794095989347741577211330592),(898,1116998272919207993),(902,3383655),(905,1117019159009239136),(908,927841582420713503),(909,3449209),(914,3383599),(916,36574286124865180886564896),(919,2892063),(922,36573843430029008950460454),(923,131952066560054),(928,3023151),(929,11806425149669892284448),(930,1080969471201878075),(935,11437526296992653131814),(937,14430118038),(940,2629947),(941,132506923630800),(942,111607544397852),(944,132506923581642),(946,12952387614),(948,3514721),(949,2892097),(952,1040449725315760209),(953,3579064702805016444960),(954,3383607),(955,36574286156372784414244886),(956,1445722008624758840),(957,11843201539279130247199),(959,2810167),(960,16926990787607296603275286),(961,26599578134303431016529942),(963,3383639),(965,1117010367546597430),(966,2892119),(968,1053947876525031457),(971,105563720712225),(977,100949475365906288218857546),(978,968372336846889098),(980,13208413754460270542886),(982,1035929631336022183),(986,1035930179480633371),(988,3481969),(990,127007553347719),(993,1116998273120780461),(1002,106115086336030),(1003,127243907148985244444270679),(1006,13208332681418425950255),(1007,16174932103),(1011,132506923581610),(1012,118211057508499),(1013,1445686270402904086),(1014,19647258430258388293386262),(1018,129206710821018),(1019,571996609764109550677863374870),(1020,15503851727),(1022,3449191),(1026,968389382498336903),(1027,532377693136060106355676102720),(1028,105563787100214),(1030,34154552728566677006180377),(1033,151046518514938761147261861910),(1036,12987016787981636993041),(1041,14430126230),(1044,1080982122229792827),(1045,12281569311),(1051,29319698144468883111936022),(1052,29319698112917294823981078),(1054,1040449725517127830),(1056,15237406969485557424159),(1057,13577312604388730871887),(1058,14429659271),(1061,29319698004843549425926166),(1063,1777871),(1068,15772278865),(1073,10551929453568162258970),(1075,16175161561),(1079,1925327),(1082,129206576603275),(1085,48058970730734766980005920),(1087,98416425255046),(1090,129206710657163),(1092,11437373169657520209951),(1096,96718234826095207838384153),(1098,3579064702805016444957),(1099,8855364983771751915550),(1100,8523413684433464967302),(1103,127008157327526),(1107,129207784562858),(1111,1044962121573064870),(1113,100957481266335730660638790),(1116,15503999142),(1122,11806425149670160793647),(1125,10671095862),(1126,1035927976296177703),(1129,86871082917935),(1130,16712106168),(1131,113260302041135),(1132,113260301647919),(1133,12617969311018801094687),(1134,927843788423544859),(1136,927847086958313519),(1140,810742502202261534),(1142,1585320400450224145),(1145,1932106369059119136),(1155,1053944577050402863),(1164,8855473083357954695207),(1165,6715326496793754263686),(1166,1585329197751590944),(1167,13577348635934797389872),(1169,72844643617810174343331871),(1173,136905036882101),(1177,124806650757288),(1178,98967590600871),(1180,8486430102296889712670),(1186,8486430115490425069607),(1191,128656686399566),(1192,9150620988537844391975),(1197,11437373169657520111647),(1198,129207784399021),(1199,113256140496927),(1201,11806425149670160719904),(1204,279794095952431733781381193750),(1207,927841589400092719),(1209,1695883),(1212,1396207697397170198),(1214,131948912058401),(1218,1022632166377712273343293677590),(1224,1589895470011703334),(1225,61056435924611024069853206),(1232,1085466478256726161),(1238,7600770207383070752815),(1239,34156139337725794375295008),(1240,34155733428283682287116320),(1242,927843781712404511),(1243,62266763985044668414427183),(1245,240186664156269352916145717279),(1252,113643491624268673533354039),(1255,105565599457344),(1263,927794854787031071),(1265,124807523311784),(1266,136355146842232),(1267,128655343992862),(1268,128655344189494),(1273,9150422813660022513722),(1275,106394622792125097779666976),(1276,927847080649941023),(1278,1035941170838364191),(1280,131957100331120),(1281,128658297012326),(1283,1531950),(1287,1117005966950203423),(1289,11806740428032691372064),(1293,102264246001680),(1297,128655343943704),(1300,8486466127797655748697),(1302,1035941174596911151),(1308,1117024663345430617),(1309,136351925076083),(1313,927843787483856927),(1314,15704997984),(1317,1085462078800461854),(1319,131953677172766),(1323,1121530462131118290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2404a83c30c2d 0x12b41c4845b00de 0xb5c242826f0782 0x80c17d829b0c3e) (w 0xb5412582d90132 0x1dc0a1800d021e 0x186a038c04d0c26 0x340268071015a)) (q (w 0x1dc16b84850286 0xc41e0807e809b 0x1c623e86de8063 0x43c03b80310019) (w 0x134168804d05ee 0xcbc12680e4801b 0xf0418b82eb0066 0x34148812f0063))) (q (q (w 0xc2026c10f00ee 0xa44087804d017a 0x44c16a8077001a 0xc6090800d85b6) (w 0x1a2a026c00d0311 0x4543044077823e 0xb8c24240d78bd6 0x2cc14c40e58132)) (q (w 0xc405b840a8167 0xc425681b88063 0x35c4e74031801a 0xc40c440d7895a) (w 0x8dc15c400d801a 0x34170804c8063 0x13616d8070801b 0x13435281290bf1)))) (q (q (q (w 0xb5c16a81aa809b 0x2012038c3dd0002 0xf0403741138176 0x98a038c0710002) (w 0xc540af80130432 0x14dc16c809900ca 0xf400c807d040e 0x1e1c431839b073a)) (q (w 0x158c2ac84eb0a36 0x2a4026864107a2 0xb5c33d80710da6 0x103200cc2db0c32) (w 0x1b4c1d986fb0536 0x641d6800100e2 0xf440aa82c88033 0x19ec04d828880e3))) (q (q (w 0x1f600c85db05ae 0x9f400982191095 0x1bec03e8115877a 0x19ec00c85db0542) (w 0x10fa00cc04d05ae 0x34434f407d8826 0x47e1b3859e81a3 0x20da094c2bf05e5)) (q (w 0x19c2ad412f8306 0x156428d89848287 0x88c1cd41518ac6 0x55638d85150a9e) (w 0x136c269852502f9 0x80e292836882fb 0x1562103c55b034d 0x73a038c071013a))))) (q (q (q (q (w 0x1ac338409d8402 0x69c365406b8152 0x6bc2b441cf923a 0x16c12441af82b6) (w 0x2a405884fa80b7 0xda43384223812a 0x166a11bc69b0d96 0x213c132424984f2)) (q (w 0x20ac343424d86ea 0xeb412a868884cb 0xdb40c084568513 0x14a415480f88303) (w 0xa462f080670216 0x24d40cc84470539 0xa1c0ae8169096a 0x108c4768a1a82d3))) (q (q (w 0x12b4521428782a6 0xa5e22184988527 0x3a40f342938526 0x16c2c241e781d6) (w 0xb0c0fd84c503ce 0x16e07c82f5058a 0x19ac08085eb04ae 0x1a5c314868d03be)) (q (w 0x1a4c343868b06da 0x15fc0c041df8526 0x77e25681de8303 0x4040358067040d) (w 0xdcc27d82650cd6 0x79e345869703be 0x88c0a1c14306f1 0x5bc335810109f6)))) (q (q (q (w 0xdb44da809905c6 0x1a5c34581e70d26 0xaa4431416f83be 0x79e29484e501f2) (w 0x202103c27900ce 0x3b42ff429383be 0x149409481808533 0xdb414c85848253)) (q (w 0x5440ab41818dfe 0x6ac27d867d020a 0x3e42f441058672 0x158c07682a90a5e) (w 0x4141b685671072 0x6ac27d81810766 0x6ac27d806b0672 0x77c19c82931056))) (q (q (w 0x79c27d410582de 0x13a40d5822300ce 0x414372882b0cea 0x4160ef833902de) (w 0x149439281691171 0x264363818b1426 0xce4343808105c6 0xa420a8c1df020a)) (q (w 0x6ac11184fb0766 0x1b1c0a886710812 0x1a1c36586bf0102 0x21bc0ef8339020a) (w 0x2040a8c9cf020b 0x5be083824e82d3 0x25e41364181820a 0x158c18482ad0a36)))))) (q (q (q (q (q (w 0xecc1bc88371072 0x19b40d5822309f6 0xec0a883390302 0x1a7c355868302d2) (w 0x14a2082c86f020a 0x41c0c4415180ce 0x1a2a082c10502d3 0x1bfa0c0c697034e)) (q (w 0x20e7c1a7039e 0xdd43fc41df820a 0x88e08289e483cf 0x93e082882b129d) (w 0xc7420081e3003d 0x16bc1008582803f 0x4da02ac68700aa 0x37c10c809501da))) (q (q (w 0x11413c80130816 0x78e0548206826f 0x4de09b84fb13d2 0x4140ef822300aa) (w 0x102c27d4055849e 0x41c02a82e88403 0xeb40374055849e 0x156c04a806680df)) (q (w 0x19ac03785670816 0x2a40a1406f8202 0x1a4c1b6806f09f6 0x77c343866b0202) (w 0x4dc02a824f0446 0x414127822303be 0x1e4202ac105148a 0x154037c077095e)))) (q (q (q (w 0x191202ac105020e 0x15203bc13b096a 0x1f7c43f4137805a 0x93209dc9730816) (w 0x69a0a1c055026e 0x1c605483b300e2 0x81e054825b10c5 0x5741e8851304c1)) (q (w 0x20f404a83f7115e 0x11417583ad04f2 0x4144f4424d84aa 0x16444e4424f826e) (w 0xbd41bc8775089e 0x864294855b1112 0x78c349801300ce 0x13ec12780a904f2))) (q (q (w 0x4dc02a8105049a 0x29140a181df0446 0x41c082806f020a 0x154082806c80ab) (w 0x1a1c491822080ab 0x12b402a836b0392 0xd1c3b0406f8002 0x4037805506d6)) (q (w 0x19ac080805a80df 0xdb42f5825704ca 0x18a43468a3b0d0e 0x12b4437806f0d26) (w 0x8a202dc0010846 0xbb448f8457038a 0x1be202827f0502 0xf7202dc05b139d))))) (q (q (q (q (w 0x4de02281ab06d2 0x11a0a1c02d04c9 0x1840cf40c5818a 0x108401184b10d0e) (w 0x3a406281ab07ba 0x102c34585eb01d6 0x20da011c62901ce 0x3ae1d9836d0212)) (q (w 0x13ec34b80710d15 0x8c0a181010cd6 0x8e02d80550d2e 0x17e2038c0c50815) (w 0x29c3b981e90442 0xaa407684af008e 0x31607685ff0bea 0x3aa0e2c02d0569))) (q (q (w 0x1ed446e85fb0616 0x3b403884fb020e 0xb407681c50bea 0x8c02d8055018a) (w 0x254054820080e3 0x17542f487ed018b 0x3b415682a900e2 0x3e2011c05b0046)) (q (w 0x10d4294407184ae 0xcc43ad40eb8e86 0x716409824481f3 0x62c3b980a7008d) (w 0x253c11081e911b2 0xb8c04c80650d96 0x16c0a18107005a 0x2114048418b80aa)))) (q (q (q (w 0x26403288d902fe 0x77e016810705c6 0x1ee4292806f05e5 0xaba037c4e709c6) (w 0xafc0cd89630eb2 0xe4287814d044a 0xa04037810b0146 0x244053859d04fe)) (q (w 0xb8c04c81f511b2 0x1b1c36186c10c66 0x77c27d882b0d96 0x12bc083802d04b2) (w 0x8c02a818b0286 0x27404c402d80b6 0x27942218065141e 0x8bc33a406f86ae))) (q (q (w 0xd5c1b4806b0cf2 0x4dc27d84e50a9e 0x15402d84e30a4a 0x2914054822e813b) (w 0x13ec04e8a0313d2 0x138c2a78525026e 0x27602d805509ca 0x13ec051c2eb061d)) (q (w 0xd5c02d806b0287 0x27a40d58048829b 0x42c0a6804987ba 0x16c02a806f013a) (w 0x1b2a037c02d0046 0x8da04ec9e504ce 0x864124414d84ce 0x13ec0a6801313d2))))))) (q (q (q (q (q (q (w 0x15402d809d026e 0x13ec133806a813b 0x12409bc0950816 0x27429284e30216) (w 0x8c02d805500de 0x2544114049805a 0x247204ec10b00df 0xbac37f86e503ca)) (q (w 0x1a2c48e8692829b 0x15642058095038a 0x2720c5c04504f2 0xbac0a6818b09c6) (w 0x1240e786e4813b 0x42c271855906ae 0x159c378414d8046 0x7120c5c3b3045e))) (q (q (w 0x62c345867509d2 0x138c2a78559029a 0x13ec035810b09ca 0x8c02a8357013a) (w 0x126024805b005a 0x9e4343806f0389 0x276175804510de 0x1a1c204806b0389)) (q (w 0xde2035c05b0ce2 0x21bc035414d90b2 0x124195809d09f6 0x12602d802d0046) (w 0x86413c859b09f5 0x279400989e90356 0x8c016804907ba 0x264a011c05b00aa)))) (q (q (q (w 0x17b2016c10b01ce 0x5ba024c68301da 0x8bc0a1406b8046 0x4dc08584e50a9e) (w 0x1a8c355804900d6 0x1a6c34f805b00aa 0xc24025406b8046 0x2540d583ab07ae)) (q (w 0x1c3404c810b05c6 0x158c2ac88e109d6 0x12408382eb123a 0x15434d86a700b6) (w 0x20e2025c0230d56 0x13ea04ec3b30306 0xec024809d0096 0x18b402d869b00d6))) (q (q (w 0x15435186ab0d06 0x1b443780230d3e 0x1f5a011c1690046 0xecc2bf858100f2) (w 0x9d40fd82f48093 0x15600d80228097 0xbac1a983bf14ad 0xb5c095867080b7)) (q (w 0x1e6095815280d7 0x64522409d818a 0xcc091807e826f 0xdf41378253026a) (w 0x20e43c1878106e2 0xecc45c815d11ba 0x2040d584fb08b2 0x1b2c35f894f0672))))) (q (q (q (q (w 0xb5c03c809d0256 0xce035801b020e 0x62016c72f0059 0x21bc09b4019895e) (w 0x1e6019806b895e 0x1e402984290b5d 0xce01982d90132 0xb200cc0191489)) (q (w 0xb61a3814d0766 0xce420783f90519 0x13602686de80f3 0x41c03289df11b1) (w 0xb6404c806b0066 0x2512019c03302e6 0x7b409f406b80ca 0x6ba03fc4f103e2))) (q (q (w 0x1943ae409d8282 0x15ba091c42106c2 0x1b2c04e8263080a 0x17c2d386c3128a) (w 0xa62095c10700ca 0x48c27d812b005a 0xab407680e70036 0x12b407880ef0212)) (q (w 0x21bc46c402d8842 0xb6083802d01db 0x2512062c4ad0189 0x1fa077c919123a) (w 0x169c15586c30d82 0x98c032805f00b2 0x139428a810701de 0x138c2ac84e70a0e)))) (q (q (q (w 0x1fe04c886f0216 0x17c02c821f0139 0x2334389826307e2 0x1fc25686dd0dc2) (w 0x42c27285150ffa 0x108416b802d018a 0xcc16c80990032 0x89c38c402d8036)) (q (w 0x10143c581f70b5a 0x19d433e8681008a 0x12b400d802d0cf2 0xcc16b82d90132) (w 0x21bc2f8402d8032 0xb6404c811700ca 0x2640768019005a 0xb6083801905b2))) (q (q (w 0x8144f184671265 0x110c2d582210416 0x6416c84ad00ff 0x8ec03d402d805a) (w 0x57c02f826304c2 0x146c085803d807a 0x41c135407b89d6 0x27601682d90132)) (q (w 0x2a403d85630301 0xf7400081ab09f6 0x1a3c16c8099013a 0xb5c016866b0066) (w 0x1a2c083824b0036 0x21bc4f3402d805a 0x26616d802d0067 0x27601682db0179)))))) (q (q (q (q (q (w 0x31648e89910355 0x13ec49c83b3025d 0x2dc4fb40ed818a 0x101407640ef8816) (w 0xb5c30786090c02 0x225c30d80430c2e 0x6c30f40ed805a 0x10c30b815f01da)) (q (w 0x3b60168613005a 0x1d9407682d900fd 0xb6c4f3802d05b6 0x1f5404c802d013a) (w 0x2f203fc02d05ae 0xc2c0974099805a 0x3b620284be813b 0x2fe05f84050bb9))) (q (q (w 0x19a2078c0bd0085 0x76c0ba41078292 0x42e0ed82e88213 0x9208bc1db0f59) (w 0x76c44c402583b6 0x4ae0ed81c88247 0x5c2097c1db0b55 0x76c03c413583b6)) (q (w 0x4de00684a480f3 0xfcc39a83510469 0x115c0e1828502be 0x24e444b80491086) (w 0x1854300886f0c1e 0x101409b83b30842 0x26430b861f0c36 0x26603f802d0c26)))) (q (q (q (w 0x6c04c800b00fd 0xb6c01686090032 0xb44f3802d01e2 0xb43ea400b85b6) (w 0xf3a005c00b05ae 0x101424e85970ed2 0x1c416085e28033 0x225c00c83b3026e)) (q (w 0x182430d886f0c1e 0x182c30b861f0c26 0x964005802301e6 0x2c01180bc805b) (w 0x182c0bb861280e3 0x2660d3801480ff 0x14b43b486130146 0xb4038807f06d2))) (q (q (w 0x8c30f860b04b2 0x2c4e7402d8016 0x1a1c0dc887a80e3 0x9e4005868b0d26) (w 0x21bc01684ad00e2 0x4ac064407f9476 0x1fe016836b00fe 0x1a0a078c0c90059)) (q (w 0x2c12c810101d6 0x3ae0af8697080a 0x31434e83b30139 0xec34d840502be) (w 0x18b4351869f0d4e 0x31612c800b0d06 0x3ac27882ab0d79 0x149439281f502be))))) (q (q (q (q (w 0x2474361412b8e86 0x1d0c29687690256 0x4fe078886f00fe 0x1a4c41480c31045) (w 0x90a061c0050ac2 0x2fe37880bf0efe 0x2fc014813300d1 0x27439a836706e2)) (q (w 0x29c06180150616 0x191434982790ac2 0x96448c86f1000a 0x65400a40298d8e) (w 0x3dc1a683610e8a 0x2c09f86930052 0x1fc0628279005a 0xa612c80f110de))) (q (q (w 0xa436e812b0dc1 0x21bc03f80c504f2 0x67c29d402981e2 0x146c2a288b303aa) (w 0x18c2b9857106a2 0x57c26787a90082 0xec34d851d080a 0x18b4351869f0d4e)) (q (w 0x1d3a020c00b0d06 0x1a1c4628069854a 0x1664185852f0a36 0x10140af89c90e6a) (w 0x76205fc3b304f2 0x2fc4be40c38016 0x3409b80410186 0x108443780f10052)))) (q (q (q (w 0xd441d8818c817f 0x1cd405280ab00ba 0x1c4c185869107e6 0x1b7437088cd0d7e) (w 0x9e405f863b0db6 0xa400681370082 0x3c4437842104b2 0x18dc2b1891c801b)) (q (w 0x7d437a86cb0d2e 0x44400586ab0dfe 0x21bc078800d0dca 0x47c1bc400d8016) (w 0x1da40d340298766 0x5427785710083 0x1a7c133869b0146 0x96400586a30d56))) (q (q (w 0x3c409783d700fe 0x99c00640a5801a 0x3403f80a28157 0x1b7427786be817f) (w 0x2ac05f80150052 0x1494296870d0ed2 0x110c12c836904f2 0x34078812f07ae)) (q (w 0x15cc27740bf814a 0x28c0f480150c6e 0x1bd413386cb0442 0x96405280bf0d2e) (w 0x3c409783d700fe 0x9c0fe407f801a 0x4343ad80f90212 0x254110837b041a)))))))) (q (q (q (q (q (q (q (w 0x154c02b822f0b62 0x99c34d84ef0ae2 0x2c35186ab0d3e 0x4bc1eb802d04b2) (w 0x4dc087800d01e2 0xaf424d402780fe 0x1c34297859105de 0x7a422884ef0ae6)) (q (w 0x30c1108279026e 0xf5c09b800b0766 0x1a4177402d825e 0x15cc0f4852f0a36) (w 0x233435f84ef0442 0x2ac016868b0dba 0x4bc1eb825904f2 0x1fc09b800d01e2))) (q (q (w 0x2c03f8111004e 0x9e09580c8801b 0x1c3413084070fb9 0x11a2016c15f0eea) (w 0x15e20287430a5e 0x1822034c00b0215 0x2c470407f8192 0x75406981ca814b)) (q (w 0x3600d800c8157 0x12b4005810500fd 0x1dac01440bf801a 0xda2062c0150187) (w 0x1dc400a40c38186 0xa240a6834707aa 0x1a5c34582570d0e 0x1a4c3a1852d0ed2)))) (q (q (q (w 0x2fc12c86830202 0x2fe256800b001a 0x2fc069c00b0371 0xa5c14340bf895a) (w 0xda4191852d0ed2 0xda40628697001a 0x1a5c080868b0886 0x2fc256800b04b2)) (q (w 0x12b4069407180e2 0xe843fb407180e2 0x2dc14589f30b9e 0x9640588087012a) (w 0xce400581050086 0x2fe34b800d00e2 0x2c08280c90085 0x53a062c071001a))) (q (q (w 0xc7c3de8875011e 0x12041b38025083a 0x126c1ea86870806 0x1c6c3b481191392) (w 0x14a429680150d12 0x1a4c3458743017e 0x96400586830202 0x1c419c80c5025e)) (q (w 0x21c09a408f801a 0x21e19c80210162 0xc7c45c82190a2d 0x1ca42b184810a36) (w 0x21bc34d803b0ace 0xecc19c812f0d4e 0x31404380150d3e 0x1c400581050086))))) (q (q (q (q (w 0x842058c259001a 0xbe071802f0666 0x2d41ce83090245 0x26dc01740bf812a) (w 0x159c2ac8787017e 0x9bc382886f0d36 0x1a9c34f83b30162 0x116400a8339025e)) (q (w 0x41402180c5010e 0x1c412c800d0016 0xa9415585028163 0x1462069c1f50d7a) (w 0x70418f40418082 0x1043a78219054a 0x57406986e11472 0x5419c812f1172))) (q (q (w 0x41402180c5010e 0x96400680710016 0x23e0588279011e 0x1bfc34b81bd01a5) (w 0x340388339025e 0x2c600586ab018a 0x1c943ba815d0155 0x21bc20481291172)) (q (w 0x1bfc37281f50162 0x1a5c355864d0dda 0x21c00a83eb011e 0x4bc00581050086) (w 0x3403880c50672 0x464343408784b2 0x4b424d408f8d26 0x156c28d871b04ba)))) (q (q (q (w 0x2fc01740ab8ac6 0x1564055878704de 0x22e40ae83cf0242 0x414021886f0076) (w 0xce4062812f021e 0x1c412c800d08b2 0x4dc005869f0766 0x61c012402f810e)) (q (w 0x9619c833f0896 0xbe005802f0d55 0x3743e181851269 0x22428c403b81c6) (w 0x2d4130828b0246 0x57401d8095015e 0x43c00581050086 0x31419c8025010e))) (q (q (w 0x22e412c800d00e2 0x48400680710672 0x21c22c800b04f2 0x4440178071001a) (w 0x129a006c0870016 0x32012c3c50826 0x154304400d8036 0x7d4092402f8016)) (q (w 0x3424f403b8dee 0x6c011807e80e3 0x156c077407f8016 0x2543d2806712e6) (w 0x279400980710816 0x212043c01b001a 0x288c2d787bd02ca 0x27c047881906ce)))))) (q (q (q (q (q (w 0x54344809506f2 0x14b404380670ed2 0x18243a1868f0a52 0x8c34b810101d6) (w 0x1a4c03f800d04b2 0x1c4345800b0d06 0x22612b896280ff 0xaec1e5843d135d)) (q (w 0x6c03f40898112 0x9a03fc00b0372 0x280c4f38279009a 0x1b44f28a01095e) (w 0x8c038807f001a 0x3d435040278016 0x288c1b381d3010a 0x25404f83791032))) (q (q (w 0x253c033876912e6 0xec08c85290a5a 0x21c00a80d90192 0x12bc4f38279009a) (w 0x1b44f28a451402 0x9640058023004e 0x9e038807f001a 0x184c30d80890c1d)) (q (w 0x6c013403b8c16 0x2c006806c804f 0x8c00689e6809b 0x1b606480678016) (w 0x57c00a80410e9d 0x9641ee8a030356 0x127c522806d009a 0x10600680130432)))) (q (q (q (w 0x9a2038c1950099 0xf94325407f801a 0x9c09d801500fe 0x4c522806d009a) (w 0x964006849f0082 0x2dc08a8a2280ff 0x127c033840b012a 0x160c0134067801a)) (q (w 0x14b43b48180804f 0x13401381e905ea 0x1b403f8687120e 0x96400a804d04f2) (w 0x34522804100ce 0x19c00a80710582 0x3412c8a4501be 0x9e00689e5009a))) (q (q (w 0x36013800d0271 0x9e0ce81eb09e1 0x181a006c01b0019 0x2c011800d023a) (w 0x392020c01b0192 0x2c02a404d801a 0x1b600689e880cf 0xca038c00d04e5)) (q (w 0x1b2019c00b0046 0xce01982e510de 0xca020c0690081 0x2c40440338036) (w 0x4740204069801a 0x1fe01980a500db 0x5ea017c4ad005d 0x187c0488405014e))))) (q (q (q (q (w 0x186c019860f06da 0x10c0fa803b0c2e 0x1fc02a861b0c26 0x2c036802f0082) (w 0x19c4f3402f8066 0x106064802f805e 0xbc02ac2e500e1 0xb94006804480cf)) (q (w 0x1e2a036c067005e 0x197433c809d0112 0x19b433586250ce2 0x19c019800d0016) (w 0xb9403684fb0082 0xb940174071805e 0x34044867080ff 0x1a401740858066))) (q (q (w 0x57415384b480d3 0x1c94297844b12c6 0x12542b1840313d2 0x1e2c34085670172) (w 0x3433586710cba 0x1b4038803300ce 0x1fc020806903ea 0x1a4033808480db)) (q (w 0xbc172806d0082 0x232c017800d0e6e 0x279a017c00d005e 0x122020c0bd0086) (w 0x1340fa845701ae 0xbc09b8613112e 0xcc307860b0c02 0x8c30f8617080a)))) (q (q (q (w 0x35c02140338016 0x8c4f3802f0016 0x121417280330016 0x293a019c00d005e) (w 0xbc242800b0046 0x184a017c033001a 0xba019c0650f46 0x29c44a402f8036)) (q (w 0x8840f48613008e 0x187c01780bd13ce 0x178c160800d0c0e 0x2c01186090c16) (w 0x6c00580230082 0x2252020c0550047 0x1e2c4f4822103d2 0xb0433a802f008a))) (q (q (w 0x19ac005866d0bd2 0x8c1728041001a 0x36151800b8036 0x2a00dc22b0015) (w 0x6a400540238596 0x1060d8800a805f 0x2a023c33b0015 0xae4005404981fa)) (q (w 0x15616e800a809b 0x2a033ca070015 0xadc005406985c2 0x1c616a800a80db) (w 0x2a03fc2b30015 0xb3400540858466 0x22600684b0810f 0x2a047c3910015))))))) (q (q (q (q (q (q (w 0x221400540919256 0xfe006803e813b 0x2a04fc3e90015 0x3416340a5861a) (w 0x2ae104800a814f 0x2a057c0db0015 0x111400540b192ba 0x2de006823e816b)) (q (w 0x2a05ec1d70015 0xa5400540bf832e 0x32600681a2818b 0xda069c7e90015) (w 0x3040054037801a 0x35e32c800a8183 0xf2005c0310015 0x3403d4031801a))) (q (q (w 0x3cc1d98018801b 0x186c30b861f112e 0x1bd411c86ca8033 0x2343c583b30c3e) (w 0x184204403d802a 0x2a428d895b006e 0x18607f867c806f 0xbe203dc77b05e1)) (q (w 0x21140a2408d86b2 0x26bc0bf40d983f2 0x36402780d111b2 0x10403380d3028a) (w 0x73c3c6803c809f 0x13c00a886f11b2 0x10bc1e681d106fa 0x1fc03383d9087a)))) (q (q (q (w 0x46c2ee403d80e2 0xf6421780d90dc2 0x186c33e80050dfe 0xf6020807f007a) (w 0x1fc1ec81cd07b5 0x21bc46b403d807a 0xf60008067007a 0x7d425a84f105cd)) (q (w 0x3464708066809f 0x1d0c069c0650811 0x229c02787250a4a 0xdac453896f06d6) (w 0x6d40af81fe809f 0x13c30b86070c3e 0x1c445380d103ea 0x169c1b5803d00ce))) (q (q (w 0xdac01e8067114e 0x1c445388e0809f 0x3661b5803d00ce 0x5420489bb0d7d) (w 0x229c00e81dd00ca 0x13c1b5803d00e2 0x25bc03380d903ea 0x19c1b5803d114e)) (q (w 0x6d40af8056809f 0x13c30b86070c3e 0x169c033807101b2 0xf4033836b114e) (w 0xf603881890002 0x2e00580730461 0xfe0dd84f5007d 0x2384027c86f0001))))) (q (q (q (q (w 0x174a02bc06700e2 0x19443781ad078a 0x1ce033815f101a 0x1c4039804f13f9) (w 0x19c02b8001007a 0x19c027896e80e7 0xd0c019407380e6 0x543fa83cd0c1e)) (q (w 0x9bc2e3828f006a 0x151429287431122 0x13c447485090e4a 0x401e8199005e) (w 0x181c30b805703ea 0x184a017c06700e6 0x13c42848769123a 0x1f72019c06703ea))) (q (q (w 0x1af429284710e1a 0x32201ac15f0e86 0x2a01ec1bf09ea 0x71c2c482bb09aa) (w 0x184c44b803d034a 0xcc01a827104ea 0x17403180151272 0xbc453860f003a)) (q (w 0x185430b860702be 0x15c0fa80730c02 0x19c1b580010956 0x3c3a981f88017) (w 0x169c0d083470702 0x40058067000a 0x874138825c800b 0x1c40c480048017)))) (q (q (q (w 0x110c03f83d8800b 0x41b5802f8fce 0xcc03281308067 0xba019c00100ce) (w 0x405a80330622 0x33a002c36b000a 0x21bc361402f8142 0xce30b806700ca)) (q (w 0x1c942928065046d 0x66404884f100e2 0x19c3f3844304ce 0x80c30540578002) (w 0x66427880710e4a 0x19c02b8a4b0fce 0x6b202bc00102b2 0x1afc4dd8409078a))) (q (q (w 0x1b1c34d880d0ba6 0x194437801500e2 0x19c0af8001003a 0x10f44d7861280c7) (w 0x182c01a80f30122 0x54038860f1272 0x18c30d801d10de 0x4019806700ae)) (q (w 0x2002c36b000a 0x21bc28f40338442 0x4019807100ca 0xce00281e900ce) (w 0xcc03882210a01 0x4033800503d2 0x1423f8066800b 0x8c2002c1d10002)))))) (q (q (q (q (q (w 0x7d4025800b005e 0x2514360863312c6 0x19402f85a711c2 0x138c28a85070a4a) (w 0x5443184e509ce 0x1c443780e700ce 0x741b58005028e 0x12d401f89628017)) (q (w 0x1152017c1f50096 0xd9c21e84f10e82 0x229c1c084330332 0xf42c74033868e) (w 0xbe0fa84b5005e 0x225c01788f30a11 0xd413a82710c26 0x7402e80151272))) (q (q (w 0x186c0fa80330c1e 0x57c038860b028e 0x2c30086150c2e 0x1084002836b00ce) (w 0x18b2002c06708fe 0x2005c13d00ee 0xa43094005800a 0x1c430583230c22)) (q (w 0x126446940298886 0x14b43b480290c1e 0xc4452580f306d2 0x182c03380ad0886) (w 0xa6002800100e2 0xde2017c3ad0429 0x942e34033912e 0x184a012c26f04ee)))) (q (q (q (w 0x1d0c29687690066 0x184430580f30c3e 0xa430d8071003a 0x26c4305403380ce) (w 0xcc46c802500e2 0x14038860b0c1e 0x21bc03380290c36 0x126446b40258002)) (q (w 0x4221800500ce 0x5541d986be800b 0xbd400a85290152 0x147c3658409003a) (w 0x94038806511c2 0x2102014c067000a 0x22444b4852508e6 0xeb41e280a90ba6))) (q (q (w 0x169c00e81ad002a 0x14014806511c2 0x13c012807100ce 0x764b78066800b) (w 0x6000886f000a 0x6dc1db827d0011 0x602a8000800b 0x40a004c0650359)) (q (w 0x1de417a40258046 0x1c40c480008053 0xce218804c8003 0xd64a283fb0ba5) (w 0x132000c0690001 0x2741a683410426 0x9ec05f81490082 0x19a01ec00106a6))))) (q (q (q (q (w 0x1240a4403f91ae 0x413d803d0116 0xf341a0804c807b 0xd4c25d842b085a) (w 0x10e419a86728083 0x21c057819100a2 0x401580410046 0xeb411640038006)) (q (w 0xd4c46a829f024e 0x27c3cb80670076 0xf2400140238002 0x9ec01f803d0046) (w 0xf2402640038002 0x12ec00d809f085a 0x103409380af053e 0xa00dc27b06a6))) (q (q (w 0x402a801b10ce 0x59c04680328007 0x102c04e80c710fe 0x6e00082eb06c2) (w 0x25401a8065005d 0x42058045075e 0x14b43b4877500ce 0x840a587430a4a)) (q (w 0xc38280670036 0x6e00080c10f2e 0x6c000891b0815 0x56c0168a2c8037) (w 0xbac022808909f2 0x1d0c292800100ce 0x30400d80210296 0xc38284210002)))) (q (q (q (w 0x25ba00dc0670f2e 0xc241ce8555006e 0x10c20a812302ba 0x5400080670672) (w 0x5fc08c85a68047 0x1e5c382814b031e 0x19424e86ca8057 0xc241ce87870b22)) (q (w 0x5ac225826d0806 0x8c05280b1000e 0xc8401583390086 0x19c00d80150946) (w 0x1e5c00187050002 0x6e00080a2800f 0x17f2011c0010101 0x181c49c861f016e))) (q (q (w 0x167a015c5c70c26 0x1942da86cb06f6 0x8c470802b00a6 0x110c00d80150642) (w 0x40338797000e 0xe02a80030e0a 0x1e2e982770ce1 0x19c436581510e85)) (q (w 0x19c06880d70d8e 0x25a2011c0010086 0x454365402b82f2 0x174c338809b00b6) (w 0xb600080d70d7e 0x16d436389a10b05 0x14c0158017017a 0x128c06b85d30ce2))))))))) (q (q (q (q (q (q (w 0x19c001802d002a 0x582016c0d10f2e 0xbe205847b0156 0x1c04d878101ce) (w 0x35c2e98671128a 0x1e5c03380030002 0x5f2019c02d01a2 0xd428c877500b2)) (q (w 0x174c338800701aa 0x128c06b86c10c66 0x1e5c033802d0066 0x1b4017400781a2) (w 0xb600180010026 0x186c05681151495 0x181c01684a30056 0x34400385c70c26))) (q (q (w 0x15403380030f2e 0x1e437800380d2 0x1a8c355815f01d9 0xae2e8866d0d4e) (w 0xe3c03a80390b15 0xa430b85d90736 0x9844a8815f1452 0x1364005806104be)) (q (w 0x1c943ba87870e36 0x1d0c292852909c6 0x1c1401584a303ea 0x30c30f400b802a) (w 0xa622186070c26 0xed2016c3070005 0x1c01683dd06a6 0x166424e402f8002)))) (q (q (q (w 0x26c0068405077a 0x19b434f86a30d56 0x1c14033860b0ba2 0x208a019c00100aa) (w 0x114175877508ea 0x1d0c00985250432 0x15438280670066 0x304016802f0002)) (q (w 0xc29a8001000e 0x61444f8126805b 0xc02a844d053e 0xbe0038001004a) (w 0x19b434f81150d55 0x3ea019c0550ba2 0x1da429283630e86 0x97c19385190eea))) (q (q (w 0x400b8219008e 0x1a0201ac97300ce 0x173433e8675074a 0x54019803500ce) (w 0xbc38280070946 0xbe0018055005a 0x113408b8163053d 0xea44b980470636)) (q (w 0xf740658067004a 0xc02a802f000e 0x1092012c02d0002 0x7bc46d838f048e) (w 0xedc05b800503d6 0x1bfc48c85e700f6 0x19f42ee86e90c8a 0x1c14015800b0c36))))) (q (q (q (q (w 0x54033802f004a 0x160008055005a 0x400b87df008d 0x1c002801512e6) (w 0x1e5c016800300aa 0x86a001c07100d2 0x11a002c00100aa 0xbac1418021013a)) (q (w 0x8a003c0010672 0x4021806701a6 0x2c054896e8017 0x4021806710de) (w 0x19a003c007002a 0x14003800100f2 0x111c1e5400580aa 0x64c0938191015e))) (q (q (w 0x9ec1e280030002 0x26ea003c0030002 0x169c033400b80d6 0x1e02a8006802f) (w 0x27403383af1359 0x2cc1e0800105d6 0x2a010c0030002 0x236406881f501a6)) (q (w 0x184a011c01500ce 0x5400b80230032 0x25bc00380050042 0x2a00bc86f00ce) (w 0x27e406b840906ca 0x5c00d801500ce 0x19c4af8005000e 0x182c0798028800b)))) (q (q (q (w 0x5c00d8015000a 0x99c033896f000e 0x218a002c055002e 0x142428a84d30062) (w 0x2a400080670a0a 0x160c48004800f 0xc00083c500f9 0x10fc19b82168017)) (q (w 0x663f582f4802f 0xc03383c50011 0xf1418d80168013 0x40018973008e) (w 0x41d481b30012 0x26002800b07ba 0xf140f0826f0d79 0x21400785230126))) (q (q (w 0xea40d989730432 0x23c30580030076 0x57c000800507ba 0x3e30d80670c2e) (w 0x2c00780ad0621 0x1a6a004c0090c0e 0x102c12880d712e6 0x13da005c0030002)) (q (w 0x69c29c8559062a 0xecc31685ed041e 0x25cc3178011040e 0x2a41d980650d36) (w 0xfac062800b002a 0x2e34f86ab00ce 0x6402389730811 0x7d404a80bb01ae)))))) (q (q (q (q (q (w 0x403380c10816 0x62007c2190006 0x4c10c81f501a6 0x35c36340178152) (w 0x170a00bc067002e 0x9e402987bd06ee 0x5c4b98035020e 0x19c00780150152)) (q (w 0x240058013018a 0x120c3de400b800a 0x25bc4b980c5020e 0x2e005800500ce) (w 0x7a007c1f50031 0xdec12040178002 0x7e1ba80e08037 0xf8c00d80cd11ad))) (q (q (w 0x140338013017a 0x25ba010c00b015a 0x84005806703ce 0x25cc12888068017) (w 0xbac00180d70d36 0x251435e40218002 0x8e03380d70812 0xdec012c4b308c9)) (q (w 0x1ddc46b81e90806 0x10244a286cb0032 0xed4240806700ca 0xf7400082830432) (w 0x4175806f000a 0xa401180c08053 0x59c14180210432 0x1400483dd0002)))) (q (q (q (w 0x44c02340218016 0xbac141802112e6 0x2c1ee80030002 0x3411e4003800a) (w 0x1a7c35586a3001b 0x86054800100ce 0x1b0c365800d0d7d 0x2a4000806700ca)) (q (w 0x29c074816c801b 0x9c25a886312c6 0x1dd400384d30a4a 0x98c13a82710a32) (w 0x1bec37f89510d7a 0x19c37686f50c9a 0x1e00982190152 0x14640fa876902ad))) (q (q (w 0x1c13c88890032 0x4c10c80a900ce 0x4c02380110fbe 0x8400689730002) (w 0x2c0028003002a 0x1e00e80038012 0x19c05c83670c45 0x19e43408675080a)) (q (w 0x4c02380450f16 0x19f2006c9730002 0x4c023800d0fbe 0x2433680050016) (w 0x1c4b980010006 0x186c04a800e8007 0x403380170816 0x6c46b40078c0e))))) (q (q (q (w 0x46430d80ad11d2 0x2e1d980670c1e 0x57438d809707fd 0x363a186bd0a52) (w 0x186c056801f11d1 0x25cc2918327001a 0x19c00380150016 0x92003c2190c0e)) (q (w 0x120404a87770806 0x417583b51046 0x1da42d4837b0132 0x14640f481f30c36) (w 0x57c3a780830d7a 0x86400383dd0c2e 0x19c00980bd018a 0x3cc30580050c0e))) (q (w 0x2400186130c3e 0x1c4034818900aa 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h7 h59 h61 h95 h97 h109 h110 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1218,(R (R Z2646 u119 119) u123 123),Z3961⟩,⟨(R u65 Z440 65),Z1412,Z2965,Z4048⟩,⟨Z677,(R u34 (R u1 Z1668 1) 34),Z3524,Z4165⟩,⟨(R u18 Z985 18),Z2080,Z3828,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2700,Z3981⟩,⟨Z524,Z1442,(R (R Z3118 u123 123) u128 128),Z4071⟩,⟨Z789,(R u100 Z1782 100),Z3602,Z789⟩,⟨Z1046,Z2211,Z3875,Z1046⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1299 18),(R Z2778 u62 62),Z4007⟩,⟨Z554,Z1503,Z3319,Z4106⟩,⟨(R u18 (R u1 Z840 1) 18),(R u100 Z1850 100),Z3683,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1087 18),(R u100 Z2258 100),Z3915,(R u18 Z1087 18)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1366 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z615,(R u127 (R u95 Z1595 95) 127),Z3452,(R Z4137 u112 112)⟩,⟨Z938,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3763,Z938⟩,⟨(R u95 Z1157 95),(R (R Z2539 u97 97) u114 114),Z3938,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1225,(R Z2670 u36 36),Z3965⟩,⟨(R u65 Z447 65),Z1424,(R u126 Z2992 126),Z4054⟩,⟨(R u7 Z735 7),Z1746,Z3542,(R u7 Z735 7)⟩,⟨(R u82 Z1000 82),Z2106,Z3832,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,Z1265,(R u61 Z2718 61),Z3985⟩,⟨Z531,(R u61 Z1457 61),(R Z3123 u128 128),Z4076⟩,⟨Z793,Z1792,Z3616,Z793⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3897,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R u126 Z2794 126),Z4011⟩,⟨Z560,(R u126 Z1530 126),Z3325,Z4111⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),Z3703,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),(R u110 (R u109 Z2309 109) 110),Z3921,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u95 Z1372 95),(R u61 Z2917 61),Z4032⟩,⟨Z619,(R u95 Z1600 95),Z3465,Z4145⟩,⟨Z952,Z2013,Z3774,Z952⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),(R Z3944 u78 78),Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1229,Z2680,Z3970⟩,⟨Z455,Z1432,(R (R Z3015 u106 106) u114 114),Z4060⟩,⟨Z778,Z1766,Z3561,Z778⟩,⟨(R u82 Z1010 82),(R u34 Z2132 34),Z3858,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,Z1277,Z2745,Z3991⟩,⟨Z541,(R u95 Z1474 95),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4085 u112 112)⟩,⟨Z797,(R u100 (R u98 Z1828 98) 100),Z3620,Z797⟩,⟨Z1069,Z2226,Z3903,Z1069⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R u82 Z1325 82),(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z565,(R u126 Z1541 126),Z3335,Z4118⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3721,(R u82 Z902 82)⟩,⟨(R u82 Z1114 82),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3925,(R u82 Z1114 82)⟩⟩,⟨⟨Z405,Z1395,(R u61 Z2930 61),Z4038⟩,⟨Z632,(R (R Z1629 u31 31) u64 64),Z3491,Z4154⟩,⟨Z963,Z2021,Z3791,Z963⟩,⟨Z1189,(R (R Z2616 u55 55) u59 59),(R Z3949 u78 78),Z1189⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1235,Z2691,Z3976⟩,⟨Z516,Z1438,(R (R Z3093 u59 59) u64 64),Z4065⟩,⟨Z783,(R u100 Z1778 100),Z3578,Z783⟩,⟨Z1023,(R (R Z2191 u47 47) u59 59),Z3864,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1288,(R Z2751 u125 125),Z3996⟩,⟨Z546,(R Z1498 u125 125),(R u126 (R u110 Z3223 110) 126),Z4097⟩,⟨(R (R Z827 u78 78) u112 112),(R u100 (R u98 Z1838 98) 100),Z3651,(R (R Z827 u78 78) u112 112)⟩,⟨Z1076,Z2236,(R Z3909 u112 112),Z1076⟩⟩,⟨⟨(R u7 Z314 7),Z1341,Z2897,Z4022⟩,⟨Z604,(R u127 (R u95 Z1588 95) 127),Z3434,Z4122⟩,⟨(R u82 Z910 82),(R u7 Z1965 7),Z3758,(R u82 Z910 82)⟩,⟨Z1126,Z2513,Z3934,Z1126⟩⟩,⟨⟨(R u1 Z421 1),Z1401,(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨(R u109 Z660 109),(R u95 Z1637 95),Z3498,Z4159⟩,⟨(R u18 Z971 18),Z2047,Z3813,(R u18 Z971 18)⟩,⟨Z1197,(R (R Z2641 u119 119) u123 123),(R Z3956 u78 78),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,Z2647,Z3962⟩,⟨(R u65 Z441 65),Z1413,Z2968,Z4050⟩,⟨(R Z694 u46 46),(R u34 (R u1 Z1669 1) 34),Z3536,(R Z694 u46 46)⟩,⟨(R u82 Z997 82),(R Z2089 u45 45),Z3829,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1251,(R u61 Z2705 61),Z3982⟩,⟨Z525,Z1447,(R (R Z3119 u123 123) u128 128),Z4073⟩,⟨Z790,Z1789,Z3613,Z790⟩,⟨Z1048,(R (R Z2217 u111 111) u123 123),Z3881,Z1048⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1303 18),(R u126 Z2781 126),Z4008⟩,⟨Z556,Z1512,Z3321,Z4108⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z3684,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1089 18),Z2259,Z3916,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z319 7),(R (R Z1367 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨Z616,(R u127 (R u95 Z1597 95) 127),Z3460,(R Z4138 u112 112)⟩,⟨Z940,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3764,Z940⟩,⟨(R u95 Z1160 95),(R u34 (R u18 Z2551 18) 34),(R Z3940 u78 78),(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1226,(R Z2671 u36 36),Z3966⟩,⟨(R u65 Z449 65),Z1428,Z2995,(R Z4056 u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,Z3543,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1007 82),(R u109 Z2109 109),Z3848,(R u82 Z1007 82)⟩⟩,⟨⟨(R u100 Z174 100),Z1268,Z2732,Z3986⟩,⟨Z532,(R u61 Z1465 61),(R u63 (R u61 Z3135 61) 63),Z4077⟩,⟨Z794,(R Z1798 u97 97),Z3617,Z794⟩,⟨Z1059,(R (R Z2222 u111 111) u123 123),Z3900,Z1059⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R (R Z2802 u102 102) u114 114),Z4012⟩,⟨Z561,(R u126 Z1533 126),Z3327,Z4112⟩,⟨(R u18 Z894 18),Z1894,Z3706,(R u18 Z894 18)⟩,⟨(R u82 Z1108 82),(R u110 (R u109 Z2311 109) 110),Z3922,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z402 u71 71),(R u95 Z1384 95),(R u61 Z2918 61),Z4034⟩,⟨Z620,Z1606,Z3467,Z4147⟩,⟨Z953,Z2014,Z3784,Z953⟩,⟨Z1184,Z2594,(R Z3945 u78 78),Z1184⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1230,(R u100 Z2681 100),(R Z3972 u112 112)⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),Z1433,Z3071,Z4061⟩,⟨Z779,(R Z1768 u36 36),Z3572,Z779⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3860,(R u82 Z1011 82)⟩⟩,⟨⟨(R u100 Z185 100),Z1280,(R (R Z2747 u119 119) u125 125),Z3993⟩,⟨Z542,(R u95 Z1475 95),(R u126 (R u110 Z3220 110) 126),Z4091⟩,⟨Z808,(R u100 (R u98 Z1829 98) 100),Z3632,Z808⟩,⟨Z1070,Z2229,Z3904,Z1070⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1328 82),(R (R Z2881 u55 55) u64 64),Z4018⟩,⟨Z588,(R Z1547 u78 78),Z3337,Z4119⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3722,(R u82 Z903 82)⟩,⟨(R u82 Z1115 82),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3928,(R u82 Z1115 82)⟩⟩,⟨⟨Z406,Z1398,(R u61 Z2931 61),Z4039⟩,⟨(R Z643 u45 45),(R (R Z1630 u31 31) u64 64),Z3493,Z4155⟩,⟨Z964,Z2031,Z3792,Z964⟩,⟨Z1190,(R (R Z2619 u55 55) u59 59),(R Z3950 u78 78),Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R u100 Z2692 100),Z3977⟩,⟨Z518,Z1439,(R (R Z3094 u59 59) u64 64),Z4067⟩,⟨Z784,(R u100 Z1779 100),Z3579,Z784⟩,⟨Z1025,(R (R Z2193 u47 47) u59 59),Z3866,Z1025⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1290 18),(R (R Z2752 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z547,Z1500,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),(R u100 (R u98 Z1839 98) 100),Z3665,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),Z2239,Z3912,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z315 7),Z1349,Z2898,Z4023⟩,⟨Z612,(R u127 (R u95 Z1589 95) 127),Z3437,(R Z4133 u112 112)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1979 u47 47) u55 55),Z3760,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1129,Z2525,Z3935,Z1129⟩⟩,⟨⟨(R u1 Z423 1),Z1403,(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨(R u109 Z663 109),(R Z1658 u128 128),Z3500,Z4160⟩,⟨(R u18 Z981 18),(R u100 Z2056 100),Z3817,(R u18 Z981 18)⟩,⟨Z1200,(R (R Z2642 u119 119) u123 123),(R Z3957 u78 78),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2652,Z3963⟩,⟨(R u65 Z443 65),Z1415,Z2969,Z4051⟩,⟨(R Z695 u46 46),(R u34 Z1723 34),Z3539,(R Z695 u46 46)⟩,⟨(R u82 Z998 82),(R u109 Z2102 109),Z3830,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1259,(R u61 Z2708 61),Z3983⟩,⟨Z528,(R u61 Z1454 61),(R (R Z3120 u123 123) u128 128),Z4074⟩,⟨Z791,Z1790,Z3614,Z791⟩,⟨Z1053,(R Z2218 u111 111),Z3895,Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1305 18),Z2783,Z4009⟩,⟨Z558,Z1514,Z3323,Z4109⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1877 u45 45),Z3686,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1094 18),(R u100 Z2269 100),(R Z3918 u78 78),(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z320 7),(R u95 Z1368 95),(R Z2911 u128 128),Z4030⟩,⟨Z617,(R u127 (R u95 Z1598 95) 127),Z3463,(R Z4139 u112 112)⟩,⟨Z950,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3769,Z950⟩,⟨(R u95 Z1166 95),(R u34 (R u18 Z2557 18) 34),(R Z3942 u78 78),(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2678,Z3967⟩,⟨(R u65 Z450 65),Z1429,(R u126 Z2998 126),Z4057⟩,⟨(R (R Z772 u71 71) u111 111),Z1764,Z3559,(R (R Z772 u71 71) u111 111)⟩,⟨(R u82 Z1008 82),(R (R Z2114 u97 97) u106 106),Z3849,(R u82 Z1008 82)⟩⟩,⟨⟨Z175,Z1271,Z2733,Z3987⟩,⟨Z534,(R u61 Z1466 61),(R u63 (R u61 Z3137 61) 63),Z4079⟩,⟨Z795,(R u100 (R u98 Z1826 98) 100),Z3618,Z795⟩,⟨Z1064,Z2223,Z3901,Z1064⟩⟩,⟨⟨Z276,(R u82 Z1322 82),Z2859,Z4013⟩,⟨Z563,(R u126 Z1535 126),Z3328,(R Z4115 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1898 109),Z3716,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1109 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3923,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1391 u123 123),(R u61 Z2919 61),Z4035⟩,⟨Z621,Z1617,Z3488,Z4149⟩,⟨Z961,Z2019,Z3787,Z961⟩,⟨Z1186,Z2604,(R Z3946 u78 78),Z1186⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1232,Z2682,Z3973⟩,⟨Z512,Z1436,Z3091,Z4062⟩,⟨Z780,(R Z1769 u36 36),Z3575,Z780⟩,⟨(R u82 Z1012 82),Z2170,Z3861,(R u82 Z1012 82)⟩⟩,⟨⟨(R u100 Z187 100),Z1282,(R (R Z2748 u119 119) u125 125),Z3994⟩,⟨Z543,(R u95 Z1484 95),(R u126 Z3221 126),Z4093⟩,⟨Z820,(R u100 (R u98 Z1836 98) 100),Z3641,Z820⟩,⟨Z1072,Z2230,Z3906,Z1072⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1329 82),(R (R Z2883 u55 55) u64 64),Z4019⟩,⟨Z590,(R u127 (R u95 Z1583 95) 127),Z3339,Z4120⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3724,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R (R Z2460 u47 47) u64 64),Z3929,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1399,Z2946,(R Z4041 u112 112)⟩,⟨(R u109 Z657 109),(R (R Z1631 u31 31) u64 64),Z3495,Z4156⟩,⟨Z965,(R u100 Z2043 100),Z3794,Z965⟩,⟨Z1191,(R (R Z2620 u55 55) u59 59),(R (R Z3952 u78 78) u112 112),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1239,(R u100 Z2693 100),Z3978⟩,⟨Z519,Z1440,(R (R Z3096 u59 59) u64 64),Z4068⟩,⟨Z786,(R u100 Z1780 100),Z3582,Z786⟩,⟨Z1027,(R (R Z2195 u47 47) u59 59),Z3868,Z1027⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1293 18),Z2753,(R Z4000 u112 112)⟩,⟨Z548,Z1501,Z3317,Z4103⟩,⟨(R u18 (R u1 Z836 1) 18),(R u100 (R u98 Z1840 98) 100),Z3670,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1082 18),Z2242,Z3913,(R u18 Z1082 18)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1363 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨Z613,(R u127 (R u95 Z1592 95) 127),Z3439,(R Z4135 u112 112)⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3761,Z917⟩,⟨(R u7 Z1141 7),(R (R Z2537 u97 97) u114 114),Z3936,(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z424 1),Z1404,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1663 1) 34),Z3505,Z4162⟩,⟨(R u18 Z982 18),Z2064,Z3823,(R u18 Z982 18)⟩,⟨Z1202,(R Z2644 u123 123),(R Z3958 u78 78),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1224,Z2665,Z3964⟩,⟨(R u65 Z446 65),Z1423,(R Z2990 u62 62),Z4053⟩,⟨Z724,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3540,Z724⟩,⟨(R u82 Z999 82),(R u109 Z2103 109),Z3831,(R u82 Z999 82)⟩⟩,⟨⟨(R Z139 u71 71),Z1260,(R u61 Z2709 61),Z3984⟩,⟨Z529,(R u61 Z1456 61),(R (R Z3122 u123 123) u128 128),Z4075⟩,⟨Z792,Z1791,Z3615,Z792⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),(R Z3896 u78 78),Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),(R u126 Z2788 126),Z4010⟩,⟨Z559,(R Z1525 u62 62),Z3324,Z4110⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1892 109),Z3688,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),(R u110 (R u109 Z2307 109) 110),Z3919,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1370,Z2912,Z4031⟩,⟨Z618,(R u127 (R u95 Z1599 95) 127),Z3464,Z4143⟩,⟨Z951,Z2011,Z3773,Z951⟩,⟨(R (R Z1178 u71 71) u119 119),(R u34 (R u18 Z2560 18) 34),(R Z3943 u78 78),(R (R Z1178 u71 71) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1228,(R u100 Z2679 100),Z3969⟩,⟨(R u65 Z452 65),Z1430,(R u126 Z3004 126),Z4059⟩,⟨Z777,Z1765,Z3560,Z777⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3854,(R u82 Z1009 82)⟩⟩,⟨⟨(R u100 Z176 100),Z1274,Z2736,Z3988⟩,⟨Z539,(R Z1468 u31 31),(R u63 (R u61 Z3139 61) 63),Z4081⟩,⟨Z796,(R u100 (R u98 Z1827 98) 100),Z3619,Z796⟩,⟨Z1065,Z2224,Z3902,Z1065⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R u82 Z1323 82),Z2878,Z4014⟩,⟨Z564,(R u126 Z1539 126),Z3333,Z4116⟩,⟨(R u82 Z901 82),(R (R Z1901 u97 97) u102 102),Z3719,(R u82 Z901 82)⟩,⟨(R u82 Z1113 82),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3924,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z404 u71 71),Z1394,Z2922,Z4036⟩,⟨Z630,(R (R Z1628 u31 31) u64 64),Z3489,Z4153⟩,⟨Z962,Z2020,Z3789,Z962⟩,⟨Z1187,(R (R Z2615 u55 55) u59 59),(R Z3947 u78 78),Z1187⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1233,(R u100 Z2690 100),Z3975⟩,⟨Z513,Z1437,(R (R Z3092 u59 59) u64 64),Z4063⟩,⟨Z781,(R u100 Z1777 100),Z3577,Z781⟩,⟨Z1021,Z2179,Z3863,Z1021⟩⟩,⟨⟨Z194,Z1285,(R (R Z2750 u119 119) u125 125),Z3995⟩,⟨Z545,(R u95 Z1485 95),(R u126 (R u110 Z3222 110) 126),Z4095⟩,⟨(R (R Z826 u78 78) u112 112),(R u100 (R u98 Z1837 98) 100),Z3644,(R (R Z826 u78 78) u112 112)⟩,⟨Z1075,Z2233,Z3907,Z1075⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1331 82),(R (R Z2884 u55 55) u64 64),Z4020⟩,⟨Z599,(R u127 (R u95 Z1586 95) 127),Z3422,Z4121⟩,⟨(R u82 Z907 82),Z1958,Z3756,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2488,(R Z3931 u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1400,Z2958,Z4042⟩,⟨(R u109 Z659 109),(R u95 Z1633 95),Z3496,Z4158⟩,⟨Z966,(R u100 Z2044 100),Z3800,Z966⟩,⟨Z1192,Z2624,(R Z3955 u78 78),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1247,(R Z2695 u114 114),Z3979⟩,⟨Z522,Z1441,Z3112,(R Z4070 u112 112)⟩,⟨Z787,(R u100 Z1781 100),Z3589,Z787⟩,⟨Z1039,(R (R Z2196 u47 47) u59 59),Z3869,Z1039⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1297 18),Z2757,Z4006⟩,⟨Z551,Z1502,Z3318,(R Z4105 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u100 (R u98 Z1841 98) 100),Z3680,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1083 18),(R u100 Z2257 100),Z3914,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1364 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨Z614,(R u127 (R u95 Z1594 95) 127),Z3445,(R Z4136 u112 112)⟩,⟨Z935,(R (R Z2006 u71 71) u111 111),Z3762,Z935⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2538 u97 97) u114 114),Z3937,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z434 65),Z1407,(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨(R Z665 u78 78),(R u34 (R u1 Z1666 1) 34),Z3517,Z4163⟩,⟨(R u18 Z983 18),Z2068,Z3826,(R u18 Z983 18)⟩,⟨Z1212,(R (R Z2645 u119 119) u123 123),(R Z3959 u78 78),Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
