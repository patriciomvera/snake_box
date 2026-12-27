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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469810204) (lf 90119) (lf 90119)) (lf 53328528777241) (lf 1630403) (lf 132507057873101)) (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 100617059360903) (lf 15906480269) (lf 16712114409)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14430134423) (lf 3424567)) (node (lf 7969822190145161576596) (lf 1396146674501730326) (lf 123709823844512) (lf 3539313))) (node (node (node (lf 4764803079) (lf 10604027934) (lf 4764803079) (lf 4764803079)) (lf 123705863954577) (lf 56630687899719) (lf 132506990739632)) (node (node (lf 81605370651179753903570950) (lf 15369502784) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12416524455) (lf 7584096335) (lf 3162371)) (node (node (lf 954848893111279762) (lf 136355548954736) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849709) (lf 123709622509721) (lf 3293509)) (node (lf 1286299) (lf 66524816023605) (lf 1908965) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671490523280) (lf 7047028807) (lf 16309182643)) (node (node (lf 113811198828687) (lf 15705071722) (lf 113811198828687) (lf 113811198828687)) (lf 15772000427) (lf 16309215443) (lf 3178773)) (node (lf 47832446984199) (lf 8855234388183685070992) (lf 14832787611) (lf 3342675)) (node (lf 8117288054694580748428) (lf 136902151184537) (lf 62129454243881) (lf 128652524994576))) (node (node (node (lf 80396297311661228071944203) (lf 105564793733166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1876137) (lf 129206509478091) (lf 2039991)) (node (node (lf 720655664502898824) (lf 123159664394326) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906218125) (lf 14832836821) (lf 3309861)) (node (lf 7896026205551489900690) (lf 4094074931) (lf 1810645) (lf 3309923)) (node (lf 87971601793166) (lf 1581121) (lf 7315742819) (lf 126454038577176)))) (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 11953940565911115726914) (lf 16175177933)) (node (node (lf 918828892453732493) (lf 15369420854) (lf 918828892453732493) (lf 918828892453732493)) (lf 6715398561535624495238) (lf 113813078204559) (lf 136905641238713)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 35737416622121) (lf 66526426882133) (lf 3277117)) (node (lf 1269787) (lf 100617327796375) (lf 1859683) (lf 3342709))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 98531217785703672605851654) (lf 7852679219)) (node (node (lf 87420906365063) (lf 133053792796736) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 7584096329) (lf 3260675)) (node (lf 17044108140563) (lf 106114751783057) (lf 136904298930389) (lf 3293511)) (node (lf 10671579275) (lf 106115288719541) (lf 57731273252903) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 811043) (lf 7047159881) (lf 66528306159669)) (node (node (lf 7600842271574581174410) (lf 16241942642) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15771984011) (lf 5973385299) (lf 3522841)) (node (lf 100615985504407) (lf 63225610002451) (lf 14765670554) (lf 3490135)) (node (lf 990879889489035404) (lf 9150418326558640242840) (lf 108807751488355205353373736) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 117659421818926) (lf 10403045515) (lf 10403045515)) (lf 1026919682631073954) (lf 13893197963) (lf 1892567)) (node (node (lf 792721505079361672) (lf 128657222615126) (lf 792721505079361672) (lf 792721505079361672)) (lf 1360113478899417102) (lf 14832803989) (lf 3162411)) (node (lf 1253401) (lf 4094074901) (lf 15101305045) (lf 3506535)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 130307900334283) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 95668115193886) (lf 1204363) (lf 1204363)) (lf 88521357631641) (lf 1679561) (lf 8855504637150434525356)) (node (node (lf 25840603766799) (lf 133053121708086) (lf 25840603766799) (lf 25840603766799)) (lf 1384489) (lf 13893157006) (lf 25368084586)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688721) (lf 66526426882121) (lf 3473729)) (node (lf 87421711769747) (lf 1515577) (lf 8634112179769926238370) (lf 3449251))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 118210990497927) (lf 63228563054643)) (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 1400875) (lf 1728595) (lf 3350935)) (node (lf 30238247673863) (lf 132504104607917) (lf 123709622395033) (lf 3457359)) (node (lf 1286173) (lf 136902151184567) (lf 1612345298024710182) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 1859747) (lf 13490512009) (lf 16443662517)) (node (node (lf 3288473615) (lf 123159127523406) (lf 3288473615) (lf 3288473615)) (lf 4094009387) (lf 7852466261) (lf 3440927)) (node (lf 118209782161559) (lf 16308936883) (lf 1810525) (lf 3375457)) (node (lf 1288047087694594062) (lf 1458346) (lf 136905372803273) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 56628540203047) (lf 630859) (lf 2039929)) (node (node (lf 1812127763) (lf 15033213024) (lf 1812127763) (lf 1812127763)) (lf 97318524510351) (lf 1540279456911474758) (lf 3457327)) (node (lf 119307280507029) (lf 16443154611) (lf 14832803997) (lf 3342697)) (node (lf 18144022437905) (lf 12953518240) (lf 129758144512202) (lf 95667980976156)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (lf 88521357598865) (lf 1876181) (lf 16175169768)) (node (node (lf 43432789794827) (lf 113262583201856) (lf 43432789794827) (lf 43432789794827)) (lf 3288670217) (lf 5302231057) (lf 1999068)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 136903762043093) (lf 3178821)) (node (lf 10537361555) (lf 35737953558553) (lf 860261) (lf 3187075))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 127007486173319) (lf 134706483716307)) (node (node (lf 113811198697611) (lf 1876163) (lf 113811198697611) (lf 113811198697611)) (lf 10994736873683535806474) (lf 14430150867) (lf 3547567)) (node (lf 47832446984211) (lf 132503030800529) (lf 9150593986187843240088) (lf 3244369)) (node (lf 86322065875085) (lf 136902151184565) (lf 127008828350631) (lf 117657408552976))) (node (node (node (lf 1812062219) (lf 16241680498) (lf 1812062219) (lf 1812062219)) (lf 1417379) (lf 1044953874296258696) (lf 9150688575524852891828)) (node (node (lf 97317584773263) (lf 128656685744206) (lf 97317584773263) (lf 97317584773263)) (lf 11611234445) (lf 14564368595) (lf 3178789)) (node (lf 118208171532423) (lf 16308920467) (lf 15101305045) (lf 3514795)) (node (lf 88521357615247) (lf 11946770586) (lf 9150666052579048063144) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (lf 100617059377319) (lf 15906480331) (lf 1693419988130267192)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 96768768688294) (lf 14564384979) (lf 3277107)) (node (lf 119307280490633) (lf 1098979476296319124) (lf 6510288929) (lf 3441009)) (node (lf 53328528793617) (lf 581699) (lf 129207784521898) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 15369207836) (lf 155655) (lf 155655)) (lf 35736342732817) (lf 1663171) (lf 132507057873069)) (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 127005875364007) (lf 1695823) (lf 16712114393)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 35737416622125) (lf 972895731106496662) (lf 3473719)) (node (lf 7969822186296669536392) (lf 1396146124410372118) (lf 15101296800) (lf 3178869))) (node (node (node (lf 1543626759) (lf 15369224222) (lf 1543626759) (lf 1543626759)) (lf 123708011454623) (lf 56630687948871) (lf 1990771)) (node (node (lf 87420906365067) (lf 126456722931776) (lf 87420906365067) (lf 87420906365067)) (lf 15637749927) (lf 6510206993) (lf 3187075)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 136903762043081) (lf 3342661)) (node (lf 10671579283) (lf 66524816023593) (lf 1941733) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 319523) (lf 729161) (lf 1099011914909499570)) (node (node (lf 6420178585566483398790) (lf 16107044931) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745452171) (lf 14430134419) (lf 3277077)) (node (lf 87421443301523) (lf 8855301943827363070096) (lf 14832722075) (lf 3359063)) (node (lf 990879889489084564) (lf 136901614182553) (lf 66528037642281) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 15772262603) (lf 1990887)) (node (node (lf 792713258540826760) (lf 14362124374) (lf 792713258540826760) (lf 792713258540826760)) (lf 1062946280693907596) (lf 16443449557) (lf 3326245)) (node (lf 7896026202252887867526) (lf 3557187605) (lf 1810637) (lf 3359079)) (node (lf 87971601760398) (lf 35738222010417) (lf 7315742763) (lf 128653061865496)))) (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 1646787) (lf 16175177901)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 8486322024707362447522) (lf 13893189830) (lf 136905641107641)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 62125695688745) (lf 53332287348809) (lf 3350935)) (node (lf 17044376608787) (lf 12282388647) (lf 63229100089443) (lf 3252619))) (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 118211393167559) (lf 64329148424243)) (node (node (lf 96216999387271) (lf 136352327729216) (lf 96216999387271) (lf 96216999387271)) (lf 15637881001) (lf 7584096273) (lf 3285391)) (node (lf 30238247673875) (lf 132504104607919) (lf 123709622493337) (lf 3342663)) (node (lf 1302683) (lf 101717107974297) (lf 1612345848116297798) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 15435874339) (lf 92919001325703) (lf 92919001325703)) (lf 1368227) (lf 7047028745) (lf 13724904574675183108148)) (node (node (lf 7600842271574581174406) (lf 16643981379) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8633859947400709554314) (lf 6241820755) (lf 3244315)) (node (lf 118208171548823) (lf 11289920812058490978322) (lf 14765605018) (lf 3539287)) (node (lf 1302559) (lf 9150449853405433495704) (lf 136905372803303) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 123156980039726) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 129206509461643) (lf 1892535)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 1360113478899384334) (lf 16443416725) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 7852236853) (lf 15101305037) (lf 3539303)) (node (lf 18144022470673) (lf 106115288670369) (lf 130307900334251) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 100066161770526) (lf 1335435) (lf 1335435)) (lf 88521357631633) (lf 1745097) (lf 1974385)) (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 3288670247) (lf 113813011087502) (lf 16443613405)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 66526426882073) (lf 3506497)) (node (lf 87421711769739) (lf 35737953558581) (lf 8929260084949279064226) (lf 3506553))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 123705863905425) (lf 127007083520135) (lf 16443662563)) (node (node (lf 113811198713999) (lf 14362894422) (lf 113811198713999) (lf 113811198713999)) (lf 25841543503883) (lf 63227757764691) (lf 3449251)) (node (lf 47832447000599) (lf 132503030833297) (lf 136904298930329) (lf 3490127)) (node (lf 51129237069845) (lf 101717107875993) (lf 15638257891) (lf 9664225296))) (node (node (node (lf 110512261243017) (lf 16107044899) (lf 110512261243017) (lf 110512261243017)) (lf 434221) (lf 15638143177) (lf 16712114389)) (node (node (lf 79724190736521) (lf 13825253454) (lf 79724190736521) (lf 79724190736521)) (lf 4094042157) (lf 7852499029) (lf 3473695)) (node (lf 100615985488019) (lf 133602810945683) (lf 53332555767837) (lf 3440993)) (node (lf 1288047087694561294) (lf 1458330) (lf 136905372803241) (lf 105563317338136))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 56628003266567) (lf 761933) (lf 66528306077753)) (node (node (lf 3422740499) (lf 15369764960) (lf 3422740499) (lf 3422740499)) (lf 97318524477583) (lf 1540279456911474710) (lf 3506479)) (node (lf 101715094462601) (lf 12416622741) (lf 14832738461) (lf 3244397)) (node (lf 35736342749209) (lf 12953452704) (lf 129758144512170) (lf 100066027552796)))) (node (node (node (node (lf 873787397950750854) (lf 113260301500446) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677910169) (lf 1026937276964864194) (lf 132506990739632)) (node (node (lf 25840603750407) (lf 117660629778496) (lf 25840603750407) (lf 25840603750407)) (lf 7046832169) (lf 6510207049) (lf 1933532)) (node (node (lf 99516339626131) (lf 133056611369066) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 119311441764505) (lf 3195205)) (node (lf 10537361555) (lf 66524816023607) (lf 893029) (lf 3219847))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 8264866511433774596240) (lf 7896134315035445444742) (lf 134706483585203)) (node (node (lf 96217938911367) (lf 15435874371) (lf 96217938911367) (lf 96217938911367)) (lf 11745468587) (lf 118211795902611) (lf 3391755)) (node (lf 30238650327047) (lf 132504104607889) (lf 9150562459341049888920) (lf 3162451)) (node (lf 121506572230805) (lf 136901614280857) (lf 1044962122311188646) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 1482915) (lf 1663051) (lf 2040051)) (node (node (lf 97316510998665) (lf 131955220676686) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 14832804051) (lf 3195173)) (node (lf 118209782210711) (lf 8929043885775664726162) (lf 15101305037) (lf 3539297)) (node (lf 720663361889681550) (lf 35738221977629) (lf 9150634525732254580904) (lf 117657945423896))) (node (node (node (lf 95118293049483) (lf 105565330604086) (lf 95118293049483) (lf 95118293049483)) (lf 96218610196615) (lf 13758980237) (lf 1693419988130136120)) (node (node (lf 10403094675) (lf 133055940280416) (lf 10403094675) (lf 10403094675)) (lf 96768768688270) (lf 14564384967) (lf 3309875)) (node (lf 119309428072601) (lf 1499191) (lf 1585320401323098144) (lf 3457393)) (node (lf 53330676293663) (lf 614467) (lf 1941613) (lf 113260167282716))))) (node (node (node (node (node (lf 155659) (lf 126454307012636) (lf 155659) (lf 155659)) (lf 53328528777233) (lf 1728707) (lf 15906726093)) (node (node (lf 918828891648401546) (lf 123157516910646) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338427527) (lf 5302214727) (lf 16712114361)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 26941189365777) (lf 1777753) (lf 3506487)) (node (lf 7969822190145161576584) (lf 101717107957927) (lf 15101264032) (lf 3277173))) (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 47834057990151) (lf 7852679267)) (node (node (lf 96216999387275) (lf 128655746220096) (lf 96216999387275) (lf 96216999387275)) (lf 12416589993) (lf 7583948817) (lf 3195139)) (node (lf 954862087519248530) (lf 97318524493969) (lf 119311441666201) (lf 3162439)) (node (lf 10671579283) (lf 66524816023577) (lf 2007269) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (lf 352291) (lf 860233) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 16107724912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15772016811) (lf 16309182611) (lf 3424537)) (node (lf 118207768879251) (lf 1466419) (lf 14161633435) (lf 3424599)) (node (lf 990879889489084556) (lf 9150449853405433594024) (lf 108807456308923179341512744) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (lf 1876141) (lf 13758980235) (lf 1990871)) (node (node (lf 792721505079378060) (lf 15369683030) (lf 792721505079378060) (lf 792721505079378060)) (lf 1433647) (lf 14564368533) (lf 3162407)) (node (lf 7896026205551489900678) (lf 7852171315) (lf 14832738461) (lf 3424615)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 7181459531) (lf 131951596797976)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 1679555) (lf 132507057627309)) (node (node (lf 17043571204107) (lf 128655075131446) (lf 17043571204107) (lf 17043571204107)) (lf 8486322021408760414342) (lf 113813011087502) (lf 1121530463204868280)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 66526963769431) (lf 3375425)) (node (lf 17044376608779) (lf 12282388631) (lf 106994141370980030466244642) (lf 3375481))) (node (node (node (lf 9597689991) (lf 136350046027806) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 127007486189767) (lf 7718330419)) (node (node (lf 113809185431687) (lf 13825065027) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 12396644405983100600336) (lf 3293443)) (node (lf 30238650343447) (lf 132503030849681) (lf 136903762026649) (lf 3359055)) (node (lf 1269907) (lf 106115288719529) (lf 1612345848116297766) (lf 95667175669776))) (node (node (node (lf 110511187370119) (lf 15436374118) (lf 110511187370119) (lf 110511187370119)) (lf 1400995) (lf 14564270279) (lf 16712114419)) (node (node (lf 7600842271574514024582) (lf 16644595832) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1417261) (lf 7852433491) (lf 3359007)) (node (lf 100615582834823) (lf 12282405043) (lf 120960373571738) (lf 3244381)) (node (lf 10551681742394114621454) (lf 12013887643) (lf 132506789404873) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 30239724216359) (lf 15772246155) (lf 1761463)) (node (node (lf 1812111379) (lf 133055269191766) (lf 1812111379) (lf 1812111379)) (lf 1360112928808026126) (lf 1761367) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 123709890863261) (lf 3211625)) (node (lf 35736342749213) (lf 106115221553312) (lf 130307900137643) (lf 10469269532)))) (node (node (node (node (lf 1597579) (lf 105563719991326) (lf 1597579) (lf 1597579)) (lf 106113677910173) (lf 1745101) (lf 1657386792527921200)) (node (node (lf 43433863553039) (lf 12885450816) (lf 43433863553039) (lf 43433863553039)) (lf 3825541159) (lf 6510207053) (lf 16376496348)) (node (node (lf 10182981059645553156114) (lf 133056342933606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446957) (lf 66526963769369) (lf 3522881)) (node (lf 10671595675) (lf 66524279136309) (lf 8929278099347788546210) (lf 3539321))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 127008023109831) (lf 16443662547)) (node (node (lf 96217938911371) (lf 15033172035) (lf 96217938911371) (lf 96217938911371)) (lf 58827026571307) (lf 63227757748243) (lf 3482023)) (node (lf 30238650327059) (lf 106114751733905) (lf 136903761928345) (lf 3539279)) (node (lf 51131384569877) (lf 136901614297241) (lf 15638257831) (lf 13087408144))) (node (node (node (lf 900812294115631238) (lf 16107462768) (lf 900812294115631238) (lf 900812294115631238)) (lf 10773348927599370633250) (lf 14564270217) (lf 16712114357)) (node (node (lf 97316511015053) (lf 15369617486) (lf 97316511015053) (lf 97316511015053)) (lf 7315365933) (lf 6241820693) (lf 3490079)) (node (lf 118208171532435) (lf 12282388627) (lf 53332555702301) (lf 3473761)) (node (lf 1288046537603203086) (lf 1392794) (lf 132506789159081) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 88859811084653856798556166) (lf 893005) (lf 66527500640313)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 96218744414351) (lf 1540279456911376406) (lf 3522863)) (node (lf 119307280507017) (lf 16443187381) (lf 1843297) (lf 3285391)) (node (lf 53328528793625) (lf 106115221553312) (lf 129758144315562) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 117658348077086) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 1630279) (lf 16175169712)) (node (node (lf 43432789794823) (lf 123158187999296) (lf 43432789794823) (lf 43432789794823)) (lf 7046897705) (lf 7583948873) (lf 16376496348)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 123709622509769) (lf 3227973)) (node (lf 10537361547) (lf 66524279136297) (lf 958565) (lf 3244411))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773784) (lf 8486466154191170060422) (lf 16309313747)) (node (node (lf 113810124955783) (lf 15436636262) (lf 113810124955783) (lf 113810124955783)) (lf 129204361732267) (lf 16309199059) (lf 3211535)) (node (lf 47830836371463) (lf 7084346957107568115856) (lf 9150593986187843141784) (lf 3277139)) (node (lf 121506572230797) (lf 106115288604825) (lf 1908841) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 1417385) (lf 58829174300683) (lf 2040039)) (node (node (lf 97317584773257) (lf 133054732320846) (lf 97317584773257) (lf 97317584773257)) (lf 11879686285) (lf 16443416787) (lf 3227941)) (node (lf 118209782145159) (lf 1482805) (lf 1843421) (lf 3162467)) (node (lf 720663361889681550) (lf 35738221912093) (lf 9150666052578913616040) (lf 123155503644696))) (node (node (node (lf 112710479093899) (lf 12214362166) (lf 112710479093899) (lf 112710479093899)) (lf 127005338443943) (lf 15906611405) (lf 13872496542763149099064)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 96768768655502) (lf 14430134471) (lf 3326259)) (node (lf 6789122479188201341064) (lf 1396146674501828646) (lf 123709890961569) (lf 3482023)) (node (lf 18143888220177) (lf 680003) (lf 13429720636300764741676) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 1859779) (lf 15906726061)) (node (node (lf 918828892453707914) (lf 12214640694) (lf 918828892453707914) (lf 918828892453707914)) (lf 127005875298439) (lf 1504245711217672206) (lf 136905641238745)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 62125695688749) (lf 53332287348821) (lf 3522871)) (node (lf 7969822190145161560200) (lf 12416639155) (lf 123709823844512) (lf 3309941))) (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 98530627489893313900199942) (lf 7852679251)) (node (node (lf 113809185431691) (lf 131954281152576) (lf 113809185431691) (lf 113809185431691)) (lf 11879653513) (lf 7584096333) (lf 3227907)) (node (lf 1237015) (lf 132503030849705) (lf 136903762043033) (lf 3211591)) (node (lf 10671579275) (lf 66524279021593) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 417827) (lf 598025) (lf 66528306159701)) (node (node (lf 7600842263877932630150) (lf 16241279043) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129204361715851) (lf 8929188018558074372242) (lf 3490073)) (node (lf 87421443301511) (lf 63225610018867) (lf 14765670602) (lf 3473751)) (node (lf 990878240020267148) (lf 9150449853405433594008) (lf 108807751456828358694338600) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 113261375242286) (lf 13624254603) (lf 13624254603)) (lf 1876149) (lf 15772278987) (lf 1990839)) (node (node (lf 792721505079378056) (lf 126458199326806) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360113478899417126) (lf 16443482325) (lf 3309863)) (node (lf 7896026205551422750854) (lf 4094107701) (lf 1810589) (lf 3457383)) (node (lf 1318945) (lf 1441187618913386528) (lf 7181459499) (lf 133051108442136)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 53330676293649) (lf 1745091) (lf 15906480301)) (node (node (lf 17043571204103) (lf 131953610063926) (lf 17043571204103) (lf 17043571204103)) (lf 8486322024707295297670) (lf 13893189774) (lf 942187)) (node (node (lf 15944596496403) (lf 16644874360) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 53332287348761) (lf 3440961)) (node (lf 1270030489893355530) (lf 828762948696850582) (lf 133606435250403) (lf 3424633))) (node (node (node (lf 10134560903) (lf 11677319203) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 113812943986823) (lf 7718199347)) (node (node (lf 96217938927759) (lf 13826023502) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034123400) (lf 12396716463577138528272) (lf 3326211)) (node (lf 47830836387863) (lf 106114751766673) (lf 136904298930377) (lf 3440975)) (node (lf 1269899) (lf 106115288719513) (lf 1612345848116068390) (lf 100065222246416))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 1466531) (lf 15638012103) (lf 16443662549)) (node (node (lf 1187857) (lf 117661569302606) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 5704933397) (lf 3408159)) (node (lf 118207768879239) (lf 12148170899) (lf 14094516378) (lf 3318163)) (node (lf 1288047087694594070) (lf 11946770586) (lf 132506789404841) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 56628003282983) (lf 8634004080183119200394) (lf 1117025763931635894)) (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 97318524510375) (lf 48934106587159) (lf 3440943)) (node (lf 101715094462613) (lf 12148170901) (lf 15101304989) (lf 3309929)) (node (lf 53328528793629) (lf 12953518256) (lf 129207851638955) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 1876173) (lf 132507057856689)) (node (node (lf 25840603750411) (lf 13087801408) (lf 25840603750411) (lf 25840603750411)) (lf 3825606697) (lf 7583948877) (lf 1999084)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 123709622509781) (lf 3547567)) (node (lf 10671595675) (lf 35737953558569) (lf 827491) (lf 3162491))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 118211393151111) (lf 16443662515)) (node (node (lf 113810124955787) (lf 15033983072) (lf 113810124955787) (lf 113810124955787)) (lf 58827026554891) (lf 12470512450370236071954) (lf 3514795)) (node (lf 47830836371475) (lf 132504104607913) (lf 9150593986187843240136) (lf 3211601)) (node (lf 121506840682651) (lf 106115288703129) (lf 15504007335) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 15638012041) (lf 16443416757)) (node (node (lf 88520417992841) (lf 126457662455886) (lf 88520417992841) (lf 88520417992841)) (lf 11879686315) (lf 7852433429) (lf 3522847)) (node (lf 100615985488007) (lf 16308953267) (lf 1567303803253391388) (lf 3490145)) (node (lf 88521357615255) (lf 11946770586) (lf 136904835670185) (lf 13087473688))) (node (node (node (lf 15944059559947) (lf 133052584837166) (lf 15944059559947) (lf 15944059559947)) (lf 88859811120682653817520134) (lf 14832738507) (lf 1693419988130267224)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3162419)) (node (lf 101715094446217) (lf 16443154581) (lf 6510321697) (lf 3375473)) (node (lf 35736342749201) (lf 1597507) (lf 1062978719843958954) (lf 10469531676)))) (node (node (node (node (lf 1006706695) (lf 123155906297886) (lf 1006706695) (lf 1006706695)) (lf 106113677910161) (lf 47834058006599) (lf 16175136944)) (node (node (lf 43433863667727) (lf 12885729344) (lf 43433863667727) (lf 43433863667727)) (lf 11879653543) (lf 5302198289) (lf 16376496348)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526737) (lf 136904298930391) (lf 3260741)) (node (lf 10537361547) (lf 66524279136281) (lf 1876195) (lf 3277179))) (node (node (node (lf 13356032135) (lf 13825064995) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773776) (lf 1646665) (lf 16309313715)) (node (node (lf 113811198697607) (lf 15704342595) (lf 113811198697607) (lf 113811198697607)) (lf 11611234443) (lf 14295916691) (lf 3244303)) (node (lf 47832447049751) (lf 8855301943827497320616) (lf 14832787659) (lf 3293523)) (node (lf 720662262378037388) (lf 136902151184553) (lf 66528037642343) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 100067235512366) (lf 5033385995) (lf 5033385995)) (lf 1482921) (lf 13893214411) (lf 2040023)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 14295916693) (lf 3260709)) (node (lf 6715326495144419672198) (lf 3825639475) (lf 15101304989) (lf 3228003)) (node (lf 87971601793174) (lf 1423171020843745308) (lf 1925227) (lf 15369175064))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707719) (lf 14832738445) (lf 1693419987324829752)) (node (node (lf 14161191059) (lf 15435874405) (lf 14161191059) (lf 14161191059)) (lf 96218677297294) (lf 118211661586583) (lf 3359031)) (node (lf 7969714099905612644488) (lf 1396146674501828630) (lf 15101296856) (lf 3506545)) (node (lf 35736342732825) (lf 811075) (lf 16175177963) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24963dd831110d5 0x249e188831b10c1 0x249c3d6830f0f61 0x24a604882e8924f) (w 0x1b323b1c7a30ec5 0x24ae38686cd8f46 0x1e44377492d839e 0x123a498c765125f)) (q (w 0x16fc47e493380d6 0x14543f0493591ea 0x24e63d1870c926f 0x1c5249dc06b0185) (w 0x24f61f487158d72 0x24fe3b287910da1 0x24de48b893711e9 0x1b541f486b70e25))) (q (q (w 0x250e3c8878e9283 0x251e33c89458e1e 0x1e443bc494987d2 0x1ae43ca494b8f1e) (w 0x106a4a6c6d70cf6 0x1e8c376494f8a4a 0x254e366878c92a3 0x1e443a9495583a6)) (q (w 0x16fc33b49578f1e 0x256e366875092b3 0x19ea4aec7a30f19 0x1d423c7c6b30f1e) (w 0x1d8c3c6495f8f46 0x20a425587a892c3 0x259635a876692c7 0x1bfa376c9390dd9)))) (q (q (q (w 0x119c2a3493992ba 0x10d621a848a92bb 0x152c4b3c069091d 0x1ae436b496988d2) (w 0x25ae05684908daf 0x17f436e878b0ee5 0x1b7616282fe8bfb 0x17c23b9c27105cd)) (q (w 0x25443bb46398c72 0x25be18783e892db 0x25c6378877d0da5 0x22c4b9c41d0921) (w 0x25de0a381e292eb 0x25e60fd81f70f75 0x25ee12783590035 0x1bda4bec22103c5))) (q (q (w 0xe6c1be46f78f32 0x19fc4a5861492ff 0x260e4b881d09303 0x26160fa812d03a5) (w 0x78a4c3c2db0d2d 0x157444e49898446 0x26362ff86189317 0x160a4c7c5ff0be9)) (q (w 0x1c724c8c55d046a 0x17fc2f849938f16 0xf9c49581d2932b 0x26661db8268932f) (w 0x7824cdc14b03c5 0x211400d499d8182 0xecc0be499f9166 0x268e3ac87569343))))) (q (q (q (q (w 0xfd2398c77d0e61 0x1d64399477d866e 0x1ace35987008e67 0x20e644b88390035) (w 0x212642488b70035 0x14ac20d856b0b05 0x106a4d2c5850a62 0x26a62b589a78ad2)) (q (w 0x26ae34d82df07e5 0x152a4ccc3bd1331 0x253a4d6c56308be 0x15742c1451b8a36) (w 0x1bc635a86f0929f 0x23424d7c71105d6 0x6a4d8c849016e 0x10142a349b38352))) (q (q (w 0x1e8c37f49b58806 0x26e649c8380936f 0x1c324ddc9450cf5 0x26fe1c089bd936e) (w 0xe044e0c6b70e09 0x169434a49c38daa 0x1e443a249c58b46 0x13d44e4c6d1138f)) (q (w 0x1d0e3d187429397 0x1acc36849cd8f1a 0x1b544e08382939f 0x274608081669383) (w 0x20d643f88350035 0x1cba35cc6b90de9 0xc741f946f5938e 0x220c1cd88ee93a7)))) (q (q (q (w 0x158c20d49d59136 0x220c286889293af 0x1adc36a49d9910a 0x22741cd88fc8d6f) (w 0x2dc0f046d5910a 0x1aac37c49db834e 0x9a2355c6df0696 0x102237cc8e5108a)) (q (w 0x93c1e849dd8e32 0x169434b49df849a 0x277c4cc89e18b46 0x95435886e29333) (w 0x1b8e08285488d63 0x68c4efc14303bd 0x211445989b293c7 0xfbc16b83d0908b))) (q (q (w 0x27960d581e49367 0x279e43582c31091 0xbe24f4c0b71071 0x2d40f249eb858a) (w 0x22624f7c1a713db 0xb142fa49e993d2 0x27ce06081e493e3 0x9524fac32b07dd)) (q (w 0x26bc1f345fd8bfa 0x27e60d281de93ef 0x1242396c7a30e59 0x1cc436947a38856) (w 0x27f64b2874693f7 0xfca380c92f0e01 0x1b4061492f8662 0x10f24ffc4910916)))))) (q (q (q (q (q (w 0x11dc20d4a018802 0x280e2c1848b0806 0x21a4502c9cb03a5 0x1e443974a079022) (w 0x282e23485469413 0x74a506c5bf0b5d 0x219400d4a0f9282 0x6ec09248319062)) (q (w 0x6a508c0fb09d2 0x492420c8af1082 0xb0c17d4a1386de 0xbac4b881d2942b) (w 0x28661a683d0942f 0x1dea50dc4530c3d 0x143443c477b8d6a 0x10e42484a1d90d2))) (q (q (w 0x28862de861e943f 0xf1e1e5825f078d 0xf2e12e82630791 0x1852511c30d07d1) (w 0x186c47c496d92da 0x289e155861e944b 0x10dc514c0bf0921 0x28b610881de9457)) (q (w 0x12e42814a2f8296 0x28ce150828a9463 0x28d620084050a05 0x28de20084030915) (w 0x122451cc51b0a05 0x130c0a2854f08be 0x28ee25c841a8913 0xac451ec34507a1)))) (q (q (q (w 0x122c27e854e947f 0x290e21b84929483 0x2452522c2ab08b1 0x23b2523c6690cca) (w 0x291c524c8e70cc6 0x292e01e8490948f 0xbb2526c36d07a5 0x1e643504a4f8e02)) (q (w 0x95400386d914a3 0xade15a82b714a7 0x19ea52ac6470cf5 0xc0430e4a578a2a) (w 0x1396272812494b3 0x296e48b866911dd 0x296c32e865f11cd 0x29762e9861e94b7))) (q (q (w 0x297e32d865f11d9 0x297c491866511dd 0x220c33388ec94c3 0x19b4332889094c7) (w 0x1bb41f34a6394c6 0x1a840034a6585d2 0x11a424746a18d46 0xb2c16b83ee8d47)) (q (w 0x29a601f849094cf 0x1b8e0d286e303c9 0x19fa535c1a51091 0xbfa536c3811272) (w 0xe6c3f44a6f94d2 0x92c1454a718732 0x217c1cd88608517 0x29d60d5854894e7))))) (q (q (q (q (w 0x237a53bc39f0cf5 0x295a53cc8cf0cbe 0x49c0f24a57873e 0x29f613885b094f7) (w 0x29fe128859f0b25 0x1c0a540c0bd03c5 0x1c42fc46b58d6a 0x17ec2f94a8380de)) (q (w 0x2a1e2338492950b 0x2902544c467091d 0x1b42fc4a4188ce 0x12ac3db4a8b80d6) (w 0x2a3e4de897e951b 0x12ac46d4a9187d2 0x2a562df867e9527 0x1a5254bc5ff0be5))) (q (q (w 0xfc17e4a998c8a 0x2a7628d81849537 0x1a5254fc6450d31 0x12ac4144aa18bfe) (w 0x2a961cd88149547 0x2a9e44b839b1199 0x164a554c4ab0f71 0x164a555c65d0cb6)) (q (w 0x275a556c6670cd6 0x2abe2a389d78ac2 0x153a4b6c96d05d1 0x2ace0d68ab18986) (w 0x261a55ac42b0915 0x196255bc2630cb2 0x26f41bf4ab989c6 0x140a55ec3e51577)))) (q (q (q (w 0x2afe00c851b028a 0xb2a54cc5fb1531 0x6b42a44ab7956e 0x10ac4eb8a0a9583) (w 0x54234849309fa 0xb6c16f82fa9587 0xa7c17d4ac58d36 0x1ad635a8766958f)) (q (w 0x153a3b3c5511531 0x1a5a54cc1e50a02 0x12f42a34ac98c8a 0x13742634acb8ac2) (w 0x2b3e1d683ee959b 0x1862568c5fb0d35 0x12ac48f4ad38b9a 0x2b5e180861e95ab))) (q (q (w 0x153a56cc4e70d35 0x1cea56dc403080a 0x191433d473b8f32 0x2b7e2de85aa95bb) (w 0x15fa570c22303bd 0x3044184ae38aba 0x119c2a74ae5817a 0x25de05e897695cf)) (q (w 0x1f0a574c42f0915 0xc3c575c875061a 0x249c5754aed85ca 0x2bbe1cf88aa95d7) (w 0x2bc626c84db0afd 0x1d92579c4c10a9d 0x156c20d4af58f22 0x26e64dc867895ef))))))) (q (q (q (q (q (q (w 0x106a57cc39f0b7e 0x2f44f44afb89c2 0x12943d849e99132 0x79257fc8a715fb) (w 0x98c1a14b01834a 0x187415485da9607 0x115420d45db8c32 0x147420d4b0589c6)) (q (w 0x1c041734b078a2e 0x2c2e297841a9613 0x2b72586c44d0835 0x2c1c2bf4add8f1a) (w 0x2c46289867a961f 0x1dda589c34507b1 0x1ad41c04b15936e 0x191433c46b58b5e))) (q (q (w 0x2c660608492962f 0x1f363eb87cd0035 0x97c131834107e5 0x1c52887189637) (w 0x1ec0df47198812 0x95e12b801a80f7 0xfcc1f882a50791 0x2c7605181e094a3)) (q (w 0x23aa58fc35707b1 0x138c34a4b21894a 0x2c2658483829647 0x2c96051822103c1) (w 0x1dfa2c8c59f0b21 0x118c2a5477f8eb2 0x8744f14b278ac6 0x2cae233848a9653)))) (q (q (q (w 0x1a62596c50f0af5 0x26f41f44b2f8aba 0x2443d74b3186fe 0x95259ac85f1667) (w 0xd9431486ab8d56 0x73c4e484f2966f 0x2cee4ad857a9673 0x2cf62a784770a91)) (q (w 0x160a59fc12f039d 0xe9c0b64b41846e 0x19a42c940438086 0x1c423743a78cca) (w 0x74a2c9c5490a8e 0x19625a1c37f139e 0xf925a2c3710c76 0x6ac1e94b479376))) (q (q (w 0x17be2f783d89693 0xfc25a5c3370c35 0x264c39c4b4d844e 0x106a256c4ad0812) (w 0x288239cc5310a56 0xe941f4867f0602 0x2c2e2948b0a9327 0x28ea5a7c37107a1)) (q (w 0x7ac3e44a3b8806 0x2b1c17f4b518f4a 0x1c60388966958f 0x17c24b3c3910cf5) (w 0x8640f14b538c0a 0x1d5e3bf875696ab 0x17e23bfc19703c1 0x8640ed4b5788da))))) (q (q (q (q (w 0x273c1bf4b598146 0x74a5aec1cf16b7 0x21d25afc4f31392 0x272c0e74b618942) (w 0x2c7a5b1c13f1397 0x14542bd4b658592 0x2da60f787f096cf 0x5f2391c7230811)) (q (w 0x2da40e74b6b808e 0x21aa5b4c1890342 0xe944304b6d8afe 0x5460a887ce96df) (w 0x15ec37fc95f0dfd 0x7925b8c37f12bf 0x29c2474b73816e 0x2dde11a89a496eb))) (q (q (w 0x15fa3a4c7590e91 0x16125bcc4e309ce 0x8742c24b7b8466 0x2dfe250886696fb) (w 0x2182383c7170e0d 0xe42454b819326 0x87c0f14b83891e 0x187c15583f4970b)) (q (w 0x8d41f84b87866e 0x2e2e0f385829713 0x1d143c886d1039e 0x2e36282857e8e8b) (w 0x1d1609f874509e9 0x1d145c7c1ab1021 0x15642a48189171a 0x217c43a84a110d6)))) (q (q (q (w 0x21a443384230cce 0xcdc1f747458cca 0x119c2ff87449723 0x1d1633188711596) (w 0x2b2e3d680b11021 0x10f62458b830879 0x151a5c9c51f0afd 0x106c5cac47d08f2)) (q (w 0x1d1643788650e8a 0x1eb25cbc13f039d 0x12f420d4b99894a 0x2e762df85aa9737) (w 0x2e7e3a989c709e5 0x1f3a38ec71d0811 0x217c539839f046a 0x21bc3028b9a9743))) (q (q (w 0x10f23a2c74510ca 0x2dfe5bf886508c2 0x2e8e231855b0a8d 0x1f3a5bfcb7f10e9) (w 0x10225d2c4f5025e 0x83c56547218e42 0x6bc2a74acb83f6 0x2ea609f837e974f)) (q (w 0x5425d5c5db10e9 0x5464308a73074a 0x2eb633f894507c9 0x2ebe43384670879) (w 0x1a523b2ca090ec9 0x282632785698ad2 0x15a25d8c13f10bd 0x13842c245698e8a)))))) (q (q (q (q (q (w 0x2d845d74bb38b06 0x19942b4886b10ca 0x196c3a2886f0bb6 0x2ebe5d1841a8ad3) (w 0x2ed643788650ad2 0x2ed443585db16fd 0x219443785690836 0x15a632d86650e8a)) (q (w 0x21944378b79175d 0x119c4334b798ad2 0x2de44358bab0942 0x21bc2b486330be2) (w 0x15a6331865b0e8a 0x13c22e5c5cb0c31 0xe641f44b79939a 0x29fe2038a7e96ff))) (q (q (w 0x1642509c0fd1425 0x92c144459184a2 0xa3e125828e8513 0x165232cc5a50cb1) (w 0x100421d459584a2 0xd6e127835a8877 0x131a165c24d0595 0x92c14644c7880a)) (q (w 0x18462d18610851b 0x1762237c40308dd 0x16842ee45d98b42 0x2bae1f08aea8bbb) (w 0x28ca572c0b715c9 0x16945824a338496 0x2b362028acc960b 0x2aaa55cc5a51571)))) (q (q (q (w 0x9445564aab84a2 0x2d162d28b44955b 0x17121d3c251074d 0x167432545c58b32) (w 0xae612282b88c97 0x17222e3c5990b8d 0x91c1a545c98b32 0x12de1fe84b68697)) (q (w 0x9d213bc24304ed 0xfe421442758486 0x109e1fc84268853 0x299a124c2490b19) (w 0x167459b458d849a 0xade12282b68b3b 0x280a244cadb0911 0x93455b4a038822))) (q (q (w 0x1ab6356800694cf 0x1a357c6af000d 0x1a9c00346a58d4a 0x1e35480068d4f) (w 0x952030c6bb00c1 0x1b6c12a46a98db2 0x1b6636f82548d77 0x102212ac6e104a9)) (q (w 0x1c7c20446db8e36 0x1b7e3ce86908813 0x1a42370c79f0d21 0x1e8403046918f2e) (w 0x1b163c886c480c3 0x1b22363c7590d8d 0x1e643ae46c98e2e 0x1c6e3cc87248e2f))))) (q (q (q (q (w 0x1ba2372c7990dc9 0x1e6434846e98f32 0x1a963cd86a48d23 0x1b6a35dc79b0d75) (w 0x1e2c3af46db8f36 0x1a9e3c586a68e3f 0x1a38ec78b0e39 0x1dd436c40078eea)) (q (w 0x10263ba84088db3 0x1cfa392c74f0e51 0x1d3c35647298e9e 0x1c863a787208d5b) (w 0x1aba37ec70b0df9 0x92c00d46af8e16 0x96e12d801a8497 0x6a128c2510035))) (q (q (w 0x93c00d424d849a 0x96612c801a849f 0x6a385c83b0035 0x213400d473f901e) (w 0x1d6642c801a8e9f 0x6a3aec8550035 0x217400d475f8fde 0x1e2e428801a8eeb)) (q (w 0x9a200dc7ab0035 0x4c134400d801a 0x5e00b82688027 0x922134c83d04d1) (w 0x1642124c59707fe 0x167c2ca4597880e 0x1e462038aaa8b2b 0x2d123cbc4071559)))) (q (q (q (w 0x101c1d3479989ba 0x9462038250874f 0x9a2385c3f70e15 0x206439f42699172) (w 0x1d3e45e874e8e7f 0x1d723acc8c90eb1 0x1fe43af475d918a 0x1dd646687748ebf)) (q (w 0x6a3c5c8c10f15 0x91c2ce401b8f6a 0x1e6e20b8a028b3b 0x21bc4328b9b0ad1) (w 0x1e7e5bc89588f3b 0x17c23b0c7610491 0x1e7431e87a188c6 0x93a2b4c5690e8a))) (q (q (w 0x160a3a2c013001a 0xd40b147ab8ada 0x203e03782ca8fdf 0x281a41dc10907a5) (w 0x1ab437d483d8126 0x19ec4e684f2909b 0x215622f843c90a3 0x16fc1118b8110e9)) (q (w 0x1e3459f867f1022 0x1acc4db86b70e1e 0x4cc1a2837f0e0a 0x14ac27187cf0c86) (w 0x15fc0f38ba10a0a 0x21a42c888711766 0x15a432d88790cca 0x156425e85490312)))))))) (q (q (q (q (q (q (q (w 0x217c432886f0836 0x1bd424348598cce 0x1bd6093808b09ea 0x20f242ec6090bb5) (w 0x8cc40887ad027e 0x141429d8423043a 0x160c2bf886703ce 0x216420a855b10aa)) (q (w 0x199432d885f10d2 0x20f643888650cce 0x216624389fb03a1 0x20f245cc1d11021) (w 0x4dc357483d8cc6 0x2eb24e6c1d3027a 0x8845cc4a03874a 0x2ab611b8b989557))) (q (q (w 0x2ade2b6822d0b05 0x19fa59bc06b0595 0x2d161f48945928a 0x187430c83010b7a) (w 0x5c006883096f3 0xedc1988b818026 0x21bc1f883f3077a 0x2e6e04581d09733)) (q (w 0x7cc3f881971021 0x12c42a44bab83fe 0x2ebe2798189175b 0x2b925dac12f1671) (w 0x4cc4284bb7898a 0x219443789a690a3 0x2ab65568860934f 0x1a625dcc9a70afd)))) (q (q (q (w 0x4cc2794bbb89ba 0x2efe01b824a977b 0x1dba428c39f10a1 0x7c45af4bc18e42) (w 0x19ea5e1c513025e 0x2f1e3c68bc5953e 0x1db42e24bc98e86 0x78a5e6c6bb1797)) (q (w 0x189c3c74bcf8152 0x1e3e59f8bb50da2 0x15140388b831061 0xdfc315867a97a3) (w 0x20440498bc297a7 0x2f5611a82230f9e 0xe945d5878f171d 0x15244338aad0312))) (q (q (w 0x21ca556c58310ea 0x2eae4ae8b8f8d1e 0x164a556c505155a 0x2ab45d588651542) (w 0x14ac27188690f9e 0x106c5dc851709b2 0x21e44d3886510de 0x266a4d3c83d10ee)) (q (w 0x53c4184aad843a 0x292c0f14bab957e 0x2f6609381e297af 0x2f6e0d481a51061) (w 0x15225eec6530d31 0x6242a54bdf8312 0x194c34a4be188b6 0x12c422d854697c7))))) (q (q (q (q (w 0x269c2948bb897cb 0x14a6432886f0836 0x6244d3c34507a5 0x1f3c1d783f09773) (w 0x2f9e0fd81f510c2 0x106a5c0c86f1701 0x2c8a2b9c5710ae6 0xccc5c04b2389c2)) (q (w 0x2fae19d83f297d3 0x83410588610f5a 0x1b6c5e54bed83ce 0x2f9e0f38be69797) (w 0x60a5f7c44f0c31 0xc041f44bf186ee 0x2fd619d861e97e7 0x13c427a80f5096d))) (q (q (w 0x2fde5cc886081eb 0x2fb43e781e7040e 0x2fee23c846e97f3 0x1b405481051061) (w 0x7842a4854b03be 0x1c743a6855697fb 0x1c7630087a08aaf 0x26323a6c33b07e9)) (q (w 0x1ac43b847a18b9a 0x2fbc5d585028ee3 0x21bc432869b13ae 0x2ffe29f869a9757) (w 0x17c4231846d1756 0x2eae2ff866914fe 0x152a600c5410d35 0x1a6a601c1af08da)))) (q (q (q (w 0x301e2e68c0593ae 0x2632604c3710cb1 0x128443a85ff180e 0x2042603c86f10ca) (w 0x302e0c481ab172e 0x21ca606c62709e5 0x303e43b868f180e 0x1a6c1a6854307a5)) (q (w 0xce419985f11702 0x21d43d685ff0c3a 0x304653f84a10946 0x19ba609c5ff0d35) (w 0x1a3c4398c0f1822 0x1b5c0e74c0f90ee 0x11bc23c869a9823 0x1a6431d83d2982b))) (q (q (w 0x7bc59d8b96982f 0x30660c481ab1022 0x15ea60dc07308dd 0x198c6074b9f973e) (w 0x19442ea8be8983b 0x17fc550898d0c3a 0x128c3d684a110ea 0x199c5b1885e97d3)) (q (w 0x6ac3f8881103de 0x108c2a481890342 0x28746078c1d10e2 0x1cc1654c1f90d2) (w 0x308e0d083d29843 0x1bd60f086f503bd 0x1d8c612cadf1319 0x2042613c57b0ea2)))))) (q (q (q (q (q (w 0x309c0f381ef0dea 0x177c36f871f0492 0x1b7e25088750846 0x11bc37ac07307a9) (w 0x153c22d86df0e3f 0x158c2b387f11832 0x1544241866710be 0x188c60e8871183e)) (q (w 0x1b7e4348a1d181e 0x1e765938be90f39 0x2d842ff86391541 0x18e6439879d0a8a) (w 0x120c2a586f51829 0x126c04c87188deb 0x15ec0e884730aa6 0x745b481ef026e))) (q (q (w 0x6ac41887f11022 0x1bd40c481af0342 0x218c43686390bbe 0x1d2c36b84c5105e) (w 0x12c427889c70ea6 0x1b7c60788710846 0x18e64348c1d143a 0x21d42b38bf90fe1)) (q (w 0x18e42a884a10af6 0x12c427889c70ea6 0x307443884230dbe 0x2d8231cca1d10d2) (w 0x1a3c43986df9826 0x1bd631c866510ee 0x21840a88bf916f1 0x1eb4229833b0a06)))) (q (q (q (w 0x2fbc30e84a3131a 0x114c4c641518bfe 0x1a3c0a888728f3b 0x301c53f415190ee) (w 0x21e40a8853f0be2 0x275c2ff85670fe2 0x21cc432886f0dea 0x145431c88770d1e)) (q (w 0x21e43ce8bab0f9e 0x275c34788730c72 0x219443786f510ee 0x54631c866516c2) (w 0x131a31cc19d07a9 0x2e8c37ac54b0212 0x20be20a855b08c6 0x2e92436c22f0b05))) (q (q (w 0x13c25b0c5050a62 0x42c41d4b698846 0x190a5d2c4c71077 0x15fa5d5c5410bd6) (w 0x253c4354be98a3a 0x18145c74bf982a2 0x21ac29488770d36 0x5445b6452982a2)) (q (w 0x301e237854a96db 0x164c26380110212 0x4bc5d7878e981f 0x2ebc5558810975f) (w 0x79c43083a51792 0x21ac29485310f9e 0x2fe45b6850502a2 0x151a5d7c87710f2))))) (q (q (q (q (w 0x19642588b4f0bda 0x8dc3d68b2f17aa 0x303c2ff8875175e 0x21ac24188650d36) (w 0x10445fc887902a2 0x2fa443485290826 0x15740a8886b0a52 0x2cba294c15110d6)) (q (w 0x306c1ec4baf8c76 0x2fa60d58bd58a96 0x20445da818917a9 0x164c2588baf17d2) (w 0x14c43ce88690f9e 0x21942bf85050a3a 0x14a441e84110906 0x2fe40f3815110d6))) (q (q (w 0x19fc11b8b6e975f 0x1d0c049878d0f5a 0x16fc2118b61140e 0x2aac408812f03ce) (w 0x2fe45d788750a0a 0x1f3c28e886910f2 0x14a441e8b6d0a62 0x21c2503c15110d6)) (q (w 0x14a62948a070cc6 0x14a204cc09914a5 0x5460a8886b0aba 0x128443a85d11319) (w 0x84c5fe452993ae 0x180430c4a07832e 0x2d862e8841a9557 0x146629185190835)))) (q (q (q (w 0x14b629a852d0835 0x2db62588bdf172d 0x151a5b7c3c107e9 0x66c2a446f58dea) (w 0x2d4e2318b52975f 0x1a625eac6070d35 0x1b7c4354bdf8caa 0x41c1ad46df90e6)) (q (w 0x1b7a5f4c3d107aa 0x219429488770d1e 0x1a3c439886b10de 0x2b8c294c15110ee) (w 0x147c4178b8e8dbf 0x219429486df1616 0x14a643b815110de 0xcf236fc2a50c3d))) (q (q (w 0x4b40e74bf985ae 0x30560d583d497fb 0x7ec3f8877f1021 0x1a5a60cc1e7040e) (w 0x196c2944c1b8c16 0x1c5c354415182a2 0x2c410981e08a53 0x65c05881e0983b)) (q (w 0x82c40887f10f5a 0x307e0f381f50402 0x10f6245844d0879 0x10f2613c4d912b9) (w 0x2b9445c4c2988ce 0x117c37a4ae58116 0x30b6230841a9857 0x153c0c48bdb1171))))))) (q (q (q (q (q (q (w 0x107404584f10962 0x22e6245848f1706 0x2f6e05680a71061 0x2ef2617c6070d2d) (w 0x2f7420d4bbd8a1e 0x30ce20a8c2a9863 0x2f8e4eb8be30835 0x27360e8818d1399)) (q (w 0x60a565cacb1831 0x3066500803d0066 0x153c61ac10b07a5 0x1ac4188c37835a) (w 0x119c2fc848f1706 0x30ee2b9854a9873 0x1e440a88c3910cd 0x159c5034c3990de))) (q (q (w 0x30f65c78876940f 0xac2144c399872 0x1a6a015c4f309e2 0x17e261fc41b0c0a) (w 0x309a620c46b1266 0x10b42454c2789c2 0x1a763cc869c9887 0x31045c18ab31061)) (q (w 0x4245e8483188ce 0x2f46233895d0a96 0x15ea08cc1190219 0x20c44334c4592ae) (w 0x20c643783a702a2 0x2e02437c23107e1 0x21bc1de83b7185e 0xc5418c86b09703)))) (q (q (q (w 0x21dc4188b8e985f 0x18ae315837e9063 0x1a62623c13f03a5 0x1eb410287f10ace) (w 0x21bc5394b819702 0x22e44344c498722 0x21ac61c8831143a 0x21dc347887308ce)) (q (w 0x1d6c36b815110ce 0xfc2625c7510e86 0x21845c0864512ce 0x79c60f87cf1596) (w 0x219c3a989431896 0x20c450e887902a2 0x1a3c439886b1872 0xdd432c496790ee))) (q (q (w 0x1eb45c0856110de 0x12ac3e7886117a2 0x259c2bd8c1f1596 0x28740a8886710ea) (w 0x21cc4358c391062 0x2632418c8770d1e 0x17c453f89678b66 0x21cc23388310bfe)) (q (w 0x54443388770d1e 0x21ce11583f09063 0x1242565c3b107e1 0x25d40e94b818116) (w 0x11dc57d4c1f89ea 0x1fc42b38bae9873 0x2c4262881103de 0xcbc4cc4baf97b6))))) (q (q (q (q (w 0x2ec2625c3f107e6 0x49c0f1881117ce 0x11ac2474bb183ce 0x13140d6854e88d7) (w 0x313623c861897cf 0x17fc3ce8b230835 0x2d2e2e78b4a989f 0x1f3a628c5ff0c39)) (q (w 0x312642f839f1892 0x12445d8841d09e9 0x1d0c4d1857b175e 0x312433f878d0f26) (w 0x54443384ab0f5a 0x199450e88690cce 0x198c43888750b7e 0x2caa438c65b10f2))) (q (q (w 0x15a62ff856917de 0xb2a43ac64f0d31 0xf4c1ea8637130e 0x22e42348c0b175f) (w 0x1d6c3a886d70e86 0x21a4333885f0af6 0x15a432d8665143a 0x15a60a8886710e2)) (q (w 0x1f3c0f3820f17ed 0x281c3f848b997da 0x21840fd82071022 0x1f3c45c87ad1732) (w 0x21c42b481e717da 0x307a2b4c86b1062 0x1e543c686d70e86 0x15a42a88bd08f5b)))) (q (q (q (w 0x15223f8c15110ce 0x182434d44bf897e 0x7440d288109063 0x2186045818915ca) (w 0x21c643b87f1171d 0x1842144c29f0511 0x199443848b9882a 0x15a42a88698940f)) (q (w 0x1eb609f87ac95cb 0xe44539858d07a1 0x6ac40887ad0cf6 0x18dc42f8a0b0a92) (w 0x15a42a886670c6a 0x21a43f8815110ce 0x193443c8645140e 0x12422c6c87115ca))) (q (q (w 0x196c50e47ad885e 0x21ac4388a070b1a 0x15a643585690aee 0xf4a2bbc19103b9) (w 0x54c0ef458d92f6 0x21c64d48c3e8fe3 0x15a42ae8bd11879 0x2cba503c15110ce)) (q (w 0x250c33d8a1d8c8a 0x2edc4084a738da2 0x29cc43081d30a92 0x199c42f8ba10266) (w 0x21e42c181e70a0a 0x1f3c297851d10d2 0x1134248808b0a62 0x15742bf8a07107a)))))) (q (q (q (q (q (w 0x5460a888670ad2 0xe02297c12d1685 0x11f430c45698e0e 0x42c26347cf8836) (w 0x1a5434386189023 0xb7c34b46878c12 0x218612485aa907b 0x1c8a43cc47b0109)) (q (w 0x12ac3d74a07894e 0x2b9616183d494e7 0x20d25c7c4a11101 0x12944474b998322) (w 0x2ec625287ae9743 0x128c4424bb79102 0x2fb6255888e97a3 0x223c5fbc4a11109))) (q (q (w 0x307e250888e9817 0xf6261ec3a51125 0x15142494c3f858a 0x314e5c7888e9893) (w 0xf625ccc1931731 0x1bb41744c558592 0xc0c184825498af 0x316e0d5854e98b3)) (q (w 0x222400b80131069 0x317e0d083d498bb 0xa2601b82f30511 0x8e2630c00d18b9) (w 0x2ac17e4c638e72 0x319e16283d498cb 0x5f2634ca7f0bf1 0x50c0f24c6b847e)))) (q (q (q (w 0xa3417f4c6d834a 0x160c4424c6f958e 0x31ce01f82fe98e3 0x151a57bc4e115ed) (w 0x281263ac54b0212 0x85c0f04a05825e 0x3042484c77832a 0x31ee2a8857a98f3)) (q (w 0x31f62c886430cdd 0x14f263fc35107a1 0x152229cc5390826 0x14f62b381a1182e) (w 0x2e6260bc88918c1 0x204c3e88c1d12ee 0x81c0fd820d0fe6 0x2e6460e4c6183ce))) (q (q (w 0x320e1de83f49903 0xcbc62e4c85866a 0x32141f883f3076e 0x31740fa87d098bb) (w 0x21ec0f38c811026 0x1c441a4c5d98c2 0x2c40f081e30286 0x8040f787d11026)) (q (w 0x31760f38c5d0fe6 0xfca640c3b707e1 0x32040068c87865e 0x21ec0f38889190a) (w 0x204a630cc5d18c2 0x31843e881f517ae 0x2f5e0f38c5d015a 0x160a62ec35907a5))))) (q (q (q (q (w 0x2f5c4428c618abe 0xf441a4c8983ce 0x78c24880710202 0x322e0f380b103c2) (w 0x123c24884771619 0x21fc2268af6961b 0x7a43f94c8d9112 0x322664588131912)) (q (w 0x1f4439c8c8d0f35 0x16142c18bb31912 0x22245eb888503ce 0x6640e1479b90fe) (w 0x2f5e05982fc9767 0x2d1618785bf1689 0x258633f89610b5d 0xa32644c2df0d35))) (q (q (w 0x250c4ac42a38546 0x2b405388349917 0x323e10f83f4991b 0xf42648c27d05f1) (w 0x305a649c3d5020e 0x106a64ac3b7077a 0x196264bc9ad085a 0x192a64cc63509ba)) (q (w 0x1faa64dc3650f0e 0x30c2474c9d840a 0x25ae21b896a993f 0x207a650c9d70a91) (w 0xd6a551c7a91546 0xd41274ca386e2 0xc8430e4ca58206 0x2c060aa8b00994f)))) (q (q (q (w 0x21224dfc9bf07d1 0x40c1274ca982b2 0x27e60aa89f89957 0x294a656c4a50f75) (w 0x92c17f4caf85a2 0x100c58c4cb1849a 0xe644df4b198802 0x29ae0d48a6a937f)) (q (w 0x1f32659c15503bd 0x78265ac7db02aa 0x119c2fc4cb78352 0x9cc1378a529973) (w 0xe0c1588b1284e7 0x1ba43544b1385ce 0x2dfe1878b7e9977 0xdf265ec33107dd))) (q (q (w 0x185265fc70d136e 0x12944d84cc18b7a 0x12ac3ae49b18956 0x131c2a74cc38036) (w 0x69408281e4998b 0x131c26d854a998f 0x440b14cc9974e 0xb7c3084ccb8012)) (q (w 0x333e1f78697199b 0x23d2668c4db098d 0x12f46504cd384e2 0x2eec6504cd58836) (w 0x2eee56d84130ac2 0x1a6a3d5c7ab0e71 0x11345004cd78c1e 0x336e0c981e099b3))))))))) (q (q (q (q (q (q (q (q (w 0x17e266ec5d10c31 0x25b266fc5f308f2 0x128444c496d861e 0x1ea2671c89d19c3) (w 0x1eda672c095013e 0x3396672881b0122 0x229a673c4a11139 0x334c4424ce98942)) (q (w 0x33ae09f8a1699a7 0x13ca676c4231409 0x2040744cef827e 0x338e67188a699e3) (w 0x227440a81f90f61 0x33d6250881e99e7 0x12844704cf79036 0x33ee0ca81de99f3))) (q (q (w 0x283a605cc0b1101 0x180c2f94cfd825a 0x33de67b88288c07 0x79c074897919e5) (w 0x340609f8b4299ff 0x20a4681c4a11035 0x341e25088ce9a0b 0xc3c44c4d0991d6)) (q (w 0x226404f88149a17 0x4c00687589a1b 0xc740064d0f9216 0xc743a24d118646) (w 0x6ac1ec4d138646 0x51c05d81e29a2b 0x93412582f89a2f 0x34661348013001a)))) (q (q (q (w 0xbec17c8069177d 0x346e0d383d4977f 0x346268ecc93177d 0x34741ea4d19802e) (w 0x206a690c2bb1a3f 0x4c39f4d23894a 0x208c00b8823001a 0x1a5c27386589a4b)) (q (w 0x34a625287a89a4f 0x3400980171071 0x128c44e4d2b9142 0x19ea697c7b11a5b) (w 0x69c41c4c45988a 0xe1c1e84d318346 0x226a69ac2c11a67 0xbe269bc8a30846))) (q (q (w 0x2f5269cc2a50542 0x2f3a693c6071a4e 0x3042374d3b8432 0x196269ec54f167a) (w 0x1340bf4ad995b2 0x350625188dc9a7f 0x329a6a1c4a51241 0x181c2f94ca78c16)) (q (w 0xf5215ec2bd1a8b 0xdb41e84d478576 0x2a4e2518a929a93 0x186a6a5c21d03c5) (w 0x6446594d4d8bfe 0x353e58385849967 0x2ec05780b50035 0x354e67088a69aa3))))) (q (q (q (q (w 0x11ba6aac4a10f85 0x79259ec54f167a 0x35660ac8d578176 0x9342618d3d1601) (w 0xb0c0d58adb1ab2 0x128c45b4d3d858a 0x356e1ad83d29ab3 0x357665580c703c9)) (q (w 0x1f1a6adca4d1ab5 0x1f126afc8df0946 0x1ac1ea4d618956 0x35960d381e11ac7) (w 0xf4a6b3c35b07b1 0x1a5a652c1e1194a 0x108c4404d698c9a 0x32966b28ca49ad7))) (q (q (w 0x35b60c284e502f9 0x1e926b7c1470096 0x12943ec4d718956 0x35d623e86109ae7) (w 0x35de34c8697058a 0x1f626bcc3751a92 0xa9c0be4d7b8946 0x70c23f80849afb)) (q (w 0xb142fc4085837e 0x31f63318c7c9aff 0x32b64688cad11f1 0x2a4c6aacd550f6d) (w 0xfd2656ccad1b03 0x198c2c84d83877e 0x4246498643058a 0x1a62084c01918ba)))) (q (q (q (w 0xdd42c8c6971aea 0x35d66bc83f098bb 0x31926bcc5410c85 0xec17e4c6584f6) (w 0x67c2a54d85806a 0x79c2c24d8788da 0x29c056873e9b13 0x208c40c89a89b17)) (q (w 0x363e2df86149b1b 0x1440bf4d91861e 0x365611b85849b27 0x29326cbc6550d2d) (w 0x17444eb4d99901e 0x1a3c4154d9b8c3e 0x17fc413865b1b3b 0x1a3c4134d9f9b2e))) (q (q (w 0x20ac2e9898d1b43 0xefc1f74da38cb6 0x369e193861e9b4b 0x34926d0cda11055) (w 0x1a626cfcd9f1b46 0x17fc34b4da393ae 0x36ae180893c9b53 0x33d26d6c1a10a91)) (q (w 0xc040714daf8afe 0x214628988509b63 0x36ce30085cd0835 0x36d644985130fa1) (w 0x36de3e685130ee9 0x36e628685130fb9 0x36e43f4850f11f9 0x238428a87da9b73)))))) (q (q (q (q (q (w 0x23f26ddcdb911de 0x143c4674d5f9abe 0x143c3f14dbd8fb2 0x143c47d4dbf91ee) (w 0x1ce42c24dc18fce 0xefc1dc8d249b87 0x371e331882a9b8b 0x28525fec1e917f9)) (q (w 0xd3c1e94a15816a 0xf541618caa9b93 0x15442a44dcb87a6 0x373e1e083f09b9b) (w 0x25e43d4820f103d 0x37461628b4e92f3 0x305a6e9c067010d 0x370a6eac32f066a))) (q (q (w 0x4740c34dd78ada 0x376e04f88809bb3 0x327a6eec42d1655 0x195c20d4c9f9706) (w 0x14b41dd8dd89bbf 0x2bde28e8af69bc3 0x378e0a181471069 0x16526f2c2210b05)) (q (w 0x167c3c84595880e 0x1e5e2cf87968f23 0x21e21d3c59f074d 0x2cc5ed487980ce) (w 0x32561d78c9497b7 0x32024bcc97919e5 0x8c46424cf3844e 0x30e62018c38990b)))) (q (q (q (w 0x373a6c5c0b11b15 0x5246f14dcf844e 0x1d1600b87449bc7 0x34ea64dc6291935) (w 0x98c6934d3b828e 0x36ce2d18db29a4f 0x33fa2c9c9b50b25 0x13845864cff8396)) (q (w 0x325e2008c96961b 0x35d25ddc4191775 0x97c6b74d7584c6 0x37861338de09adf) (w 0x21d242ac41110a9 0x90c13948758ac2 0x303e4da8c0e84e7 0x32606480090195))) (q (q (w 0x32e0b0800b02c9 0x4220b0c2690e89 0x2c6b7410986b2 0x1d1616d861082cb) (w 0x35be10f82310195 0x30226f3c3cb07dd 0xcb430f4c098c6e 0x46c0c880849bd3)) (q (w 0x22c53d40858022 0x29ee1d483ee8237 0x108c2d74deb9a32 0x16842d1861a8b5f) (w 0x37b60c887f08c37 0x34a26f7c073091d 0x1fd2694c81f046e 0x128447a4df18402))))) (q (q (q (q (w 0x12846944df391ae 0x37d60a481de9a53 0x171a6fbc21507e1 0x13ac09145c78ee2) (w 0x37e605e87ac8ee3 0x37ee0a981571961 0x1cfa4bec0af12f9 0x292a6fec0bf0172)) (q (w 0x16fc4914dff817e 0x5c6584e01922a 0x4c00b87749c07 0x2272702c90f001a) (w 0x119c5c14e078afe 0x382e305861c9c13 0xf4a240c481010d 0x203c1e94e0d8202))) (q (q (w 0x38461318a191c1f 0x2b3a709c55d0d35 0x182c34d4e15866e 0x38662ea861e9c2f) (w 0x386e3058ad91835 0xf4270ec56d160d 0x23721c2c2f7070a 0x247c70fc7c5094a)) (q (w 0x4c00b82509c43 0x5822cfc59f001a 0xbbc1f74e23869a 0x1b6438442ef9432) (w 0x38962de868c8e13 0x124a713cb0b0afd 0x1ea254dc0bf1536 0xc8c1f74d239a46)))) (q (q (q (w 0x36d44414e29877e 0x10f4200848a9c57 0x38b62df8678887b 0x1232717c2c51a3d) (w 0x2fc53745b98b72 0x6340c586ae94df 0x38ce0d0854a9c63 0xbfa5d3c46d174d)) (q (w 0xcd47114e358156 0xd5c1e84e37865e 0x31761318c5c9c73 0x349a56ccad90d2d) (w 0x1c8a71cc2c11c72 0x14ec2bf4497892e 0x38f62ae8cf49c77 0x164456c88b90cb1))) (q (q (w 0x38fe5ca86109173 0x2b62720ca8b0db9 0x1ea2721c8b905be 0x12c46e64e458622) (w 0xcdc2e7861e9b9b 0x3926211881a9c8f 0xe7c289813314d9 0x13b40ac8cb49c97)) (q (w 0x4c00b87cc996b 0x39363ef800d0fbe 0x5c009800d0f15 0xaec6494e4f9206) (w 0x5c006824c9ca3 0x4c00688409ca7 0x220272ac8d5002e 0xbaa72bc8d704e2))))))) (q (q (q (q (q (q (w 0x108c04a85b11262 0x267c13888410b16 0x197c3a7848b0eb2 0x198432e88350cb6) (w 0x3c18085ff1182 0x100c00c80150802 0x6400d869710ca 0x33122c5c00f002a)) (q (w 0x6ac165801100e6 0x24c6270823b182a 0x3316347857b11f5 0x2c2c34c85671261) (w 0x1a3432d865f0a5a 0x168c2ff86090c2e 0x27d41f8858b0d2e 0x162e1f783310676))) (q (q (w 0x93454b868f1c9d 0x5c009800d1a1e 0x193432a859f04d2 0xcc45c8858b0b4a) (w 0x168c30c458b87de 0x2f042e445a18b42 0x24c612683d08b93 0x58400b800d04d2)) (q (w 0x168c3058b918026 0x1a5c2c583bf0772 0x2cf22c5c58b0d0a 0x25446e4bc18216) (w 0x4fc09687da9cb3 0x1ad613886b49cb7 0x4c00b800d1091 0x1d7c102801a9cbb)))) (q (q (q (w 0x81410087a49cbf 0x1f4409788829cc3 0x7d43dd4e5b9cb6 0x4c00d4e6383e2) (w 0x39764798e5c9ccb 0x285a687c0171a1d 0x9c448b4e6784e2 0x27c2434e699126)) (q (w 0xe02736c4231cd7 0x16c6574e6f827e 0xfca738c2eb05ce 0x4fc4e04e73843e) (w 0x19e431285ac9ceb 0x35161608d449cef 0xb9a73cc42310b1 0xd40ef4e7b8562))) (q (q (w 0x39fe18783e69cfb 0x3a061cc81f307c9 0x3a0e0a2814f0499 0x285a742c09f11a1) (w 0x2445074e87813e 0x1bf43c44e89861a 0x2bb449388a68dfb 0xcfe152833e924f)) (q (w 0x1ff42b688b30e71 0xfca576c52111ca 0x2aec5bf4e8b8652 0x9ec17e4abb8732) (w 0x3a3e04881d09d1b 0x2072748c22303c1 0x119c4674e938122 0x7840c9899e9d2b))))) (q (q (q (q (w 0x329665281de9d2f 0x16c15c4e99832a 0x3a5274dc2e705d6 0x65460e4e958942) (w 0x3a7e0cc899e9d3b 0x267a750c08b1511 0x6444ef4ea398ea 0x3a960598a8893bf)) (q (w 0x2b025bac46916e9 0x2b450f4ea7898a 0x3aae37282749d53 0x31d2503cc2f140d) (w 0x64c58e4ead88ce 0x3abe383837c963b 0x1be2758c0bb133d 0x17d2759c3270642))) (q (q (w 0x17d2230c60108c2 0x2adc6e145f588c6 0x23843dc87fd0c03 0x79c0fd81f703da) (w 0x7cc3ed88b311ca 0x2a162c48a849d6b 0x23822bbc1430aed 0xef437c4eb78946)) (q (w 0x21b62af886c9d73 0x238275dc2351b85 0x156c6154ebd8956 0x9ac17b4c2b882a) (w 0x3b0675e87b89d7f 0x233a761c4a5119d 0x196c4ea4ec58946 0x3b262e6861e9d8f)))) (q (q (q (w 0x1be2765c13b0d41 0xfc4191831d06da 0xdb44fa4ecd87e6 0x3b0610f8ec09d9f) (w 0x6fa6a6c5cf1a99 0x1ce42bf4ed185ba 0xa8e01b82a29da7 0x3b563048e190835)) (q (w 0x2e2276bc64d0d31 0xdd45974ed9876e 0x3b761ba86989db7 0x38b2641c21b1905) (w 0x196c4764edf8c8a 0x286c23e841a9dc3 0x4d47654ee38c3a 0x3b961dc83f09d97))) (q (q (w 0x160c2b68b0b0b09 0x364458a897e9dcf 0x1e143254b1584e2 0x26c04b86ac8f0b) (w 0x3bae72d881c9dd3 0xba2771c4e11dc5 0x18345b04eed92e2 0x1be2306c61d0c3e)) (q (w 0x1a5a5b0c3390666 0x2b5c1f44eef86ea 0x3bc638e8be295af 0x2a22779c2a91319) (w 0x13443254ef581b2 0x3142268c6790cfe 0x19542c84ef78602 0x3bee2b3869a9df3)))))) (q (q (q (q (q (w 0x15fa77ec5d50835 0x1ff277fcb2f1572 0x8cc2c14f01845a 0x3c16110894e9e07) (w 0xba2783c07f0391 0xf92784c30d012a 0x21341a54f0b8736 0x3c36623887a909b)) (q (w 0x39ba787c2c30c71 0x3c4e5cb8f11939e 0x63a5dccbb906fd 0xf620c7c6a70d96) (w 0x25c417646cb835e 0xb6c1ea497183a6 0x3c5e05f82fc9e2b 0x74278cc091142d))) (q (q (w 0xff427b4f1b9256 0xb140a84f1d87f2 0x91c07b884c9e3f 0x3c867768c46909b) (w 0xfa25dfcbbf02a1 0x3c961cb8f23862e 0x3c9e09f8b5b172d 0x3c821efc70907bd)) (q (w 0x2e456347098122 0x3cae250891e9e53 0x2462796c05101c5 0x108c53e4f2f8942) (w 0x3cce6a381509e63 0x1b7271ac2c51c69 0x2fc17f4f3584d6 0x3ce6286857a9e6f)))) (q (q (q (w 0x1f1259dc50d1675 0x3cf646e8f3b8946 0xbea37fc6ff06fd 0x106a79fc2bb063e) (w 0x376c4094f418102 0x1f4468087ca9bb7 0x29c461e87d09e87 0x29c457787d2987b)) (q (w 0x396c09987ca94e3 0x27c0e94aef89da 0x394a7a3c12f1e8b 0x60a729c2690026) (w 0x30b27a4c04f0786 0x2de2616c5f10806 0xf7412a4f4b8bfe 0x25bc1f383a30742))) (q (q (w 0xce40b04f4d861e 0x3d466288f4f8666 0x324a7a9c3651099 0x3d561ad80110596) (w 0x3d5e46c868f11b9 0x383c1e84f598942 0x3d6e347891e9c1f 0x242c6874f5d9232)) (q (w 0x3d7e727868f1a1f 0x1eba7b0c5d30c31 0xb2a7b1c7c70736 0x3c542a680730bda) (w 0x1a641e9869b0f32 0x3c5662f85670342 0x2fea7b2cad31cd1 0x1e2a5fdc0730bda))))) (q (q (q (q (w 0x3da63ac8f678d1e 0x22927b5c68f1231 0x240a7b6c2c90d1e 0x13ac09249038d1e) (w 0x13ac5094f6f81f6 0x3dce02981829ee3 0x1c8a7bac2cb07a9 0xf927bbc5550aa6)) (q (w 0x1c044bf4f7987b6 0x1a3c474470185da 0x3df64de8e6e9ef7 0x3827bfc2c117d1) (w 0x1aa27c0c52d0102 0x9c47374f8387ba 0x7ec7be83e89f0b 0x3e2603f80e09f0f))) (q (q (w 0x3a7a7c5c2bf07a9 0x1fc0e24e9f833a 0x1e405380e09f1b 0x3e4671183d29f1f) (w 0x3e4e0d781ad1081 0x3a27cac06b01c1 0x5c7324f9782ee 0xdc40b04e65801a)) (q (w 0x3e6e08e81c29f33 0x21227cec3391c31 0x21327cfc19d0332 0x293c1c14fa186c2) (w 0x3e8e027817c949f 0x3e96103820f0f4d 0x25fa7d3cf2b11b9 0x9c42d74fa9947e)))) (q (q (q (w 0xe6c286867e8b5f 0x1384274817e9f57 0x3ebe1a883d29f5b 0x76e0a380a903b5) (w 0x3ec6440839b11bd 0x4c00680170ebd 0x2d660c98b589f67 0x4c00680170eb9)) (q (w 0x3ede10387fa9f6b 0x21027dcc4a111b9 0x18146164fbb8942 0x26344534c2d8836) (w 0xe0a7dec5bd0b7e 0x1c627dfc3d1068a 0x31444534fc18966 0x7bc3fa4fc38942))) (q (q (w 0x229434788a89f8b 0x3f260ce88389f8f 0x5827e5c2d71ca5 0x3f364f088b9066e) (w 0x23ea7e7cf7b11d9 0x24727e8c8f70d1e 0x1e9a7e9c9190b16 0x16427eac1ef03f2)) (q (w 0x5847074fd784c6 0x391672288289fb3 0xd027edc23107e5 0x1d327eec25f04c6) (w 0x32743d4474d8462 0x7ac3ff4c9d9faa 0x100c23682569fab 0x7ec0fa87d29fbf)))))))) (q (q (q (q (q (q (q (w 0x7ec10687ca9fc3 0x1e941978e4c9fc7 0x1f227f2c1f903ea 0x1faa7f3c1f503de) (w 0x3fa67f387cb0402 0xfc41f7833b0475 0x31ee3a88c7a9fd7 0x244a483c9071f69)) (q (w 0x12845028fb58846 0x145446f4fed813e 0x394c1e84fef8fb2 0x3fce1978e729fe3) (w 0x3fd63ed820b0f71 0x1e9a3dec7bd1cc9 0x398673087c90416 0x399672682011f65))) (q (q (w 0x3fde3dc8e8f1039 0x3fe60fc820b0f95 0x3fe43d481f50f49 0x1df61d6877c9ff3) (w 0x200a7fdc19507a9 0x39967328e4d0402 0x6fc0e284e90245 0x3ff619783ec8247)) (q (w 0x3fb628781f51fd9 0xcbc16f8efb0475 0x386a77dc3f107de 0x27c6764e1b84c6) (w 0x6841d48fea99db 0x388c1e883d31ca6 0x3ffe4f0858b1c36 0x2ed436886271915)))) (q (q (q (w 0x388c1e98189167e 0x19844f08d2711be 0x19ac7f688d711b6 0x199c7d3850f03ea) (w 0x2ed47978f56976b 0x199c7ff8fa70d1e 0xd025dac57502d2 0xea453d83f11dea)) (q (w 0x1e5c69385f91ca6 0x322e4f084670cc2 0x27847118e111171 0x3e9e3a283d09deb) (w 0x3bec56c83870c1e 0x322c3308ef504c6 0x15d41728fff176a 0x3faa5dac66702d2))) (q (q (w 0x384460983f1036e 0xf441e98e530752 0x27842c58e1b1c46 0xf4c5dd88109df7) (w 0x20460d085671b5a 0xfc419a8feb8476 0x2ed41d6866707de 0x2ed60b4857509da)) (q (w 0xaba768c3eb1da1 0x8ac6434fed8ba6 0x38461a68e109fff 0x3bea800c2c90bf1) (w 0xb943338efb9c2a 0x1642801c1690aea 0x13742c9483d907a 0x2ed43368d08a00b))))) (q (q (q (q (w 0x8ac0e14d09a006 0x1ee419a8c8aa00f 0x23ac17283ef0956 0xea41d686f8a013) (w 0x19847e78d272012 0x2ed480186670cda 0x322c6814bb59a12 0x1ea419783351dea)) (q (w 0x20a41f786610956 0x15d40b486671df6 0x3672681cbb505ca 0x349471c88270cce) (w 0x340c1d483b1075a 0xb7c1a04bb5976a 0x34261b781829a07 0xba26cec24d0bf1))) (q (q (w 0x200c7d949839306 0x3bee2a185f09deb 0x38447d9cc130bfe 0x388c1e883d31ca6) (w 0x2b62801c9e1197a 0x400c7ee8d030cc2 0xb94333866b14fe 0x119c6c0500987de)) (q (w 0x327c6c0500b8bf2 0x390c80585ed0592 0x19ac53f866115b2 0x402412f83370cce) (w 0x1f6264fc3ef05ca 0x6244c1809f1916 0xf441e98e110562 0xcd471b8e4d0cce)))) (q (q (q (w 0x327c118833b065e 0xfbc1f8830103ce 0x322e4f08bb505ca 0x199c64fc68f0fcd) (w 0xeb47268e390fc6 0x322c1d483af0762 0xebc4374c8b976a 0xcdc53f900290df)) (q (w 0x258c71bc3ef0cd6 0x1f2c1d7866710de 0x21be1728bb51916 0x32da5dacdbf11d1) (w 0x55c5e74c8b8146 0x1f1c04a88de996f 0x396672c87c49b7f 0x3dba170c2e10901))) (q (q (w 0x3046fe448186ee 0x249e17289269bfb 0x2bba65ac14b1969 0x8442bb4aef86f6) (w 0x3dbe2c58e1a8aef 0x215258ec2131639 0x40c7064855881a 0x21613180849c1b)) (q (w 0x171a7f2cfe51fc1 0x89430045c78b32 0x3a260fb8e888c03 0x183261dcadb1875) (w 0x150c1ea460d84ca 0x402610a877ea007 0xbba042c2150109 0x186c77142ef8752)))))) (q (q (q (q (q (w 0x402e0368cc89dc7 0x17cc1e885a302c1 0x34d47f8500d9432 0x360230dc61b070e) (w 0x10546034d35817a 0x301e59e84c709b6 0x330a7f8c2d7166d 0xcdc1c681e51a6a)) (q (w 0xd547e68e230592 0xf541e982d7069a 0x34d6437821f13c2 0xb7c1658fcd07a1) (w 0x34d2807ce1115b2 0x19841f7886f0356 0x404616d8e529a6b 0xea41d88ad9182a))) (q (q (w 0x27844378d35075a 0xea471c8b908763 0xfcc565900f075a 0x27841d88d6507e2) (w 0x390a1d8c86f05ca 0x20c46ef486f9fba 0x34d613389d70d32 0xec26efcfdd14f5)) (q (w 0xb5c16543b18cce 0x403e1d483f09c73 0x2122809c0112015 0x55c0a9838d18aa) (w 0x385472e415383ae 0x153a80ace1b1c22 0x2eec60a84c70bda 0x54c1c783550356)))) (q (q (q (w 0xfbc4378d03053e 0x2b642fd89810722 0x238410d8db911fa 0x24d410f89251bbe) (w 0x54e335822311f2 0x17fc56c834d1691 0x88c1728153202a 0x20920a9c6670762)) (q (w 0x144c3d2486f9c92 0x54c6d049258f8e 0x2b642fd8d8e9303 0xb946ef8e451052) (w 0xfac30d4e45905a 0xea671b83ad0752 0x1de44a18a1d12b1 0x20941d488291c8a))) (q (q (w 0x8dc41682e50cd6 0x144c4c083b1103e 0xec440f82350f96 0x199c0a9881d105a) (w 0x1de61d88fd08c37 0x404416d8fcd159d 0x2b644f083d507a6 0x2b3e2ae8efe9303)) (q (w 0x1de63bc82e51c22 0xac4708c18907a9 0x1b5c722c2e903a2 0x17ec30a87810d72) (w 0x3f7447c8ad9126a 0xebc1f78e370602 0xb943dd80911fd6 0x54e0a981e70762))))) (q (q (q (q (w 0x10742118b2b11a1 0x27c54488d0875f 0x1f741d78a050116 0x23d40a982311b76) (w 0x1de430d81e70cd6 0x2b3a0a9c3b111c2 0x1de417283a91bbe 0x19843338153046e)) (q (w 0x30ac666869a82a7 0x3b0c3dc43a98aba 0x186e58e8848875f 0x1f2a3bcc1f10f4d) (w 0x156c6e14b5196a2 0x7a43bc455b9e06 0x54c1f8477996a2 0x333671183d09857))) (q (q (w 0x2b6472186072022 0x30ac1d683f313c2 0x3972615c153201e 0x1df449783b1129e) (w 0x19840a98c2b201e 0x1df66b987a482a7 0x22c20a9c66702a5 0x144c3f14c2b9e3a)) (q (w 0x15744d54d7391d2 0x363c4a589589b87 0x377e19181509297 0x32b271bc27913d5) (w 0x5341c74e49891e 0x3f36055823a9dff 0x1f827e8c2c52019 0x1d62806c8e70a26)))) (q (q (q (w 0x3f5440f501598ea 0x54264ecc9d0f76 0x7a43ff415382a6 0x244c18887be9fab) (w 0x406625287bea02f 0x54a80dc4a50f81 0x7641c241538cda 0xeb456c89812022)) (q (w 0xe164f083ef14f6 0xf4c17781d7071d 0xc741918e431c46 0xe164f0838507d6) (w 0x279a4c0c3291fd5 0xb944c0814d1986 0x28641618329070a 0xfac177838f0202))) (q (q (w 0xc747118e4307a6 0xe164f081530646 0x303c4c0cb950d35 0x2b341c283a90aba) (w 0xbbc32b838f0202 0x390c41e8e2307a6 0x27841f5831d0646 0x404469942ef82a6)) (q (w 0xfbc53d83ad15b2 0x38da177c9e105de 0xe166938fd10646 0xbbc1f9900f1c85) (w 0x54c53f83850cda 0xcac6538dea85df 0x199c17743859c2a 0x54e4f08153070a))))))) (q (q (q (q (q (q (w 0x2d443f581fd0f51 0x143447c42ef8ef2 0x3ab21c2c92111d6 0x128447b43a98aba) (w 0x1de619183f4875b 0xfb20a9c66b02a5 0xaec7294a19866a 0x2d461d28b4494f7)) (q (w 0x1d3c41c875d0f9a 0x20e41d287cc9987 0x3f847f188149bd7 0x38de10587b09c2b) (w 0x11aa721c21913c5 0x2bc1204fd1814e 0x1b2e16186ca9fd7 0x199c4548f6d07a9))) (q (q (w 0x3db641c81af1072 0x403e1aa81ad07a5 0xafc7c84f6d9eda 0x6647e44f9187aa) (w 0x34c440a81ef0fea 0x3db60a98f6c9f93 0x106a80ec35507a5 0x3d6280fc42b135a)) (q (w 0x44664846d08d2 0x932810c6670cda 0x408e1ea83d306aa 0x4086810902595b6) (w 0xac44b65027835e 0x123c2fc85fb0116 0x21047b384670be2 0x16fc33387590942)))) (q (q (q (w 0x409c0d682510e9e 0x3d9e0a88f6d2042 0x408a481c9031215 0x6743f54f6d8032) (w 0x6543af5021834e 0x11b47b550278346 0x19b448f80111992 0x1d72814cf670cce)) (q (w 0x3db67b390291eda 0x6bc814c1ad0eb9 0x3d9e7b38f6d2057 0x152c2588551173d) (w 0x38dc3e94b9f8a9e 0x45c112817c9c6f 0x3f167e288149edb 0x17cc13c85a31f21))) (q (q (w 0x3d62720c2c31c82 0x39044818f911e52 0xb0c1ec835714fe 0x2d5e1638b569e53) (w 0x3ca60d78f291ecd 0xb14816c35507b1 0x40c612683d8a05f 0x40d656d9033849e)) (q (w 0x409264fcc9f0fc5 0x119c7c950379e52 0x1e2c16284a10bf2 0x94433387590d1e) (w 0x3d9c7949037035a 0x81c0fd87ea9e53 0x159c2a44fc59f8a 0x228c0fd8824a06f))))) (q (q (q (q (w 0x40ee0fd873ea073 0x20e281ecfc90332 0x67c81e503ba076 0x40fe02880e0a07b) (w 0x29fc48f8e411ed5 0x390616183d906ae 0x3d6e48c86671eb5 0x3d9c720875d205e)) (q (w 0x3906794902b1e52 0x3324347846d1239 0x3ca600886671246 0x390479488cd2045) (w 0x6bc3ba4f298cda 0x39067948e41035a 0x93a499c0731265 0xb141ec85f90806))) (q (q (w 0xe8c7914f29a05e 0x217642e841a9e47 0x3d9e193827905f1 0x40ae03980111991) (w 0xf52817cae52045 0x40ae56d90232056 0x1a62820c3271c31 0x27cc237504386e2)) (q (w 0x11440c149ed93da 0x34dc44c5045889a 0x41265f7848aa08f 0x2442815c66d2055) (w 0x40aa488c9150d1e 0x26d46ce504b8cce 0x17c4201824ca09b 0x3da42ff8a971506)))) (q (q (q (w 0x29fc82581ad035e 0x36ac3ad504b9c82 0x412e333904a9b57 0x413e107820d0f49) (w 0x3f240d38207204d 0x40f681e8fc49f93 0x1ec2828cd8b0921 0x3e967d287f5040a)) (q (w 0x253a25ac4b51f81 0x6a45b94fc183ce 0x440d78cc896e7 0x414e23285469993) (w 0x1bd225fc1a5097d 0x1a8a82ac41508f2 0x104471d5057816e 0xe361c683d89c77))) (q (q (w 0x119623281af0a95 0x41664b7830f135d 0x2b02235c0b708d5 0x414c2c9505b8986) (w 0x41761878614a0a7 0x2e8a82fc6b905d9 0x33225d1cb0709f2 0xe44712506188d2)) (q (w 0x2bbe5778eea9c4b 0x223a775c3311ca5 0x6ac6524bb7976e 0x419610187a4a0c7) (w 0x21c25e7c159179d 0x1f62833c517138a 0x8243d350698a26 0x41943e4506b83fe)))))) (q (q (q (q (q (w 0x41b666581e4a0cb 0x38407382dd010d 0x41c6104801aa0df 0x41ce0d181a70eb9) (w 0x2fa283ac2c318dd 0x69c59250778cb6 0x41ee21c8a86a0f3 0x5fc0c283730249)) (q (w 0x41968359064a0fb 0x1e9a83fca7110f5 0x207a840c1f703da 0x398e7fc87dd1cc6) (w 0x3fe647b81fb1149 0x2052841c4a11091 0x42163fa87d303d2 0x37da843c1f30f91))) (q (q (w 0xcd407450898772 0x564655508b809e 0x423e0f98896a11b 0x24b6740812d1259) (w 0x413c3ee82090f75 0x413e10688489d03 0x421a848c3371b05 0x128447e508783da)) (q (w 0x425604a801aa127 0x207a3bcc3bd0ef1 0x3f1444e87ff03da 0x42664e181cea12f) (w 0x5fa84dc32d1d91 0x1aa284ec117028a 0x38dc44e509f8742 0x3edc44c4e379d02)))) (q (q (q (w 0x428661e83e89f6f 0x1e926c1c3351b05 0x7fc10187cd20f2 0x4084592906aa147) (w 0x72c85187c90ebe 0x1f2c0ff87eaa043 0x78c0549064a0d7 0x40864fc902102b2)) (q (w 0x41ae842908720d5 0x1eba842c5210b09 0x582843c7bf04e2 0x1632851c3510576) (w 0x428c1e950a59e1e 0x1fc16550a387aa 0xc9c74650a780f2 0x28be0ca8a2ea153))) (q (q (w 0x24c2855cb1d0f99 0x3c3c852897b0332 0x3c3e0968f449263 0x932773c2291dcd) (w 0xc0468f50a58586 0x39ee1808e7aa15b 0x42be4898271111d 0x270c7a250b1861e)) (q (w 0x42ce11085849387 0x42d6049831b141d 0x270a2f0c5e11b1d 0x80c3d450b7825a) (w 0x52c5aa50b98fd6 0x42b685683e896ab 0x23e27dbcfb711a1 0x20b285dc809040e))))) (q (q (q (q (w 0x204a85ec8fd03f6 0x42da85fc88503f6 0x20f46f350c184e2 0x2c6c52850c38b22) (w 0xcac69089989637 0xcdc77550c593ea 0xd4419181609dd7 0x278416283d11a3e)) (q (w 0x77c7f581e4a18f 0x420684090b89fd7 0xe04180808b1d7d 0x1b5c38383e903a6) (w 0xd417f4ebf8e2a 0x42e61aa8389049e 0x13d2343c6871615 0x2bbc40950c98e92))) (q (q (w 0x9c45274aef9cb6 0x433604f8a04a197 0x13da867c9c909ed 0xb422c50d18846) (w 0x340440d50d38072 0x222a86ac8cf1102 0x435e47388251a02 0xa322b4c5690e95)) (q (w 0xee468c50d9806e 0xa8c17d50db877e 0x399c47342a385f2 0x1ee2733c81d1106) (w 0xee45f44e939d26 0x278453d50dd87de 0xfbc6d290dd0772 0x437604981d294f7)))) (q (q (q (w 0x23ea86fc64d165d 0x129448f50e18942 0x287c2348758a1c7 0x8f406f4a1f891e) (w 0x43960598d6081bf 0x3cf2873c32d1e79 0x283a874c0bf0156 0x3bb40e950eb874a)) (q (w 0x2372876c0911ddb 0x3b438c50ef92e6 0xa5465744d589aa 0xba4078805d0052) (w 0x1ae40e981d105d6 0x1aba38cc3670dae 0xba4078802900ba 0x25447a281d105d6))) (q (q (w 0x343a014c09f0d9a 0x84c0ef405d8c16 0xa742e34caf832a 0xfa438c83e68b8f) (w 0x3b40e747198e2a 0x1d62076c12902d6 0x2d6469d81df0322 0x2a405187588253)) (q (w 0x6f60de80e096b3 0x202c10781290f89 0x20ac10687e7040e 0x1d62878c1e703f6) (w 0x43c40a18147163a 0x20ac3f3880b0f8a 0x7ec1068207041e 0x43ce32e8914a1e3)))))))))) (q (q (q (q (q (q (q (w 0x2c7466d80b71e79 0x50c3ac50f583ce 0x2d643bf4143828e 0x1f9c10587c503ce) (w 0x3caa87bd0f50286 0x40460e88dd17d6 0x1f9c10587c521ee 0x22a40f390f50286)) (q (w 0x32046874c1da1e2 0x194072832f066a 0x1f140a180a303c2 0x202c10082050fce) (w 0x43c445481e7183a 0x5be0b7887280cb 0x21ca60ec3b71a1d 0x1fc19a8d0f076e))) (q (q (w 0xef460e50f59016 0x43d487bc3ed183b 0xd401780e100fe 0x22a4080819f0eb2) (w 0x43d640587c50fce 0x43da87cc02f01cd 0x159c80350f780fe 0x43dc19a8d0f023a)) (q (w 0x6fa803c80b00fe 0x5be405900702de 0x5ba803c11d037d 0x7bc3f387c521ea) (w 0x19441581f503f2 0x19687888a903ce 0x1fc4398f97037d 0x422c687416f865e)))) (q (q (q (w 0x3e5e0df816f023a 0x286608e8a191a1d 0x36c1f6508b983a 0x30747cb908b02fa) (w 0x7bc3e2880b02de 0x79c0ef882b03f2 0x36e03290f11152 0x5f40278cf31a1d)) (q (w 0x3ffc60e8a19183a 0x28667d18d0e82df 0x7bc3e2816f1015 0x43c445481e703f2) (w 0x2f479e416f80ca 0x1a40c881290eb2 0x6945ac412983c6 0x4a440582050f8a))) (q (q (w 0x36c0b7882b03c6 0x78a06dc06503ce 0x202c0ef819116b2 0x82c100882b0f8a) (w 0x19406d87e703ea 0x3f0447d406583ce 0x28440bf406580ca 0x69c62a40db8b02)) (q (w 0x5be6eb85828253 0x2040e0817901d1 0x68461a84c682f3 0x2a7c58841919b5a) (w 0x2a7e1d286d11286 0x2f1636889431789 0x23ea62ac12d14c5 0x375e26c84a10afe))))) (q (q (q (q (w 0x1bf632586fd0695 0x3e5e27184e10d31 0x2caa7d1c21b03bd 0xc44494508b889a) (w 0x33364858ccc9253 0x13d210bc21719f5 0x2e4127497392e6 0x41459e4cfb9e6e)) (q (w 0xe1c1ec50f1835a 0x351c5638012870f 0x2a457e43d98586 0x43d633188a2958f) (w 0x20e287bc5430919 0x217287dc15902aa 0x104420a8aab0b9e 0x3bf677e898c9557))) (q (q (w 0x187287ecd9f1059 0x380a87fc6190552 0xb82701c013001a 0x440624780e300ce) (w 0x37be1658b371bdd 0x1b7a881cd4917d1 0x1b7e2e9868d0ba6 0x1eb2882c3bb0d19)) (q (w 0x2e403a50d3a1a6 0x441e23480711266 0x542884caef039d 0x1cc664510b85fe) (w 0x1e5c63e510d8596 0x4cc43d4c7d8c86 0x30f483f510f8fa6 0x44462b58830a0ff)))) (q (q (q (w 0x2ce2889c1f31e8d 0x2e542a584b10312 0x1a2422c511588f2 0x18242ff85928d13) (w 0x440398d66a22f 0x44660c488589acf 0x121a778c5ff1de1 0x1a4c36f511b88b6)) (q (w 0x1b8e2d080170dc6 0x3420d86530dbd 0x1b8c7b485a10f5a 0x215432d848f08d2) (w 0x2fa2371c5ff0cbe 0x1b8c060911d9bde 0x17fc32e86610cb6 0x106c4eb84be8dc7))) (q (q (w 0x1744526868c897f 0x168412d81a5097e 0x195432e865f10aa 0x37e46d1511f8dc6) (w 0x16843718655223e 0x33745f146e3a0ae 0x2f764eb8bdc9b47 0x168432f88550836)) (q (w 0x1b7e36f8f5ea0af 0x3da400b83272239 0x17fc32d85a112d2 0x3d7e30f860b0cc2) (w 0x196c7af86930dbd 0x43236fc5ff0c16 0x43661b853f0a86 0x131c03884690a9d)))))) (q (q (q (q (q (w 0x1a64065810d04b6 0x1a341b683730776 0x174486986df0caa 0x182c37190570826) (w 0x198432f88551b46 0x28dc2d0865d0cb6 0x4361908d208197 0x23544578ef11ead)) (q (w 0x1e442ff865b19ba 0x196c7ab46df8196 0x235606586df0dc7 0x40c6c08f490fb1) (w 0xf4c5968ca301fa 0x15742a188d11f6e 0x1bcc4d1869b0aa2 0x219c72b830f05ce))) (q (q (w 0x17c440882b1058a 0x198453c865f0be6 0x236c44c86711caa 0x196c34b8d9711aa) (w 0x400c2fb4d218dc6 0x1b8c69082c117aa 0x34862a185f88bef 0x348434c86611945)) (q (w 0x34861ea83d11926 0x368e09681f3137d 0x3486371865b1a41 0x1a64329865f0de9) (w 0xfa471286149cab 0x395a712c70d0eee 0x38944a882e70cc2 0x1a4c2b3855d1f6e)))) (q (q (q (w 0xb14433830f1caa 0x17ec69082b10bda 0x236c44c865b0bee 0x19743c886e311aa) (w 0x1b8e0f9892c8bef 0x13ca433cfb11131 0x4372496c513025e 0x8d43d387c9025e)) (q (w 0x267a690c1e7046e 0x389605a80bb1926 0x3b1a72ac1a31d61 0x3b643ed4eb18cce) (w 0x8140fe889b11c2 0x3a7c6e44ef18406 0x390c4cf4f5f933e 0x20727b4cd3b163a))) (q (q (w 0x41e44cf4eb59d6a 0x238440e8b291a76 0x1f6c7b4881c9653 0x3ede470820d03f6) (w 0x415e45981e720c5 0x7a43fe81a11499 0xedc3ed9057103a 0xfca82bc1e707e2)) (q (w 0x321c82b86f9066a 0x2ca43ed505783ce 0x226c0ff820703da 0x38344cf4b29a0ae) (w 0x31dc5928caf0152 0x226c75a8b290ffa 0xa940734cafa0ae 0x1ff40d08cae9d6b))))) (q (q (q (q (w 0x2ca43fe8fb71652 0x3a5a594d0571136 0x7e440e81e70aee 0x3fd43dc82050ffa) (w 0x358a2bbcb2911c2 0x277c2bb899f00d2 0x8143fe81f9103a 0x2ca44708ff50f72)) (q (w 0x6547d1457783ce 0x1ff440e8577028e 0x8147fa81f91136 0x2ca43dc88e1041e) (w 0x277e57685828aef 0x16140d8857703ce 0x2c82576c57703ce 0x3b641de86f90662))) (q (q (w 0x2ca43dc83f307e2 0x25dc0f388cf0aee 0x80c0f5889b103a 0x1ee40f38aed0ffa) (w 0x39f463b4aed9652 0x2b2c0a94b21832a 0x1ff4590881c9597 0x2bb43ed81fd03e2)) (q (w 0x15dc59487b903ce 0x2b2e0f38aca95db 0x7c43fe8ffb1039 0xee43ed8fcb03fa) (w 0x2ca43dc88e50782 0x79c1f983f1054a 0x278c68d899e9643 0xf52657caed03ce)))) (q (q (q (w 0x20740f587fd1d3e 0x23945288fcb195e 0x2b2c5768b290f72 0x79c1f983f1054a) (w 0x2140b14b219642 0x7c474f881d03be 0xedc77887db0ffa 0x1ee40f383f11642)) (q (w 0x2165658aed1652 0x80c3ed816f0ff9 0x15dc042889b0412 0x22cc0f38b290f72) (w 0x8442c2408591ca 0x15de10881b113be 0x51c4cf80b71d89 0x3da40ef81e10f72))) (q (q (w 0x15dc470821113c6 0x5344d04211832a 0xef45a645778096 0x23ac5b080e89343) (w 0xf124efc8cf0942 0x39a345c68b06ea 0x25040e84acb806a 0x239445986009283)) (q (w 0xd8416983de8c03 0x283c366870d07ca 0xe4409381d31686 0x210c471818702fe) (w 0xa440d88883010a 0x22c40e89a11136 0x2c8615280e895db 0x59c12b818500f2))))))) (q (q (q (w 0x13c57681171166 0x11647a04b29844a 0xa9415580e9195f 0x2ca401a8039030a) (w 0x23944598aed023e 0x1c8a576c04f044a 0x19ec38684d30052 0x14b447789d507d2)) (q (w 0x15444758b6102f2 0x15ec24d84a1092a 0x22cc38c875b0f2a 0x2394458884311c6) (w 0x18044708225010a 0x6844d0889b04be 0x47c29b40298a0a 0x5e6155845302fa))) (q (q (w 0x114e02782250c3e 0x23ac22983c31fd9 0x233c0148301061e 0x2b401a803710d2) (w 0x226c02786010156 0x2552229c08b1342 0x16f40bc867f024e 0x14b447789d50c3e)) (w 0x21447288b319e2 0x26840278601044a 0x207457685050116 0x2f3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(20,19824002383790259849384938866789308708825610838030),(21,846849518089030855946956030024),(33,693282995252667918627511648273),(46,8929309629489828135026),(48,126033247002113479417102347),(50,16241279009),(56,13892804747),(61,6383294111765882896523),(66,14362001441),(76,136126074233601554334350604022784301588486),(100,927837191354318991),(101,136905372664015),(109,557138306314228841378277933192),(111,37222278540424197716425408041853223048),(118,708186330525489717430808944659),(122,103375628089503363965288518),(132,134156727476371),(134,132504171700397),(140,64383048328715367900954771),(141,87421509361679),(145,54407565547911714012545164),(148,129204562944139),(161,8928940288138948984946),(168,1425454),(169,16644579511),(176,1026919683100868776),(178,55616823422433217888854151),(183,8412728714191080497305),(188,328067762252506279119671526412889999138902),(199,19948530528354027813552134),(200,1089992070465749149),(222,66799055198962212339302536),(237,5903674260600472608903),(264,963857741969039446),(267,123705729720470),(292,194621209395299),(293,873790146729820294),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(298,14905419600110310195234),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(308,107214464712872),(313,2089335797133173826439968242941962),(314,10847144907794660253702),(315,10847144912192706764806),(324,100067437764751),(325,1035927981531660455),(326,1035927981128999046),(327,1035927981531652230),(337,8597218666330316988586),(347,2170465435547780508135207559380998),(348,1342130966025822218),(350,129207784300717),(357,1053937981860438154),(368,130302598029450),(375,711654513233231905),(415,8855301948225745174700),(421,1378164161628233746),(429,1089971177462849682),(450,9150666047630171045977),(451,101717107884186),(454,100616723710103),(467,1859799),(468,129207717453971),(470,1053965465691177039),(471,963883579619549270),(472,106115153797167),(483,1116998273120780440),(485,1116994424628682904),(492,8412526041762085585035),(495,30225396227354094496661532),(516,14794739153262386675778),(531,12027664488512367419398),(532,12027736546106405347334),(538,127008023109834),(541,963883583378350214),(542,1035947225669820618),(553,295400655028078851839675588442273285324831),(560,1085496716705767594),(562,14765629579),(565,129206509101195),(567,1053955576194228362),(576,134700644655253),(580,68916704750315353595338895),(587,123314603015258981706301506),(598,247617025176151133020431597584),(602,19109680895795185690677187267669344262),(603,1522279351851835410),(607,8412634141899722317971),(611,1089988771796639890),(616,113652751966364216383176756),(618,16617236399593237087901235419493253126),(626,977380085656101010),(652,9187505488733838868674),(653,8412692696941886718105),(660,13097638680886774136866),(662,9187505488733100589209),(663,16926990841650492131713038),(668,1117015867454570648),(670,1990813),(683,30226576963107594317611036),(685,8412728714191080464529),(692,1544765462204956694),(697,1026942224498704541),(699,6752269527285920596103),(709,16712081601),(710,1094481372414820486),(712,134156526633132),(713,1053963273178300620),(714,16242262243),(715,15705358563),(718,526949196901974034),(719,124806650757288),(720,1974501),(727,108202698242195238399959087),(732,8523418192982236782734),(738,13282160193960348811304),(739,297137347494716231541116469282),(740,2434166482744992868098160277864488),(741,136905372827879),(748,1117024664621465768),(749,9150670557827942875336),(750,1117024664621220008),(752,111225640025577310462435376),(759,1058470720626376858),(762,129758144340138),(763,1121515068297052238),(766,269902968788123804504984715298),(768,8301998689811487137878),(769,1085496717980573866),(774,9187564032778806100141),(776,1080994218401956012),(781,67705712670180088998838368),(789,93696068076206599713513494),(796,11409793163),(805,1675403390463148084),(812,1117027414004367540),(835,75264524628598618993664194),(836,75264672148494817525440648),(837,9039881982802352586920),(840,26106282090),(846,1117022464725639347),(848,14351864145614343323654),(849,13892698251),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,282280554021248159845097685010),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,31435871654542306642878486),(859,3514655),(860,3547439),(861,14499591230488700059682),(866,3449113),(867,3514649),(868,3547417),(869,11946811531),(870,3383583),(874,9150593972441799458873),(875,3547423),(876,14794739135668052885538),(877,14499591248083033849922),(878,129204361674894),(879,1121528814138753102),(880,26844479594),(881,2398346975798534291481),(882,3186983),(884,3186987),(886,2629935),(888,3481903),(890,1089992070465749194),(891,3186995),(892,963869287847886934),(894,4317051569788533760018),(895,1589801458478759958),(896,299601136580997818180438376462),(899,3547447),(900,215418191336774992334095114257),(901,80273610948675),(906,3547457),(907,3187043),(908,71946493676246668789299004826024402958),(909,3187015),(910,132506923581645),(911,1053955576194228378),(912,14942313105852063088706),(913,15052993570294320398402),(914,3318087),(916,3318099),(918,3383631),(920,3481935),(921,3514703),(924,8412728726838417309849),(925,3187027),(927,711649014735487006),(929,3383639),(930,1080994218401956011),(932,3514711),(934,1085473625417654417),(935,1035908187906162790),(939,3023201),(940,1089951383434608754),(942,1080944184179867760),(943,702641815480746012),(944,222109000089699),(945,3383655),(946,2941263),(947,7852630109),(952,1103480874954039442),(953,11142297321521979711530),(954,1116972981198831736),(956,869290946692645017),(957,3481969),(958,927825095786635288),(959,87971601817742),(962,1801504180029521972),(965,1053922586415644778),(967,2454456314850465775970684909076505),(968,2040035),(971,1859767),(972,136355885244595),(973,932345188155047969),(974,132506923507913),(975,299616552525258930575983132742),(976,132506923622601),(977,118211393167502),(981,68917073730254814762475673),(982,113812943519879),(990,810742502202146832),(998,684627416971264024),(999,72846340947973834312057026),(1015,7896026202252887867535),(1016,824246703410593939),(1031,1053937981860438171),(1032,16242098333),(1047,1090000317541171405),(1048,16175038669),(1050,819735405792378934),(1052,864771402066083904),(1053,1728659),(1054,134156526633137),(1056,927821796849270862),(1058,7895922621110390145110),(1060,1008886590141939808),(1062,34456821063449881121734662),(1064,4464634531228745654297),(1066,126458200187085),(1068,23879015370781403396653070),(1070,74962293182703809685160130),(1072,108211921663782136115421254),(1075,9150512907648506642489),(1078,15101075613),(1079,8486430102296889712670),(1080,8670996659067816575170),(1081,106115221397649),(1082,1990869),(1084,111611974123661),(1116,9150675063626861543596),(1130,136905372663886),(1153,16242262245),(1155,1080962878159519856),(1160,133056612319334),(1170,9150269686874108518416),(1171,1080969473349263407),(1172,11142342353119804121105),(1173,2629919),(1174,12618117929806504124441),(1175,132504104575136),(1176,1094481373824262278),(1177,13892935819),(1178,9150621011627119288416),(1179,9150621011629736509529),(1180,3088695),(1181,6420237140058287759494),(1182,1950094376537817120),(1183,2941215),(1184,19647110820264355939172366),(1185,3449209),(1186,1445722007819452472),(1187,1445722008624889912),(1188,36574286156377732283760672),(1189,36574286196933771584536624),(1190,1292599621294161976),(1191,1843360),(1192,3383599),(1193,3088671),(1195,3088737),(1196,13872496542763753201752),(1197,2892063),(1198,129207381934287),(1199,1400672816600907808),(1200,36573843430029008950460454),(1201,1080950781651984414),(1202,3481959),(1203,132506923622627),(1204,14765645963),(1205,118211392708743),(1206,34156139369243293977493518),(1207,11806425149669892284448),(1208,14206428078128464511811598),(1209,12618505269611430862870),(1210,13892116495),(1211,932333094467477639),(1212,1008911880251637793),(1213,1094481374092542086),(1214,1013406134097330321),(1215,11437526296992653131814),(1216,14765670605),(1217,14508844018487257410519054),(1218,10551974489564368805902),(1219,16375980203),(1220,1013416029701980302),(1221,121508920557632),(1222,16175161576),(1223,132506923385002),(1224,15101075609),(1225,931027632500050764523907579929),(1226,132506923581642),(1227,19647258394216945615552526),(1228,106115288629401),(1229,968361891486441614),(1230,932341340871843994),(1231,963850593868234838),(1232,106114214764697),(1233,3514721),(1234,1026944423119028377),(1235,1261619),(1236,1026944424931295426),(1237,120959232483488),(1238,13893214362),(1239,1445681871819423758),(1240,67705712620638843091951633),(1241,106115221569709),(1242,1802435),(1243,3383607),(1244,36574286156372784414244886),(1245,1445722008624758840),(1246,2629943),(1247,19647073926779507122053142),(1248,1292563332980850710),(1249,195611453197918226425913270294),(1250,1876188),(1251,3449175),(1252,2810143),(1253,26599578080260235488083990),(1254,8296213655892576140887563882962958),(1255,2547999),(1256,7896026205551691227270),(1257,106114617548960),(1258,9150548936445525671993),(1259,125359158264002),(1260,9150593984536427307062),(1261,113810192195723),(1262,14315123807345938333762),(1263,4340945740885208541258791042949206),(1264,229),(1265,87971601784979),(1266,10671538318),(1267,8264911540831501680686),(1268,7084265876919165763648),(1269,129204428857510),(1270,70729687633364822512582806),(1271,96217938968715),(1272,129758144315567),(1273,932341340804694166),(1274,132504104665263),(1275,19647258394225192422604814),(1276,118208238706835),(1277,2744607),(1278,2941271),(1279,7637843854910089724038),(1280,1035945575462789254),(1281,36573843362462369484898329),(1282,26599578080260235488075790),(1283,18777373921608059592012769921887248418),(1284,133606502310101),(1285,120960373612683),(1286,13208413754460270542886),(1287,19647110820264355939139598),(1288,121508115734677),(1289,116560246309013),(1290,96768768598155),(1291,14508844000472858901004302),(1292,40212879281571180919325734689263722610),(1293,132505715417264),(1294,1843317),(1295,8929264576998598099058),(1296,16174678121),(1297,11806208971939372072977),(1298,8707908161061572706400),(1299,132503567728809),(1300,113812742463623),(1301,118211392954503),(1302,716158662750707862),(1303,118208171581593),(1304,972895731307823254),(1305,1035929631336022183),(1306,118761685803158),(1307,1695939),(1308,564565645425489045818807885974),(1309,8412683687543608795336),(1310,1392691),(1311,417835),(1312,129207046365338),(1313,968387732895285383),(1314,7969898772231695442056),(1315,7651246166),(1316,117655395418198),(1317,113809588076679),(1318,12416622746),(1319,16624574905800796888285198),(1320,9150454355355659141272),(1321,2028404384168011861222355525255174),(1322,13872496542212319518776),(1323,13872496542762679066649),(1324,16175169585),(1325,8053899350),(1326,136905372336297),(1327,16711041110),(1328,8053997654),(1329,7651115062),(1330,19647258394225192691040270),(1331,614091408131738465186056855690),(1332,113810661818503),(1333,1008893738108371040),(1334,36573843362457421347078166),(1335,113811198918791),(1336,1116998270905163831),(1337,819734304602726454),(1338,14765670559),(1339,13872496542762075086873),(1340,113257751429198),(1341,9187568525932267700399),(1342,13208332681418425950255),(1343,16242229475),(1344,932333094467453063),(1345,129207784136843),(1346,129204025663587),(1347,129206509420686),(1348,15772278926),(1349,129207784038539),(1350,927820695659618382),(1351,11843354666614263267366),(1352,299601136617913825975664427040),(1353,131955220553745),(1354,13872496541113814548536),(1355,132506923581610),(1356,968384981230633102),(1357,932356185352691847),(1358,4624921765511848535975169767948424),(1359,10589421956753596620825),(1360,134156593750236),(1361,1080987066475610142),(1362,7084261359569871495198),(1363,1116999922856960055),(1364,963849492678582358),(1365,74962293205221807352201385),(1366,1013428124329910414),(1367,1026936177319018690),(1368,118211057238163),(1369,14430060691),(1370,118211393175753),(1371,123708816728209),(1372,1117027414004408500),(1373,279794095952431733781381193750),(1374,19647258430258388293386262),(1375,68916704763853643288092819),(1376,14765670547),(1377,1026938926433157259),(1378,120958024523918),(1379,58034306050206611356115008),(1380,1933429),(1381,6493974572909001244807),(1382,1103514963975757970),(1383,136355684032692),(1384,1802349),(1385,132506990731465),(1386,1090003058870198289),(1387,11807001702232020680736),(1388,136355684122804),(1389,1597594),(1390,1855617744771940408),(1391,1612416766616289350),(1392,1013416029702013078),(1393,1843416),(1394,11745312907),(1395,129206710821018),(1396,113813011112071),(1397,1080959577744744497),(1398,35893496772509167271508930041344024662),(1399,963870386419859479),(1400,15101239507),(1401,133605092835482),(1402,3449191),(1403,8412728729038313152706),(1404,299616552525258912430752473110),(1405,8412710712439907877058),(1406,864770300876283968),(1407,1080969473349509184),(1408,118208171499662),(1409,8855301946026721869968),(1410,1103501219409182857),(1411,8412728726839155589314),(1412,16624574910307145563291670),(1413,9187505493132019597506),(1414,8412710712440109154446),(1415,8412728728488423030978),(1416,13872496542762007986201),(1417,767614103938161574013628104726),(1418,299615645646426766220475121711),(1419,1693488158186733624),(1420,113812541137055),(1421,614090802155988457352766619792),(1422,87421711687819),(1423,133602945089690),(1424,6826056503580221866120),(1425,15839469781),(1426,1013397337668722827),(1427,15772262554),(1429,15772278982),(1430,12986944727638752886809),(1431,1999073),(1432,19647110851799450076315670),(1433,6715263390866586460175),(1434,6715398548333900587023),(1435,1053937981860438159),(1436,26599578134303431016529942),(1437,10588976087196683132960),(1438,1053957775351300234),(1439,10551929440923711389721),(1440,123709823656081),(1441,16926990841650492131688462),(1442,299615645461891771489036132384),(1443,36574286084320138514333728),(1444,1458335),(1445,1085497268072095913),(1446,106115221397657),(1447,16443154602),(1448,299615645461891771488432029721),(1449,15772434637),(1450,968361341327909006),(1451,129207784300683),(1452,8928940284290255675506),(1453,1292563883072307222),(1454,16926990841650492131721238),(1455,26599578134303431016497166),(1456,8892294512816187121750),(1457,26599578080272879938953242),(1458,1094503914349478027),(1459,12987052816778924392473),(1460,12618036865563303231567),(1461,55616491349509745386070151),(1462,86446313061697219199238175),(1463,1121502421899804825),(1464,240188176162094098593387642902),(1465,113810125013131),(1466,13892722827),(1467,1026944423119298713),(1468,72846488039968136470396960),(1469,123709554892945),(1470,123709554942105),(1471,96718234826095207838384153),(1472,13893156879),(1473,13893189767),(1474,869282149324431502),(1475,132504104542368),(1476,123708011643033),(1477,15101296673),(1478,15101296729),(1479,927841586380546102),(1480,125356406571176),(1481,136904298954967),(1482,15906521293),(1483,10551929453568162258970),(1484,6715331001493094449206),(1485,1288108110657085466),(1486,13208413754460270772294),(1487,61056435924611024069853206),(1488,1080963971429089297),(1489,8670996659068152242370),(1490,133055269994707),(1491,15772303499),(1492,11437373169657520209951),(1493,604188190159622321231877202075),(1494,14765211731),(1495,1094503363989684362),(1496,819734304602578998),(1497,990879889489035411),(1498,8634085150470546735193),(1499,1080977172481572918),(1500,1396146674501640214),(1501,1745050),(1502,12618009843415447429145),(1503,7158129427602614665262),(1504,8634004066435935133834),(1505,36573216146123571549315086),(1506,1292654047455281208),(1507,1855604000876593208),(1508,1544855626588028984),(1509,2271889873848535144671761798807592),(1510,2271889873848535090615370251567138),(1511,968361891486376071),(1512,1008906377391161361),(1513,7626953570371634206016490371997718),(1514,15772385453),(1515,932341891634348177),(1516,87971601694743),(1517,932325396946477102),(1518,1121521665836646594),(1519,16711909557),(1520,14764564507),(1521,9187541523577433555138),(1522,14764630091),(1523,16309108883),(1524,133053122248874),(1525,132504104468625),(1526,1080963972637048849),(1527,132506990485703),(1528,74054676273597726984421512),(1529,1441249191900151840),(1530,132506721984657),(1531,1008906379673067574),(1532,7084346957107501006992),(1533,130305953980587),(1534,10551785325185745502233),(1535,15839420619),(1536,15839420571),(1537,15772385419),(1538,129757674537154),(1539,73148646126795141430788234),(1540,136355885252787),(1541,1080987069697146934),(1542,12618099930801560543254),(1543,73148646153821141134328012),(1544,1950076232918056982),(1545,16175161564),(1546,1392799),(1547,819754099772031030),(1548,569517707961641409315949715604),(1549,16376537261),(1550,8929093428119875035250),(1551,1080963972637253686),(1552,1053953924913266859),(1553,1458333),(1554,13208954253485764526150),(1555,129207180632271),(1556,8671005661869159080130),(1557,188030850195478),(1558,71032804635587153480974530),(1559,123616834470152191827386402),(1560,9187505490382368080066),(1561,1089992070465708237),(1562,14161232019),(1563,1654931),(1564,1026942225639629000),(1565,1026931779137937562),(1566,1116992773347090489),(1567,129204563075226),(1568,129207784562827),(1569,127007486197961),(1570,36574286124867380446691360),(1571,10551929453568162258958),(1572,950373334117474446),(1573,106113610752145),(1574,132506722083019),(1575,8892389114799325806786),(1576,16175161520),(1577,1080977172481187894),(1578,513457638600810519),(1579,1445681871819456526),(1580,122105197422654854925770786),(1581,14094516383),(1582,131957100322997),(1583,1392797),(1584,15100805277),(1585,37887561959358563428460754992710779024),(1586,792729753027223687),(1587,15772016794),(1588,1090000317876617386),(1589,37222278560231238344995998789048336520),(1590,87421443268750),(1591,8486322025257252274310),(1592,990891984317841462),(1593,896312544523829383),(1594,14765605011),(1595,123705729720462),(1596,113812742463647),(1597,1855604549021794336),(1598,614092012926716688527108096178),(1599,16308936874),(1600,106115020095641),(1601,869291496448450713),(1602,106114214731921),(1603,106114483224721),(1604,14765400237),(1605,87971601719435),(1606,7637771781922016583734),(1607,869295894964723857),(1608,1040428282691272873),(1609,1392787),(1610,869296444452053046),(1611,8523422699330979029146),(1612,136355885244596),(1613,222109201236019),(1614,1008893188419747873),(1615,133056611680280),(1616,1026936177184751770),(1617,1103514961828012178),(1618,106663366615194),(1619,16174669997),(1620,67707778714526292569571424),(1621,873796744135131270),(1622,131956429406352),(1623,38552236802006370240575356662191333512),(1624,7158124910807975280774),(1625,968361891486474387),(1626,968361341193633816),(1627,824246703410520199),(1628,129207784562858),(1629,11031603344631304355874),(1630,132504104665261),(1631,1445686270402904102),(1632,1657452763561164848),(1633,326709291443578763060133405436107263696928),(1634,106394401359084189374939168),(1635,116009148244110),(1636,133055269912715),(1637,963870386017198219),(1638,8929048384976641654898),(1639,9003092100537382346936),(1640,1089992620221554834),(1641,8486511180284925698087),(1642,8966144552701491953818),(1643,14765629613),(1644,1035947225669755014),(1645,720663362090942603),(1646,136905372827849),(1647,129207784546474),(1648,927847083938684992),(1649,1080987069697228864),(1650,927828394320977935),(1651,1008911877231206464),(1652,1080969470195392576),(1653,215418191336774990135071858702),(1654,255042247670909137507758366745),(1655,12617969311018801094687),(1657,106115020071065),(1658,1008893185533534238),(1659,1080987069696950302),(1660,1008923971859169359),(1661,512565815771121345115649622159),(1662,160949132097932079029763121166),(1663,67706930240854047609593887),(1664,26296202859679909463449614),(1665,8855504605810728960144),(1666,1080977170870575134),(1667,963883577539043414),(1668,65288783476259049662759048),(1669,7600923311624432263215),(1670,7600923336362504347663),(1671,1089970077414260850),(1672,8412584591307564245127),(1673,564559297937638673671957897362),(1674,11946770591),(1675,788217906391621767),(1676,8412526042313250930856),(1678,873795096478564507),(1679,106664440488106),(1680,5801326277998667512979586556354588),(1681,927828394321518622),(1682,810742502202261534),(1683,136355684114605),(1684,7121168378860896116766),(1685,864790096045736000),(1686,1008911874949382161),(1687,1008911879311581248),(1688,864778550032515136),(1689,12416639146),(1690,132504574509237),(1691,8486466149785069477952),(1692,101716571013289),(1693,87421443252359),(1694,118209245438111),(1695,65289410570967669760229511),(1696,1089984367172526097),(1697,1117024657036926993),(1698,15772434605),(1699,11745468570),(1700,12416622762),(1701,1013397337601654926),(1702,1085496718316142761),(1703,8412728725738905682080),(1704,788217355763310608),(1705,1080977173152276544),(1706,1080977169931051024),(1707,788217356300238983),(1708,123158389186577),(1709,1089972826864304274),(1710,4178656753193337445729113929236614),(1711,1117015866715799672),(1712,1089950282312196193),(1713,10335936651),(1714,10738720907),(1715,8929138462467418177675),(1716,16712098028),(1717,7600878270131204579382),(1718,455616342022563348727372857480),(1719,7896075758342134489233),(1720,684626315781611544),(1721,8634040080387332194393),(1722,1080970025589137568),(1723,1099010262219194539),(1724,9003105606939358675099),(1725,927825092631789585),(1726,55617118610871343442477204),(1727,129207784521903),(1728,131955220938849),(1729,1121502421430042769),(1730,96768768532615),(1731,129207381500043),(1732,15101263905),(1733,932325396946477086),(1734,1013431425616298014),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1737,65289410570967669760229521),(1738,123709555220625),(1739,16712040629),(1740,8633909491944614363307),(1741,9187564041576711209136),(1742,71032730740514567887077510),(1743,1121528809910419486),(1744,133056611729438),(1745,2398324453952576544793),(1746,136902151110825),(1747,132506721837225),(1748,16376537323),(1749,1589867979603378208),(1750,14765670557),(1751,8117540256820717281310),(1752,653100020690649137),(1753,72846525446946367144100034),(1754,9150404799260976144438),(1755,74959009283906837427200087),(1756,1117015863091470423),(1757,1117015867252736089),(1758,7896134288640320413774),(1759,9150512881256066572303),(1760,8929233021562488823895),(1761,123708011552928),(1762,9187347845151808798750),(1763,127004197142558),(1764,12147966099),(1765,873794545313308806),(1766,10335526995),(1767,136902150955161),(1768,134705946468527),(1769,918845935957803149),(1770,7121262966551994310710),(1771,73148129613460224030416975),(1772,65288783476248604570755208),(1773,7600878300365559554063),(1774,129208120107209),(1775,106114751733806),(1776,616555801939071663091001532552),(1777,716156463526002742),(1778,123709823377553),(1779,9150454355355390812312),(1780,132506721837201),(1781,58034047809302028981575737),(1782,824246703410618515),(1783,1053956123936522411),(1784,7084252339176946802713),(1785,1035951073422876774),(1786,824246703410593945),(1787,106115221414045),(1788,113812943659143),(1789,58639654547857848767987850),(1790,932341339932188702),(1791,113811198763143),(1792,9150675058121249792105),(1793,68915929865478614002499726),(1794,1116991675178483832),(1795,990910678162997312),(1796,15772278919),(1797,16174678189),(1798,1237139),(1799,128654807253164),(1800,1392667),(1801,1933537),(1802,864778000075071521),(1803,16175038637),(1804,132504641470633),(1805,136355684163757),(1806,68917073748281861346967709),(1807,1089984369185931377),(1808,1090003065044598898),(1809,1026921332368310440),(1810,7895994686951637770326),(1811,9187505493132220924098),(1812,136902151102633),(1813,9150548930945954291766),(1814,13872496542763753201720),(1815,129205636825263),(1816,123615100178952994481725446),(1817,14765605021),(1818,1058442130840756359),(1819,1008911879848984609),(1820,1053939631262097546),(1821,74961702841849758124449944),(1822,995382386651422750),(1823,1080994218402005164),(1824,9150666050926625734753),(1825,87421443268753),(1826,91284451134713287338614798),(1827,132506654875817),(1828,1080987069428400270),(1829,4464580488031405129753),(1830,810742502202212376),(1831,1053941280395296874),(1832,11745468563),(1833,1026919682631098536),(1834,64683988425966021690605654),(1835,8486430115490425069607),(1836,8929151952371149299727),(1837,963870386016215063),(1838,1008905284121591904),(1839,47153494062834282639663137),(1840,702645114417979425),(1841,1008893188151312417),(1842,54408008319310178454085665),(1843,38219645765129442846264554911344803854),(1844,9150620988537844391975),(1845,12322780866295170981919),(1846,100949106358957323512569887),(1847,11437373169657520111647),(1848,3367548648892260790728930442054176270729756678),(1849,106114684543121),(1850,10588822941716789379103),(1851,931039112868091513011654033446),(1852,255041945144283802426570653710),(1853,1360184405720948774),(1854,720663361889624199),(1855,11806425149670160719904),(1856,1008889889078911009),(1857,7932973744041330139274),(1858,8265069139324829949967),(1859,23878056036510077672480790),(1860,2398328957001978265617),(1861,106114617442449),(1862,792729753027199111),(1863,10551749296938616569873),(1864,1013416029702013070),(1865,7895918111459421577231),(1866,8670933596571760861270),(1868,106663366615197),(1869,91284894117780385517895718),(1870,113810125070481),(1871,963856642323038294),(1872,15772278799),(1873,8117531273812396523606),(1874,129206509232273),(1875,16309256339),(1876,127007485730951),(1877,14352026281799475060742),(1878,129207381909651),(1879,1950089428668399654),(1880,1094492370080809017),(1881,8892294512816187367510),(1882,6826056503580221882504),(1883,1008923970047172625),(1884,64684652625860011387723862),(1885,8412728719690920632473),(1886,1008923971859169297),(1887,8782716688776668839248514517295126),(1888,67707741974166030911414358),(1889,963883577538953233),(1891,8966081495708430155833),(1892,132506654941360),(1893,117570471175457090184601610),(1894,7896075756693806645334),(1895,1085473625216540847),(1896,58337496888945382551404692),(1897,8412728728487684751513),(1898,72846525415409622397092009),(1899,16712098012),(1900,123708011618457),(1901,15101010101),(1902,14765465781),(1903,13873054991866326212664),(1904,136903559888982),(1905,1085489020795371696),(1906,136902151151776),(1907,9187505493130475708569),(1908,122406174417886809864421391),(1909,8892357570357997478059),(1910,14508844018487257410486286),(1911,15839207605),(1913,132506923180201),(1914,810742502202245148),(1915,16175161393),(1916,1121528264315543724),(1917,1062978719844114587),(1918,72846451628433328230121641),(1919,6789226075724599992455),(1920,8301998692009973039132),(1921,123709823328401),(1922,15100797073),(1923,8117346603139205333137),(1924,11142189240628413808657),(1925,11806461178467179749408),(1926,708159737625585710627062800398),(1927,86441110935733452277014553),(1928,10588822942266880737311),(1929,26296202859673312393682970),(1930,16644423837),(1931,932341891634348167),(1932,14508844000472858901004305),(1933,1445673074652561422),(1934,188022327369750),(1935,15771983918),(1936,215418191336774992334095114254),(1937,11806461178465904492561),(1938,11806208971389213605905),(1939,26296202859679909463449626),(1940,71032730654935730143445126),(1941,1090003058870198351),(1942,7416383835288028430476),(1943,1080992560543703119),(1944,108202661326189092844003375),(1945,11611095086),(1946,129204361478183),(1947,932341341542989959),(1948,12987052816778924843040),(1949,1089950282312065103),(1950,1089984369185931361),(1951,96218878451854),(1953,3691789782859409328379071029248014),(1954,10551893420373096783894),(1955,86441406191725022686732313),(1956,75263602025642968384438417),(1957,72846451146479989051293728),(1958,67132504457827065467285634022837059613),(1959,8892357563211104788625),(1960,8892389114796842573969),(1961,35365286378642323902906374),(1962,73148645982665661381722284),(1963,133056612122702),(1964,1089999766509461601),(1965,131957100306544),(1966,133057015005296),(1967,7896021701401167052886),(1968,136905372827817),(1969,9150404794861318774800),(1970,614091105973948924137363071015),(1971,1085468127255675049),(1972,7895922622210371625046),(1973,131957099749488),(1974,55616380669045303061651592),(1975,133057081778349),(1976,134702188167317),(1977,65289410679062857111486612),(1978,1053937981860298890),(1979,123314123386407213708361757),(1980,11806208971939774726173),(1981,128657222688854),(1982,11843201539279130247199),(1983,1090000314655211693),(1984,41376846295519754980759256396637257864),(1985,960671696029296936800586317853),(1986,93695551441256902805544991),(1987,240186664156269352916145717279),(1988,6383294111765278867592),(1989,11611095179),(1990,8117346603139205382289),(1991,7637672708777528352904),(1992,1026921331629965451),(1993,113260100632654),(1994,6309507128873035325576),(1995,1777877),(1996,1103507265045233832),(1997,8117382631936224346265),(1998,132504641413265),(1999,1008892638596743264),(2000,34456821103982277768069126),(2001,869282149592932502),(2002,864776900026572833),(2003,1080994218401956018),(2004,11437526296992653074470),(2005,113643491624268673533354039),(2006,8154420235271450837128),(2007,16308936858),(2008,9150512902143969075257),(2009,132506923581595),(2010,8855473044873370263623),(2012,1089984367172657249),(2013,7600716159789227188321),(2014,8670834472299445149760),(2015,1396209346664513558),(2016,1843233),(2017,8670834502535477846080),(2018,864778000343506977),(2019,133056612008000),(2020,7084265881866364264481),(2021,1026919682966642856),(2022,554650034045021749428909891719),(2023,133056612188246),(2024,129206508986507),(2025,1053948423730757738),(2026,8264843959342521901081),(2027,134156526633141),(2028,8634103146178835480744),(2029,106114684493969),(2030,1080963428250927248),(2031,1058457524204880006),(2032,864774697848676383),(2033,711652310518341665),(2034,54408192786748712834834463),(2035,702645111263338527),(2036,711654513232846881),(2037,554655172496268449266531500182),(2039,9150512885652569923662),(2040,1053939631262097551),(2041,106114483216529),(2043,708166385832406592823859871770),(2044,8634085138372831223839),(2045,11409809565),(2046,869295894763405457),(2047,106114483200145),(2048,129207784521867),(2049,14832722090),(2050,9039958559391059919052),(2051,6678442016945235763340),(2052,106113543676046),(2053,8929187986667874672779),(2054,8486466127797655748697),(2055,1499283),(2056,1067478468093370536),(2057,1089988767903768715),(2058,8929215034653381017714),(2059,8855473062466562695215),(2060,1035907086716551247),(2061,1053921485226065999),(2062,12282183827),(2063,68916704772862491877720218),(2064,557138003344899671722662830113),(2065,873798943359713414),(2066,100615649837190),(2067,716157562165182492),(2068,1080949131982192752),(2069,133053189144710),(2070,100616723710099),(2071,873798944769130630),(2072,7158138426005172338822),(2073,873782999904239750),(2074,84672194363526),(2075,14094147738),(2076,8486367051903113371681),(2077,58034269170230913495998497),(2078,7084261378266736893985),(2079,7416311777693990502540),(2080,132504641462441),(2081,14765433011),(2082,7416487435122425118868),(2083,8486466157489234174016),(2084,1085497266461556937),(2085,1117019163707097185),(2086,71032730821583759226257542),(2087,67705232969259177191153689),(2088,932353984315924510),(2089,1053963273178300555),(2090,1090001416717254861),(2092,34154552733070276633559054),(2093,14765711507),(2094,13577312604388730609711),(2095,1950084479993561102),(2096,133055269953675),(2097,13020430495),(2098,702645114417717281),(2099,71032693928103862775382210),(2100,7600743172038122463310),(2101,864778000343957537),(2102,64684246680382504472526987),(2103,61661120461090940959932552),(2104,44131105699797613446176793),(2105,1080951332146298992),(2106,8486322025255373201542),(2107,136901412946090),(2109,1058472919917772935),(2110,534854175943384603354314457224),(2111,1116998272919207993),(2112,711654512695713825),(2113,8264798946442771046479),(2114,123709487841433),(2115,8486322008206566809616),(2116,1121502422235340957),(2117,129207180583113),(2118,7932973748439779303562),(2119,878307482668359705),(2120,1121528811319795872),(2121,1117015860944183375),(2122,44131105699797614385815567),(2123,1008911880251736097),(2124,16926990787607296603275286),(2125,1085494517279613073),(2126,65289927079803932852248712),(2127,960678044181140015910979174434),(2128,96723215973969593341706272),(2129,1094500065522024602),(2130,873794546454118534),(2131,8633859946850014077069),(2132,1085463728806281351),(2133,48060594291948071934803992),(2134,96721223694094330923253792),(2135,8855473083357954695207),(2136,72544035498842526474166311),(2137,123709554942097),(2138,279798327561762279809043578897),(2139,195611453197918226425913270297),(2140,58639654565881044645634186),(2141,8855446047466539458593),(2142,9150593953745940783137),(2143,8264961087019841667105),(2144,255039526444008785631066185753),(2145,74962403908207545475842200),(2146,1085474175777628313),(2147,8966176072400855490732),(2148,1932092624492609558),(2149,31131869222130632009891854),(2150,217903743965704388027491803161),(2151,1292580927314640918),(2152,12618036865013211848726),(2153,1044953874698936455),(2154,4340945741489597362302450498011150),(2155,4665484102188652763256395961466894),(2156,1035927981128999055),(2157,75264044855604722401665196),(2158,10551893412126692392977),(2159,16712098017),(2160,1089994262777307215),(2161,1090003058870050833),(2162,73147649826940138346651745),(2163,73148904345167434835968097),(2164,8929012340234354835553),(2165,299601136322662327557977980942),(2166,14508844018487257410486289),(2167,1089949182800281671),(2168,1053955572636999818),(2169,136905438937190),(2170,133603548512320),(2171,995409330391179406),(2172,6493974572909001293959),(2173,7932964730244871307328),(2174,1085462078800461854),(2175,16175169705),(2176,71636492556932600411832456),(2177,133053323591850),(2178,9187577554574280925337),(2179,113811198673035),(2180,708166386717913395039578611738),(2181,93469629595694),(2182,8929278091647650201771),(2183,7084369463005371957271),(2184,16175079629),(2185,86441406191734919298015257),(2186,586850077104910489725822033942),(2187,1085497817089851598),(2188,46848790428935384109146126),(2189,1504313881274138638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c64882c51f9d 0x15ec2a88bb292ab 0x21a418787190eb6 0x19fc2df88e712aa) (w 0x214458884311c6 0x15ec2a881c292ab 0x27544aa87931346 0x95c296811711de)) (q (w 0x239445980630102 0x18044708225010a 0x22c0d089a11136 0x207457684530a0a) (w 0x894074817911d6 0x45c0e04179809e 0x15ec7c7855104ae 0x1c64014875b119e))) (q (q (w 0xc0419280d510d2 0x2bb4282845302f2 0x210c47188b30116 0x238411280851162) (w 0x268444d804f0c02 0x2eca014c81d0342 0x239c7548257022e 0x14b447789d5168a)) (q (w 0x38446780790102 0x22cc2bd84a10aa2 0x2384112808511ca 0x268444d804f0c02) (w 0x5e619288690052 0x1c544b78f8113a9 0x239445981790eb6 0x226c0278225010a)))) (q (q (q (w 0xc9443480291342 0xf465780e082f3 0x61408f811702ce 0xa941548179030e) (w 0x13c11288e51166 0x13c11280e70052 0x2d8407341798052 0x97c112817911d6)) (q (w 0x61a0bcc029009e 0xa402782251d6a 0x11620e0c1790a0a 0x61412b841b007a) (w 0xa9415480790102 0x47c08b80e701c2 0xa40bc85050382 0x13c11288e51166))) (q (q (w 0x40fc20d40298422 0x267c15f807508ee 0x6fc0e2811f022e 0x68447288b300fe) (w 0x36ac0734075844a 0x5e62a885050af6 0x4740df80791ebd 0xa411281a10df2)) (q (w 0x293437c407580ea 0x8940d081bf00fe 0x27540bc41c18052 0x7046ec8b4d1136) (w 0x11fc03f86f91bc2 0x21445981c3037e 0x18040d0802911c2 0x5e603a8047044a))))) (q (q (q (q (w 0x5e408e8f890df1 0x1d402382250052 0xb4c14983de80eb 0x27541f483e50702) (w 0xfcc1ae8de11136 0x1fc06a80d30df2 0x1c340e181bf08fe 0x1b4436681170d66)) (q (w 0xd40e98e9f02ce 0x210c47188b3024e 0x8940d88883010a 0x22c0148f69103a) (w 0xa6c1ef40d580ea 0xfa41f2867f05a6 0x1d6c3a987151286 0xe44477889b0af6))) (q (q (w 0xd746f083b70a0a 0x34c37c817f02fa 0x6fc2a8847f00fe 0x210c47188b30386) (w 0x238411281b1010a 0x35403a80290c02 0x11c05689de81a7 0x3546b1899e81ab)) (q (w 0x45c08e86f900fe 0xa403a81a101a6 0xa6112860111c2 0x1d615d831d1a3d) (w 0x2382069c2231d81 0x3563dc84ab0aba 0xc3c4b7809f18ad 0xbec86c82f882f3)))) (q (q (q (w 0x7061878da28363 0x1a9c35f84a10141 0x90402d80cf0423 0x7940f182e7032a) (w 0x49c098812b12a2 0x1f6c5bf89bf0e1a 0x22c04288b11086 0xc3c1f081cb0aea)) (q (w 0x34ec42281e08257 0x2aa4098cc6d0432 0x21a444182710256 0x1c1c589412b8116) (w 0x87c1f844538d72 0x226c25587b908ef 0x94c1a5412b8256 0x25444db8e9b06fa))) (q (q (w 0x94e187896f0e1a 0x179c2d884a9084d 0x119c3118c68884f 0x1c9c21388e904a6) (w 0x3ba435286eb0df6 0xb9c1c082b1026a 0x1c344a889b70ec6 0x214458884312de)) (q (w 0x26c04b82710b4e 0x94e187809f119e 0x109e3118a891f9d 0x226c12989d51dc2) (w 0x27c467808b1106 0x11fe434812b103a 0x22c1cf842714c1 0x8c43ed809f119e)))))) (q (q (q (q (q (w 0x39ec1ea442787e2 0x62438186f107de 0x2bbc21390990702 0x3a4c23f83f10462) (w 0x9c4042812b103a 0xfc2095c8691106 0x6ac7484427846e 0x22c43484271d26)) (q (w 0x8744df87da88ff 0x2140f281e1024e 0x180610e89a48bcf 0x22c74981ab0bcd) (w 0x26fa2f3c89b061e 0x4c40f187db024e 0x2d12098c0850442 0x141429988ef13aa))) (q (q (w 0x7043ed82330b0a 0xc3c2f38131103a 0x4ac470847f1136 0x220c13880850116) (w 0x634765412b90d2 0x210c40e8e6703a2 0x11fe44180851162 0x278c69d8d65133d)) (q (w 0xf74354847f0432 0x1f6c35b80290ffa 0xe641cb83930de6 0xc3c82c82eb13ee) (w 0x21442188e31136 0x21a444182710b4e 0x399c18083ee8053 0xfc410f823115de)))) (q (q (q (w 0x21a42d380850052 0x2e24470447f8256 0x9541c990588d4f 0x226c4fb8f2507ba) (w 0x1c34042884311c6 0x1a9c18882eb12a2 0x210c0c686ad0956 0x1adc7fb80f11162)) (q (w 0x2bbc13882eb0de6 0xc440958e670276 0x169c434847f0f72 0x1a9e40e8883010a) (w 0x27542558ee711c1 0x1ff45a6889b20b2 0x22cc7338aef0d4e 0xc442d388e5010a))) (q (q (w 0x220c138847f0f72 0xfc2353c12b10d2 0x1f6c5bf889b0446 0x239404288b30c02) (w 0x1c3435384ab11c2 0x1ee418882eb12a2 0x220c138812b08fe 0x119c761412b90d2)) (q (w 0x3f3c0d5855d0a96 0x11fe4a782210f72 0x1a9e09588e70cc6 0x2a2235fc8b320c5) (w 0x12ac46787b90162 0x239c3318fcf0942 0x1a9e35388e10256 0x3bb457782351d79))))) (q (q (q (q (w 0x3f741f88be90562 0x1ee4749831107de 0x20744348613010a 0x4ac47386630d4e) (w 0x3f3c5448d068dd7 0x23841f883ef01b2 0x239c33186eb084e 0x157467c44278256)) (q (w 0x2bbc1cc8a0e8dd7 0x207444180850fb6 0x1c9e085835a8df7 0x1c3436689511c89) (w 0x21432e89d512de 0x226c18786a7103a 0x4ac4738869084e 0x119c21c8ea2884f))) (q (q (w 0x41847e78793950e 0x109c045809f119e 0x198c353881d10d2 0x233a213c12b11ce) (w 0x3f3c4eb86eb1bba 0x109c353c8e51166 0x4ae09588e70cc6 0x22cc4d2817b0afd)) (q (w 0x12ac470855d11ca 0x4ac1878e930df6 0xbaa0bdc7b910d2 0x198c47382710bce) (w 0xc3c1f0888308fe 0xe444b7870d12a2 0x5ec04288690256 0xf1a0bdc7b91d7a)))) (q (q (q (w 0x239c35f82190cba 0x109e0bd812b07c2 0x16c01180f30421 0xa4173838106fa) (w 0x22c4421842704e2 0x254418783e11106 0xe444b7870d136e 0x33c04288690256)) (q (w 0x4c2011c1cb02f6 0x239c4cf82710152 0x329433181a70346 0x8c470822108fe) (w 0x21a418788831166 0x8cc4d2402382f6 0x9c41c08aef0263 0x26dc47288831166))) (q (q (w 0x4ac1c8896f0e1a 0x8c0bd808510d2 0x197478183c68423 0x8ce09583e10aba) (w 0x239a1e3c53116f5 0x8460bd82110466 0x3f3c3538e950de9 0x104c10888e10cc6)) (q (w 0x220c12980288467 0x21a4095839107c2 0x8444708a490053 0x94e0bd8023103a) (w 0x7440c48e950a95 0x2144b7870d0d9a 0x10e621c899e884f 0x22c04f8793119d))))))) (q (q (q (q (q (q (w 0x188c7e78c03084e 0x22cc11989d704a6 0x4ac1c8886911ca 0x844470802911ce) (w 0x8e0bd8023103a 0xa64cc8231190d 0x3bb433182b12205 0x3a4c09580851cce)) (q (w 0x21a43dc83110396 0x440c16d8ad882f7 0x12ac5bb88e08423 0x239445980290f72) (w 0x36ec2bd88e08053 0x1a6c6b482370aa2 0x2a24180874507e6 0x74c158808b05ce))) (q (q (w 0x1adc4d183d5135a 0x1c0c38281890de2 0x270c1c09099119e 0x9c40148aef02f6) (w 0x220c042866311ce 0x4ac1c888690c26 0xa60e580231136 0x2a1c3378c370871)) (q (w 0x233c830910d08ce 0x8ce434808b013e 0xfcc52b823711c1 0x18a436883011286) (w 0x8cc29781d31dda 0x220c04288ef0796 0xac4476839110d2 0x226c09580292206)))) (q (q (q (w 0x2bbc0bd87db0046 0xb047e7417b8396 0x5ec1df83b91ca6 0x4ac014910311ca) (w 0x26620bdc0231136 0x5ec1e083b70422 0x8c44d812b0052 0x22cc10d90628053)) (q (w 0xa440e80231136 0x1a645d58fd682f7 0x3bbc6a48375149a 0x184c0698a5106da) (w 0x94e1118ebc8467 0x109e73983f30f72 0xa947e581ab1499 0x23941199103084e))) (q (q (w 0xa440e817b0256 0x440a0bdc0231136 0x8ce16b82df1ad2 0x1ee4119825307e5) (w 0xefc1dc86f91fe6 0x226c014881d02f6 0x3ae2011c12b0046 0xd843554029876e)) (q (w 0x19e43ca871507ca 0x4ae18c83150b3a 0x1d8c3bd85e10b59 0x4ac1f4870d0e22) (w 0x3cc32d88ef0b7e 0x23b4042884311c6 0x16fc58b859082f7 0x239c0bd88e884a7))))) (q (q (q (q (w 0x16b45428d8e82f7 0x16fc3b1877b0256 0x42b4530870d0e22 0xe04079817b058a) (w 0x21447388b306fa 0x42b2079c8e31086 0xaec129412b858a 0x4ac30990ad14c2)) (q (w 0x26dc386878d02f7 0x239c04288b301e6 0x220c47686631d62 0x27c2079c89b0046) (w 0x2382129c60508c6 0x94c29684a115c6 0x8c47288b31f9e 0xe643ed89d50c46))) (q (q (w 0x32e2213c89b1106 0x233c01182c50f22 0x188c7e789d5084e 0xb1451e442781e6) (w 0x10e64db8fcf06fa 0x22cc386812b1f9d 0x3cc3118427010a 0x220c21c80231136)) (q (w 0x109c07986230046 0x109e1428f3681e7 0x233c3dc80b31709 0x2b8221cc4a10956) (w 0x10e447089891caa 0x36ec54a443993de 0x428c3c683bf11de 0x42641c08189136e)))) (q (q (q (w 0x2074118839115de 0xca47398e8b07de 0x239c4728883010a 0x3dec01188ed0cc6) (w 0xefe554857501e6 0x430c477864515f1 0x1f6c33188e70c26 0x2384111823515de)) (q (w 0x3dec47680f3077e 0x3dec47690df1106 0x160a23fc3bf11c2 0xa947e583751af2) (w 0xfc41f983d307a2 0xefc470847f1d9a 0x3dec47686630b2e 0xefe079802311ca))) (q (q (w 0x8c1df8075218d 0x35223fc8b301e6 0xb144598d1f0652 0x11fc1e88be92086) (w 0x8c07983bf058a 0x3ce2fd869681ab 0x1a44cf8f371d85 0xca46338c930f72)) (q (w 0x8c16286dd05f2 0xeba1dfc0d504d6 0x41c4cf80ab1e6e 0x3541358023079a) (w 0x3b7c473447f80d2 0x23bc7e786630b22 0xbc41f7839121b6 0x250c23f83d10576)))))) (q (q (q (q (q (w 0x21404581d10da2 0xefc011861311ca 0x1e5223fc81d0312 0xa433c8aef1822) (w 0x394c19183ef0722 0x23bc32286510b7e 0x2394042865b0b22 0x198c473881d0c26)) (q (w 0x8c1e882bb077e 0xd4468982f68b5b 0x22cc2d683cd020e 0x354135802311ca) (w 0xefc7e7847f0312 0x3a2c63c83ae85ef 0x69c4cf81d7007a 0x8c17b84390346))) (q (q (w 0xf4c0698ecc83af 0xbf2069c02303ae 0xa43ed852f0116 0x428c19183ef0722) (w 0x9ac4728883010a 0xaec1e9834501aa 0x207401181d707aa 0x38a4729402981a6)) (q (w 0xaec2c883711172 0xefc0148fce81a7 0x75e1318ef88053 0xbde47288b30261) (w 0x78408090f902c5 0x8c057897d0442 0x2bbc5dc8bfc875f 0xc0444183af103a)))) (q (q (q (w 0x3b1a17bc2f70fb6 0x198c473817b0052 0x1c343c6868f1f9e 0x226c01180851166) (w 0x160a0bdc5df0052 0x26dc36682f71e02 0xfa418d87b902f6 0x2384014889b010a)) (q (w 0x2f5c46786eb0942 0xfa4180831b0f72 0x21401180d504d6 0x1a620bdc0291136) (w 0x20f45eb42f78dd6 0x157447084ab0f72 0x191417b88cf0d32 0x5ec38789430cf2))) (q (q (w 0x16fc06a826b0c26 0x177c7e7866311ce 0x3b1c3478a610046 0x5ee01485df1f9e) (w 0x23a41628bdf20ed 0x319a17bc02302f6 0x1e4416285f90a86 0x5ec474802305ee)) (q (w 0x744712881c85ef 0x22c0428c3f0312 0xd0a18dc2c50dba 0x267c12f83af9c6a) (w 0x319c6498be900d2 0x184c18d863f1a4e 0x9ac16282f90dba 0x4ac38686cd01aa))))) (q (q (q (q (w 0x5ec47482f713aa 0x21401180291136 0x98c1d7431b9166 0x2fa4034899f04be) (w 0xa43098c671926 0x9ac16282f90dba 0x8c0bd88e901aa 0x17ec6c788e70cc6)) (q (w 0x1c443bd831b0be6 0xbdc47789d50256 0x23a416282f90602 0x9ac014889b02f6) (w 0x214459802301aa 0xa65a786968047 0x2b6206ac2c5152d 0xa6c5e6417b9dde))) (q (q (w 0xc6e296868c85ef 0x25220b7c22902dd 0x27541d7c3010b7a 0xefe30e861911de) (w 0xebe30e83af0c31 0x21437c8655077d 0x17fc34b86451136 0x16521dfc02311d6)) (q (w 0x29fc01188eb12ce 0x6240d58ff68873 0xdc41e9447f810a 0x1a5c2f0c5430b5b) (w 0xaa437c85e78d36 0x31444c682c10be2 0x8c4758a970bfe 0x36641e444398872)))) (q (q (q (w 0xfbc4cc91030556 0x18667b7858b0c3e 0x365c23e86170635 0x3f3a353cbdf0caa) (w 0xa2424844398872 0x39ec54b42898b76 0x17fc40746bf98a2 0x1bae7778d49149a)) (q (w 0x1bee19b8a2707dd 0x1e4e01188eb0df2 0x23ac30583310c39 0x150463e47db8046) (w 0x1a5c34c85ff0ffb 0x1e4c1a8865107a6 0x23ac459858b0fb6 0x428a3c9c4390046))) (q (q (w 0x1f6e12f83510ffa 0x1ee44678b2f1d6d 0x267c74680ab017e 0x1be47598d1f0586) (w 0x1a5c08485ff0fb6 0x42647288b30d32 0x3acc32788e51da9 0x3acc30e88b30ca2)) (q (w 0x10e408486510df2 0x10e432d802311d6 0x74c09d8e308213 0x2141d747db83a2) (w 0x164c6f783d08ffb 0x17fc34986350c6e 0x23bc4ea87fd0c12 0x8c47586450c9a)))))))) (q (q (q (q (q (q (q (w 0x4243c9889b0872 0x21160428ad69087 0x2ebc1ea8933119d 0x2d843dc847f0946) (w 0x1b3459788e10c3e 0x106c2ea88450e1a 0x1a6423e88e51166 0x158443486970bfe)) (q (w 0x188c530839b0d32 0x211604589e488ff 0x8c475847f0871 0x210c3c9889b1106) (w 0x383a23fc1090df2 0x11fc12f8351077e 0x42608487930872 0x191447789d50ff9))) (q (q (w 0x4243058c1b1ad2 0x226c21c802311d6 0x9c452340238f26 0x24bc6798c168213) (w 0x223c3e887f3170e 0x12ac105820510f6 0x79c3cd87af041e 0x364442f43bf8af6)) (q (w 0xb6c68f85fb10f6 0x164441e8697199e 0x19dc33f86450722 0x1d543a9877b1286) (w 0x10e644785bf10fe 0x223c21c83bf171d 0x141c2858722877f 0x224c54a888a8873)))) (q (q (q (w 0x1c343c6899288ff 0x133431380f48a17 0x125a37cc74109e2 0x13041ad4497893a) (w 0xec655449d8986 0x3f2a3a0c6dd187e 0x1d561f983f1054a 0x1e4e33185950b75)) (q (w 0x222a3cdc0731531 0x19ba3fec4230cc6 0x3b8c2c148438ca2 0x2e8c57148698b0a) (w 0x23962ae85489107 0x2b943a090f1180d 0x77a3a0c1ab13ca 0x378c0ef48e99732))) (q (q (w 0xb4c1b48a529293 0x3b40b58299003e 0xa660e9816d07d2 0xf941898317213d) (w 0x113461c431387ce 0x419a18bc48f0922 0x1e641e949558a3a 0x259e2ae86990a92)) (q (w 0x1d724c4cfdd07dd 0x23148178c93035e 0xb0c81449a58502 0xa04462902f134a) (w 0xbfc034900a934b 0x444d286670cda 0x34cc1c749d58586 0x27be330815293bf))))) (q (q (q (q (w 0x27ae48f89eb1ed5 0x20a446d81f71cf1 0x2ec05f818908b6 0xb1463385f90116) (w 0x29fc4898f5d0dba 0x27ae4f583250f86 0xbe416f85f31eb9 0x23ac4f589070576)) (q (w 0x199c3358a7f0cda 0xd543ae834d134a 0x277c4f788a713aa 0xb147ad49a5934a) (w 0x22e24d2c9a513ab 0xa641f249df98ba 0x27ae2898a048533 0xe2417f80692171))) (q (q (w 0x269446283d107aa 0xc5c2c2438993aa 0x311a462c0b11bca 0x2696448882b00ca) (w 0x22a4491839b12dd 0x3f8444e49d59122 0x289e61f815093e3 0x204251ec2c907a9)) (q (w 0x2ea440f4a498a7a 0x2a1631b83d294a7 0xf4454ac6370d2d 0xb7c16b868f11f6) (w 0x79c84c4aa991ee 0x22741f783f30722 0x62440f8b15027e 0xf441ea8c15068a)))) (q (q (q (w 0x2b5e13885fb05b6 0x2bb61c883ef0da9 0x261c56b81b102a1 0x23d4442825d0d2e) (w 0x1c1c7c2886a95af 0x6ac3ca82bb103e 0x18dc542867907a2 0x24d45768ad70c8a)) (q (w 0x23d44708e0b11f2 0x198c332888511fa 0x1a3c47d86670cb6 0xb9a435c8f71552) (w 0x10cc2dd42e7861e 0x159c597823a8867 0xe7c3e34aa98d26 0xc9c6484ad78f4a))) (q (q (w 0xfcc6ba8fdc95db 0x1a5c2f583d095f3 0x198c319863f0b2e 0x18fe62786de8c67) (w 0x13d427b84c9096d 0xf9e78d83e68dbf 0x2372589c063010d 0x14411e4b159512)) (q (w 0x275c04380e501c6 0x2c3a58bc55d0ace 0x2c3e2ae88c91216 0x2d043e2911121c5) (w 0x4384587855d11ba 0x6b441d8b3c961f 0xcdc6874b298022 0x13b462a4b618662)))))) (q (q (q (q (q (w 0x2dee2b38e3296ef 0x364a5c2c04d0305 0x3bcc6284b87844a 0x41407f81829757) (w 0x14b41e1865f098e 0x14e209841100a6 0x8546fb8a4d0ea9 0x328a07fc19507aa)) (q (w 0x33f21d8c6970762 0xa7c36e43c38732 0x2a4217dc2c505f6 0x97c6664a918736) (w 0xdb43aa4baf84c6 0x7cc2974bb387e2 0x115457d4bb98732 0x60257dc17d0302))) (q (q (w 0x260a5e6c18301ae 0xf4c1e881890562 0x30e60cc81be9823 0x21c2608c30f1821) (w 0x2142295c52b0a62 0xb9a428c6290c5e 0x6f2376cb7f0dda 0x181418d41bd836e)) (q (w 0xc6e1dd8d970caa 0x4b462ac3990701 0x2444d78a2298af 0x18a433d49af861a) (w 0x39da62ecba90a1a 0x3a2634c76b0f2a 0x433c6234c798462 0xc840b04caf827e)))) (q (q (q (w 0xd347b382f9199f 0x100c2028c5a99e3 0x108c0fa90cc99f3 0x27c60f989f099fb) (w 0x341e70a87dd103e 0xb2a23dc47b1ba5 0x335a16cc0e305b2 0x2c2c5714cd78ad6)) (q (w 0x20a418788149a27 0x342e68588da9a37 0x27ee7a289fb1cd5 0x8ea693c09f1049) (w 0xb142f94d339e2a 0x35a617080e29acb 0x171a51bca37115d 0x4dc0e745c7888a))) (q (q (w 0xa845268e529aeb 0x16ec2f587929b27 0x2d2c13e85cf1922 0x173e09984f484fb) (w 0x4040f14b4b8a1e 0x410a648c0c1133a 0x124a6ccc3d12006 0x3a4a6d5c4010806)) (q (w 0x2e12492c091124a 0x3d5a1dac3b50a5a 0xfbc4544dd39e56 0x1acc1c08c570722) (w 0x285c0e983010da2 0xcd45a78fd898af 0xcec41e832f1c72 0x30ce2b18c32907b))))) (q (q (q (q (w 0x30640c1802d0921 0x251e4a3896e9bb3 0xe943f3814d1bb1 0x251e03289470722) (w 0x54405f8ac51171 0x138c5608759128e 0x191432b84eb09ba 0x418448f86991c02)) (q (w 0x198449189ef1f8e 0x138e335841309da 0x9e41938f1704ad 0x195c26e8d0f1582) (w 0x2fc3d642799192 0xf4c0d6875909d7 0x251e4648c090836 0x30cc4a3856104f1))) (q (q (w 0x13746074279a0c2 0x18726ecc8310b26 0x157434988fb21ce 0x19b465382791bb2) (w 0xcb479d42799206 0x157434988fb0c3a 0x37765e28bfc994f 0xe6c5c28c9f0a2a)) (q (w 0x3f1c3ac8da11016 0x34f40c481a111f6 0x106c2bf89f500de 0xdd45a7837707a6) (w 0x137428084f90986 0x164c6ec8c990f32 0x240c7ab8ca71062 0x9e444889231192)))) (q (q (q (w 0x251c4998b4e84f3 0x42a470143778cb2 0x282c3ac80bf158a 0xddc32b84dd1582) (w 0xdda26ec8c91062 0x9e426e84e70ac6 0xc9c68742799206 0x2324349810d0c3a)) (q (w 0x1bd46268c0e821b 0x195446a8483021a 0x197c34186810ca6 0x174c6d3410d84f2) (w 0x128c46a42799a1e 0x24f21bbc55d11f6 0x331464f875b0732 0x1f141bb85050a5a))) (q (q (w 0x224430f8301065a 0x158c2a8891b0cc2 0x232448189d70ba2 0x23ec2b3880b040e) (w 0xdde2c58fc70aba 0xddc5ef8e1704f1 0xdde05f8c0684f3 0x1a6226ecc63129d)) (q (w 0x2f145cb4681821a 0x13d2499c50d0736 0x4fc045809321de 0x1f144488da1134a) (w 0x240c4eb866f2136 0x1d0c3ad86d71192 0x3f3c286857b0ea2 0x23ec2a882791246))))))) (q (q (q (q (q (q (w 0x24f603286810aba 0x23244eb90411a1d 0x9e448186811c36 0x14545bb8b70928f) (w 0x3b3c5c28c9f14e2 0xf4c6ad834506de 0x24f421885030a82 0x154413c89231b42)) (q (w 0x157447d88c913ae 0x2244481868100ca 0x2ec3a0493d928e 0x2a6c6c2893d1a7a) (w 0xb0c7718c370eb2 0x1d0646486811a3e 0xf4c1a784eb049d 0xb0c3a0854308de))) (q (q (w 0x23244eb85631a3e 0x1d064a389030d02 0x96c21584c3157d 0x441c86987e70046) (w 0x3cf428285150a1a 0xfa438989a3198a 0x185c7e380890736 0x1d04180832b065a)) (q (w 0x248c48d8891128e 0x23244eb85630aa2 0x1942ae88fb0ace 0x1a0434b82791c36) (w 0x1f9a044c10d1206 0x388c4c983911dfe 0x386c180832707d2 0xa044f78fc71206)))) (q (q (q (w 0x1d6c38a866b2096 0x14342bd87531286 0x248c044837b14c6 0x157447d855104f2) (w 0xbf2086c0650d02 0x412c140810d21d2 0x157447d80890cd6 0xaba044c2790d02)) (q (w 0xecc0258af515be 0x7443f385e50da2 0x368404f8ced10b2 0x301c21181890356) (w 0x2c004891b1eae 0x60c7b88698821b 0x175420d89d71f2e 0x12c0a6838f055e))) (q (q (w 0x440213cc8c90766 0x288c3e2861d015a 0xab433f87950e2a 0x327c1d2861f0b7a) (w 0x33340868c3304f2 0x382c7e38a49221a 0x54c3368a631222 0x2240a889030cd6)) (q (w 0x3332086c67106f6 0x19b4705827f221a 0x9e2086c089021a 0x1f9c666911104fe) (w 0x1434289910d11f6 0x19b45318e0b1492 0xdec0448903021a 0x2e32086c6611246))))) (q (q (q (q (w 0x240c76942798aba 0x95a340c55d1192 0x2cfc8308189203a 0x327c6768a9f1eae) (w 0x23246d082790d02 0x19ac488808902a2 0x402c4f247418aba 0x6ac41d838d0eb2)) (q (w 0x4444666874114ea 0x3f1c47d910d0aba 0x412c3368a631c16 0x194086866b02a6) (w 0x2241bd86611246 0xf4c821835a821b 0x29d40d587419076 0x1d063a08548927b))) (q (q (w 0x1d040d78e1b0595 0x264e1318be8928f 0x1a64707837117d1 0x286c2bf4a9b9326) (w 0x251c54d4a1b8836 0x2b16044810d128f 0x1f9c70786eb1a11 0x9c44e18127025a)) (q (w 0x115c1cd89111a1e 0x187c7e385cd0baa 0x224404481510c32 0x3b8c4918065021a) (w 0x240c5628e1b13ae 0x2b41274adf9192 0x26bc1eb87c5069e 0x9c42a18469166e)))) (q (q (q (w 0x2444687848b0922 0x17342ea844f0736 0x3d5c30c861f1f8e 0x2244044815115be) (w 0x275c4918065021a 0x23244818ac51c36 0xb2c59b879a821b 0x20ac0d58c15221a)) (q (w 0x4360448e1b021a 0x43230cc8c91b35 0x2f7c34d805d14ba 0x17608689030c32) (w 0xa43758aa907e1 0x2d8419d82b1128e 0x22a4776858b1ede 0x54444883c3025a))) (q (q (w 0x2240b481cb00ca 0x27aa086c05d0602 0x298c48889230846 0x4341bd866b0cc2) (w 0x2240328151013e 0x3f1c09790ea8c33 0x19844f78a631246 0xc04032810d06f6)) (q (w 0x10b469a410d80ba 0x22446d182711222 0x38e47e38d0f175e 0xcec19983390922) (w 0x22c04887c516ea 0x232430c8f57021a 0x22402e830102a2 0x3f3c1388f86821b)))))) (q (q (q (q (q (w 0xe6c216842b1222 0x54446489231a6a 0x14b446a46198112 0x117c5d788910c32) (w 0x123c71c8fc71a1e 0xccc19c88fb0922 0x1f140988b750676 0x22c04f80911eae)) (q (w 0xc040a888c91206 0x4343f3808900ba 0x14b42938c328c33 0x149e4818f5711aa) (w 0x9c4743813f14bd 0x2324293865d1222 0x174180806502a2 0x224408687e70112))) (q (q (w 0x254408482ea8f37 0xfa4507870d027e 0xc0403281510736 0x224430c808900ba) (w 0x3312084c79b1246 0x269428686cd0ea2 0x3cf246ac8fb00ca 0x49c8228b8513fe)) (q (w 0x291c28d8271142e 0x154447d88d50046 0x251c76c8d3506de 0x2d8419d8c1d1c1e) (w 0x240c08488a91ede 0x1940a8891b1192 0x72c044805d0602 0x224430c810d0fce)))) (q (q (q (w 0x20c2084c79b1246 0x426084879b8ac6 0x1574662850d11f5 0x8fc6b649478aa2) (w 0xa9c152800b029a 0x33345d7904b0672 0x3224340910d11f6 0x1c643ad89471062)) (q (w 0x298c40889231f8e 0x19ac330866d13de 0x1f9c30c810906f6 0x231c42b81cb021a) (w 0x1940a8891b1212 0x426044805d0602 0x77c2bf81830481 0xe1c1c68339054e))) (q (q (w 0x44344088f97199a 0x19b44f78ba509be 0x6ac49e8a751912 0x22402e81091056) (w 0x246fc8b3c821b 0x19ac336904b174a 0x325c14443878356 0x2e942e6854f0e3e)) (q (w 0x3052144c5950cde 0x2ad4234838d9c72 0xe1c0d585630512 0x275c2b0855d11f6) (w 0x20ac4648903021a 0x1736044805d0212 0x1c7c1ea8ff11531 0x6ac1c382890b9a))))) (q (q (q (q (w 0x22402e81091056 0x232448189d70ac6 0x4342ae88fb0ac2 0x1c7c830838c870f) (w 0xe1c32f8ba50a9e 0x6ac08685630ac2 0x22402e81091056 0x2260d7875880bb)) (q (w 0x1f9c4548fdb0f89 0x315c180830f0622 0x18446004109942e 0x297c533899307aa) (w 0x8c218851b0a06 0x49c096813f0fce 0x104c20880091192 0x1d1454d410d86f6))) (q (q (w 0x248a1c3c4110d36 0xe1c48d89470cba 0x291c172806500ba 0x1b3413887511222) (w 0x19448f81d30212 0x174172810d06f6 0x14344ac41099206 0x27c3d68f56821b)) (q (w 0xfba084c1090116 0x3d5a1c3ca7b02f6 0x1f1425080ab0922 0xe3602e891f0956) (w 0x1a6434d8ca31f4d 0x264c30845cd8822 0x2fc434b46198e8a 0x23ea340c17b15b2)))) (q (q (q (w 0x2c2e6855d071a 0x10c402e810902a2 0x3d5a1c6c37b0046 0x23ec48f84a109d6) (w 0x54448188c91a26 0x42602e84110212 0x22c2508a1f1ead 0x15442ae88d511f6)) (q (w 0x42449185cd0cde 0x246c1bd838d09da 0x72c005805d123e 0x23ec02e8dd28213) (w 0x62c6ba438d8aba 0xc3c7a687191dd2 0xe342178a2902a2 0x202c3ad87150dae))) (q (q (w 0x231c42b8567128e 0x17448f891b1212 0x3f1c4918fcf00ca 0x424448866102a6) (w 0x24442f18d90871b 0x246c135828705ce 0x1bc43bd805d123e 0xe3c6048698850f)) (q (w 0xe441d287e7029a 0x102275c9230826 0x1f9c093808b009a 0x1b3459f81cf03a2) (w 0x247c275896f0e1a 0x4dc77444eb80ba 0x1b4c7a681cf03a2 0x215c27582870e22))))))))) (q (q (q (q (q (q (q (q (w 0x17448f8909118e 0x28a40a842879246 0x10bc4058189050e 0xe3460781910a92) (w 0x131c33081531f8e 0x104400580651f9e 0x19b408488910826 0x301a084c1091122)) (q (w 0x55c0f280bd0cda 0x54e0d5800b0012 0xf4c165826306b5 0x301a0c8c00b0012) (w 0x2ec69e81e51bfe 0x6ac0a983d50322 0x2c00481091056 0x17430c869a8213))) (q (q (w 0x2324481810913ae 0x240c0848c0482a7 0x275c0a990551192 0xa1e46489030212) (w 0xf521c6d0550d35 0x1232275c1ab0322 0x2a6a2e6c43708be 0x54c34d860f0596)) (q (w 0x240c08489d70012 0x328c1e941539192 0x152c23c86950016 0x2324481810913ae) (w 0xc5409a809888f3 0xfa40e781d10632 0x19e43ca87150dae 0x19a434c8e010c8a)))) (q (q (q (w 0xd745ef89230736 0x247c48488c710ae 0x275c00e806500ba 0x224446489030212) (w 0x6ac6d08189050e 0x1a6204ccf571f8e 0x240c08489d70cb2 0x11e404c84151192)) (q (w 0x2645c990e08133 0x275c02e891f1eae 0xa1c46489030212 0xc5605f85cc8133) (w 0xc547ab8b0f0131 0x54c143805d123e 0x12e451585928133 0xa1c0a980990836))) (q (q (w 0x2324481810913ae 0x19b42718fce8133 0xe34336809882a7 0x2324481810913ae) (w 0x3d5c6eb8592850f 0x275c143841b123e 0x17448188c90212 0xa1c04c841b02a6)) (q (w 0x240c464810913ae 0x403c3ac409980ba 0x374c33690608213 0x54e02e80990212) (w 0x15742a48c990d31 0x3e4412f815311f6 0x2640848903035e 0x6b404441538cc2))))) (q (q (q (q (w 0x12ac02887c48113 0xac437687e70306 0x25ba143c2711926 0x14b43f3438d997e) (w 0xe341c88399050e 0x24442ae827111f6 0x3f44d68ac11942 0x20ec32e83451956)) (q (w 0x232448183d31652 0x2244032805d123e 0x2643ac808902a6 0x275c2328c30850f) (w 0x138e15f83d688f3 0x365c32f8d671991 0x54c04c80890c22 0x17414384790822))) (q (q (w 0x138a23cc9031192 0x4423c826306b6 0x54c04c8089050e 0x328c7eb835a850f) (w 0x36442f1877288f3 0x2241e944e3861e 0x54c00884790132 0x251c560447980ba)) (q (w 0x19448d8a471076 0x268c27184790eb2 0x1c4438989510ef6 0xa1c49189d50e1a) (w 0x246c1f081531122 0x264032805d123e 0x261c342821082a7 0xb2c71c834f07de)))) (q (q (q (w 0xf5417287590212 0x2240a988a907a6 0xec447d41098132 0x152c2c8855d0d26) (w 0x4240088073057e 0x54c45483d507a6 0x42604c808900ba 0x11e43ac8c350a91)) (q (w 0x123a0a9c0990112 0x14fc2508f5721ca 0x4240a8805d123e 0xa1e0a9855d11f6) (w 0x2c5c6cb83251f95 0x2cc79f861918de 0x37043e286611c86 0x251c66284ab1246))) (q (q (w 0x247c48d88c91206 0x4240a8806500ba 0x23ec2b185510eb2 0x2cf40a98fcf0aba) (w 0x2640448479050e 0x343c7b987e68763 0x351c58683910732 0x26946d0808b1752)) (q (w 0xd3c07e89ed1122 0xf4c1a28cab06aa 0xec43ad86d70e0e 0x2241438b3d0a9e) (w 0x158c04c84790eb2 0x3f3c464890313ae 0x4240a88fc702a6 0xe6c5648c44850f)))))) (q (q (q (q (q (w 0x224430c89230a1a 0x3f3c143866b0cba 0x158c2a8806500ba 0x3f1c0a9855d11f6) (w 0x19fc4ab8cc4850f 0x327c5388e010a2a 0x2afc52f8a6114c6 0x130c3348b3d0856)) (q (w 0x157447d828709da 0x54c2a8856313ae 0x247c48d88c91206 0x1d64044806500ba) (w 0xf4a0a9c09908f2 0x54c069c3d501a6 0x264044810902a2 0x344a02ec05d1206))) (q (q (w 0x2662ae869b20aa 0x23044818919075a 0x426276805d0d1e 0x128c3e083390c3d) (w 0x54e2e9805d0d1e 0x23dc2ae86870afd 0x240c727810902a6 0x42602e868f1182)) (q (w 0x3cba0a9c41317b9 0xccc3e042879836 0x246425185d10c42 0x23044eb86930942) (w 0x1a6c3058f2e875b 0x26447b8287075a 0x17434788c11206 0x1414882428789da)))) (q (q (q (w 0x23dc596857b0fc6 0x2642a889d70ba2 0x4245ef865503ae 0x1a3c4608903050e) (w 0x4263ad84ed00ba 0x23dc0ebc5511e71 0x1743478b2f0d32 0x15446ec8918850f)) (q (w 0x13b4286857b0942 0x1a3c48e875b0906 0x415430843ad80ba 0x23dc2ae869b1bb2) (w 0x120c2768287075a 0x174347891d0eb6 0x157466b90048763 0xeb413188f70cb2))) (q (q (w 0x42448e82870762 0x1d6c241805d0d1e 0xeb604f87188213 0x7921d8c7431819) (w 0x12e46504479817a 0x11e460344138826 0x13cc6d081270356 0x35cc5888627125a)) (q (w 0x327c02e868f1f9e 0x173680d8f5689c7 0x10e22e9c5210afd 0x297448c8c2f094e) (w 0x10e645f884f1202 0x77a253c53f0a05 0x18860d5814b0432 0x792343c65f1239))))) (q (q (q (q (w 0x1a560d580bb02ae 0x1e3a46ac3151eb1 0x1a3c64f8d73074a 0x6ac6d0818900ba) (w 0xeac77f478f9f9e 0x19b4330891d0f1e 0x1e2c1318e0f0502 0x1a3c1e981af035a)) (q (w 0xecc1c743ab80ba 0x275a13fc14d04fe 0x2b642408563076a 0x393c80889870d36) (w 0xf44460814d04fe 0x6bc0d6878b0342 0x1e3c48e427f87a6 0x9fc1e986610cda))) (q (q (w 0x240c02e868f0756 0x5ac0da83e484ff 0x198448e41b5965a 0x19b41bb90a8871f) (w 0x404416d82cb1172 0x241aa890307aa 0x1e3a1bbc34d15b2 0x1a3c48e83770cda)) (q (w 0xeae330827f00ba 0xa1a1bbc66106ed 0x5443228d910eae 0xb7c48c8d1f12b2) (w 0x1a3c48e88c11c36 0x23621d9c5fb00ba 0x150c20e84230916 0x189433986990b56)))) (q (q (q (w 0xed602e868f0c8a 0x8fc2bb84e50309 0x19dc2de82af0672 0x393c45c804b076a) (w 0x19ac1c589110766 0xd541f0894315ea 0x3f3c1bb83cd029a 0x198456c891d1022)) (q (w 0x17434783ab0722 0x8fa19cc27f069a 0x2ae40c18181008e 0xce43a982871ee2) (w 0x1a3c1c88661123a 0x9fc1a683e100ba 0x20447e783ab029a 0x1f0402380e28673))) (q (q (w 0x74418080d10116 0x34638786d107d2 0x104774828102a1 0xb4c14d808b04aa) (w 0x1b5c1f483e503a2 0x107409b804d0e2a 0x13c459c89d70eb6 0x189c3248699050e)) (q (w 0x271c33d867f0c8a 0x2b6417080d11286 0x213c4808903123a 0x17434788c1117e) (w 0xce4330814d0012 0xddc0c483ab069a 0x72c4088fcf04fe 0x26455c8ae281a3))))))) (q (q (q (q (q (q (w 0x230448180d1165e 0x9fc1a6805d0d1e 0xe3a0a6c27901a3 0x3440a688f70a1a) (w 0x19b47e7805d0d1e 0x9fc1bb81ab1b42 0x1e2c0d7902a81a3 0x1a3c13f835501a2)) (q (w 0x253c7fc40d180ba 0x3440f390631b42 0x1a3c46089ef1f8e 0x377448e40d180ba) (w 0x147c0a6cc9f20fe 0x34444685050a42 0x684403818907c2 0x6ac6d0805d0d1e))) (q (q (w 0x1ce457142798afe 0x26482a891d0f1e 0x7b4460890304f2 0x17434781a1100e) (w 0x26634d81ab1b42 0x327c5da83990369 0x1c343a886190a4e 0x1b4436684830d8a)) (q (w 0x4fc5cb8593123a 0x3f3c56690551266 0x624068888d1182 0x68440381ed035a) (w 0x1a6434d81ab1b42 0x174347809911ee 0x9e628c80ca836b 0x140a13fca210cf1)))) (q (q (q (w 0x744093808b1892 0x9fa143c189039e 0x1b344a1870d17e6 0x201c0f682870da2) (w 0x19140d58da10342 0x6bc3c584370d32 0x22341cd81b5035a 0x9fe02e868f01a2)) (q (w 0x146c5e28bfd193d 0x24741cd827f0a0a 0x2234460890304f2 0x684403818901a2) (w 0x6ac6d0805d0d1e 0x146c0a64279836a 0x230448185050a46 0x6241f080d1111a))) (q (q (w 0x17434781a1100e 0x5360da81ab1b42 0xdd43f1814f1709 0x191448e865914ae) (w 0x1f8c0938b8484ff 0x1e5436b8bfd039e 0x197c32c827f06ea 0x445c25c841b029a)) (q (w 0x2234460890304f2 0x6bc3c5818901a2 0x368440381ed035a 0x1a64240869b0356) (w 0x1a3c04c88f70342 0x34430c81b500ba 0x11c11e414d8d36 0x383a13cc0e501c6))))) (q (q (q (q (w 0x183c304891911aa 0x26447b81b5029a 0x34434d86991946 0x1a3c0d681af0f16) (w 0x184c30c409980ba 0x53604c856301a2 0x11620dac0ad0f59 0x8c282827f8862)) (q (w 0xeb43ad81090af6 0xc0430b832d02a2 0x1a3c45f884f1202 0x3f3a143c04900ba) (w 0x116428185bd0b5e 0x2bd43a8857b0a0a 0x7440a886d10d9a 0x2ac01c80351222))) (q (q (w 0xa1c58b8ec90116 0x246460d81b51eae 0x3444468049029a 0x6bc3c5818907c2) (w 0x68440381ed035a 0x158c2a881ab1b42 0x1504460890313ae 0x174347855d11ee)) (q (w 0x23620a6c0990d26 0x5343e084a315d2 0x275c0d681af0f16 0x23dc2a188c11206) (w 0x17434780990aba 0x10bc05690f6829b 0x8c2188a38850f 0x49c096813f0fc6)))) (q (q (q (w 0x60a19cc88d1182 0x2ed402686810d12 0xd5628286970a06 0x174448e839b0cf1) (w 0x16f47ab84a11232 0xbc01a845921ee 0x1204322888d06aa 0x1b444a1814d0d2e)) (q (w 0x1b343a8857b0a0a 0x275c2a08339039e 0x6bc3c585631182 0x62448180d1035a) (w 0x36840d0880703da 0x157447b85510356 0x53602e868f0132 0x10bc7e781091ead))) (q (q (w 0x73c36b814d0862 0x158c4eb85410672 0x201c3c581ed0132 0x6ac0d081af1b42) (w 0x23044818189035a 0x266068805d0d1e 0x2ac1968feb162d 0x64470d8a13170a)) (q (w 0x197c1ea83d31ab6 0x242b3855d0ac6 0x1f0427c89d70016 0x34425084a31232) (w 0x23044818bbb07c2 0x174347855d11ee 0x2cf40058c071eae 0x3052084c0090132)))))) (q (q (q (q (q (w 0x646275814d9a7a 0x301c59e85010211 0x42600580090132 0xf4c30c8ca30d2d) (w 0xdde3d689d686ab 0xf0c1c88a9d0fc5 0x2444138830d135e 0x19a40a887c1047e)) (q (w 0xb405f8035015a 0x6446d083770116 0x34444688c11206 0x23dc103856307c2) (w 0x1a3c2b388070aba 0x2bea0c8c10900ba 0xe443f183d71426 0x3bb474483c30562))) (q (q (w 0x1f0411f813f061a 0x2f405681511b42 0x240c04580bf006a 0x81c2b183e11182) (w 0x159c403855d11ee 0x3f3c3d6805d0d1e 0x34444681090322 0x240c4eb80991776)) (q (w 0x42602e868f1182 0x3ba412a82cd1ee9 0x4fc1878271142e 0x19746d089191222) (w 0x2474636852d0196 0xe5c1c9839b0fc6 0x22fc42789010732 0x158c04c80d1111a)))) (q (q (q (w 0x23dc10388c11206 0x3f3c2b388070aba 0x424830878b01d6 0x32e0a8805d0d1e) (w 0x244462e865d1239 0x1c3c13889b71286 0x22341f48f870e1a 0x157447b820701a2)) (q (w 0x1743478567100e 0x382c48c40eb82a2 0x3ac180830f162e 0x368409f8e890f82) (w 0x34444688c11206 0x41847e7856307c2 0x32c0a8805d0d1e 0x3ae70681e48197))) (q (q (w 0x143418084391239 0x268c386857b07d2 0x2af438289b707b6 0x64609f82071752) (w 0xe441cc8f730fc5 0xd3c5868e4f0322 0x39441e9834501fa 0x3ac6d080cb1b96)) (q (w 0x22347e790610f16 0x275c2a8809901a2 0x157447b88c11206 0x1743478567100e) (w 0x1e8c4eb40cb8212 0x1a3c46089030196 0x11a424540cb80ba 0x197c53383d481d7))))) (q (q (q (q (w 0x10ac04c8bbb01d6 0x1a3c460890313ae 0x2ee464f40eb80ba 0x1e2c6d083450912) (w 0x3ac57280c107a6 0x1a3c068888d1206 0x22c084809900ba 0x2bec3f140eb8196)) (q (w 0x3f46808bb90722 0xf4c6d0823f068a 0x240c0598dcb0182 0x81c2b183e11182) (w 0x159c403855d11ee 0x646045805d0d1e 0x12ac3f18bcd0f81 0x1a1448882710dda))) (q (q (w 0x2b6448c86830cba 0x261c07e834f0c3a 0xac471c82cb05b6 0x81c1ea83d31c1a) (w 0x159c403855d11ee 0x41843c5819102a2 0x42406580eb1f9e 0x1a3c068888d0132)) (q (w 0x2f043c540cb80ba 0x2ca2075cae507a6 0x2641e941918196 0x15ec28a8c9e86ef) (w 0x1f046d089a30c42 0x25fc186809f0e0a 0x81c2a88a910e02 0x159c403855d11ee)))) (q (q (q (w 0xf5415883451eae 0x3324334891104e2 0xddc3c585630e3e 0x32c07581510322) (w 0x34444680990212 0x3324343805d0d1e 0x32c0c8878b0e3e 0x17434785630212)) (q (w 0x34404c87410132 0xf4c39385488133 0x42a45718fcc8197 0xfbc45c8ab9077a) (w 0x1e2c1658d111c52 0x6b40d581a1035e 0x1d5416d90110196 0x32e34c869b17d2))) (q (q (w 0x1e2c82a83150b99 0x6bc48c86190652 0x383c4fa83ef035a 0x98c1b8837507a6) (w 0x240c34d86990196 0x1a3c04c88a501a2 0x113c28140cb80ba 0x36147e9839109c6)) (q (w 0x27d4862832b0c3e 0x26445286190c26 0x141436889c71286 0x73c36687510af6) (w 0x23044eb85410672 0x6b40d7878b0ac6 0x7bc0c4890301a2 0x159c40381ab1b42)))))))) (q (q (q (w 0x32c2ae88f70aa2 0x3602075c05d0d1e 0xcac1788329091e 0xf4470780eb070e) (w 0x3442a18099114a 0x1a3c065855d11ee 0x128c7ab40eb80ba 0xcec3e08b830213)) (q (w 0x328c1b68fd707de 0x6bc2a1878b01d6 0x26445280d1035a 0x1a3c065855d11ee) (w 0x4220c8c26300ba 0xa241658b371586 0xcec767858b0f82 0x29341a783ef06aa))) (q (w 0x98c0c883d507a6 0x158c04c88a501a2 0x1584460890313ae 0x1a3c065855d11ee) (w 0x10980ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,14362787926),(20,15839174826),(21,846849518089030855946956030024),(33,693282995252667918627511648273),(41,616567287988871729611703394457),(46,16242262130),(48,126033247002113479417102347),(50,16241279009),(56,13892804747),(58,106665581338797),(61,6383294111765882896523),(66,14362001441),(68,133051309932658),(76,16242262081),(100,927837191354318991),(101,16242262236),(104,16242262199),(105,73148867577808115738206362),(106,132506923581615),(109,557138306314228841378277933192),(111,37222278540424197716425408041853223048),(117,1089999764630896795),(118,708186330525489717430808944659),(121,1998957),(122,103375628089503363965288518),(127,125357278879901),(132,16242262197),(134,113643491678320666228826199),(140,64383048328715367900954771),(141,87421509361679),(145,54407565547911714012545164),(148,129204562944139),(149,96722736412679516805595168),(152,1026944423118971025),(161,8928940288138948984946),(166,14429839519),(168,1425454),(169,136904500224194),(176,1026919683100868776),(178,55616823422433217888854151),(183,1026944423119003801),(188,279798327561762288056119066655),(189,136355684122809),(199,19948530528354027813552134),(216,8486322025807343861928),(218,113812943544455),(222,8154168030943002083464),(224,34154552728566677006180377),(235,12987503189936136970272),(237,5903674260600472608903),(264,9150675033386802118829),(267,123705729720470),(281,1121498024256086189),(292,194621209395299),(293,873790146729820294),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(297,15772262575),(298,14905419600110310195234),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(308,107214464712872),(313,2089335797133173826439968242941962),(314,10847144907794660253702),(315,10847144912192706764806),(316,4543735173391625697801987450568839),(318,72846303919362302492926121),(319,8560262145931733958791),(323,8154393236213809160327),(325,1035927981531660455),(326,1035927981128999046),(327,1035927981531652230),(332,239478555724302879372056982676053456799775627191435274),(337,8597218666330316988586),(347,2170465435547780508135207559380998),(348,1342130966025822218),(350,129207784300717),(357,1053937981860438154),(364,579409137541858145247805128840),(368,130302598029450),(371,11142342363015744405542),(375,711654513233231905),(379,2271889873848535090615370587144226),(381,129204361699470),(393,7870367244415686452791706793541649),(395,1026942225639661710),(397,75264303285685780510843033),(415,8855301948225745174700),(421,1378164161628233746),(429,1089971177462849682),(450,9150666047630171045977),(452,131953677688944),(454,279794095989347741577211330592),(467,1859799),(468,129207717453971),(470,71946493708433412669367604883407241247),(471,72846488039983529633185824),(472,15237537589268316872726),(479,39881586462529277295797023183322415158),(481,19647073926776208520060942),(483,123708548259985),(485,1116994424628682904),(492,8412526041762085585035),(495,30225396227354094496661532),(499,19647258394216945615585294),(516,14794739153262386675778),(521,1026938926836236442),(531,1040445325121503367),(532,12027736546106405347334),(537,8560329705973458714759),(538,127008023109834),(541,963883583378350214),(542,1035947225669820618),(553,130871901818182681642713110),(560,1085496716705767594),(562,14765629579),(565,129206509101195),(567,1053955576194228362),(571,106115221414033),(572,932332544376094855),(573,111611974221965),(575,931005871429744064899861381174),(587,15053052125886106165314),(590,968389930576674995),(595,8154433776310258548886),(598,247617025176151133020431597584),(602,19109680895795185690677187267669344262),(603,1522279351851835410),(607,8412634141899722317971),(611,1089988771796639890),(616,113652751966364216383176756),(618,16617236399593237087901235419493253126),(622,4624946528242012137263275554603152),(645,124528251295934270784405529),(653,8412692696941886718105),(660,13097638680886774136866),(661,8670996659068152070297),(662,9187505488733100589209),(663,16926990841650492131713038),(668,1117015867454570648),(670,1990813),(683,30226576963107594317611036),(685,8412728714191080464529),(692,1544765462204956694),(697,1026942224498704541),(709,16712081601),(710,1094481372414820486),(712,134156526633132),(713,1053963273178300620),(714,16242262243),(715,15705358563),(718,526949196901974034),(719,124806650757288),(720,1974501),(726,16443154586),(727,108202698242195238399959087),(732,8523418192982236782734),(738,13282160193960348811304),(739,36271648864092855810228258),(740,2434166482744992868098160277864488),(741,136905372827879),(743,12617969311017995788313),(745,123709823836313),(748,1117024664621465768),(749,9150670557827942875336),(750,1117024664621220008),(752,134705007124661),(755,15839355061),(759,1058470720626376858),(762,129758144340138),(763,1121515068297052238),(766,269902968788123804504984715298),(768,1026944423119020185),(769,1085496717980573866),(774,9187564032778806100141),(776,1080994218401956012),(780,8929305125893824938166),(781,67705712670180088998838368),(784,118208171548817),(789,93696068076206599713513494),(793,1990883),(796,11409793163),(799,75264524660125464578768974),(805,1675403390463148084),(812,1117027414004367540),(832,74962330103206953838887048),(837,9039881982802352586920),(840,26106282090),(842,100617059295367),(846,1117022464725639347),(848,14351864145614343323654),(849,13892698251),(850,14499438098204019736582),(851,616566985757340255414023233689),(852,14315123789751604543522),(853,282280554021248159845097685010),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,31435871654542306642878486),(859,3514655),(860,3547439),(861,14499591230488700059682),(863,11142918917238548717606),(866,3449113),(867,3514649),(868,3547417),(869,11946811531),(870,3383583),(874,9150593972441799458873),(875,3547423),(876,14794739135668052885538),(877,14499591248083033849922),(878,129204361674894),(879,103375628089502813068115986),(880,26844479594),(881,2398346975798534291481),(882,3186983),(884,3186987),(885,1085469227169988780),(888,3481903),(890,1089992070465749194),(891,3186995),(892,15054083459546891345990),(893,16174817449),(894,4317051569788533760018),(895,1589801458478759958),(899,3547447),(900,215418191336774992334095114257),(901,80273610948675),(906,3547457),(907,3187043),(908,71946493676246668789299004826024402958),(909,3187015),(910,132506923581645),(912,14942313105852063088706),(913,15052993570294320398402),(914,3318087),(915,1089987120515678387),(916,3318099),(918,3383631),(920,3481935),(921,3514703),(924,8412728726838417309849),(925,3187027),(927,711649014735487006),(929,3383639),(930,1080994218401956011),(932,3514711),(934,1085473625417654417),(935,1035908187906162790),(938,1026926829993549984),(939,3023201),(940,1089951383434608754),(942,1080944184179867760),(943,702641815480746012),(944,222109000089699),(945,3383655),(946,2941263),(947,7852630109),(952,1103480874954039442),(953,11142297321521979711530),(954,1116972981198831736),(956,869290946692645017),(957,3481969),(958,927825095786635288),(959,87971601817742),(962,1801504180029521972),(965,1053922586415644778),(968,2040035),(969,1053969871657287846),(971,1859767),(972,136355885244595),(973,1974477),(974,132506923507913),(975,299616552525258930575983132742),(976,132506923622601),(981,68917073730254814762475673),(982,113812943519879),(990,810742502202146832),(998,684627416971264024),(999,72846340947973834312057026),(1005,8296213649545309759541139105619982),(1015,7896026202252887867535),(1016,824246703410593939),(1022,8965937322789081505846),(1031,1053937981860438171),(1032,16242098333),(1047,1090000317541171405),(1048,16175038669),(1050,819735405792378934),(1052,864771402066083904),(1053,1728659),(1054,70730573032045464815542410),(1056,927821796849270862),(1057,9150688568926843355317),(1058,10671538191),(1060,1008886590141939808),(1062,34456821063449881121734662),(1064,4464630027627306311705),(1066,126458200187085),(1068,23879015370781403396653070),(1070,74962293182703809685160130),(1072,108211921663782136115421254),(1075,9150512907648506642489),(1076,1085491218274975904),(1077,128657894252640),(1078,15101075613),(1079,8486430102296889712670),(1080,8670996659067816575170),(1081,106115221397649),(1082,1990869),(1084,111611974123661),(1089,1058471271858888898),(1116,9150675063626861543596),(1122,8412728721337906094225),(1138,15101214874),(1140,55012028466727876987764790),(1153,16242262245),(1155,1080962878159519856),(1170,5030567467800606741440113011843087),(1171,1080969473349263407),(1172,11142342353119804121105),(1173,2629919),(1174,12618117929806504124441),(1175,132504104575136),(1176,1094481373824262278),(1177,4462429723612535707182718316175386),(1178,9150621011627119288416),(1179,9150621011629736509529),(1180,3088695),(1181,6420237140058287759494),(1183,2941215),(1184,19647110820264355939172366),(1185,3449209),(1186,1445722007819452472),(1188,5903674260600472551478),(1189,36574286196933771584536624),(1190,1292599621294161976),(1191,1843360),(1192,3383599),(1193,3088671),(1194,8670983145520491061442),(1197,2892063),(1198,129207381934287),(1199,1400672816600907808),(1200,36573843430029008950460454),(1201,1080950781651984414),(1202,3481959),(1203,16644841626),(1204,14765645963),(1205,118211392708743),(1206,34156139369243293977493518),(1207,11806425149669892284448),(1208,14206428078128464511811598),(1209,12618505269611430862870),(1210,13892116495),(1211,932333094467477639),(1212,1008911880251637793),(1213,1094481374092542086),(1214,1013406134097330321),(1215,11437526296992653131814),(1216,14765670605),(1217,14508844018487257410519054),(1218,10551974489564368805902),(1219,16375980203),(1220,8855306451275885166736),(1221,121508920557632),(1222,16175161576),(1223,132506923385002),(1224,15101075609),(1225,133053122191530),(1226,132506923581642),(1227,19647258394216945615552526),(1228,106115288629401),(1229,968361891486441614),(1230,932341340871843994),(1231,963850593868234838),(1232,106114214764697),(1233,3514721),(1234,86447125146319662665621518),(1235,1261619),(1236,1026944424931295426),(1237,120959232483488),(1238,13893214362),(1239,19647110815764054913835025),(1240,67705712620638843091951633),(1241,106115221569709),(1242,1802435),(1243,3383607),(1244,36574286156372784414244886),(1245,1445722008624758840),(1246,2629943),(1247,19647073926779507122053142),(1248,1292563332980850710),(1249,195611453197918226425913270294),(1250,1876188),(1251,3449175),(1252,2810143),(1253,26599578080260235488083990),(1254,8296213655892576140887563882962958),(1255,2547999),(1256,7896026205551691227270),(1257,106114617548960),(1259,125359158264002),(1260,9150593984536427307062),(1261,113810192195723),(1262,14315123807345938333762),(1263,9150675063626861584556),(1264,229),(1265,87971601784979),(1266,10671538318),(1267,8264911540831501680686),(1268,7084265876919165763648),(1271,1581239),(1272,8265006119715432816665),(1273,932341340804694166),(1275,19647258394225192422604814),(1276,118208238706835),(1277,23879015370789649801011222),(1278,2941271),(1280,1035945575462789254),(1281,36573843362462369484898329),(1282,26599578080260235488075790),(1283,18777373921608059592012769921887248418),(1284,133606502310101),(1285,120960373612683),(1286,13208413754460270542886),(1287,19647110820264355939139598),(1288,121508115734677),(1289,116560246309013),(1290,96768768598155),(1291,14508844000472858901004302),(1292,40212879281571180919325734689263722610),(1293,596756016009297068013580206256),(1294,1843317),(1297,11806208971939372072977),(1298,8707908161061572706400),(1299,129204562903086),(1302,716158662750707862),(1303,118208171581593),(1304,972895731307823254),(1305,1035929631336022183),(1306,118761685803158),(1307,1597518),(1309,8412683687543608795336),(1310,15771844747),(1311,417835),(1312,129207046365338),(1313,968387732895285383),(1314,7969898772231695442056),(1315,7651246166),(1316,1753245),(1317,113809588076679),(1318,12416622746),(1319,16624574905800796888285198),(1320,9150454355355659141272),(1321,767590530032437710360200798258),(1322,13872496542212319518776),(1323,13872496542762679066649),(1324,16175169585),(1325,8053899350),(1327,16711041110),(1328,8053997654),(1329,7651115062),(1330,19647258394225192691040270),(1332,113810661818503),(1333,1008893738108371040),(1334,36573843362457421347078166),(1335,113811198918791),(1336,1116998270905163831),(1337,819734304602726454),(1338,14765670559),(1339,13872496542762075086873),(1340,113257751429198),(1342,13208332681418425950255),(1343,16242229475),(1344,932333094467453063),(1345,129207784136843),(1346,16443662490),(1347,129206509420686),(1348,15772278926),(1349,129207784038539),(1350,927820695659618382),(1351,11843354666614263267366),(1352,36572404367797585294180384),(1353,131955220553745),(1354,16309387443),(1355,132506923581610),(1359,10589421956753596620825),(1360,134156593750236),(1361,1080987066475610142),(1362,7084261359569871495198),(1363,1116999922856960055),(1365,74962293205221807352201385),(1366,1013428124329910414),(1367,1026936177319018690),(1368,118211057238163),(1369,14430060691),(1370,118211393175753),(1371,123708816728209),(1372,1117027414004408500),(1373,279794095952431733781381193750),(1374,19647258430258388293386262),(1376,14765670547),(1379,58034306050206611356115008),(1380,1933429),(1381,6493974572909001244807),(1382,1103514963975757970),(1383,136355684032692),(1384,1802349),(1385,132506990731465),(1386,1090003058870198289),(1387,9150269686871960772624),(1388,136355684122804),(1389,1597594),(1390,1855617744771940408),(1392,1013416029702013078),(1393,1843416),(1394,11745312907),(1395,129206710821018),(1396,113813011112071),(1397,1080959577744744497),(1398,1085494515534741673),(1399,963870386419859479),(1400,15101239507),(1401,133605092835482),(1402,3449191),(1403,8412728729038313152706),(1404,1080970025589014672),(1405,4624936620792319960538468557439124),(1406,864770300876283968),(1407,1080969473349509184),(1408,118208171499662),(1409,8855301946026721869968),(1410,1103501219409182857),(1411,8412728726839155589314),(1412,16624574910307145563291670),(1413,9187505493132019597506),(1414,8412710712440109154446),(1416,13872496542762007986201),(1417,918828892453724301),(1418,1090000311970316366),(1420,113812541137055),(1421,614090802155988457352766619792),(1422,87421711687819),(1423,133602945089690),(1424,6826056503580221866120),(1425,15839469781),(1426,1013397337668722827),(1427,15772262554),(1428,15705161875),(1429,15772278982),(1430,12986944727638752886809),(1431,1999073),(1432,19647110851799450076315670),(1433,6715263390866586460175),(1434,6715398548333900587023),(1436,26599578134303431016529942),(1437,10588976087196683132960),(1438,1053957775351300234),(1440,123709823656081),(1441,16926990841650492131688462),(1442,299615645461891771489036132384),(1443,36574286084320138514333728),(1444,1458335),(1445,12618009843414642122777),(1446,106115221397657),(1448,299615645461891771488432029721),(1449,15772434637),(1450,968361341327909006),(1451,129207784300683),(1452,8928940284290255675506),(1453,1292563883072307222),(1454,16926990841650492131721238),(1455,26599578134303431016497166),(1456,8929309605300572397682),(1457,26599578080272879938953242),(1458,1094503914349478027),(1459,12987052816778924392473),(1460,12618036865563303231567),(1461,55616491349509745386070151),(1462,86446313061697219199238175),(1463,1121502421899804825),(1465,113810125013131),(1467,968336594128019479),(1468,72846488039968136470396960),(1469,1654941),(1470,123709554942105),(1471,96718234826095207838384153),(1472,13893156879),(1473,13893189767),(1475,65289410557456870878118033),(1476,123708011643033),(1477,15101296673),(1478,15101296729),(1479,927841586380546102),(1480,125356406571176),(1482,15906521293),(1483,10551929453568162258970),(1484,6715331001493094449206),(1485,1288108110657085466),(1486,13208413754460270772294),(1487,61056435924611024069853206),(1488,1080963971429089297),(1489,8670996659068152242370),(1491,15772303499),(1492,11437373169657520209951),(1493,16175161513),(1494,14765211731),(1496,819734304602578998),(1497,1026926829926441120),(1499,1080977172481572918),(1501,1745050),(1502,12618009843415447429145),(1503,7158129427602614665262),(1505,36573216146123571549315086),(1506,1292654047455281208),(1507,1855604000876593208),(1508,1544855626588028984),(1509,2271889873848535144671761798807592),(1511,968361891486376071),(1512,1008906377391161361),(1513,7626953570371634206016490371997718),(1514,15772385453),(1515,932341891634348177),(1516,87971601694743),(1517,932325396946477102),(1519,16711909557),(1520,14764564507),(1521,9187541523577433555138),(1522,14764630091),(1523,16309108883),(1524,133053122248874),(1525,132504104468625),(1526,1080963972637048849),(1527,132506990485703),(1530,132506721984657),(1531,1008906379673067574),(1532,7084346957107501006992),(1533,130305953980587),(1534,10551785325185745502233),(1535,15839420619),(1537,15772385419),(1540,136355885252787),(1541,1080987069697146934),(1544,53801368229771473083162638),(1545,16175161564),(1546,1392799),(1547,819754099772031030),(1548,569517707961641409315949715604),(1549,16376537261),(1550,8929093428119875035250),(1551,1080963972637253686),(1552,1053953924913266859),(1553,1458333),(1554,13208954253485764526150),(1555,129207180632271),(1556,8671005661869159080130),(1557,188030850195478),(1558,71032804635587153480974530),(1559,123616834470152191827386402),(1563,1654931),(1564,720662261975376012),(1565,1026931779137937562),(1566,1116992773347090489),(1567,129204563075226),(1568,129207784562827),(1569,127007486197961),(1570,36574286124867380446691360),(1571,10551929453568162258958),(1573,106113610752145),(1575,8892389114799325806786),(1576,16175161520),(1577,1080977172481187894),(1578,11437274089914821189654),(1580,122105197422654854925770786),(1581,14094516383),(1583,1392797),(1584,15100805277),(1586,792729753027223687),(1587,15772016794),(1588,130568453148416927244681254),(1589,37222278560231238344995998789048336520),(1590,87421443268750),(1591,8486322025257252274310),(1592,990891984317841462),(1593,896312544523829383),(1594,14765605011),(1595,123705729720462),(1596,7121235930108675588232),(1597,1855604549021794336),(1598,614092012926716688527108096178),(1599,16308936874),(1600,106115020095641),(1601,869291496448450713),(1602,106114214731921),(1603,106114483224721),(1605,87971601719435),(1606,7637771781922016583734),(1607,869295894964723857),(1608,932341340871843987),(1609,1392787),(1610,869296444452053046),(1611,8523422699330979029146),(1612,136355885244596),(1613,222109201236019),(1614,1008893188419747873),(1616,1026936177184751770),(1617,1103514961828012178),(1618,106663366615194),(1620,67707778714526292569571424),(1621,873796744135131270),(1622,131956429406352),(1623,26297162157928485549760526),(1624,7158124910807975280774),(1625,968361891486474387),(1626,968361341193633816),(1627,824246703410520199),(1628,129207784562858),(1629,11031603344631304355874),(1630,132504104665261),(1632,1657452763561164848),(1633,326709291443578763060133405436107263696928),(1635,116009148244110),(1636,133055269912715),(1637,963870386017198219),(1639,72846193157825370428661928),(1640,1089992620221554834),(1641,8486511180284925698087),(1642,8966144552701491953818),(1643,15101173933),(1644,1035947225669755014),(1645,720663362090942603),(1646,136905372827849),(1647,129207784546474),(1648,927847083938684992),(1649,1080987069697228864),(1650,927828394320977935),(1651,1008911877231206464),(1652,1080969470195392576),(1653,215418191336774990135071858702),(1655,12617969311018801094687),(1656,72846193171336169176514726),(1657,106115020071065),(1658,1008893185533534238),(1659,1080987069696950302),(1660,1597599),(1661,512565815771121345115649622159),(1662,255044967790932804961032200217),(1663,67706930240854047609593887),(1664,26296202859679909463449614),(1665,8855504605810728960144),(1666,1080977170870575134),(1667,1008911880251703329),(1669,8855365002462174257199),(1670,7600923336362504347663),(1671,1089970077414260850),(1674,11946770591),(1675,788217906391621767),(1676,8412526042313250930856),(1677,8855301933373747224606),(1678,873795096478564507),(1679,106664440488106),(1680,5801326277998667512979586556354588),(1681,927828394321518622),(1682,810742502202261534),(1683,8486213898727913283599),(1684,7121168378860896116766),(1685,864790096045736000),(1686,1008911874949382161),(1687,1008911879311581248),(1688,864778550032515136),(1689,74961665741166887163854992),(1690,132504574509237),(1691,8486466149785069477952),(1692,101716571013289),(1693,87421443252359),(1695,65289410570967669760229511),(1696,1089984367172526097),(1697,1117024657036926993),(1698,15772434605),(1700,12416622762),(1701,1013397337601654926),(1702,1085496718316142761),(1703,8412728725738905682080),(1704,788217355763310608),(1705,1080977173152276544),(1706,1080977169931051024),(1707,788217356300238983),(1708,123158389186577),(1709,1089972826864304274),(1710,4178656753193337445729113929236614),(1711,1117015866715799672),(1712,1089950282312196193),(1713,10335936651),(1714,129758144512175),(1716,71635348768721990356910216),(1717,7600878270131204579382),(1719,7896075758342134489233),(1720,684626315781611544),(1723,1099010262219194539),(1724,9003105606939358675099),(1725,927825092631789585),(1726,55617118610871343442477204),(1727,129207784521903),(1729,1121502421430042769),(1730,96768768532615),(1731,129207381500043),(1732,15101263905),(1733,932325396946477086),(1734,1013431425616298014),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1737,8412548558112096051354),(1738,123709555220625),(1739,16712040629),(1740,13624582314),(1742,71032730740514567887077510),(1743,1121528809910419486),(1746,136902151110825),(1748,16376537323),(1749,13893132430),(1750,14765670557),(1751,8117540256820717281310),(1752,653100020690649137),(1753,72846525446946367144100034),(1754,9150404799260976144438),(1755,74959009283906837427200087),(1756,1117015863091470423),(1757,1117015867252736089),(1758,7896134288640320413774),(1759,9150512881256066572303),(1760,8929233021562488823895),(1761,123708011552928),(1762,9187347845151808798750),(1763,127004197142558),(1764,12147966099),(1766,10335526995),(1767,136902150955161),(1768,134705946468527),(1770,7121262966551994310710),(1773,7600878300365559554063),(1775,106114751733806),(1777,716156463526002742),(1778,123709823377553),(1779,9150454355355390812312),(1780,132506721837201),(1781,58034047809302028981575737),(1782,824246703410618515),(1783,1053956123936522411),(1784,7084252339176946802713),(1785,1035951073422876774),(1786,824246703410593945),(1787,106115221414045),(1789,58639654547857848767987850),(1790,932341339932188702),(1793,68915929865478614002499726),(1794,1116991675178483832),(1795,990910678162997312),(1796,15772278919),(1798,1237139),(1799,128654807253164),(1800,1392667),(1801,1933537),(1803,16175038637),(1804,132504641470633),(1805,136355684163757),(1806,68917073748281861346967709),(1807,1089984369185931377),(1808,1090003065044598898),(1809,1026921332368310440),(1811,9187505493132220924098),(1813,9150548930945954291766),(1814,13872496542763753201720),(1815,129205636825263),(1816,123615100178952994481725446),(1817,14765605021),(1818,1058442130840756359),(1819,1008911879848984609),(1820,1053939631262097546),(1821,74961702841849758124449944),(1822,995382386651422750),(1823,1080994218402005164),(1824,9150666050926625734753),(1825,87421443268753),(1827,132506654875817),(1828,1080987069428400270),(1829,4464580488031405129753),(1830,810742502202212376),(1833,1026919682631098536),(1835,8486430115490425069607),(1836,8929151952371149299727),(1837,963870386016215063),(1838,1008905284121591904),(1839,47153494062834282639663137),(1840,702645114417979425),(1841,1008893188151312417),(1842,54408008319310178454085665),(1844,9150620988537844391975),(1845,12322780866295170981919),(1846,100949106358957323512569887),(1847,11437373169657520111647),(1848,3367548648892260790728930442054176270729756678),(1849,106114684543121),(1850,10588822941716789379103),(1854,720663361889624199),(1855,11806425149670160719904),(1856,1008889889078911009),(1857,7932973744041330139274),(1858,8265069139324829949967),(1859,23878056036510077672480790),(1860,2398328957001978265617),(1861,106114617442449),(1862,792729753027199111),(1863,10551749296938616569873),(1868,106663366615197),(1869,91284894117780385517895718),(1870,113810125070481),(1872,15772278799),(1874,129206509232273),(1875,16309256339),(1877,14352026281799475060742),(1878,129207381909651),(1879,1950089428668399654),(1885,8412728719690920632473),(1887,8782716688776668839248514517295126),(1893,117570471175457090184601610),(1896,58337496888945382551404692),(1899,16712098012),(1900,123708011618457),(1901,15101010101),(1902,14765465781),(1906,136902151151776),(1908,122406174417886809864421391),(1909,8892357570357997478059),(1910,14508844018487257410486286),(1911,15839207605),(1914,810742502202245148),(1915,16175161393),(1917,1062978719844114587),(1918,72846451628433328230121641),(1921,123709823328401),(1922,15100797073),(1923,8117346603139205333137),(1924,11142189240628413808657),(1925,11806461178467179749408),(1926,708159737625585710627062800398),(1927,86441110935733452277014553),(1928,10588822942266880737311),(1929,26296202859673312393682970),(1930,16644423837),(1931,932341891634348167),(1932,14508844000472858901004305),(1934,188022327369750),(1935,15771983918),(1936,215418191336774992334095114254),(1937,11806461178465904492561),(1938,11806208971389213605905),(1939,26296202859679909463449626),(1940,71032730654935730143445126),(1942,7416383835288028430476),(1944,108202661326189092844003375),(1945,11611095086),(1946,129204361478183),(1947,932341341542989959),(1948,12987052816778924843040),(1950,1089984369185931361),(1953,3691789782859409328379071029248014),(1954,10551893420373096783894),(1955,86441406191725022686732313),(1956,75263602025642968384438417),(1957,72846451146479989051293728),(1959,8892357563211104788625),(1960,8892389114796842573969),(1961,35365286378642323902906374),(1962,73148645982665661381722284),(1968,136905372827817),(1969,9150404794861318774800),(1970,614091105973948924137363071015),(1971,1085468127255675049),(1974,55616380669045303061651592),(1975,133057081778349),(1979,123314123386407213708361757),(1980,11806208971939774726173),(1982,11843201539279130247199),(1983,1090000314655211693),(1985,960671696029296936800586317853),(1987,240186664156269352916145717279),(1989,11611095179),(1990,8117346603139205382289),(1993,113260100632654),(1994,6309507128873035325576),(1996,1103507265045233832),(1997,8117382631936224346265),(1998,132504641413265),(1999,1008892638596743264),(2000,34456821103982277768069126),(2001,869282149592932502),(2002,864776900026572833),(2004,11437526296992653074470),(2005,113643491624268673533354039),(2006,8154420235271450837128),(2007,16308936858),(2008,9150512902143969075257),(2009,132506923581595),(2010,8855473044873370263623),(2012,1089984367172657249),(2013,7600716159789227188321),(2014,8670834472299445149760),(2015,1396209346664513558),(2016,1843233),(2017,8670834502535477846080),(2018,864778000343506977),(2020,7084265881866364264481),(2021,1026919682966642856),(2024,129206508986507),(2026,8264843959342521901081),(2027,134156526633141),(2029,106114684493969),(2030,1080963428250927248),(2031,1058457524204880006),(2033,711652310518341665),(2034,54408192786748712834834463),(2035,702645111263338527),(2036,711654513232846881),(2039,9150512885652569923662),(2041,106114483216529),(2045,11409809565),(2046,869295894763405457),(2047,106114483200145),(2048,129207784521867),(2049,14832722090),(2051,6678442016945235763340),(2052,106113543676046),(2054,8486466127797655748697),(2056,1067478468093370536),(2057,1089988767903768715),(2058,8929215034653381017714),(2059,8855473062466562695215),(2060,1035907086716551247),(2063,68916704772862491877720218),(2064,557138003344899671722662830113),(2065,873798943359713414),(2066,100615649837190),(2067,716157562165182492),(2070,100616723710099),(2072,7158138426005172338822),(2073,873782999904239750),(2074,84672194363526),(2075,14094147738),(2076,8486367051903113371681),(2077,58034269170230913495998497),(2078,7084261378266736893985),(2081,14765433011),(2082,7416487435122425118868),(2083,8486466157489234174016),(2084,1085497266461556937),(2085,1117019163707097185),(2086,71032730821583759226257542),(2087,67705232969259177191153689),(2088,932353984315924510),(2089,1053963273178300555),(2090,1090001416717254861),(2092,34154552733070276633559054),(2093,14765711507),(2094,13577312604388730609711),(2095,1950084479993561102),(2096,133055269953675),(2097,13020430495),(2098,702645114417717281),(2100,7600743172038122463310),(2101,864778000343957537),(2102,64684246680382504472526987),(2103,61661120461090940959932552),(2104,44131105699797613446176793),(2105,1080951332146298992),(2106,8486322025255373201542),(2107,136901412946090),(2109,1058472919917772935),(2110,534854175943384603354314457224),(2111,1116998272919207993),(2112,711654512695713825),(2113,8264798946442771046479),(2114,123709487841433),(2115,8486322008206566809616),(2116,1121502422235340957),(2117,129207180583113),(2118,7932973748439779303562),(2119,878307482668359705),(2120,1121528811319795872),(2121,1117015860944183375),(2122,44131105699797614385815567),(2123,1008911880251736097),(2124,16926990787607296603275286),(2126,65289927079803932852248712),(2128,96723215973969593341706272),(2129,1094500065522024602),(2130,873794546454118534),(2131,8633859946850014077069),(2133,48060594291948071934803992),(2135,8855473083357954695207),(2136,72544035498842526474166311),(2137,123709554942097),(2138,279798327561762279809043578897),(2139,195611453197918226425913270297),(2141,8855446047466539458593),(2142,9150593953745940783137),(2143,8264961087019841667105),(2144,255039526444008785631066185753),(2148,1932092624492609558),(2149,31131869222130632009891854),(2152,12618036865013211848726),(2153,1044953874698936455),(2154,4340945741489597362302450498011150),(2155,4665484102188652763256395961466894),(2157,75264044855604722401665196),(2158,10551893412126692392977),(2160,1089994262777307215),(2166,14508844018487257410486289),(2169,136905438937190),(2170,133603548512320),(2173,7932964730244871307328),(2174,1085462078800461854),(2175,16175169705),(2177,133053323591850),(2180,708166386717913395039578611738),(2181,93469629595694),(2182,8929278091647650201771),(2183,7084369463005371957271),(2184,16175079629),(2185,86441406191734919298015257),(2186,586850077104910489725822033942),(2188,46848790428935384109146126),(2189,1504313881274138638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18648088eeb1c31 0x38e434283ee8323 0x1a5c56c8cdd01a6 0xf4c1ad80110322) (w 0x32c46089d70ac6 0x42448180d117d2 0x1743478099114a 0x8ec14388d881a7)) (q (w 0x24640bd83c10942 0x3ac7b789b305b6 0x6ac0d783cd0f16 0x2fa43aa80d3035a) (w 0x15742b388f70212 0x26445280cb13ae 0x1a3c460890301a2 0x266333805d80ba))) (q (q (w 0x121a065c5a32021 0x1cc40e880d197c2 0x13c43a587470dae 0x3a2c6438e0e81a7) (w 0x308c8318c9d212e 0x3ae0f3894f116e 0x425c745883d07e5 0xf4c0d781ab193a)) (q (w 0x15d461189e103ce 0x7ac3d840eb81d6 0x42684087f5102a 0x27c20c8c1a7204d) (w 0xb04301416982d2 0x54e20c8152850f 0x414a144c47d20a9 0x7cc1e142f19416)))) (q (q (q (w 0xce63309076862b 0x104a1aac1f7135d 0x16842ed43778832 0xe2e200901e870f) (w 0x3bf21c7c1e72041 0x105c55543ab84c2 0xed61348e028767 0x1baa17bc59905ed)) (q (w 0x98402943c384c6 0x986133831a80a7 0xf62133c1cb1249 0xff425a431b834e) (w 0x104e0fd893287b3 0x123a20bc47d2229 0x103c0a944198162 0x103e338904a82a7))) (q (q (w 0xeca215c1f72169 0x102c02943b3881a 0x10360d7901280a7 0x84218dc0b50635) (w 0xeec353421184c6 0x24418683e68777 0x10e6332802287cf 0x10a223ec65b00b9)) (q (w 0xe0c2d485c50942 0x1cf438d84b701f2 0x1c8420489dd0ede 0x11042bd85550996) (w 0xef41db800c8903 0x19ec0128f528913 0x12d602c8e6f1752 0x172271c09f02a1))))) (q (q (q (q (w 0x2a1432144e58cc6 0x146605f8e8c89d7 0x1bf228fc1471aad 0xdfc1b284d701de) (w 0x4cc1cf8a7702d6 0x1d2c38386c90a26 0x39a2077c7430f1a 0x198c47a45238cc6)) (q (w 0x15de0cb8a2c8a4f 0x168663e84070c85 0x253a2d1cbc909e5 0x16fc72545cd8446) (w 0x3f5a301c2710bb7 0x1d5470786510656 0xf444f083f305ae 0x18cc6bc461980ba))) (q (q (w 0x3112312c3d30d32 0x2fec2a346278a1a 0x187c71d86108ce7 0x2f5c4da89310476) (w 0xa8415586730a32 0x383c19183ef1332 0x2d2434d82db0196 0x193432883d10c32)) (q (w 0x13b431286350c9e 0x157411d40cb80ba 0x31144f34687836e 0x8dc6dc81ad0eea) (w 0xa8417e86870156 0xc8c1f783911332 0x3ac7078e5305ca 0xf4403789e11692)))) (q (q (q (w 0x189432686510c8a 0x32c30c855100ba 0x39a4789468787a6 0x21ac313882d1126) (w 0xf241c88151046a 0x1a1c12e89b30576 0x193433180cb0aa2 0x62431286450ca2)) (q (w 0x26402e83d107a6 0x32e30c8b4901d6 0x1a6430cc54107a5 0xf4a31ac05d0c6a) (w 0x1a2659c86878312 0x150c57446a7827e 0x1bae466890f13ae 0x1f1c734830d142d))) (q (q (w 0x22c05f80ad02a2 0x117c20d842f0922 0x20b448786eb0a8e 0x38e2375c8cd1156) (w 0x1f1c376c61d065a 0x23f425084a31242 0x164c349855d07a2 0x17432d88df0822)) (q (w 0x106c4eb89808dfb 0x6b43ba86eb0dfa 0x193c3318a85035e 0x224c46685a1027e) (w 0x18d432d890f105a 0x13b4075809900ba 0x212231ac0cb1692 0x2a9c2a8855d0c4e)))))) (q (q (q (q (q (w 0x106c2c9800f10fe 0x158c4c046eb8ce2 0x6b40d784830dd6 0xefc37687ae8dd7) (w 0x222c4ec88850946 0x28921dfc4110ce2 0x19e418085bd0b7e 0x227447a86d507d2)) (q (w 0x250c38687511e72 0xefc5cb86d10d9a 0x1544349855d07a2 0x26437584110b26) (w 0x191424180cb01d6 0x624331864f0b4a 0x13b42d08a85035e 0xefe02e86350ce2))) (q (q (w 0x15442ae8627103d 0x1bac4c085928dd7 0xefc40988150736 0x32c5a480eb0132) (w 0x13b42d086450906 0xefe02e86350ce2 0xbda375caa51025 0x4fc86846ed8606)) (q (w 0x186630c83be8dfb 0x381a380c7fd09e1 0x311a38fc5050a1a 0x1a1c5cb44b5896a) (w 0x14142bf89d88e7b 0x1c023b7c4ed0e83 0x12c431a805d1792 0x1d0404c8619077e)))) (q (q (q (w 0x18d433884ed0132 0x108c29347018c32 0x1d2c36b873c8a4f 0x3ac2bf852709ee) (w 0x186402e83bf0962 0x14342828701027e 0x3ac38086a70c6a 0x21ba293c3bf0962)) (q (w 0x1d0c27887018cc6 0x1d062588483178e 0x1414286857f103d 0x18d45a485270e82) (w 0x149e30c805d077e 0x1d06338839b0edd 0x1d0404987fd01a5 0x1d061cd86711ec6))) (q (q (w 0x20d430e82e104f1 0x27c0a886cb065a 0x222c21180d30116 0x307c26284b10cc6) (w 0x1d0409888851846 0x12c430c8b490dd6 0x41fc444805d01d6 0xefc20280cb0ce2)) (q (w 0x26431a85270736 0x22243a0813113b2 0x101427680eb0736 0x186402e83bf0962) (w 0x149c375867120fe 0x2645a480cb0c6a 0x2274286868881a7 0x9e609f88a10262))))) (q (q (q (q (w 0x1414286857f0da9 0x437436889c719de 0x21ec09f82790f62 0x149c83f86eb01a6) (w 0xefc20284b10c32 0x32c5a480eb0132 0x1ce2069c6350ce2 0x3bc0c487d3135a)) (q (w 0x225c4508cef1672 0x137213cc505027e 0x9e4258854708be 0x188c2ae8c230afe) (w 0x18d45a480eb00ba 0x225c450809910f6 0x9e606580d31132 0x19ec33b839d0901))) (q (q (w 0x1b344a186b30ea2 0x2e5c5b1801d0da2 0x19143fa81891072 0x16846d6854905e2) (w 0x13b407586230962 0x4fc44f88950ce2 0x18d4286809910f6 0xbc602e80cb1d4e)) (q (w 0x20e43d689ad19a9 0x152c62384690116 0x2ce43a581890dae 0x3a9c17883bf99de) (w 0x225c45080eb00ba 0x226404c887b027e 0x9e444e850d01a6 0x1682240c6350196)))) (q (q (q (w 0x62425884dd950a 0x1b5c3a18b9719de 0x154479c875b0ea2 0x9e444e850d0902) (w 0x19c427680eb00ba 0x32c04c887b0c6a 0x311c4ba84f484f3 0x1d6c3a886d70e86)) (q (w 0x15444c58f390a1a 0x21ec09f863501d6 0x32c06988990132 0x41fc282894c8903) (w 0x624098857f172e 0x16842a4889d0c8a 0x3ac02e84b105e2 0x21ec31a867109da))) (q (q (w 0x32c44b88a10132 0xefa13cc48104f2 0x4fc44b88a101d6 0x1204753809910f6) (w 0x17406580d31132 0x32c240871f04f2 0x16a421442798c6a 0xbc407c84f685e3)) (q (w 0x1bdc268834b05e3 0x1ac435487250f12 0xd841ee829304aa 0x271c38683e507d2) (w 0x1b44366801d1286 0x3c9c84c88490ffe 0x6240d781a1172e 0x276436a813f07a6))))))) (q (q (q (q (q (q (w 0x2642bf88f1108e 0x32c27680eb0c46 0x141413c80d30ce2 0x3a9c31a85110a1a) (w 0x2f145b643bf80ba 0x2d1a240c13f0b46 0x164322884d06c2 0x311c5d480270b42)) (q (w 0x2f144db84f50962 0x104c5e38bc90b46 0x13b4075805d0c46 0x149e09f86350ce2) (w 0x2644408fb10901 0x34c31a867101d6 0x2e5a240c3bf04f2 0x19140c4867b12a6))) (q (q (w 0x1a9c25885a10a92 0x19c427680eb00ba 0xf9a30cc3bf0c6a 0x1ac4718815107ba) (w 0x1eb47bb8f63017e 0x1a2600e843f036a 0x17432784bd0b41 0x193e31a867109da)) (q (w 0x104c353cb831069 0x18d413c89ad0312 0x26402e8ea708ca 0x1a22209c48108be) (w 0xf9c5e283670746 0x3ce47bb8e31139a 0x54418687190eb6 0x1eb43d7808b017e)))) (q (q (q (w 0x25a441a801d036a 0x20cc43e843f0ce2 0x3ac04c87f3110e 0x3a9c1df82790c6a) (w 0x104c20d8c2300ba 0x12044da89c50c9e 0x168c1fe852687cf 0x18d41f3813f0736)) (q (w 0x18621f3c3bf04f2 0x104e13c86350736 0x117c0c487392211 0x149e4da85470a92) (w 0x26b424681891735 0x107472d873908be 0x149c25884f109e6 0x26d42768bc9178a))) (q (q (w 0x117c23286a68a4f 0x15fc293907f0e72 0xf9c4e28413110a 0xefc24089b51d4e) (w 0x2d24075809900ba 0xefe31a86710196 0x17429f854309b9 0x18d42768671077e)) (q (w 0xc4c1ed8f8287cf 0x4dc0c68f230d42 0x74c0e887af027a 0x123c5f3808b191a) (w 0xf9c443883310fa 0x3ce43ad87150dae 0x17444088850fe6 0x34c31a80eb0132))))) (q (q (q (q (w 0x159c2ae855104f2 0x1c1c25a4313877e 0x2e7c3a588b50dae 0x150429f8cef1672) (w 0x19ec32285a10962 0x13b4075805d0c46 0x4fc1df855d0ce2 0x18d413c83130736)) (q (w 0x1640138fa087cf 0x2e5c5d48c2b09ea 0x1c1c3a183e5188e 0x1e543c687150dae) (w 0x3ac02e862307ce 0xc4c1cd813f09da 0x2132013c63504f2 0x2ea41ed8059004a))) (q (q (w 0xf946238b971cde 0xf9e38a86d70e0e 0x104e18980eb0e79 0x13441a5800305e1) (w 0x1aa439287890dee 0xd841ee82550d62 0x2ea41f283e90526 0x1b34359870d1cde)) (q (w 0x104c1cd813f0da2 0x1ffc1f3874b0f2a 0x144447888b5108e 0x17431180270a1a) (w 0x159c2ae80d301d6 0x9e4189839b077e 0x2a3c1f240038c6a 0xac1ed83650b52)))) (q (q (q (w 0x1e1c25880f50c96 0x155c2d0871b0e76 0x111432289dd0e42 0x19fc33d847309a6) (w 0x1d2c3ad87951e72 0x13b4075805d0c46 0x205440980d30ce2 0xc3758821102e)) (q (w 0x143404c8b490196 0x3c9425740278c6a 0x1b6c61786b10e6e 0x3d62a984731eee) (w 0x12a4414866310b9 0x19c479c80f5087e 0x205c40688191046 0x16744bf40f59042))) (q (q (w 0x13cc01581390b52 0x1cac37c84b10882 0xa6c32286b10b42 0x1d0c4a1867f0cf6) (w 0xf6c07a87510ea6 0x193c33884ed00ba 0x34c410880d1026 0xfa416987070a1a)) (q (w 0x2054013871507ca 0x32c31a80030dd6 0x9e07580991692 0x106c11c844d20a1) (w 0x206441188550e72 0x15fc753894f0cc6 0x1fac013881f0aba 0x193c001881b1846)))))) (q (q (q (q (q (w 0x2d24276805d01a6 0x89c3aa40038196 0xf2c4d9402799e6 0x26400184388057) (w 0x27845c840cb80ba 0x3ae031812281a7 0x3d67f48fd50fb9 0x48e40f8b671059)) (q (w 0xf1213cd04302c1 0x8c402a42938556 0x274a14dc1830302 0x27047a242d3844e) (w 0x79c0e2909685e3 0xd2e85e88aa8627 0x24821b2c6eb1059 0xefe44788a70736))) (q (q (w 0x260a1f3c8670942 0x5147b64413924e 0x110628d909c8873 0x2d42222ce85103d) (w 0x236c3ec88df1fde 0x27c682446591ae 0x20a404f88da8903 0x12d63288698895f)) (q (w 0xbfa269c327199d 0x26dc5e344dd99f6 0x153a293c97f0736 0x32722cec54b19a2) (w 0x262c6f245a199e6 0x10748644619913a 0x3ed446d46358e0a 0x222c09f88248c9f)))) (q (q (q (w 0x1ac627087ce8d13 0x1ffc44e82030f75 0x15e427a46cb9f4a 0x11c10c817e8af3) (w 0x33bc6b586888db7 0x13c443784f309e2 0x235c6c788de8d13 0xf1c6c646eb8942)) (q (w 0xa1417f46f79e06 0x1be608b8c3885ff 0x1f2a38fcab71a9d 0xe441b2839f1712) (w 0x1ad2392c82d1026 0x11fa395c423027e 0x196434b47379c56 0xdcc0bf473b8cca))) (q (q (w 0x3214134473d830a 0x1dbe58980e68e83 0x225a3c3c3450195 0x142a3c4c7f903da) (w 0x27bc528450b8a26 0x17fc50483aa8f17 0x1e3e4e781d48757 0x1f2a3d1c3cd0195)) (q (w 0xba23e0c82d0a26 0x1b6413a82b3060a 0x1b0436186e50d42 0xe042678363022a) (w 0x109407c816b0086 0x1b1435986f10846 0x1b4c502852f1786 0x1fdc69080930da2))))) (q (q (q (q (w 0x1e9c0f387ed1002 0x88c3f5812d046e 0x27bc3f9839f0a26 0x10a438d86c08f9f) (w 0x133c1b18045022a 0x3e4362816b02da 0x144c0e98bc30da2 0x1f3c5c087fa808b)) (q (w 0xe042d4867e8853 0x74c36889430d66 0x1fac09681e70852 0x1fcc1cf85130446) (w 0x5b2214c41d13de 0x11436880210d8a 0x144c096852f03a6 0x10742148b81073e))) (q (q (w 0x1fac11b87a703ce 0x1fec4f787f30446 0x1e7c40440458f9e 0x45419584cf09ae) (w 0x1b9c36182fd04ea 0xd8c356800704d6 0x10c076837f0702 0x1b24383815102d6)) (q (w 0x23c048808d0dae 0x13d4502874b0116 0x1fdc289839f008a 0x8dc3d381e70fda) (w 0x1fcc11187eb025a 0x100c2fc400793de 0x2361628045880e 0xd443aa408f8256)))) (q (q (q (w 0x13ca08ac3d307aa 0x4ae3a189b70c56 0x9d602e83510195 0x1f243ee82070fa5) (w 0x10a60ff87fe86c7 0x133e4428f27103d 0x262c26bc9550afd 0x1284315c89d112e)) (q (w 0x1b0e3cd8c4e8d83 0x1b9e613908b0835 0x26141c0808b1e69 0x1c6e09686d70e0e) (w 0x2a243d88c7517b5 0x229c6a984ab08ce 0x19fc2a885bd131a 0x1c6c3ad87950af6))) (q (q (w 0x21ec455851505ca 0x1f4c2ba816920fe 0x2a24045852e8e37 0x16f44c68d530c52) (w 0x14543ca8a570cfe 0x13523cdc57502d2 0xe040128097088e 0x26140e7816d02d6)) (q (w 0x1e6c36b86c90e0e 0x225444f857b08e6 0x15d40b48515106e 0x3ba464d4025825a) (w 0x3b41bf8a5714aa 0x1b243838943130a 0x943ad87530dae 0x5a4096871b02a2)))))))) (q (q (q (q (q (q (q (w 0x14542ba8837112a 0x41fc43d88ab0fa6 0x5a61d385f8804b 0x111e6288bab0679) (w 0x27a426281a515cd 0x1e8482344d59132 0x120c2508487114e 0x1e6e32d88aa8e37)) (q (w 0x1cb43a8879f9e72 0x417a3d0c4ed0e36 0x17cc39a82710562 0x198c349871b1146) (w 0x225c4eb86430cca 0x3d4445346439142 0xd4e45083530942 0x226c38d87651e61))) (q (q (w 0x16242c788a30cca 0xd4c333887b0c86 0x13142a7845b13ae 0x2bc41c8d3102a2) (w 0x228469780a90146 0xd4e44e808b112e 0x15d44c5458989aa 0x14343cd45898b12)) (q (w 0x2da4282857f113a 0x34dc243872f138e 0x116c25886631146 0x22c2c4854b0a92) (w 0xd4a2c4c4d51136 0x19942c443538aba 0x1ec42c18d2c8b13 0x34c40ec80a906a6)))) (q (q (q (w 0xae21a9c4d50b12 0x1aa435586e9000a 0x13561808cfe800b 0x1e7a2c4c0391655) (w 0x21ea2c7c5470aa2 0x1aae65786438cce 0x39b422d858f0962 0x128c3d880ab02a2)) (q (w 0x1b4c36687310ea2 0xd4c40a808b03a2 0x411c44c88a31136 0x163e2c486630cca) (w 0x1d440e984ef0af5 0x121c39a872d0dae 0x153c2a4845b0aa2 0x163c0c486ab0962))) (q (q (w 0x226c1a988150116 0x198c33290471132 0x199c786458f8b12 0x116c24387350dae) (w 0x199444d808b0a9e 0x6245b186428e37 0x22c35584b10e36 0x1d96332889b102a)) (q (w 0x27742de871710c1 0x11c422189a908b2 0x216457a845b0a8e 0x1c6c0e981890da2) (w 0x22c25884ef0992 0x225c45085df0c46 0x20540168895113e 0x141444e88a31136))))) (q (q (q (q (w 0x1994823858f0eca 0x198c1a985891132 0x162482386ab0072 0x226c1a988150116) (w 0x41f2221c6630cca 0x157c4d4906b0a62 0x79c44b88a10ab2 0x1cc406881d488e3)) (q (w 0x13d43a587470dae 0x79c238858281a3 0x34409f864288e3 0x227444d879b0a1a) (w 0x25e405690471132 0x198c3328471102a 0x22c0058035005a 0x15e2068c44306a6))) (q (q (w 0x159c06844c9827e 0xd4c2218471212e 0x3460058035005a 0x110e034819b1071) (w 0x40da238c97b187d 0xbaa277c0d10886 0x1ae40a8827109aa 0x341c3a580a500a2)) (q (w 0x4fc65784f712f2 0x21ea052c0630116 0x205482380a516ca 0x1aaa052c5a709da) (w 0x25e426acb2b083a 0x30ec2af80a5014e 0x131441c806d1b0e 0x22c22184ef0962)))) (q (q (q (w 0xd4c40a80d11142 0x29c08484d4814b 0x2941a988150116 0x110e036854f0962) (w 0x425c83583c71351 0x2c7c43d8caf0212 0x152c2588443208e 0x22c035806d0a9e)) (q (w 0xd4c40a88971142 0x1ae05285a709da 0x262c4eb8fc50f41 0x153c44c855108b6) (w 0x20e42628ae70a92 0x225c450808b00d6 0x1ae052835301a2 0x1ac03481ad1071))) (q (q (w 0x226a035d0f501a2 0x19da035c06b0cca 0x17fc37789431592 0x18ac7de8ce90d7e) (w 0x197c45583a700ba 0x19a445182710cca 0x29644c866d10f6 0x1994068ca8900b9)) (q (w 0x2ac4233805c86a7 0xd4c05e89e91a62 0x172221c4830cca 0x3f0a26ac6651482) (w 0x4c40c2889d01b2 0x225c450839120fe 0x3ef463444ef8a0a 0xac417686b909de)))))) (q (q (q (q (q (w 0x33401a802d07aa 0x32402e80a51516 0x22a41d384d51132 0x21ec045827105ca) (w 0x22ac33488a30cda 0x229a064c6650cbe 0x150460984d58d82 0xe401a85050a06)) (q (w 0x2264066805d014a 0x32403482e50cca 0x2b40848412819b 0x17c441c82b10bfe) (w 0x119c0d681a10bf2 0x205404583a700ba 0x32403481890cca 0x1352056c353019a))) (q (q (w 0x140a064c3a7152e 0x18ac0128e8317fe 0x1bcc3998487083a 0x3241588bfb05da) (w 0x9c444b845b08da 0x22a405285051132 0x343402e865f102a 0x19b443d86691146)) (q (w 0x1352012c665015a 0x17401285f10bfe 0x19941d380ad1132 0x1f4c28a8618804b) (w 0x22ac57f80a50c42 0x29644c80250cbe 0x106c6098bef094d 0x17c4164837721f6)))) (q (q (q (w 0x313c54b85ff0356 0x1c7401288971142 0x199402e80a5074e 0x1dfa012c0250886) (w 0x3182052c1971cfa 0x24438c40ad845a 0x382404c40c9861a 0xb6671c82d8819b)) (q (w 0x13c21a9c9c504f1 0x24441444138a1a 0xd452544438f86 0xfa418082e2894f) (w 0x144c4a2896e85c7 0x28dc12644d5874a 0x400421a8a7e89df 0x40b22bcc46720c2))) (q (q (w 0x16262fc8251035a 0x17406685792049 0x6b4277458f8cce 0x119c2bc85890b1e) (w 0x334241866700ba 0x4140808ae689df 0x2405c90748af3 0x16260f688028173)) (q (w 0x208a2c7c5211b11 0x1d7a2c4c8a10b12 0x1d7a0f6c83903da 0x97c58146199916) (w 0x10740458cae8c43 0x115c15685dc8c57 0x190e21689a8855b 0x64e0c980a303b9))))) (q (q (q (q (w 0x6a355c14b1f45 0x5540ac8cb50416 0x64e10981928d83 0x23f210ac21519b5) (w 0x1c5e44287dd1c96 0x12da116c22d0e3d 0x3dfa25bcc9b0e52 0x1c6e4f78c1d076e)) (q (w 0x1a5c60985e115b1 0x17fc2f8805d0bfe 0xe9e02e83a70cbe 0x387a2f0c1a70eb1) (w 0xb141ea8089084e 0x1d961118ca48e3f 0x31c3cdcae700b9 0x2c008810303ca))) (q (q (w 0x27bc1b68d5b0e4e 0x30545d9821f079a 0x119c6a0479f9216 0xd3c02e83a70b3a) (w 0x1f143cf83ef16c2 0x1d9447d8bb3043e 0x23244858c15079a 0xdb423b89888ecb)) (q (w 0x11de3b289ef06b6 0x2b8447d80b11f71 0x23ec6b081a303ca 0x11dc0d1810315c2) (w 0x43b20d1c765123e 0x1e6c70f44778562 0xfba3b2c10b020e 0x8d43f3852f0722)))) (q (q (q (w 0x27bc4488f3d11f6 0x20ac3e28091068a 0x1e7e1a78b6103ce 0x1e7a3d0cf39148d) (w 0x41c3b2891f0f36 0x1d9643b81a30216 0x1f9c3cfc02707a9 0x242c0f581f11016)) (q (w 0x1f2613890f28f4f 0x1f3e36886b30706 0x14bc1cf8f451246 0x1f8e4f78891025a) (w 0x115402a82a707e9 0x388202ac17d0302 0x1f9c02a8c1d125e 0x1e6c46e87a70fc6))) (q (q (w 0x21dc3e280910eca 0x2c0d1882b068a 0x3f40858103020e 0x8c46438c1c80ab) (w 0x6047fe8a188303 0x1947a241818462 0xfd6096879b11ba 0x4b41bf87050d6e)) (q (w 0x248c3e783f48ecb 0x1f9c0968765073e 0x42c07e80550302 0x21dc0838103069e) (w 0x20ac1a289ef1122 0x27c58a40558346 0xf541588eed0116 0xfbc180810380ba))))))) (q (q (q (q (q (q (w 0x21dc09683f103ce 0xdb40d1882b1122 0x6064f7805506b6 0x23b4180813f0205) (w 0x12ac48f83a707de 0x27bc44882310f8a 0x23ec1f880651056 0x21dc0c087e71db2)) (q (w 0x1541ad836d0346 0x43cc491410393de 0xdfc1c1839f04e2 0x4b45fe86d10d66) (w 0x3cf20c0c9ef1122 0x3b6411888fb1c12 0x21dc1f881810fce 0xdb40d1882b068a))) (q (q (w 0x6244f7805506b6 0x684405808900ba 0xe7c5ad40558206 0x3582081c12d17fa) (w 0x382446e41818462 0xfc40c088fa8347 0x60602e871b1322 0x154447d87730f41)) (q (w 0x304c0f382350602 0xac470783f107de 0x21dc1e88f6f1332 0x1bc402a89ef1122) (w 0xfd636687510da6 0x247a3b2c3a711d9 0x606491818107ea 0x8c46438c1d07e1)))) (q (q (q (w 0x1e860f58e8e87eb 0x21dc3d083f50f89 0x9c5f441818302 0x242c0c0880b19e6) (w 0x9c1e7418193de 0x1543438180804f 0x34ec2f081e08303 0x3e8a1e7c9e316b2)) (q (w 0x17409481ab0286 0x50c0a5840c8253 0x50e10d8fa303c2 0x20ac10d871b07e1) (w 0x38e41f9440d8302 0x69c206805507a2 0x604415821b0286 0x4a602a81288287))) (q (q (w 0x197c1388ceb11d9 0x2dbc180865d122a 0x202c0f589ef1122 0x4a441580911b9e) (w 0x21dc0a183f50f8a 0xe9c09f88ec8303 0x27bc4488271142e 0x20ac04881eb21e6)) (q (w 0x1f1409483ef0602 0x21dc6e7880b07ea 0x23ec56a81430782 0xfd43e28181046a) (w 0xc2c1af80048253 0x25c41c18381060e 0x1acc4848857142e 0x12da002c1d30da2))))) (q (q (q (q (w 0x24b458880f9099a 0xe7c297866911da 0x9c448a865d1246 0x177c4a189c7000a) (w 0x4b40e9805d0da2 0x163f389ef1122 0x1441580551691 0x1648f88770252)) (q (w 0x1207ccee50ea9 0x87c72c400580ca 0x1740d581e11512 0x50e00288770116) (w 0x3420c0c373037d 0x20ac04f88dd0116 0x1643b80050286 0x20aa068cdc10ec9))) (q (q (w 0x23b436b8f471692 0x50e2bd83a70eb6 0xf4c7b78c13101d 0x3440a1855107a2) (w 0x19400287e711f6 0x34643b80550252 0x14068823717d5 0x187c6d989148287)) (q (w 0x25c418082710c3a 0x20ac158812d21da 0x21dc5a483d11c1e 0x1f9c02a89ef1122) (w 0x156446480050252 0xcc4306802a860f 0x27bc4648559060e 0xae002812900aa)))) (q (q (q (w 0x140158c1300b9 0x50c72c87c500ca 0xf4a002c87711ba 0x3824002402b80aa) (w 0x16015805d0112 0x17400280d10345 0x23b2002c02b0112 0x119c80a402b8cd2)) (q (w 0x154446e8e0912d2 0x1744d1857b0942 0x83443b896f0e26 0x145400288a9074a) (w 0x119c704901480ab 0x4a62a88c1281a3 0x19146d4414380ba 0x1740a18c450347))) (q (q (w 0x145402a891f0287 0x22a43f3820d074a 0x68c02e4055800a 0xc1e77b83e88347) (w 0x17400288a9041a 0xe6433088908617 0x14454830b074f 0x22442778fb88617)) (q (w 0x1c54185891f16fe 0x83443b857b0eb6 0x297a185c0051152 0x1f9c2ba830b1b82) (w 0x2372185c0551246 0x4cc2b443f581a2 0x29d42588a61177a 0x21dc3e490b71056)))))) (q (q (q (q (q (w 0x22a41cc8551041a 0x300c1fa8923000a 0x1984448805d0aa2 0x1f9c02a89230616) (w 0xe941d3892280ab 0x1445487e70617 0x245432180d0874f 0xbac415827108d6)) (q (w 0x2cac448808b062a 0x232448584ef1512 0x2544186805511f6 0x8241d38a230e1a) (w 0x21dc00288a90fce 0x13345e543f58f8a 0x29dc09984f30cfe 0x19a449188ed0a26))) (q (q (w 0x9b413889150cba 0x1c343a18909118e 0x824511870f1286 0x1f1443b80051152) (w 0x108c88d85f8881b 0x19ac5318797122a 0xbac158840d1122 0x396424c849f05d2)) (q (w 0x1cb41fa88dd1c3e 0xe9c511870d12a2 0x21dc3e2830d0412 0xe9e3f380051152) (w 0x248c53185131e95 0x14454837b0cc2 0x3c1441543f58fce 0x1b341fa88911e1e)))) (q (q (q (w 0x1445483e90e1a 0xe9c02a88fb0fce 0x88446243f590ee 0x4bc33688ec881b) (w 0x22c18a8a0f1122 0x1942c28583062e 0x242c206882b1152 0x364227861e862f)) (q (w 0x23245448b2b1352 0xe9c02a88fb1216 0x23747e8831701a2 0x143f3806507ea) (w 0x3bdc02a88fb074e 0x3d145bb88ec862f 0x25bc38686cd2226 0x19443b8317123e))) (q (q (w 0xfd600288a90fce 0x322c4fc8bcf0eb1 0x23240d28ca4881b 0x78c017906e893f) (w 0x127c5ac87590efe 0x884645840d105e 0x23ec1d383f51056 0xc54415405580aa)) (q (w 0x2a2444884190116 0x15446e84ef08ce 0x21dc18b891f061e 0xe9c00288a90fce) (w 0x1445487e70616 0x14ac02e405580ba 0x242c464857f0617 0x438418bc55d00aa))))) (q (q (q (q (w 0x12c465788ec874f 0x1d6420e879b0986 0x2cac7e8808b0112 0x1740328a891c12) (w 0xe9c46e84ef1122 0xfd63358890874f 0x2324485842d13ad 0x1747e880d11656)) (q (w 0x103453f8994881b 0xe9c48f805d08ce 0xe1c22b8680881b 0x242c62785ff131a) (w 0x1c7433880551192 0xe9c48f805d14fe 0xc041588eec8833 0x13d222bcc51152e))) (q (q (w 0x115a24fc4230a1a 0x19453f8419024e 0x27c1d3891f00ba 0x106643b840d11ba) (w 0xd8418182f70cf1 0x2d0c1f283e90346 0xe9c48f88570736 0x250c20c85a7013e)) (q (w 0x1b3424d870d0da2 0x237447d88771e8a 0x22a418b8065081a 0x68e20c83f5000a) (w 0x19ac448813f148d 0x68e20c85a70346 0x2eac19983bb1a1d 0x174464890b18a2)))) (q (q (q (w 0x247c0d1892300aa 0x24ec4c741a3874e 0x3cf454484671c12 0xc5c47d84ab123e) (w 0x1740d187c50396 0xd8670d84468347 0x20ac02a8219079d 0x17441b040558346)) (q (w 0x2b54609898d13ae 0x242c02a87c500ba 0x1418b88fb1192 0x112433a85c8800b) (w 0x16dc53f4055853a 0x140d58c668347 0xc5e00f884c853b 0x2e5c258818915cd))) (q (q (w 0xda418b43a799de 0x5ac0b6837f00b2 0x1b2438389a5172e 0x4fc03288c70dae) (w 0x3aaa18bc82b1122 0x5b41c087830042 0x133436286b30c96 0x19ec36885c306d6)) (q (w 0xe9c67784f50cfe 0xe7c18b874b0f2a 0x19400282e50a26 0xda64158891027e) (w 0x232448581310e3d 0x3a943e243a7800a 0x141d388fb0956 0x22a41cd842a874f))))))))) (q (q (q (q (q (q (q (q (w 0x23ec09887c51322 0x4fc1d388dd0942 0x197449188c91216 0xa74415891f07ea) (w 0x287447d402b8056 0x23743ca84a11622 0xe7c1b48513062e 0xc5e4f78891148e)) (q (w 0x250c26885c30d51 0x1c3c3c183db07ba 0x317c04786911016 0xc5c45483a5058a) (w 0x1974491802b0fce 0x1448488570b4e 0xa74032891f0bbe 0x9ac1cb8eae8057))) (q (q (w 0x185471a88910f02 0xa442e087c51c46 0xf7446e86a9094a 0xd142fd846707b6) (w 0x1a4418080891016 0x317c1e88d651afe 0x215c1628e2f18ce 0x177c464890b1212)) (q (w 0x2fa214ec005057a 0x27bc1628d7f1b32 0x247c14e88a9057b 0x140158a7f122a) (w 0xa7623a85fc8057 0x1218bcbfb0d35 0xcb448f436998ce 0x1b721d2cf3d0942)))) (q (q (q (w 0x30fa01dc03b006a 0x23243ac8cab0202 0x1b72080c0050076 0xda40348a830346) (w 0x40602e80050202 0x173a0d1c39f0701 0xb1402e43698a26 0xeee1a28c3e874f)) (q (w 0x1418f83251a1d 0xf3e1138778863f 0xa0e1408283081d 0x17400288c91c5d) (w 0x13bc3938ae687b7 0xe9400243f580ba 0x2a4a1d2c3db0906 0x134c5f487c5019a))) (q (q (w 0xf441ed890b063e 0x1741628c670112 0x137479e40cd800a 0x1acc1c1826b1c6a) (w 0x224409f8b970da2 0x19446480cd069a 0xd1404481891926 0xb1460a882b07a2)) (q (w 0x336002805d18ce 0x119c21b80bf0925 0xc7c1d288dc863f 0x319c04480cd11da) (w 0x25ca044c05d000a 0x38d2066c6d1138e 0xdc4597431f850a 0x1416283d117d2))))) (q (q (q (q (w 0xd3604488fb0cd6 0xe968888c4f0b09 0x3421a6c34d00b9 0x1470f8b570aba) (w 0xd3453f808911f6 0x2af40c483ba81a3 0x20ac1cc812d0dc6 0x3441e3897d0fce)) (q (w 0x40415e88a90056 0xd3453f8065000a 0x22447d805d123e 0x406441866e81a3) (w 0x3441ddc79d15c5 0x34602e808911f6 0x2324338834d0201 0xdec04488fb1216))) (q (q (w 0x337c713410180ba 0x232448589a9058a 0x1402e834d14fe 0x23ec080892301a2) (w 0x185c15140058112 0xeec330838681a3 0x18241c341018bfe 0x280a1edc411078f)) (q (w 0x1f9c48f802b0b7e 0x1ce408089230a0a 0x15745a986610afe 0x194464890b00ba) (w 0x29fc48a808911f6 0x22444f788a9069a 0x15742a54005800a 0x19607581e08057)))) (q (q (q (w 0x14743eb87df10e1 0x12744c040898a2e 0x2c1c065827506ae 0x1f7c3eb89a90112) (w 0x2b8c044805d0a3a 0x3ae2b785808113 0x14ea080c66500b9 0xd362ff879d1646)) (q (w 0x1f321abc6630009 0x103658e8bcf1966 0x42aa0c9cccb0325 0x1220cccb71bda) (w 0x41481b442b8cb6 0x10640c980a50f9a 0x65c0f381df1d02 0xf841b187dd1fc6))) (q (q (w 0x3a047f18363081a 0x64e3ee81e707c2 0x3f921b1c6650009 0xfcc34c8375066a) (w 0x1f2c0f3856710e6 0x1f4c0f387dd081a 0x2dc6bd440d8326 0x2944fc90090f9a)) (q (w 0x1f742068e630f4a 0x2960f381930fa6 0x322c5e789f90f99 0x79c0528fe91cc2) (w 0x2ec2c640a58fba 0x1e8c68f440d83b2 0x27bc5d044199c5e 0x281421190d6888f)))))) (q (q (q (q (q (w 0x36d43d7844704fa 0x3d0c4f090db0a5e 0x79c3328023068a 0x27bc1f7839107e6) (w 0x1d2438084f484fb 0x204c289837f0e0a 0x43547a1827d105a 0x25ec6328f170072)) (q (w 0x10641e990a3068a 0x79c1c8808b05ea 0x8c68f82c307e6 0xfbc4f0807521b6) (w 0x9f633289ef15de 0xf3406986510c49 0xbd64f08d930542 0xbd417e840d04f9))) (q (q (w 0xfbc03a8d1f0586 0x18ec34c427d87e6 0x266413e440d8a82 0x19f203ac3ef00ea) (w 0x426436885a91286 0x191440c81cd16c6 0x189404581d9117a 0xbd41e682fd0cc6)) (q (w 0x23341f981e70722 0x196c00780151b6e 0x26643eb81330032 0x1d443f802307de) (w 0x5820e6c18913de 0x7661e88d3918fe 0x88c6a88d59115d 0xd1429788191bfa)))) (q (q (q (w 0x73417e83d30116 0x26643eb81d905ea 0x79c1f7839113c2 0x27bc43f801907e6) (w 0x3c9c40c41cd80ea 0xf4410d8189068a 0x97415d83cb2146 0x27bc43f81e70722)) (q (w 0xfcc03a865b039a 0x27844f7802307de 0x31fc3288d7680eb 0xcac191831d01a6) (w 0xbcc2dc407580ea 0x29fc04682c509ba 0x7342ae8cac839b 0xf4464982bd0bd2))) (q (q (w 0x1a5c34c8591058a 0x736195832900ea 0x7341b88dd10195 0x440a0e6c32301a6) (w 0x7341f789ef074e 0xaec4c941cd80ea 0x1d64f78075039a 0x27bc4c982c100b9)) (q (w 0xb5c3268de6839b 0x29420ecc9ef130e 0x27bc1f883f30466 0x340c6f3423384c6) (w 0x9744f7869b1dae 0x8cc11b855d04fb 0x370a15ec1cd00ea 0xf2c65e42d7846a))))) (q (q (q (q (w 0x27bc16b82bd0b16 0x86c0d58114857b 0x20b216bc1cd13c2 0x133c31388931e4e) (w 0x1f1c0fc88fc85e7 0x24e45d442f5905a 0x7e428687af0cf6 0x4fc048878e85fb)) (q (w 0xbf444287bb1752 0x191417982f51546 0x15441e88697068a 0xe441e082df0312) (w 0x45464389ab0eaa 0x8c1f883f3125e 0xaf40e6826313c2 0xb5c03a89ef02a2))) (q (q (w 0xbd659a81d0822b 0x258c3ca8f270dae 0x14342a8867b1c2e 0x32a179c4cf05e6) (w 0xbcc1a283d10582 0xb5c15e80750046 0xe4408a823103ce 0x3402179c9ef0782)) (q (w 0x22143dd881f0122 0xd1434d85510c4e 0x6241ea83d305b6 0x54415e802305e6) (w 0x8c40f382d700ea 0xbce4f78391022a 0x1b5c4b18f2705e9 0x6242678f390eb6)))) (q (q (q (w 0x261c2a8834507aa 0x191434c8c1b0c4a 0xaf40e6802305e6 0x79c16b807513de) (w 0xbce1c881150462 0x1b4435985231cdd 0x1f1c09f809103a6 0xf041798893105a)) (q (w 0x5440e680230722 0x79c16b807513de 0x2a5208ac1150462 0x4544d983ef05be) (w 0x305411d4115839a 0x32f4197827d036e 0x8cc15e807507de 0x73408a81d907aa))) (q (q (w 0x98c32d83c883b3 0x73408a81d904ba 0x159c11d411593de 0x34c6d283350aba) (w 0x27bc5f48755022a 0x73632a89e10cb6 0x30c2be8b0d1959 0x2c00c83350d1a)) (q (w 0xa9415487550592 0x34c5f4835b1b4a 0x27bc03a865b13c2 0x162c08a81cd0b22) (w 0x17b41e6859c83b3 0x8cc6cc85f88467 0x1e4432d81d9069e 0x4540e685910d2e))))))) (q (q (q (q (q (q (w 0x3ec09041d98b16 0xee41bc412189d2 0x1a342be823a8467 0x369415282a9066a) (w 0x6dc090823301a6 0x7641e983d101f2 0x3e608a89e1039a 0x2fa439385ed18b5)) (q (w 0x162c2c8869713de 0xfc410f8d028243 0x48412f836d07de 0x4862c586971692) (w 0x441658ae71ab9 0x1c9c1e6800b0032 0x1d5410f8b491946 0x3e4090865517d2))) (q (q (w 0x45403a89e113de 0x17b437a40f98cb6 0x1a6c03a8e0f0243 0x27bc5f486990ca6) (w 0x45407c8bdf0cb6 0xb2c2f6854c836f 0x328c39383cd0022 0x1a6c5ef8be9036e)) (q (w 0x27bc32d80f90d32 0x262207cc11500ea 0x6de4f78be92206 0x2d0a0e6c9ef1635) (w 0x1efa0ecceed147e 0x1e943e390870bb6 0x1f82119c4430122 0x7647348271073e)))) (q (q (q (w 0x20920ecc233142e 0x204c414882d0c06 0xe44737427d8f96 0x1b441f782710d66) (w 0x7640e98301202e 0x7664f7827d0466 0x19dc30a864501e5 0x1b4436989430ef6)) (q (w 0x222c0e985bf0622 0x2cd444987af111e 0x2bbc13e81d91b6a 0x7340f3822302a2) (w 0x27bc07c80750046 0x157431b869883b3 0x19bc31984571c1e 0x76407c8115166a))) (q (q (w 0x2bbc03a815103ce 0x3efa119c9ef0446 0x25c436882b10d66 0xe0215ec27103a6) (w 0x24456b84910c6a 0xaf4045826719ca 0x210c775426784e2 0x383c1e88c511b52)) (q (w 0x2441cf852f068a 0x99c48b87bf0fc2 0x4544f080230466 0x5440f381d901f2) (w 0x27bc1118aef00ea 0xbb415b88268467 0x1244319808b0d7e 0x8420e886f0cde))))) (q (q (q (q (w 0x5b427a810f0222 0x1b1c3a4804302d6 0xe0438187050de2 0x2094392851304e2) (w 0x204c3f590fd0f52 0x8cc41088170f96 0x8bc111815115de 0x45403a802303ce)) (q (w 0x860ec89ef01f2 0x841f883c314a1 0x3e403a89ef03b2 0xdb4312866e8043) (w 0x43e1f88a5106ea 0x3e44f78021046e 0x3e44f7810e8043 0x1f6472b85da821f))) (q (q (w 0x236c44088d711be 0x8ce04f8eec83b3 0x99e32883510c49 0xb5e07c89ef0cde) (w 0x1a6c20b895d0c21 0x3ce40ec840d0aa2 0x1d4425083d517d2 0x334c73490af0562)) (q (w 0x74c50b8eed0d9a 0x43c0f38dbb022a 0x9f457782d70042 0x8c07c807502a2) (w 0x16fc38b42d793de 0x23f466988f511f2 0x27c75081d885bf 0x1d40a8827d05ae)))) (q (q (q (w 0xb5e4f7802301f2 0x6241ea8c210a9d 0x15ec3ad86d7039e 0x154471f869a85e7) (w 0xb5c2c8879905e6 0x45408781e71b76 0x9f4577802105be 0x8c07c807502a2)) (q (w 0x18dc33742d793de 0x27bc07c869905e7 0x2ea423f888e85eb 0x1d6c3a987071286) (w 0xe4417a85510af6 0x36ec16b830107de 0x8416f810f03ce 0x3e403a815104fa))) (q (q (w 0xb5e1a289ef0046 0x25740ec84a10c9d 0x12c43a8857b0aa2 0x73c4e58b390d9a) (w 0xb5c1e98e0f0312 0x36ec08a8aef04fa 0x54416f810f03ce 0x8c07c802100ea)) (q (w 0x11a416541d993de 0x6ac60a8b9f08ce 0x43c0f38dbb022a 0x8403a815105be) (w 0x7644f7802301f2 0x93c0858ae684fb 0x2b6c5b984790596 0xb5e0d58b49182a)))))) (q (q (q (q (q (w 0xbd63f28133111d 0xbd46b8813314e5 0x1d40a882df04fa 0x27bc01180f90042) (w 0x32b408781d9043e 0x8408781d9043e 0xaac1e180d28043 0x43e19d8bf507de)) (q (w 0x19bc13386fb01a5 0x3e4010811513de 0x2e7c233910c8043 0x1d433181ab182a) (w 0x840118db5022a 0x383a0ecc0f913de 0x15446098e4704f2 0x1d44255857b111e))) (q (q (w 0x204c59a81d30d9a 0x27843d7820b03b2 0x36d4010811500ea 0x27bc44087d10046) (w 0xdc42c8427d81f2 0x73a17ece0f1172 0x62464680cd819a 0xbf42338b9f186e)) (q (w 0x36d40ec88130cc6 0x43c07c80210046 0x1d408a888104fa 0x3fc3f9410f93de) (w 0x43c0fa82011026 0x3fe4f787d113c2 0xc440db84771025 0x217c0e6888f0446)))) (q (q (q (w 0x3662087c9ef0f5e 0x10742458b2b221a 0x204c0698b35140a 0x43c4a782231c8e) (w 0x8c6da811500ea 0x847e086630fa2 0x27bc44080ff110a 0x15745a0410f81f2)) (q (w 0x27bc07f8885021e 0x29441e18af881ff 0xb5c577410f87e2 0x45444080ff024e) (w 0x167207fc9ef00ea 0x2f420e6c1ab186e 0x76607f89ef0446 0x1dc03082b304a9))) (q (q (w 0xf641ae8721031a 0x391c00280d30966 0x8bc003888f0cc6 0x128c4428499094a) (w 0x10943628043090a 0x2f0c36786d1083e 0x2bbc40990dd140a 0x8408a81e703b2)) (q (w 0x36d4443887d1066 0x1f4407c88930046 0x1d44f7885f012a 0x27bc3d7810f01fe) (w 0x8ca003c0f900ea 0x2bbc40988851fce 0xac40d58a490aba 0x29341ba8d490d32))))) (q (q (q (q (w 0xfc41f98a510602 0x27bc42f80ff01f2 0x391c069404380ea 0xcec1f783c300c3) (w 0x8dc44284a1111e 0x27bc07f80070086 0x1e010811500ea 0x1d2427a841d0f25)) (q (w 0x383c1a2837f0e0a 0x18dc4ef40439a9a 0x20b203bce0f0b22 0x6245cb87cb10a2) (w 0x1c1c1bf834507a6 0x107427a874b0dae 0x440c0bd85eb0b76 0x10c03b8663000a))) (q (q (w 0xfbc1c882a10556 0x48a021c9ef066a 0x2d8c3a187cb0ea2 0x268c091407789ea) (w 0xe0484c87050f96 0x2d0c3178b3881ff 0x122c071808b19ee 0x3fc13585bb055a)) (q (w 0x21c2a88077083a 0x1a642f685eb0c0a 0x3524777818900de 0xe441f58a4d06ea) (w 0x34c10f822b03ce 0x30dc1264077846e 0x366207fc5f92002 0x16cc02080ff17f6)))) (q (q (q (w 0x366207fc4910b6a 0x35bc07f410f8bda 0x1dc1f780dd01b2 0x34c133800505fa) (w 0x10c2ee844f0816 0x8dc10f8dbb15de 0x3e4010800703ce 0x27bc0118075022a)) (q (w 0x150c2d985f081ff 0x1a6c34b837107a6 0x34c13382fd01fe 0x87c6dd8aef0086) (w 0x8c00381e7046e 0x1d408a80f913de 0xd3c2ce40ff8042 0x454069826707a6))) (q (q (w 0x10412885ba8247 0x1acc317838304d6 0x272c368841d1672 0x6240d781ad039e) (w 0x1c4f780230246 0x34c13380051b76 0x48e010811501f2 0x48a087c10f0bcd)) (q (w 0x37406c8d6f01fe 0x43c002807707de 0x10c069826705fa 0x1c0f38dbb15de) (w 0x8c03a80f90042 0x8dc10f811513de 0x207c5448d0481bb 0x1dc1f780d901ba)))))))) (q (q (q (q (w 0x34c133800505fa 0x87c6dd8aef0086 0x8400381e7046e 0x27bc011807501f2) (w 0xf0c1f74077822a 0x10c06980770676 0x8dc10f8dbb15de 0x3e408a80750046)) (q (w 0x79c003802113de 0x10c03a8d328087 0x31ec34c407781f2 0x1a5a06ec6450256) (w 0x7341b8910d0bda 0x99c03b8b49182a 0x454030811500ea 0x157460940618042))) (q (q (w 0x157413c407780c2 0x383c03089e104be 0x3d5403a811500ee 0x27bc33180771c1e) (w 0x186010811500ea 0x198c0db83cd12cd 0x184021802101f2 0x195c090407780ea)) (q (w 0x15745978e13159e 0x1dc70783d10cc6 0x8407c811500ea 0x17b4604869680ef) (w 0x6ac5a481cd1776 0xbf40db8f150476 0x10c07c811500ea 0x84331807700c2)))) (q (q (q (w 0x15ec33f88fc8087 0x16ec4a187510b7a 0x107436886cd04d6 0x3d45b18b972132) (w 0x80406e8c4480c3 0x1f2c416881f0fd6 0x3c545a48aef00c2 0xe4400380210046)) (q (w 0x624133800506da 0x1bc1f98e390bd6 0x15447778d49149a 0x29446dd83750d32) (w 0x10c1f880f913de 0x3b6c528400780ea 0x3e402183f113de 0x43c2f84007800e))) (q (q (w 0x16dc02e80218bfe 0x34c145834104ce 0x8c41f789ef053e 0x1d408a899907e2) (w 0x10cc69a4043800e 0xa6a030c5bb0802 0x1844e890450d62 0xa430b85bb0802)) (q (w 0x383c1e6904306de 0x34c133866f0042 0x27844f7858b066e 0xfc4021821b07de) (w 0x1c03a81151332 0x43 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(2,1982578),(3,14362878104),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(16,1085491769373106331),(17,14362787926),(18,118210385412143),(19,8412584590206710268057),(20,15839174826),(21,15101149338),(29,129204361552007),(33,14362878119),(34,15772180650),(41,9187568535829147361433),(42,277330306792439746886575341625),(46,1982698),(50,445706777042293249384404631691),(53,1094503914953367616),(56,13892804747),(58,14362878127),(61,6383294111765882896523),(66,14362001441),(68,123709487775768),(70,15772180655),(71,11806974649298175066144),(76,1917111),(82,1008924524231794712),(86,15100780689),(92,1035941725963935883),(100,8782530966338704681682979587874833),(101,1917106),(102,512550096377762540878668447766),(104,72846525437937515333279914),(105,12081004712),(106,132506923581615),(109,557138306314228841378277933192),(111,37222278540424197716425408041853223048),(117,123709554950301),(118,708186330525489717430808944659),(119,103669853657478479409840153),(121,1998957),(122,8264852999535111446559),(128,1917143),(129,36572035410387666330664985),(132,864778000343892001),(134,113643491678320666228826199),(138,14362878125),(140,64383048328715367900954771),(141,87421509361679),(148,16175161437),(149,1022573837773095336522956595222),(152,1026944423118971025),(161,73148903962317480205418528),(166,14429839519),(168,1425454),(169,2040021),(176,1026919683100868776),(178,55616823422433217888854151),(180,129207046324394),(183,1026944423119003801),(188,279798327561762288056119066655),(192,6826110546776555733132),(199,19948530528354027813552134),(200,87421577379868),(201,1008889883777048600),(209,11437526291493953937430),(216,8486322025807343861928),(218,113812943544455),(219,8929305101700542316688),(222,8154168030943002083464),(224,34154552728566677006180377),(230,133055269912735),(235,12987503189936136970272),(237,5903674260600472608903),(246,58034195383254618657267743),(264,1117025760911474861),(266,869282149794168971),(267,123705729720470),(278,8412728725738234290321),(292,194621209395299),(293,873790146729820294),(294,873792345753075846),(295,873796743799586950),(296,124804368777350),(297,15772262575),(298,14905419600110310195234),(299,873791246241448070),(300,873793445264703622),(301,873797843311214726),(304,9187537022176158195865),(307,1990837),(308,107214464712872),(313,2089335797133173826439968242941962),(314,1917109),(315,10847144912192706764806),(319,8560262145931733958791),(321,824254950284402785),(323,132506923581613),(324,133056813514957),(325,1035927981531660455),(326,1035927981128999046),(327,1035927981531652230),(329,9150634504838647824564),(332,239478555724302879372056982676053456799775627191435274),(334,32947139744630824428175394),(337,8597218666330316988586),(347,2170465435547780508135207559380998),(348,1342130966025822218),(350,31131869208611586052374542),(357,1053937981860438154),(361,869290946961055897),(363,932340791921336470),(364,70728580684588718048231560),(367,5030631862445970836595770831593519),(368,130302598029450),(369,792352958149339777467081490464),(371,11142342363015744405542),(375,711654513233231905),(376,195611150781995882031524077590),(377,9150688568926843355315),(378,8855256894083166822423),(379,277330306866150144393750085666),(381,129204361699470),(382,9150675063626861494444),(383,1040427732599685255),(387,11807001703881288122400),(389,8929251076100085792921),(393,67707963330589666195898401),(394,2398324453952106733582),(395,120960105144491),(397,1026919682832326795),(399,1058472917770313863),(412,16711581866),(415,8855301948225745174700),(421,9150593972440189042721),(422,9150670557277314531480),(425,120958292951208),(426,2398328957002448101393),(427,1892466),(429,1089971177462849682),(432,74962330125735399953645712),(433,1761394),(434,9150449851754554531870),(436,12618117929805699014681),(443,118211795763354),(450,9150666047630171045977),(451,1117025214578606280),(452,131953677688944),(453,8412683688093565903002),(454,279794095989347741577211330592),(455,68010010169432699044372513),(466,8892389114799862595744),(468,129207717453971),(469,73451135930701871549268137),(470,71946493708433412669367604883407241247),(471,72846488039983529633185824),(472,15237537589268316872726),(473,1117025214511292585),(474,8412526041763293757582),(477,132506923573449),(479,9150666030035837517881),(483,1117025214175748296),(487,869290946692620441),(492,2332724718724998253256490438705158),(493,136355616964813),(495,30225396227354094496661532),(499,74962256181109477985755193),(506,1089984921358196890),(516,14794739153262386675778),(519,1035928528602734689),(521,12618117935304398225478),(523,71636418373601597629653014),(531,1040445325121503367),(532,8264843959344669401113),(533,2039922),(537,8560329705973458714759),(538,127008023109834),(540,64986551913254707258335368),(541,963883583378350214),(542,1035947225669820618),(544,4624921765511848427887129443590280),(545,8855148803294063091727),(546,8265069173412978876431),(553,130871901818182681642713110),(560,1085496716705767594),(562,41210936217151951820151936521968410656),(565,129206509101195),(567,1053955576194228362),(568,73450914385097911165862022),(572,932332544376094855),(573,111611974221965),(574,2040042),(576,72543149947058191558107151),(580,8412584594056007590023),(587,15053052125886106165314),(591,103367622153040725921095702),(595,13892771975),(598,247617025176151133020431597584),(599,8855364983772758269967),(602,16309256373),(607,8412634141899722317971),(611,1089988771796639890),(612,103366736637252748269854751),(615,4543710409148386094868209466605594),(617,8892357563211104788655),(618,299615645498780756036223762457),(619,1058469622255902914),(622,62569069307998211073687698),(625,95662813470735),(626,1917159),(629,1094498968359288986),(631,1695927),(645,124528251295933721028591641),(652,932341891634372743),(653,8412692696941886718105),(655,788217356300263559),(659,66495384587222947348234278),(660,13097638680886774136866),(661,8670996659068152070297),(662,9187505488733100589209),(668,1117015867454570648),(670,1990813),(683,30226576963107594317611036),(685,8412728714191080464529),(697,1026942224498704541),(699,87421711753366),(700,129206509035667),(708,1031429878388588577),(710,1094481372414820486),(711,123709487783969),(712,134156526633132),(713,1053963273178300620),(714,16242262243),(715,15705358563),(718,1089988771125084306),(719,124806650757288),(720,67706967156870089911959585),(721,66495384587235043788128278),(726,16443154586),(727,108202698242195238399959087),(738,13282160193960348811304),(739,36271648864092855810228258),(741,136905372827879),(742,15101075615),(745,123709823836313),(748,1117024664621465768),(759,1058470720626376858),(762,129758144340138),(763,1121515068297052238),(768,1026944423119020185),(769,36574175471421784959868953),(776,1080994218401956012),(780,48362899551842422576168988),(781,67705712670180088998838368),(784,1080969475833340048),(786,16376553650),(787,36574286124867380379582496),(789,60149335686491133622616095),(793,1990883),(796,11409793163),(799,75264524660125464578768974),(807,8855473096552094556231),(812,1117027414004367540),(825,1067474072060412075),(836,846820507706706249576388157522),(837,9039881982802352586920),(842,100617059295367),(846,1117022464725639347),(848,14351864145614343323654),(849,13892698251),(850,14499438098204019736582),(851,7637861873705840361526),(852,14315123789751604543522),(853,968380033428308121),(854,14942159955973048975366),(855,15089733908562725388294),(857,3449143),(858,31435871654542306642878486),(859,3514655),(860,3547439),(861,14499591230488700059682),(864,64985629549024475609833505),(865,1085496718115152066),(866,3449113),(867,3514649),(868,3547417),(869,1008911880117420065),(870,3383583),(874,9150593972441799458873),(875,3547423),(876,14794739135668052885538),(877,65287861012938631364616327),(878,129204361674894),(879,103375628089502813068115986),(880,26844479594),(882,3186983),(883,8670996654669434552514),(884,3186987),(885,911198830801286066893874798640),(886,2271889873847502041422045460684834),(888,3481903),(890,1089992070465749194),(891,1013396787845799966),(892,720662262310920332),(894,103366957998188231465033759),(895,1589801458478759958),(899,3547447),(900,215418191336774992334095114257),(901,80273610948675),(906,3547457),(908,71946493676246668789299004826024402958),(910,132506923581645),(912,14942313105852063088706),(913,15052993570294320398402),(915,1089987120515678387),(916,3318099),(917,257522661221303457866307723295),(918,3383631),(920,3481935),(921,3514703),(923,7626800098753644282063944331755574),(924,8412728726838417309849),(925,1117022464390103220),(926,7969808679346279465096),(927,711649014735487006),(928,7195099482442398113937),(929,3383639),(930,1080994218401956011),(932,3514711),(934,1085473625417654417),(935,1035908187906162790),(939,3023201),(942,1080944184179867760),(943,702641815480746012),(944,222109000089699),(945,3383655),(947,7852630109),(951,505132735110898818910633697416),(952,1103480874954039442),(953,11142297321521979711530),(954,1116972981198831736),(956,869290946692645017),(957,3481969),(958,927825095786635288),(959,87971601817742),(962,1801504180029521972),(963,1916979),(964,878307490922766367),(965,1116998822540869784),(968,2040035),(973,133055001518234),(975,1026926828449906841),(977,15704875163),(981,68917073730254814762475673),(982,113812943519879),(990,810742502202146832),(992,9150296712869919252510),(1005,8296213649545309759541139105619982),(1015,7896026202252887867535),(1016,824246703410593939),(1032,16242098333),(1048,16175038669),(1050,819735405792378934),(1052,864771402066083904),(1053,1728659),(1056,927821796849270862),(1058,10671538191),(1060,1008886590141939808),(1062,34456821063449881121734662),(1064,4464630027627306311705),(1066,126458200187085),(1068,23879015370781403396653070),(1070,74962293182703809685160130),(1075,9150512907648506642489),(1076,1085491218274975904),(1077,128657894252640),(1078,15101075613),(1079,8486430102296889712670),(1080,8670996659067816575170),(1081,106115221397649),(1082,1990869),(1084,111611974123661),(1138,15101214874),(1140,55012028466727876987764790),(1155,1080962878159519856),(1171,1080969473349263407),(1172,11142342353119804121105),(1173,2629919),(1175,132504104575136),(1178,9150621011627119288416),(1179,9150621011629736509529),(1181,6420237140058287759494),(1183,2941215),(1184,19647110820264355939172366),(1185,3449209),(1188,5903674260600472551478),(1189,36574286196933771584536624),(1191,1843360),(1192,3383599),(1194,8670983145520491061442),(1197,2892063),(1199,1400672816600907808),(1200,36573843430029008950460454),(1202,3481959),(1205,118211392708743),(1206,34156139369243293977493518),(1207,11806425149669892284448),(1208,14206428078128464511811598),(1210,13892116495),(1211,932333094467477639),(1212,1008911880251637793),(1213,1094481374092542086),(1214,1013406134097330321),(1215,11437526296992653131814),(1217,14508844018487257410519054),(1221,121508920557632),(1222,16175161576),(1225,133053122191530),(1226,132506923581642),(1227,19647258394216945615552526),(1228,106115288629401),(1229,968361891486441614),(1230,932341340871843994),(1231,963850593868234838),(1232,106114214764697),(1233,3514721),(1235,1261619),(1236,1026944424931295426),(1237,120959232483488),(1238,13893214362),(1240,67705712620638843091951633),(1242,1802435),(1243,3383607),(1244,36574286156372784414244886),(1245,1445722008624758840),(1246,2629943),(1247,19647073926779507122053142),(1248,1292563332980850710),(1249,195611453197918226425913270294),(1251,3449175),(1252,2810143),(1256,7896026205551691227270),(1257,106114617548960),(1259,125359158264002),(1260,9150593984536427307062),(1261,113810192195723),(1264,229),(1265,87971601784979),(1266,10671538318),(1268,7084265876919165763648),(1271,1581239),(1273,932341340804694166),(1275,19647258394225192422604814),(1276,118208238706835),(1277,23879015370789649801011222),(1278,2941271),(1280,1035945575462789254),(1282,26599578080260235488075790),(1283,18777373921608059592012769921887248418),(1286,13208413754460270542886),(1287,19647110820264355939139598),(1288,121508115734677),(1289,116560246309013),(1290,96768768598155),(1291,14508844000472858901004302),(1293,596756016009297068013580206256),(1299,129204562903086),(1303,118208171581593),(1304,972895731307823254),(1305,1035929631336022183),(1306,118761685803158),(1307,1597518),(1309,8412683687543608795336),(1310,15771844747),(1312,129207046365338),(1313,968387732895285383),(1314,7969898772231695442056),(1318,12416622746),(1319,16624574905800796888285198),(1321,767590530032437710360200798258),(1323,13872496542762679066649),(1324,16175169585),(1325,8053899350),(1330,19647258394225192691040270),(1332,113810661818503),(1333,1008893738108371040),(1334,36573843362457421347078166),(1335,113811198918791),(1336,1116998270905163831),(1338,14765670559),(1339,13872496542762075086873),(1340,113257751429198),(1342,13208332681418425950255),(1343,16242229475),(1344,932333094467453063),(1345,129207784136843),(1346,16443662490),(1347,129206509420686),(1348,15772278926),(1350,927820695659618382),(1352,36572404367797585294180384),(1355,132506923581610),(1359,10589421956753596620825),(1360,134156593750236),(1361,1080987066475610142),(1363,1116999922856960055),(1366,1013428124329910414),(1367,1026936177319018690),(1369,14430060691),(1370,118211393175753),(1371,123708816728209),(1372,1117027414004408500),(1373,279794095952431733781381193750),(1376,14765670547),(1379,58034306050206611356115008),(1381,6493974572909001244807),(1382,1103514963975757970),(1383,136355684032692),(1384,1802349),(1385,132506990731465),(1387,9150269686871960772624),(1388,136355684122804),(1389,1597594),(1390,1855617744771940408),(1392,1013416029702013078),(1393,1843416),(1394,11745312907),(1395,129206710821018),(1397,1080959577744744497),(1398,1085494515534741673),(1399,963870386419859479),(1400,15101239507),(1401,133605092835482),(1402,3449191),(1403,8412728729038313152706),(1405,4624936620792319960538468557439124),(1406,864770300876283968),(1408,118208171499662),(1410,1103501219409182857),(1411,8412728726839155589314),(1412,16624574910307145563291670),(1413,9187505493132019597506),(1420,113812541137055),(1422,87421711687819),(1423,133602945089690),(1424,6826056503580221866120),(1426,1013397337668722827),(1427,15772262554),(1428,15705161875),(1429,15772278982),(1430,12986944727638752886809),(1431,1999073),(1432,19647110851799450076315670),(1433,6715263390866586460175),(1436,26599578134303431016529942),(1437,10588976087196683132960),(1438,1053957775351300234),(1440,123709823656081),(1441,16926990841650492131688462),(1442,299615645461891771489036132384),(1444,1458335),(1445,12618009843414642122777),(1446,106115221397657),(1448,299615645461891771488432029721),(1449,15772434637),(1450,968361341327909006),(1451,129207784300683),(1454,16926990841650492131721238),(1455,26599578134303431016497166),(1457,26599578080272879938953242),(1458,1094503914349478027),(1460,12618036865563303231567),(1461,55616491349509745386070151),(1468,72846488039968136470396960),(1469,1654941),(1470,123709554942105),(1471,96718234826095207838384153),(1472,13893156879),(1475,65289410557456870878118033),(1477,15101296673),(1478,15101296729),(1479,927841586380546102),(1482,15906521293),(1483,10551929453568162258970),(1484,6715331001493094449206),(1486,13208413754460270772294),(1487,61056435924611024069853206),(1489,8670996659068152242370),(1491,15772303499),(1492,11437373169657520209951),(1493,16175161513),(1494,14765211731),(1496,819734304602578998),(1497,1026926829926441120),(1499,1080977172481572918),(1501,1745050),(1503,7158129427602614665262),(1508,1544855626588028984),(1511,968361891486376071),(1513,7626953570371634206016490371997718),(1514,15772385453),(1516,87971601694743),(1519,16711909557),(1521,9187541523577433555138),(1522,14764630091),(1523,16309108883),(1524,133053122248874),(1525,132504104468625),(1526,1080963972637048849),(1527,132506990485703),(1531,1008906379673067574),(1532,7084346957107501006992),(1533,130305953980587),(1540,136355885252787),(1541,1080987069697146934),(1544,53801368229771473083162638),(1545,16175161564),(1546,1392799),(1547,819754099772031030),(1548,569517707961641409315949715604),(1551,1080963972637253686),(1553,1458333),(1554,13208954253485764526150),(1556,8671005661869159080130),(1557,188030850195478),(1558,71032804635587153480974530),(1563,1654931),(1566,1116992773347090489),(1568,129207784562827),(1569,127007486197961),(1571,10551929453568162258958),(1573,106113610752145),(1575,8892389114799325806786),(1576,16175161520),(1577,1080977172481187894),(1578,11437274089914821189654),(1580,122105197422654854925770786),(1581,14094516383),(1583,1392797),(1586,792729753027223687),(1587,15772016794),(1588,130568453148416927244681254),(1589,37222278560231238344995998789048336520),(1590,87421443268750),(1591,8486322025257252274310),(1592,990891984317841462),(1593,896312544523829383),(1594,14765605011),(1595,123705729720462),(1596,7121235930108675588232),(1600,106115020095641),(1601,869291496448450713),(1602,106114214731921),(1603,106114483224721),(1605,87971601719435),(1606,7637771781922016583734),(1607,869295894964723857),(1608,932341340871843987),(1609,1392787),(1610,869296444452053046),(1611,8523422699330979029146),(1612,136355885244596),(1613,222109201236019),(1614,1008893188419747873),(1616,1026936177184751770),(1617,1103514961828012178),(1620,67707778714526292569571424),(1621,873796744135131270),(1622,131956429406352),(1623,26297162157928485549760526),(1624,7158124910807975280774),(1625,968361891486474387),(1626,968361341193633816),(1627,824246703410520199),(1628,129207784562858),(1629,11031603344631304355874),(1632,1657452763561164848),(1633,326709291443578763060133405436107263696928),(1635,116009148244110),(1636,133055269912715),(1637,963870386017198219),(1641,8486511180284925698087),(1642,8966144552701491953818),(1643,15101173933),(1644,1035947225669755014),(1646,136905372827849),(1647,129207784546474),(1648,927847083938684992),(1649,1080987069697228864),(1650,927828394320977935),(1651,1008911877231206464),(1655,12617969311018801094687),(1656,72846193171336169176514726),(1657,106115020071065),(1658,1008893185533534238),(1659,1080987069696950302),(1660,1597599),(1662,255044967790932804961032200217),(1664,26296202859679909463449614),(1665,8855504605810728960144),(1666,1080977170870575134),(1667,1008911880251703329),(1669,8855365002462174257199),(1670,7600923336362504347663),(1674,11946770591),(1675,788217906391621767),(1676,8412526042313250930856),(1677,8855301933373747224606),(1678,873795096478564507),(1679,106664440488106),(1681,927828394321518622),(1682,810742502202261534),(1683,8486213898727913283599),(1684,7121168378860896116766),(1685,864790096045736000),(1693,87421443252359),(1695,65289410570967669760229511),(1697,1117024657036926993),(1698,15772434605),(1700,12416622762),(1701,1013397337601654926),(1703,8412728725738905682080),(1705,1080977173152276544),(1706,1080977169931051024),(1709,1089972826864304274),(1711,1117015866715799672),(1713,10335936651),(1714,129758144512175),(1716,71635348768721990356910216),(1726,55617118610871343442477204),(1727,129207784521903),(1729,1121502421430042769),(1730,96768768532615),(1733,932325396946477086),(1734,1013431425616298014),(1735,13577348635934797389872),(1736,111225640025577860217970735),(1738,123709555220625),(1739,16712040629),(1742,71032730740514567887077510),(1743,1121528809910419486),(1748,16376537323),(1749,13893132430),(1750,14765670557),(1751,8117540256820717281310),(1752,653100020690649137),(1754,9150404799260976144438),(1755,74959009283906837427200087),(1756,1117015863091470423),(1757,1117015867252736089),(1758,7896134288640320413774),(1759,9150512881256066572303),(1762,9187347845151808798750),(1763,127004197142558),(1764,12147966099),(1766,10335526995),(1768,134705946468527),(1770,7121262966551994310710),(1773,7600878300365559554063),(1775,106114751733806),(1777,716156463526002742),(1778,123709823377553),(1780,132506721837201),(1781,58034047809302028981575737),(1783,1053956123936522411),(1784,7084252339176946802713),(1785,1035951073422876774),(1786,824246703410593945),(1787,106115221414045),(1789,58639654547857848767987850),(1794,1116991675178483832),(1796,15772278919),(1798,1237139),(1799,128654807253164),(1800,1392667),(1801,1933537),(1803,16175038637),(1805,136355684163757),(1806,68917073748281861346967709),(1809,1026921332368310440),(1813,9150548930945954291766),(1814,13872496542763753201720),(1815,129205636825263),(1816,123615100178952994481725446),(1817,14765605021),(1818,1058442130840756359),(1819,1008911879848984609),(1820,1053939631262097546),(1822,995382386651422750),(1824,9150666050926625734753),(1825,87421443268753),(1828,1080987069428400270),(1830,810742502202212376),(1833,1026919682631098536),(1835,8486430115490425069607),(1837,963870386016215063),(1838,1008905284121591904),(1839,47153494062834282639663137),(1840,702645114417979425),(1841,1008893188151312417),(1842,54408008319310178454085665),(1844,9150620988537844391975),(1845,12322780866295170981919),(1846,100949106358957323512569887),(1847,11437373169657520111647),(1848,3367548648892260790728930442054176270729756678),(1849,106114684543121),(1850,10588822941716789379103),(1855,11806425149670160719904),(1859,23878056036510077672480790),(1860,2398328957001978265617),(1862,792729753027199111),(1868,106663366615197),(1869,91284894117780385517895718),(1870,113810125070481),(1872,15772278799),(1875,16309256339),(1878,129207381909651),(1885,8412728719690920632473),(1887,8782716688776668839248514517295126),(1893,117570471175457090184601610),(1896,58337496888945382551404692),(1899,16712098012),(1902,14765465781),(1906,136902151151776),(1908,122406174417886809864421391),(1909,8892357570357997478059),(1910,14508844018487257410486286),(1914,810742502202245148),(1915,16175161393),(1917,1062978719844114587),(1922,15100797073),(1923,8117346603139205333137),(1924,11142189240628413808657),(1925,11806461178467179749408),(1928,10588822942266880737311),(1932,14508844000472858901004305),(1934,188022327369750),(1935,15771983918),(1936,215418191336774992334095114254),(1939,26296202859679909463449626),(1940,71032730654935730143445126),(1942,7416383835288028430476),(1944,108202661326189092844003375),(1945,11611095086),(1947,932341341542989959),(1948,12987052816778924843040),(1954,10551893420373096783894),(1955,86441406191725022686732313),(1956,75263602025642968384438417),(1957,72846451146479989051293728),(1959,8892357563211104788625),(1968,136905372827817),(1969,9150404794861318774800),(1970,614091105973948924137363071015),(1971,1085468127255675049),(1980,11806208971939774726173),(1982,11843201539279130247199),(1987,240186664156269352916145717279),(1989,11611095179),(1990,8117346603139205382289),(1993,113260100632654),(1994,6309507128873035325576),(1996,1103507265045233832),(1997,8117382631936224346265),(1998,132504641413265),(1999,1008892638596743264),(2004,11437526296992653074470),(2005,113643491624268673533354039),(2006,8154420235271450837128),(2007,16308936858),(2008,9150512902143969075257),(2009,132506923581595),(2013,7600716159789227188321),(2016,1843233),(2020,7084265881866364264481),(2021,1026919682966642856),(2029,106114684493969),(2030,1080963428250927248),(2031,1058457524204880006),(2036,711654513232846881),(2039,9150512885652569923662),(2041,106114483216529),(2045,11409809565),(2046,869295894763405457),(2047,106114483200145),(2048,129207784521867),(2049,14832722090),(2051,6678442016945235763340),(2052,106113543676046),(2054,8486466127797655748697),(2060,1035907086716551247),(2065,873798943359713414),(2072,7158138426005172338822),(2073,873782999904239750),(2074,84672194363526),(2075,14094147738),(2076,8486367051903113371681),(2077,58034269170230913495998497),(2078,7084261378266736893985),(2081,14765433011),(2082,7416487435122425118868),(2083,8486466157489234174016),(2084,1085497266461556937),(2086,71032730821583759226257542),(2087,67705232969259177191153689),(2092,34154552733070276633559054),(2093,14765711507),(2094,13577312604388730609711),(2096,133055269953675),(2097,13020430495),(2098,702645114417717281),(2100,7600743172038122463310),(2101,864778000343957537),(2102,64684246680382504472526987),(2103,61661120461090940959932552),(2104,44131105699797613446176793),(2105,1080951332146298992),(2109,1058472919917772935),(2110,534854175943384603354314457224),(2111,1116998272919207993),(2113,8264798946442771046479),(2114,123709487841433),(2115,8486322008206566809616),(2116,1121502422235340957),(2117,129207180583113),(2118,7932973748439779303562),(2119,878307482668359705),(2120,1121528811319795872),(2121,1117015860944183375),(2122,44131105699797614385815567),(2123,1008911880251736097),(2124,16926990787607296603275286),(2128,96723215973969593341706272),(2129,1094500065522024602),(2130,873794546454118534),(2131,8633859946850014077069),(2135,8855473083357954695207),(2136,72544035498842526474166311),(2137,123709554942097),(2139,195611453197918226425913270297),(2141,8855446047466539458593),(2143,8264961087019841667105),(2144,255039526444008785631066185753),(2149,31131869222130632009891854),(2153,1044953874698936455),(2155,4665484102188652763256395961466894),(2174,1085462078800461854),(2175,16175169705),(2181,93469629595694),(2182,8929278091647650201771),(2183,7084369463005371957271),(2184,16175079629),(2188,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b449d848f0875 0x19bc17e8be90b76 0x30c2488cac80c3 0xbcc2c840779506) (w 0x198c50080771c1e 0x124c656406180c2 0x324c07d85ed208a 0x184454180c304ae)) (q (w 0x2744030840b0822 0x38e42f68e4880c3 0x18419c806f1276 0x1861a082a91fba) (w 0x17b42a386930d19 0xa2471c84c70a5a 0x278432d833902a6 0x8c41a082a91fba))) (q (q (w 0x26641f7807507e2 0x1a62037c115000e 0x10cc4eb8aaf159a 0x2c4f089ef0cde) (w 0x1a4c2a34077801e 0x17b403b86251932 0xd041548fdd079a 0x24005800f00de)) (q (w 0x8c410d804300c2 0x844f783ef046a 0x1d408a899907e2 0x400c34c4077800e) (w 0xf445f485f90c6e 0x847ee89ef00ee 0xfc411883ef00ea 0x1de00381151332)))) (q (q (q (w 0x383c2c8863705f9 0x2c007806f00ee 0xfbc4f780610012 0x10c10d8231046a) (w 0x1d408a899907e2 0x328a010c021000e 0x383a021c1070c6e 0x1a6c34b80431df6)) (q (w 0x1d408a89ef0042 0x2b644c68fdc8043 0x26641f8823107de 0x1860038075022a) (w 0x1842ff85eb036d 0x16543c88a7f0b66 0xfc411880210c66 0x1c03a81151332))) (q (q (w 0x1868438b088043 0x19743938ae705f9 0x3bb467280610cc6 0x27bc25587af027e) (w 0xd141ea82b102a2 0x110c790406187a6 0x5444f78061111e 0x1eea030c3d50562)) (q (w 0x2a8c03088850e12 0xc040a889ef1fba 0x4432030c3d50562 0x3bac13383711b52) (w 0x841ea83d300c2 0x79c11a82310436 0x1c4cc83ef07e2 0x8c4f08075022a))))) (q (q (q (q (w 0xa5c175400793de 0x1b44359826d1cde 0x3392010c6d30de2 0x3e62030c08b0922) (w 0x15744da406f8b4a 0x30e318842a80ef 0x323a06ec36d07dd 0x29bc3ba40f98676)) (q (w 0x3fe64983d500e2 0x36a2087ce75188d 0x38bc48784d31ba2 0x1f1c46f8d43119a) (w 0x1dd405582c501fe 0xf446338069020e 0x25ec02e40ff858a 0x456008800b0196))) (q (q (w 0x16240f388190ab5 0x48683590970212 0x79c09087890ab5 0x425c83581090b12) (w 0x4860c987d28213 0x48e3d481f30f49 0x48c10481f70f95 0x91c1218a4e8247)) (q (w 0x4254420417b848a 0x206404f88ae8327 0x7662508444836f 0x782115c65f000d) (w 0x8be672808b0356 0x2b5c3d285150285 0x27bc04a87af0f76 0x1f641cf81428467)))) (q (q (q (w 0x8cc44088d11fde 0x8bc0f3821b0446 0xb946728fdd1b7e 0x31a20a1c22b13de) (w 0x235c1c085bf0e0e 0xe7c00386691cae 0x206c46f87d9025a 0x12044f7800511b6)) (q (w 0x8c422289ef1bb6 0xcec115821f046e 0x130400241438286 0x8ce3338004845f) (w 0x196211ac3510009 0x25ec002423b8c46 0x99e31e8004848f 0x12136c62306b5))) (q (q (w 0x188c2634279897a 0xa6e262800484fb 0x12150c6410009 0x188c33742ab8c76) (w 0xace31b8004855b 0x12179c3590009 0x188c53f431195e6 0xc8e3118ab8863b)) (q (w 0x1bd2194cb650009 0x2f9c00243398c46 0xd4643a80048683 0x121acccd50009) (w 0x188c6ad435b8a7a 0xdbe3118e1a86db 0x121bcc62315b1 0x188c5f443a79d4e)))))) (q (q (q (q (q (w 0xf063118ace8773 0xa221e1c6231021 0x188c66442898c46 0xf2e31190608793) (w 0x121f5d0a30009 0x2c7c002440d8b1a 0x107e3118ca28833 0x842212ced70009)) (q (w 0x2a1400242118c46 0x14e31180528867 0x1202ec62300b9 0x188c4c9443b89d6) (w 0x111e311859c8887 0x121d5c3ab0009 0x3ebc0024449896a 0x1ae035800488af))) (q (q (w 0xc2a1b0c62306c1 0x11c4002430b8c46 0x11c63118726800b 0xfd223bc6230f35) (w 0x188c17e43f58c46 0x73631181cc85fb 0x1ec20a1c6230285 0x252c447447f9ec6)) (q (w 0x2d41638c6e8903 0x27040ea40b58012 0x12162e38614858f 0x186a24cc4a9140d) (w 0x378c474449d979e 0x12d67838c948967 0x314a25bc5410a05 0x275c2b18c4f2116)))) (q (q (q (w 0x222457b888500ba 0x1b9c5c744bd90fe 0x2554129888f110a 0x21fc444805d0d86) (w 0x444417e44c1897a 0x147428b887119ae 0x130443f8889160e 0x183c70742fd8cbe)) (q (w 0x313c24044c58c0a 0x98c1f78e0f0602 0xdc42fd8375098a 0x1a6434d86450646) (w 0x224c282887f1112 0x223c627805c8647 0x222428d87d116a2 0x21ec449850510fe))) (q (q (w 0x2204616805c8903 0x1054418888f0942 0x21ec10384810822 0xc7417e88850646) (w 0x54432f86691116 0x21fc44484bd0982 0x313c62942fd8fe6 0x22246278c1e8647)) (q (w 0xce2240c05d10fe 0x105620a84630ac6 0x105437384811101 0x222443f82fd00ba) (w 0xc8e37383228903 0xce225ec1310f5d 0x3452260c54709b2 0x136413e810b0bda))))) (q (q (q (q (w 0xc2c5778a750d36 0x130443f888900ba 0xbf424088850aba 0x6240e788128983) (w 0x168c258854914ea 0x21ec83f81ff153e 0x224c2ae8023000e 0x1a6c14487390fa2)) (q (w 0x1fcc282887f1112 0xbf424088850aba 0x105402e41ff8982 0x120444281ff1616) (w 0x7fe17e887f1112 0x2eec13e810b07ad 0x38cc4aa8dad0bda 0x15bc02e869b0342))) (q (q (w 0xc8a144c1ff10fe 0x222402e81a1164e 0xa2444281ff10fe 0x8042b387f283ff) (w 0xa242ae88848513 0x32541f842898fa2 0x15ac75d42fd9fe6 0xbf43d78205110a)) (q (w 0xa240f3887f1112 0x120625e88848647 0x21fc44482070406 0x7bc0f584808407) (w 0x204a0f5c87f1112 0x80c43d81eb0646 0x24bc5f643238512 0x204c43d8df7192a)))) (q (q (q (w 0xa240f381f9041e 0xc8c3f9856f110a 0x76c05481bc8903 0x38403c8de2837b) (w 0x28c4a441db83ba 0x1440de8b9903b6 0x6f6444887f0ae6 0x37540eec07f18f1)) (q (w 0x21ec1f883b7192a 0x1ebc02881bd217e 0x1fcc2b9856f0902 0x21fc44482890646) (w 0x5dc0ee41bd83ce 0xedc25a8c951baa 0x79c85f887b07e2 0x21fc4448131037a))) (q (q (w 0x1a64152868a82ef 0x6e46f186db02fa 0x3840ed80791732 0x12ca0dcc2fd01ce) (w 0x6e60dc80a30152 0x2e647c68f9b182d 0x5dc0dc8047009e 0x204a0bbc1bd03ce)) (q (w 0x80c0f5887b05fa 0x5de0f381770fe6 0x79c3f9820118e1 0x6e60bb87d1037a) (w 0x37dc7398edd1ba9 0x8346f2888483b7 0x1f440de81db10f6 0x31c20dcc1b902ee))))))) (q (q (q (q (q (q (w 0x1f440dc881303ea 0x5de0de81e702ee 0x1f4444287ab0b0d 0x222440981f103f2) (w 0x1ebc0de81e710fe 0x26ac64a41b982ee 0x160c442820b0fa2 0x1ebc0de81e71bee)) (q (w 0x31c20dcc1b902ee 0x79c0dc887b041e 0x6e60bb87af037a 0x6e43f9820518e1) (w 0x79c0de81770f5e 0x28c054883482ef 0x6f62c38cac8373 0x189c43384a308fd))) (q (q (w 0x227436a83ae83b7 0x165c5958d5f03b6 0xd8c0118bef15a6 0xcc436586970c8a) (w 0x182c1bd861d0666 0x275c2ae85670aa2 0x305452941db84ca 0x1c3400189b7068a)) (q (w 0xdec44e86d505c6 0xbac048881483bb 0x1db42e28271182a 0x227c41b86bb0cee) (w 0x11fc1ca86b91286 0x1d6c3a9839b073a 0x7742868f390c4e 0x7761bd8151059a)))) (q (q (q (w 0x20b409f8f651e31 0x19140ee87c7182a 0x1b2c0a88a970d2e 0xcc41908fcb05ba) (w 0xdec30983010666 0x182c132825d04c6 0x10fc2ae85670aa2 0x182c1bd80230c3a)) (q (w 0xd8c0ed826513ae 0x102c1ab838683b7 0x182c34d860b03b6 0xa1c02e41db8856) (w 0x182c2e581db063a 0x6c20edc1db06de 0x22da0d8c25d0576 0x77600780152076))) (q (q (w 0x200a0f5c0190881 0x80e479882303de 0xcec20d805118f1 0x21c107c561040b) (w 0x1872132c0110032 0x3d2144c33b0c12 0x3274144820304ca 0x425c4f7817703b6)) (q (w 0x83c7f442658ace 0xa240438265103e 0x27bc0bb81db0406 0x442b39097193a) (w 0x11c0c3420f8032 0xef400942658912 0xb761f682cd876e 0x138427482650e7e))))) (q (q (q (q (w 0x814028876e84cb 0x207c7f482650836 0xcec101820f1032 0x76c0f38c9d0512) (w 0x99684b89ef02ee 0xb8e42481ef0ebd 0x11c1028acb1f59 0xb7404382e3001e)) (q (w 0x5dc0ed826501ea 0x80c4f7833b0512 0x83c0f39097193a 0x21240fc801a8407) (w 0x80e2b38202840b 0xfc415283730025 0x157407a420f87e6 0x20e2132c5670396))) (q (q (w 0xa266598b1d179e 0x10a216ec1551951 0x37c444e42e3841a 0x1574171c12105c6) (w 0x3fa440f42fd8ace 0x2f3c4fc875e8647 0xc8c0f38c8b000e 0xbf413285670aba)) (q (w 0x1c17e43318402 0x322c4fc88488667 0xcc4199833b979e 0x159c2ae832303ce) (w 0x294003426584ca 0x99617e855d04ca 0x1eec3ee81fd0ffd 0x159c2ae82651cc2)))) (q (q (q (w 0x197c108899884cb 0x79c00389ef07e2 0x8462ae86cb04ca 0x79c2ae8c4b212d) (w 0x27a217ec21104ca 0x28c57e4331958e 0xcc64f483311072 0x5f2199c1a715c9)) (q (w 0x2ec17f404b8096 0x5f66de88d08177 0x345217fc2c51925 0x23405d82ff049e) (w 0x54402e8333058a 0xbfe0468e2e8177 0x25f2199c14d02a1 0x1dc098436f824e))) (q (q (w 0x32ac818437393c2 0x4142028035016e 0xebe81d8848873b 0x59a205c1fb114d) (w 0x10a62778105094e 0x17e221fc2050e7d 0x2caa220c24d04a2 0x8ba23fc42909fe)) (q (w 0x10a623f842900ba 0x58a23fccab0195 0xd8c2778105094e 0x11fa0b1c46700ba) (w 0x58c0a3846708d2 0xe742478429080a 0x58e21481ab0852 0x27847ff8cf30025)))))) (q (q (q (q (q (w 0x10a64f0879e873b 0x153a10ac0b70429 0x11fe0b18469033e 0x32b4034807d01c1) (w 0x5428d8521044e 0x146c03e81bf13c2 0x59c00a817102ea 0x27bc004815f044e)) (q (w 0x2d3203ec9e108fe 0x27bc004815f02e6 0x61c03d82cc81c3 0x240af822701c2) (w 0x1ee4f0807d13de 0x4741b1826d1845 0x57c03d816713de 0x6f203dc9ef0012))) (q (q (w 0xfb415381870376 0x38611383bd190a 0x1f411385851959 0x27bc004815f08fe) (w 0x5ce4f0822c82e3 0x1ec070839d02e1 0x240af847f00fa 0x24bc166407b93de)) (q (w 0x57c113807b169a 0x1ee4f089ef0012 0x1f64f082d31a31 0x146a070c9e10835) (w 0x27844eb415f93c2 0x5d64f08b0682e3 0x2c2a0c3c9e11475 0x278439c41bb93c2)))) (q (q (q (w 0x5e4f08016837b 0x32009c9e10025 0x27845f1400d93c2 0x8b64f08572844f) (w 0x582153c9e10a59 0x27841ac416193c2 0xd664f08aae85a7 0x325a1cec9e11941)) (q (w 0x278471143ed93c2 0x11fe4f08eba8837 0x2172240c9e11ca5 0x27845d1448f93c2) (w 0xe2e4f0838a8967 0xfaa25ac9e115ed 0x27847a743eb93c2 0x13064f089a8897b))) (q (q (w 0xed2262c9e11c39 0x278418d43b593c2 0x12fe4f084be8637 0x353a0b7c9e102dd) (w 0x278430044c793c2 0x4c64f0813089a3 0x2bea26cc9e11f95 0x278431f44e193c2)) (q (w 0x13ae4f08cf089d3 0x122227fc9e10a55 0x2784269448993c2 0x9e4f0802689a7) (w 0x2eca185c9e10615 0x2784361451793c2 0x148e4f08a1a8a37 0x7aa1d2c9e10749))))) (q (q (q (q (w 0x278416641eb93c2 0x83e4f0820e859b 0x2ea20d1c1330345 0x6408a452b8daa) (w 0x22c409f8c2a8a5b 0x14f633480068a5f 0x1f2272c5df09c9 0x1f619583cf19e6)) (q (w 0xc1a1e7c4a30f65 0xbfc45f43078736 0x3afc3a542ff89ca 0x232c09f839b1856) (w 0xb14334865d1162 0x1ecc0fb84e5117e 0xbfc1958895065a 0x1fdc0f788b485ff))) (q (q (w 0x22c411684c1195e 0x22c2458435085a 0xfe42338a890a96 0x139445f83fd07ee) (w 0x10b65698170865b 0xf2c0d68e090e15 0x22b427288bf065a 0x30ac3a387311cd6)) (q (w 0x218c33488b1027e 0xd5c1fd83f905fe 0x1fdc10388b485ff 0x1c541e1855d060e) (w 0xff41fc84f10e96 0x2254458865d1196 0x22fc1ab8669000e 0x8741d2430789ca)))) (q (q (q (w 0x144c28687d5116a 0x2b74550432d87ee 0xcb427883070e86 0xfe400388950736) (w 0x22c432e88cb07fa 0x22fc17f88170cd2 0x129c38542ff89ca 0x79c183cc9103c6)) (q (w 0x304183432d8182 0xcac1f48894860f 0x19fc2de861f0602 0x1d2c3a187150f1a) (w 0xff41fc850d09e2 0xda43a1850a874b 0x87411187d5112a 0xcb418383a5116a))) (q (q (w 0xfe405a842b1196 0x32ba05ac2ff06f6 0x8761fe83f91d42 0x225445a832b10d1) (w 0x2cc3d981f703f2 0x205c10e81e71512 0x2ce45883f7016a 0x24c2de8de90f65)) (q (w 0x1cc44b284870b56 0xfe409f8c2b0e8e 0x22ec45883ff07f6 0x259461240b585fe) (w 0xfe461581f98e8e 0x87617f88bb07fe 0x7e61ff83f903f1 0x22d4286842b1195)))))))) (q (q (q (q (q (q (q (w 0x2bd461242239a96 0x88c04584870e5e 0x7e427883ff07f6 0x4cc3ea83f907fa) (w 0x2d440b821d024e 0x22ec45880b3115a 0x352059c36305fe 0x2ce17f80b3063a)) (q (w 0x22b473589e5102d 0xfec1fc808b1512 0x4fc68a881683f3 0x17e418e83631162) (w 0xbb445682b108ce 0x1ccc1fd81f9090e 0xe0409383450ed2 0x1dac35c870706fa))) (q (q (w 0x9c41fc83ff0b62 0xbfc45d80b310c6 0xe6c3c888ca8167 0x3441958d65112a) (w 0xb1417f837b0546 0x1dca068c0b3131a 0x16c43b586b91dee 0xfe4068886304e2)) (q (w 0x7e617f88bb07fe 0xe7c44a874d0fa9 0x30aa10ec3910736 0x88e5aa821917b2) (w 0x1f541cc80f91129 0x25440b87b30446 0xfec2438e6b0116 0x1da43a487330722)))) (q (q (q (w 0xffc43182710b62 0x3e617f88bb07f2 0x1c2a111c3f709d1 0x1f5410d89e312ee) (w 0x232c1cd839f112a 0x86e456846b0446 0x74445881891481 0x2d340488c9d195e)) (q (w 0x22543ea87b308fe 0x232c1cd839f043a 0xe441fe83f70446 0x86c40b876b0dae) (w 0x7e415888ad08c2 0xffc13885b101f2 0xbfc45d886307f2 0x2cf2059c0d10166))) (q (q (w 0x28540d580d18542 0x134c1b180b5102e 0x120c065805d04ea 0x3a3400640b58166) (w 0x91c26981db017e 0xfdc065805d04ea 0x22b41bd80b90166 0x225205ac2ff016a)) (q (w 0x10ac19b88cb0736 0x182407085d50c3e 0xdf40b090ff06a2 0x32c13a834503b6) (w 0x1a3c2d8876b0e0e 0x22fc05a886304e2 0xfe417f88bb0166 0x1522059c3ff07ee))))) (q (q (q (q (w 0x232a05ac55d0542 0x10ac45d80f9973a 0x7e61ff83f906ae 0x9c4548820710d5) (w 0x232c3fb8591165e 0x10ac1ad82b31176 0x32c02e834506ae 0x2cc4618895061e)) (q (w 0xfe453e421b8bbe 0x4c43ea421d87fe 0x7cc111c7b3116a 0x7de1fb81f703f6) (w 0x259410e86691175 0x1c343a1852f0e22 0x230c18781f707d2 0x19a40e642a38166))) (q (q (w 0x9c434b88bb0bda 0x79c5dd838d1812 0x2d2483181ab068a 0xfdc1518817182a) (w 0x232c1cd80b31186 0x22c54488ac839b 0x22c409f8caf13f6 0xfec1fc81f70cbe)) (q (w 0x225440b886307fa 0x114c08d82ea8547 0x9c410e876b0d72 0xa8c0d5865d1176) (w 0x230c44a830f039a 0x218c10d88bf0166 0x1dca0e6c42b0237 0x1dac35c87071f52)))) (q (q (q (w 0xffc1fc8271173a 0x86e05988c3061e 0x232c10d83571175 0x46c4318895039a) (w 0x42cc25a85828237 0x25445a87b3046e 0x39ac40b84870942 0x2561fb83fb07f2)) (q (w 0x15740e6c4a11169 0x22c21b8a868437 0xac461b82ed0e16 0x22fc6208cb908ce) (w 0x9c43b5868f0d72 0x232c18e88bb173a 0x1c32f83630a7a 0x2cc46183ff07f2))) (q (q (w 0x46a11bc11b10c6 0x2bd410e42a3800e 0x14f404a88bb0e5e 0x22b415180b31186) (w 0x256431811b046e 0x205c3ea8b7d1169 0x14bc1b485050a1a 0x22c41fe83f909e2)) (q (w 0xff41fc84128237 0x259421580f8843b 0x27cc0938f1d0e8e 0x230c45d83ff07f2) (w 0x2541b188b10166 0x2e744fe811a81f3 0x6ac07c411b9196 0x1d1c4b281f881f3)))))) (q (q (q (q (q (w 0xd8c07c88170a5e 0x35fa07cc0b31186 0xc7404a805d08ce 0xdbc40b40f981f2) (w 0x7e604a852f1856 0x94c2ae81750afd 0x2541fb836300ba 0x8de25088c282eb)) (q (w 0x2cc46181750399 0x46a0bac0f9115a 0xffc1fc821b084a 0x1eca08dc0b31186) (w 0x128445a84a503f2 0x22b405988c30e92 0x22ea0e6c17501f2 0x5d407c88ad0236))) (q (q (w 0xc9400b870a8237 0x2f7c25287b31c6a 0xb146a2821b05f2 0x46c18e805d16ae) (w 0x2e742d888cb04d6 0x3e445681cd0ed2 0x230c1ff83f91176 0x88a07cc0950166)) (q (w 0x32bc1cc80930942 0x4fc0fb874b1d7e 0x2ec44a88170a5e 0xfdc1fc88b100ea) (w 0xb9405988c307fa 0x3e4334809501f2 0x1d604a805d058a 0x19a41e48c930e15)))) (q (q (q (w 0x1d4456842708ce 0x3e404a805d058a 0x128457188b480eb 0x3e403a83568127) (w 0x1d4119887c80eb 0x2ce27788ac812b 0x56c0ef8213079d 0x2cc0cb807510fa)) (q (w 0x21f2059c07510fa 0x1dfa05dc07509de 0x1cc410984870116 0x13c425187470f66) (w 0x22c41fe83fb07f2 0x2ee05d88ad0166 0x143c3ea81490aed 0x22c403a887d0176))) (q (q (w 0x230a059c8b50166 0x154445684a11826 0x1d442bd84ef00ba 0xff41fc84f10e86) (w 0x21f44f78895040e 0x232a05dc09500ea 0x21f405d850d0cc2 0x19b443e40bb80ea)) (q (w 0x2ec45880f980ea 0x2ce45a80b30fee 0x1984458821d1195 0x2ee03a887d0cda) (w 0x22b402e80d5046d 0x25403a887d09de 0x1cbc4e380ba8237 0x22b408d88631cd6))))) (q (q (q (q (w 0x205c1fd83f909de 0x22d403a887d0166 0x21f43358095063a 0x19ac43e40b380ea) (w 0x24c45640bb80ea 0x1d2427884ef0a0a 0xffc1fc8b9d0ed2 0x232c07c88b107fa)) (q (w 0x21f405d88bb0cc2 0xeec1c3409380ea 0x1984059805d0bfe 0x1d443e80bb012a) (w 0x92a03ac0931186 0x2d5c0468f29035a 0x169c18e80938502 0x2ce578827c812b))) (q (q (w 0x12944a780d90f71 0x2ee04584870846 0x3e65ab8f931e51 0x3e471a86210781) (w 0x363c3bb872d0176 0x184c4f7866101fe 0x35942fd86dd0cda 0x169c18e8d7f08b6)) (q (w 0x25416282f90602 0x3e471a8a8c8177 0x446440f40f991a2 0x2bc2118f29212e) (w 0x128465688e10156 0x116c04580bb01f2 0x35fc33686dd18be 0x184c5ab8095058a)))) (q (q (q (w 0x2564f785a7063a 0x7140e382290ee1 0x2ee633805c815f 0x3e60f983991385) (w 0x56407fc0a903c9 0x5262ae84d68237 0x210439f8cb109c5 0x15141ea415b8116)) (q (w 0x10c434d850317f6 0x18520bac05d08ce 0x28343b187771b62 0x235c46d8e570b7e) (w 0x36bc41441c794f2 0x17ec2ff81c7013e 0x54434d8ce50116 0x107401f80330dba))) (q (q (w 0x61c6d68503010e 0x118c04584ed02ea 0x19a418e8d450cda 0x174233905b02b6) (w 0x37a0bac8450806 0x28cc145829f07de 0x2c1434c40df8082 0x22c0a88ce501be)) (q (w 0xbec1a983d0830f 0x36b45fd8087030e 0x57c27d84f90d36 0x416c0ad81750966) (w 0x118c20188450116 0xc746a2866d08ce 0x33920bac05d0cd2 0x22c05d815101be))))))) (q (q (q (q (q (q (w 0xcd40a180d28177 0x339483780e3047a 0xa3206fc0870116 0x5440a1c6dd05f6) (w 0x115405d80df030f 0x2114045850302be 0x15742a1866d08ce 0x21c29f840302e2)) (q (w 0xc746a281750ace 0x2ee02e84630cd2 0xf4a0e3cd271cad 0x8c419f81831426) (w 0x339406f906f01c6 0x113c4c6814302a2 0x2ec27d843108a2 0x159c0b88561010e))) (q (q (w 0x35140ba85430aba 0x22c334831d0cda 0x119c2318403108a 0xa1418e408780ba) (w 0x23436e8cb11afe 0x9b46118d688177 0x19b4145825f053e 0x290c672831d0be2)) (q (w 0x2acc05d8151108a 0xc402e808b010e 0x10c41ac40318cd2 0xd620a1c00f09fa) (w 0x10402480e10972 0x19a418e8b530286 0x290c672800f0062 0x2acc05d8151108a)))) (q (q (q (w 0xc602e808b010e 0x27c4208dab1b39 0x54401882510e7e 0x21140438ab30176) (w 0x1102018c08b00ba 0x1b7427140879566 0x22c39f824b1082 0x17404384671c1a)) (q (w 0x27c42040878062 0x20640468dab10ca 0x22c02e80870032 0x5540d59034810f) (w 0x135a043c031010e 0x410c13640bb801e 0x68422180de8287 0x2a1c01d81510176))) (q (q (w 0xbc0a7808b007a 0x21c018815d02b2 0x18142fa40bb80ba 0x150c0b4415d80ba) (w 0x2ee02e815d0176 0xbc2ae856301bd 0x56401d8151029e 0xc4043803d150e)) (q (w 0x2ec16081a10116 0x1404339417580ba 0x2a1c05d81750d36 0x1740188087007a) (w 0x14042a440bb8116 0x37a0bac0310176 0x53c01781590c0e 0x544045803d150e))))) (q (q (q (q (w 0x2ec59380310076 0x159c2ae808700ba 0x30241e9403182ea 0x3c1bb865f0d2e) (w 0xc601880870176 0xee16481af07a9 0x354a018c05d0062 0x12ec08c403d9512)) (q (w 0x2ee0ac8478810f 0x1f4c3d881f11029 0x423c3eb40df8246 0x640ee41199032) (w 0x2064623887e8247 0x736192815082eb 0x12620eec6ff1659 0x62463341f380ea))) (q (q (w 0xbd40ee41f7972e 0x23e20eec88f0fca 0x7e62a8855d1e72 0xbda07cc12d01f1) (w 0x10ea103c30306d6 0x6400582470bde 0x440d6829b0a9e 0x10ec1ab85968427)) (q (w 0x6400582470426 0x84e00881ad0536 0x86e0d6834f07ea 0x153c1ea8bfb0d2d) (w 0x86e0d6810b0436 0x876544862b1655 0x6b4111c83b08ed 0xe640ee42298426)))) (q (q (q (w 0x1a0c3e18f490fca 0x229c47c90bb0946 0x8ec003856711ca 0xb042a884e700de) (w 0x84c0d68b3d1582 0xd14447822911b6 0x4400c8cab01fa 0xd3c10d810b0016)) (q (w 0x64008902311d6 0x1be0d683d50016 0x416c273865f1811 0x6b41e9821b00de) (w 0xef41db890680df 0x42e13881a281fb 0x68e785892b188d 0x7762c284c50b05))) (q (q (w 0x1ab2109c075056d 0x1d4357421b80ea 0x8de03a85568453 0x1c8211dc0750811) (w 0x1d4391423d80ea 0x94e03a86a08497 0x9ca135c0750d49 0x1d4718427380ea)) (q (w 0xa8e03a8e70851b 0x3b2a159c0751dd1 0x1d40c742b780ea 0xbde03a884c831f) (w 0x1f6a17dc0750e31 0x1d414c42ff80ea 0xc1e03a84ac8533 0xeb2192c075092d)))))) (q (q (q (q (q (w 0x1d402a432b80ea 0x1d603a80c880ab 0x2b82064c06f0eb9 0xdc246432d82b2) (w 0x72c07a4037807e 0x1ee008807a81eb 0x15207ac0f50645 0x3f2481e40558b32)) (q (w 0xc8e32f873a8397 0x19219bc50f19f9 0x159c64e40658022 0x2dc234854b0aba) (w 0x152a19fc6a3014e 0x1721a9c55d08d2 0xc4421a831d1882 0x2d7c40f431188d2))) (q (q (w 0x41f45778db9173e 0xfb466c84510856 0x8c1a9833f0116 0x2dc277800902ce) (w 0xc4400884470d46 0x5c42a784db0962 0x11a42a58567002a 0x159c003823f0916)) (q (w 0xd4c35180b7014e 0x1c4234854b0622 0x29e1a4838280e3 0x9440388ead2099) (w 0x2f4a05bcc7500e2 0x13ac1e841678736 0x19841e0423f8502 0x8cc17c823f0c42)))) (q (q (q (w 0xa044f780ab058a 0x15ea055c2810dba 0x1d0c4d184f31b9a 0x63a11fc70d0e26) (w 0x1640b680ed003e 0x237c1cf87d8803f 0x94e12986a8831f 0xa067048467016d)) (q (w 0x2e5a162c40b1051 0x62481e85511676 0x26d429e899f119a 0x2124334865d15b6) (w 0x101462d80770e7e 0x19ac41a824d0806 0xcfe03b90828623 0x2a1c1a4cc5b036d))) (q (q (w 0x5442018401080a 0x9444ca43538116 0xcfc420435b8806 0xd6e1ad833f8eba) (w 0x1adc39f82fd03a1 0x316c05b81890342 0x9c417684770de6 0x20d402e835b06a6)) (q (w 0xc443a784050562 0xd4e126840302a2 0x212420786611199 0x934188835300ee) (w 0x32c1e68ada86a7 0xd221b7c24d06b7 0x120c1a4c403080a 0x75407b86de874b))))) (q (q (q (q (w 0x33e439f813f2196 0x1d2435b8729074a 0xb8407240f78846 0x6dc0c98c770442) (w 0x1dcc17683010116 0x396138876b0d72 0x267c79880f70ec1 0x17c407285df06c6)) (q (w 0x8cc41a848306de 0x5441a982510806 0xac412683110e9e 0x1bcc1a482ec81cb) (w 0x20d413882b101ca 0x544188874f0466 0x39612683530906 0x3de21184c902e9))) (q (q (w 0x1adc07b8363133d 0xbb437786f3138e 0x20d4138873f036e 0x316c424848302a2) (w 0x8cc20282b101ca 0x1d3c1a9824d0806 0x3961268a370622 0x394126808d06b5)) (q (w 0x3de4dd83e8811b 0x5d60a780470e79 0x398c0f38beb1a09 0x18620c9c1f50aea) (w 0x6de7308bcf13f2 0x9946fb8edd0f15 0x64c0db819303ce 0x3d20c9c20103ce)))) (q (q (q (w 0x8042ba81e7036e 0x7560589008836f 0x99600d86c11501 0x79c659821503aa) (w 0x2a1c08041d58416 0xb866c5873f086e 0x14b4261819b15cd 0xb82188c193036e)) (q (w 0x15d4731831100e2 0x64c0db81d503ea 0x398c7ff8dc48327 0x79c0dbcfe907e2) (w 0x7560c981f50aea 0x3984659821504c9 0x6440f0421583ce 0x75410a80b1179e))) (q (q (w 0x646100820b03ce 0x360c7f98ee51cc9 0x12047fd41d583ce 0x360c0ea90891ffe) (w 0x1ef20eac1e70326 0x42246aa892f2122 0x64c0ea8e610322 0x64c0db81e70416)) (q (w 0x2942ba81e703ea 0x2243ee40a58aea 0x64e659849c8323 0xb74031818100c9) (w 0x65c6fb81df03c2 0x1eea031c0a503ce 0x18c3ff81fd0676 0x18e052819103ce))))))))) (q (q (q (q (q (q (q (q (w 0x34545708adb2119 0x6ac196808d0356 0x27e40d581e11ac6 0x1ed2031c1e700c6) (w 0xfca032c81903e2 0x35241f8418183ce 0x5400c8269011a 0x6fa0cbc173001e)) (q (w 0x21220dbc079041e 0x39747cf81b71b92 0x21ca0dfc32f066a 0x2c4f781a106da) (w 0xcd40cb81bf06c6 0x2940f38181065e 0x14746c68b408303 0x1fe426041979b2a))) (q (q (w 0x18c07a819703d2 0x65e0c080a50322 0x2d020dfc51d1b29 0x60407a81bf032e) (w 0x15b426340f580c6 0x2940c8806503ce 0x18c07a8e6305de 0x18c07a8e630b06)) (q (w 0x79c842806383ce 0x33cc7ff874080cb 0x3d66428062814b 0xf420c0cfdb00c5) (w 0x64619784d902c2 0x6da0cbc14f16d5 0x4740cb825b033a 0x79c0528191076e)))) (q (q (q (w 0x18c0c0832f01ea 0x5c1a78026814b 0x3d403180a50332 0x3972013c181065e) (w 0x29677a8d2503de 0x18c0f383bd190e 0x3ff207ac02700ca 0x29207ac0f503ce)) (q (w 0x19403180f5190a 0x79c1f84027804e 0x9e0318027076e 0x29603180650b42) (w 0x5400c82051031 0x12c00640f5801e 0x10fa025c14f0912 0x3274031814500f6))) (q (q (w 0x10fa03dc065004e 0x47664e819f0336 0x1340198a3101c1 0x12c041815f02fe) (w 0x70c0e4811d029e 0x3d464e806303ce 0xce0528065004e 0x12e292814f1a7d)) (q (w 0xfcc21f8ed10599 0x5fc22885030986 0x12c03d811d09c2 0x79c11685650a4a) (w 0x9c07a8c9d00c6 0x26aa019c03300ca 0x268406984291422 0x18c64e80a50066))))) (q (q (q (q (w 0x9e032802703ce 0x27bc046826d07a1 0x320c1de8d7c8067 0xca025c0fb002e) (w 0x1aac4cd806912ee 0x346fb81648067 0x12c01980c70912 0x1aac4cd80690296)) (q (w 0xc8a032c9ab0067 0x24bc2b883f31a06 0x194019821104ba 0x79c03180271902) (w 0x21b44d8403386c6 0x1ef46fb807d01fa 0x19664089d30ef2 0x19472f85cd14d5))) (q (q (w 0xcc4e98d170096 0x1aac4cd80690296 0x79c03180271902 0x9e03181e71896) (w 0x15da019c52101b5 0x9c05486cb02b2 0x77c01680330097 0x12a019c1e702b2)) (q (w 0x79c019873d0a42 0x79c0f1802d02b2 0x15040ef403382b2 0x12e0ac85030b02) (w 0x79c2c1800f0969 0x38dc02580271c6e 0x9c0f380a90072 0x7f43fa40338066)))) (q (q (q (w 0x78a025d0650f62 0xce0ac81e70066 0x61422c865f0525 0x1494336843102ea) (w 0x25e40a7822d008e 0x9c0f38d07212e 0x1612031c033001e 0x3c0f38063096a)) (q (w 0x425a032cb8b00c7 0xcc03280270342 0x79c0af8081038a 0x25e484b8063001e) (w 0x9c01980651a0e 0x342188a4480c7 0x3c040807f01c2 0xa9433683c4801b))) (q (q (w 0x47c00680e90cbe 0x18c0ba817f030a 0x425c4bc814f008e 0x9c0f380651a0e) (w 0x40e447a400d8066 0x41ac0b980de8067 0x9c025808880c7 0x32d42908a348097)) (q (w 0x225c3da82090112 0x23e2032c027002a 0x4640314069858a 0xebc0ce8f8a80c7) (w 0x340f3807f0df2 0x9c4bc90971a0e 0x9c31c909680f7 0x401c009804f1f2a)))))) (q (q (q (q (q (w 0x425c68381e7033a 0x4e03d802712f2 0x5c0278b210871 0x4c1d78199200e) (w 0x425c683800d03ce 0x4e03d802712f2 0x38400b834f010d 0x51408b8b87009e)) (q (w 0xebc0af81eb0332 0x1ec00980790102 0x341c84b89790246 0x4e006802703ce) (w 0x4c01380630b1e 0x5e19888a68027 0x9641048aad1c99 0x6c063825b04ae))) (q (q (w 0x27e441c814d00ca 0x3401381e70026 0x37942af838e8037 0x9c41c801b0b1e) (w 0x4c0f389f9001a 0x52c0ee804a8037 0x540d38b2503be 0x6e0f380130036)) (q (w 0x85c74e90711969 0x27e400d89db1072 0x3401381e70026 0x12c2c7838e8097) (w 0x9c00d89db1072 0x79c00989f9001a 0xcec0e581de8037 0x79c17186cb0296)))) (q (q (q (w 0x6c009800d004e 0x64c1068288801b 0x3451781211c6e 0x79c01380130036) (w 0x11cc11d8784801b 0x19fc08981110896 0x5ac0b6857b14ee 0x26dc36389a30f1a)) (q (w 0x1741a2837f0e0a 0x4e28a839f0196 0x54200dc32102a1 0x30c1c140278576) (w 0x1d42025c2711e62 0x13e59686270762 0x542031cf4b111d 0x6cc2bd406598ce))) (q (q (w 0x1b243a8816b003e 0x28143a587430dae 0x7e1cf8b4b16c6 0x1acc4e3816709e5) (w 0x2540a840799286 0x1f6047815080f7 0x1b1c35b870d0531 0x2066bf815080ff)) (q (w 0x20e0fb892b011d 0x3162043c3210361 0x90c17640898436 0x3ce446f408f848a) (w 0x3c4462340958942 0x16642cd8614814b 0x30e1b487d28153 0xa02069c1710501))))) (q (q (q (q (w 0x12c410e40db8aa2 0x3ce404a892081d3 0x3d609d81d2812b 0x3ee12182e710a5) (w 0xc3c57583730fc9 0xb5414e40fd82a2 0xe841d183e31b1e 0x44e1d983aa8223)) (q (w 0x23d43f081310f7d 0x26342278386823b 0x36c79c411f8bfe 0x34e82480d281b7) (w 0x34a091c50d16f1 0x2e7a069c4670bfe 0x311a09dc1cf0312 0x1ac54441459d42))) (q (q (w 0x11245d58d2a8297 0xbea0a6c5671c2e 0xfa20a7c6b9011e 0x3d20b2c3970632) (w 0x2b444b6409d813a 0x59e3058c1681eb 0x36c286895b0275 0x41a446f40db88ce)) (q (w 0x5ae2b382fc8277 0x5b62498c7318dd 0x2b9a0b9c4a11cad 0xd7c17b40e981d2) (w 0x9c404d83830702 0x73c0e9805980b2 0x15fa0bac6d70e0e 0x1af20bfc55d069a)))) (q (q (q (w 0x111a050c0a104d6 0x60600881a908da 0x6163a587070215 0x3c00a808d0089) (w 0x4ac52b40458032 0x4ae3ec818f0266 0xa2a0c7c3631851 0xb94147419185ca)) (q (w 0x2fe05f81508327 0x5420cbc28502a1 0xb94063419984f6 0x66e17c8150818f) (w 0xb2a0cec32702a1 0xb9419e419f85ca 0x6a61618150834f 0x542060c0c102a1))) (q (q (w 0x2c640a841b19962 0x6de68f81508367 0x5420dfc9f302a1 0x36140a841c59bf6) (w 0x72e68e81508393 0x3f720e7cf3702a1 0x3d9c0a841d385ca 0x7761f5815083ab)) (q (w 0x2fe20f1c2e5214d 0xb946f741e985ca 0x7be1da815083d7 0x5420f8c31b02a1) (w 0xe240a841f5933a 0x7f66b2815083ef 0x54206ac0d502a1 0x109c0a8420195da))))))) (q (q (q (q (q (q (w 0x82634a8150840b 0x542105c4eb02a1 0x14640a8420f8a3e 0x85626e81508423) (w 0x54210bc4d302a1 0xb941b0421d98ca 0x160028150845b 0xb6205cc0b902a1)) (q (w 0xc7c0a8423b85ca 0x99617282d68487 0x542134c28302a1 0x21c0a8426ba14a) (w 0x24e0498150810f 0x542072c2e501c9 0x20c0a840ab8156 0x3f617280fc8107))) (q (q (w 0x2120a8c16d02a1 0x1fbc0f04085801a 0x5b600681e703be 0x2c6058811f0921) (w 0x3ae0f380eb0211 0x30a08fc16f0211 0x6ec2bf40c3a08e 0x37c55b906a84f7)) (q (w 0x6ee07585330376 0x6ec07585330231 0x17fc66e822681d7 0x15208cc0450e3a) (w 0x4cc03c40558a0e 0x89e10c8cca8377 0x2de05b8c4302e1 0x12120d2c1a5037d)))) (q (q (q (w 0x45c13e42818bf6 0x159c81b81c309be 0xad41818772822f 0x7140d281b08387) (w 0x6960d980c100e2 0x2de0228467016d 0x33d20d9cd3b1959 0x16f482e41c59cda)) (q (w 0x8f611e8c5884fb 0x48465b8b1d209d 0x50a141c1e71c6e 0xf4408381438a86) (w 0xc742fc810787aa 0xd8c00342859e3e 0xfc5438d528513 0x2274035910b030e))) (q (q (w 0xfe1428f1f0512 0x390413481cf1aa5 0xfc4f788ab113a 0x128436a403f9e3e) (w 0x192432381f2830f 0x250c3bd8e2d0dd6 0x234403e870f0e22 0x236c46f883f11a6)) (q (w 0xc740fe85fb1f62 0xc040188940839f 0x20c0c481cb0046 0x223c41483bf07aa) (w 0xc920f9c3e11e3e 0x250c17f8e2d0c8e 0x1c3438780310d9a 0x1b54041807d0046))))) (q (q (q (q (w 0x207c47888470ffe 0xf8484b84a1110a 0x119c0f981cf2126 0xc7462f90970bf2) (w 0x37cc01f83e11e3e 0x317c233909703e6 0xf8478f831d0bf2 0x2fc128407d807e)) (q (w 0x119c0a883410102 0x233a0a8cf1f0172 0x220440d808306c6 0x73e0a883e110ce) (w 0x20a41df808311d5 0x7ce1f0888f06c6 0x1b541b180830045 0x12841f08885103e))) (q (q (w 0x317c84b81cf03e6 0x1f401f83e11e3e 0x37cc03d81f6807f 0x3c7c18e85f908ce) (w 0xfc119803f03ee 0xc741198150807f 0xf5203ec4670102 0x10aa041cc930286)) (q (w 0xfc330803f050a 0x40dc5fd869c807f 0x6845bd8c230ace 0x2dec2b383168287) (w 0x73e01f805c82a3 0x40dc3a282ab0d3d 0x6846118567135a 0x26b43d682d283e7)))) (q (q (q (w 0x32c04683cd017e 0x6a40e7803f022a 0x91c14d843a83fb 0x377c108826984d6) (w 0x6a401384570902 0x32b40e6821c84d7 0x45413a808d0902 0xfc0d481fd004e)) (q (w 0x85405f8a68804f 0x45406581fd848e 0x1c401381cf007e 0x8760e78362842b) (w 0x341470883e71e4d 0x8c065834518a6 0x1b5470884ce850b 0x8c0658345050a))) (q (q (w 0xfc10e80070856 0x9e10a8027039e 0x1c08481f318bd 0x9c0e7803f001a) (w 0x1c0a1810883e7 0x7ce0f98027001a 0x42210ac00d000d 0x9c0f9821518be)) (q (w 0xfc04c81cf0856 0xfe0ce8210804f 0x20b448b86fd11bd 0x8c34489d90a1a) (w 0x1eb442a80e0833b 0x3c7c06540bf817e 0x7ce78f805c839f 0x91c0ee803f01a1)))))) (q (q (q (q (q (w 0x6a40e783cd03e6 0x35201fc0271e3e 0x4002068c027063a 0x147ef8ba704ce) (w 0x5840cd8bbf0332 0xf4411a82f3042e 0xfc013808701a2 0x6da068c05d010f)) (q (w 0x3440658235042e 0xfe013803f010e 0x1064105831d0125 0xf42043cf1f144e) (w 0x21c0e5801b0836 0x21e04c8f1f03aa 0xab2013c03f004e 0x90201fc0270666))) (q (q (w 0x72410781cd206e 0x10ec11a824703de 0x6fc799826b02c6 0x30403883d503ea) (w 0xfc0d580650b2e 0x7c459e4093804e 0x6ac06582750542 0x9c01f81ab00ca)) (q (w 0x3bc1b4403f8126 0x1ec19480048127 0x7dc72088f50132 0x8240d581a5010e) (w 0xb8a002c03f004e 0x6ac032403f8506 0x11f40024027804e 0xc5c2a54005804e)))) (q (q (q (w 0x7cc1ea40278aba 0x156413c854880f7 0xd8c05f8268810f 0x1c403e83d50b2e) (w 0x289a05fc005010e 0x9a2060c005016a 0x3042cb83d50352 0x30406540d180f6)) (q (w 0x2459e82a100f6 0x1ec05f80c101a2 0x2fe06e826c80f7 0xab2060c1310f51) (w 0x17e42a1800509ae 0x7cc03d805d063a 0x1f43d1807a81a3 0x6b40fe83d081ab))) (q (q (w 0x35405c80d100f6 0xf440218b2e8173 0x10e03d8f1f000a 0x1a6c1558b950b25) (w 0x32c06ac55d165e 0x1406880b90086 0x2b605680de8087 0x3c7c51380830bf1)) (q (w 0x9ea041c31d00ba 0x3c7c2fc8cdf0a86 0xc74021800500ba 0x10e021842b0106) (w 0x22aa041c737111d 0x37ac4a040b98186 0x7b43308e0506e6 0x20e40d880c50602))))) (q (q (q (q (w 0x56c12c825b04ae 0x6b40d781cb0e7e 0x1405589ef0342 0x62403e8f1f0086) (w 0x16021809900ca 0x1600281ab00f5 0xd5a021c09d04a5 0x2212032c00503e6)) (q (w 0x1941ea407b8a56 0x2767be83e480fb 0xce2055c39b0149 0x30e22d854715e2) (w 0x6b40d782510101 0x14102807d08ce 0x93c1e8408180ca 0x1f40d781ad00ca))) (q (q (w 0x151c2f4869a818b 0x19a4656855d0166 0x110c1a182a90b76 0x1f40e581ad0a7a) (w 0x65c88580390486 0x204062800500ca 0xa42cf403980ba 0x6c014ca970bfe)) (q (w 0xe4100807d0396 0xd5c02e800500ca 0x16002866b000a 0xb6c0cf85ed186d) (w 0x197c008800506f2 0xf541e9800704da 0x271c0ce807a8037 0xde201cc0230d66)))) (q (q (q (w 0x11c461b8ae717f6 0x21ea032c3d304da 0x34348238815195e 0x19402e407b8046) (w 0xba43b981c680cb 0xf5203ec30f05ce 0xdcc673406580ca 0x21ec13890b70fa6)) (q (w 0x129408e4081800a 0x395c13884a1018b 0xc3c18a839b20b2 0x2b8c44240d1800a) (w 0xb4465d8e9a81bb 0x4b402987d281bf 0x22c2a5897102e2 0x1423b8a8908ce))) (q (q (w 0x197c011411d80ba 0x25c40adc13f025b 0x34ac08e8d0d032f 0x17403282b10582) (w 0x21ec4518271102a 0x21ea08ec0050036 0x197c03d415b82b6 0x1b4435983830c5e)) (q (w 0x32e444c815b1e8a 0x228c43d8271023a 0x6c18e8005102a 0x1f6208ec05d00ca) (w 0x27c54485f70a6a 0x197c0118c470116 0x1bcc35b8bbb01c2 0x2c9c13887730382)))))))) (q (q (q (q (q (q (w 0x1f820adc005061e 0x152c18a817100a6 0x11dc54484670116 0x634021417180ba) (w 0x260c1c983dd0316 0x5e440286b714ca 0x235c0a886f3013e 0x212c47f817100fa)) (q (w 0xb04240829102b6 0x174032801b0562 0xf54002811d061e 0x2a240458c108087) (w 0x56e02e800507ea 0x954011813d0435 0x63407883dd0cbe 0x260c77687f306ce))) (q (q (w 0x376c0a8817914ca 0x305c148815b1102 0x17403282b10582 0x20cc002811d061e) (w 0x3720a8c043110e 0x54465c88810942 0x17418e804303fe 0x206c22d81c48087)) (q (w 0x8c57388e50a9e 0x3843e5865f00a6 0x1ccc3868bbb16fe 0x1dcc69286f312a2) (w 0x2c9c03282b10582 0x209408e830f00ba 0x10e00280431026 0x1c34316876314f9)))) (q (q (q (w 0x14e138896f071a 0xe643e5813119ed 0x3394011886f00a6 0x10c1ea40dd8062) (w 0x382425781968087 0x19415882c901ca 0x1bc857888f1052 0x1741ea8043000a)) (q (w 0xd1c1c9837c8087 0x425c08b8d06823b 0x10c00681e701d6 0xde200dc01b00ca) (w 0x19602e80438bfe 0x2a5c2ff8f610901 0xc74032805d050e 0x16f4130401b8036))) (q (q (w 0x1a32032d05d0fc2 0x365c32a85fb1982 0x221c41981111126 0x4d405340eb8722) (w 0x4d62d68da8814f 0x53c18a878100c9 0x8ac6cb88a30bf6 0x19648988ff000a)) (q (w 0x12409380d90081 0x23477681d30862 0xac416483ef01c2 0x29341bb834f0a2e) (w 0x1400383d307aa 0x32e40684049964e 0x1c344a882e90562 0x124451839b12de))))) (q (q (q (q (w 0x97c0c88065122e 0x235a032c913000a 0x14045809f1512 0x54409a806482a3) (w 0x29341f74065904a 0x244c18788a302a3 0x14032830118a2 0x56e09a805c80cb)) (q (w 0x2ad20b8c0250009 0x9c0c3417988ce 0x24840bc83d51f62 0x5c41f4839b0cbe) (w 0x1c34011837701c2 0x285c0248951027e 0x141388b2705d6 0xa9c2fb417180ba))) (q (q (w 0x4c44688f8710ce 0x236c44c81c10fb2 0x2a2401180070f6e 0x22c018809f0122) (w 0x97c0c88b2702e2 0x5c6002827100ba 0x20b41b880f31b1d 0x3ce414822b07a6)) (q (w 0x365c13085fb04f9 0x41645bf83650f96 0x1c343bb80f3102a 0x1413882eb12a2) (w 0x38f45ef40f39052 0x21bc40a805306ca 0x2a2401180071036 0x20a4079808b0062)))) (q (q (q (w 0x194002815b02e2 0x14e18e801b00ba 0x8a079cc5100b9 0x56e0748b2b0716) (w 0x2f7c0a9898b19c2 0x152c2b0815a82a7 0x4c4671415b88ce 0x56c44c808114e2)) (q (w 0x54449388a702a6 0xaf2040c0050602 0x1432f8023027e 0x31044b5808c82a7) (w 0x9fc3ae408d9972 0xadc292805100ae 0x236c07c89c30fca 0x8c1bb80e1011a))) (q (q (w 0x176449083bf0156 0x241403786a902a6 0xc3c184830310a6 0x9c412f835d0102) (w 0x5444938b2700ca 0x342a028c0050602 0x144045809f1512 0x6c02e80f302a2)) (q (w 0x14c1808005063a 0x5446288d1a80a3 0x14029830100a2 0x122028c05d0036) (w 0x12602e80070062 0x3c40c683dd04e5 0x260c5328eed0fe6 0x32e423382b116f6)))))) (q (q (q (q (q (w 0x15745fb4053910e 0x384c442405797be 0x224c6c885fb18a6 0x15e447888100ae) (w 0x14c4fb80eb20b1 0xd740a7878100ae 0x376a029c88f110e 0x1402bc08b1512)) (q (w 0x124029887a80cb 0x7fc347805d000a 0xc3c0a8887a8093 0x223c03280490602) (w 0x1444458813026a 0x97c0c8831d00ba 0xf5a024c0050036 0x152c821869b0bda))) (q (q (w 0x174024801b02d6 0x12602584f68037 0x119c65c8a4301c9 0x312a025ca83035a) (w 0xdd464c40518462 0x140c180869907de 0x10dc4c18035096e 0x1c32f80310096)) (q (w 0x32e407282b10312 0x392025c1af035a 0x6bc0d68cb91c12 0x24da032c31d000a) (w 0x18a453b85051b2a 0x406402887e10206 0x244c46b880514b6 0x744368894309da)))) (q (q (q (w 0x146003865f0062 0xc0415880bf07a1 0x142040c2eb05da 0x1bc47d9808104e2) (w 0x1c01881d10da6 0x6840c4831d000a 0x17ca028c065035a 0x3441c983dd0502)) (q (w 0x25bc73f830f0562 0x244c451880500fa 0x1b4c378877b000a 0x193a03ec6cd0e1a) (w 0x18bc03d84f7061e 0x1f413882c705d6 0x1940d0800502f6 0x4fc18e8fb300a2))) (q (q (w 0x1b4c37886d1138e 0x6c0c48023172e 0x47405382a280f7 0x20fc73f830f02ca) (w 0x12bc6868e5711a6 0x1c3403d809f0136 0x1b4c36686b30de2 0x140118b970da2)) (q (w 0x3ecc02880650312 0x140a03dc31d0036 0x42643f2812702be 0x1445383bf01f2) (w 0x2341878024811b 0x197c6858e6b083a 0xac42fc845b0a8a 0x1f413882eb05da))))) (q (q (w 0x1b4c3788731011e 0x2d4c03d803103a2 0x1940d08189000a 0xc7400d8fb300a2) (w 0x196704873e80a3 0xfc203dc1af035a 0x16fc63483911a52 0x1f432f882c80fb)) (q (w 0x20a435c807b1036 0xc40d68fb30102 0x9c400d831d000e 0x1ee0028051104a) (w 0x59417380df1cfd 0x7d861e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15704932439),(2,1589294),(3,1753281),(6,1761313),(9,4746383458970722347661785047441430),(11,8855301933930013384768),(13,8486376072300266209395),(15,164712784264250576267646060376872479563798),(16,86743637538542289527496718),(17,14362787926),(18,118210385412143),(19,123708883951770),(20,1085496714356670632),(21,15101149338),(24,14429347855),(25,8486511185786645037089),(27,113813010833543),(28,4694644462618530410717177262384846941316333599),(29,1925259),(30,8855495606855663362112),(31,554655172791416352246323486753),(33,1117025214511087731),(34,1925315),(36,487341180215767187237750970763050597343254),(37,39050656735604995047655813909940797471),(39,20106906153539448682002546451022028822),(40,4766935767915831402338369633779743),(41,1471371587754376313799215492387991764305907651193983983630),(42,33853797202363193859080249),(43,8670789456640713547791),(44,6287829258592844106737360927113231),(46,1917043),(48,891799597302013967),(49,4766816903606580938415215902900256),(50,8670902046637572571166),(52,8855446067260836151329),(53,1058451475145834560),(55,16107331696),(56,1695883),(58,1072086299564918101250582765585),(59,1843395),(60,1042382087327481035551121268758),(61,4766935767916237338818025827524640),(62,3568530311641635819797157393001582385713922080),(63,4784070647042639330752900292227786498428289034),(65,7626800101776549271042559341690934),(66,704545),(67,123709353574514),(68,2028401908288117789427740214116358),(73,36574212292842992492085273),(74,871584749913088770774127009824),(76,1917111),(78,215421214094086426219935694879),(80,193128923104871765245213884422),(82,26296202859673312393682958),(84,202317723639856),(85,299607786041963093164753674254),(86,8301899611169709293601),(87,606658629444567784278776234124),(88,74962293205222906997760145),(89,1013427578063700083),(90,123707071873138),(91,129208120107142),(92,56829527426903962384450532925260693559),(93,968387730009702535),(96,8301908618368694599696),(97,1013430876799656011),(98,69520392473504616280612888),(99,7600707155339020124207),(100,131950657454192),(101,1917106),(102,512550096377762540878668447766),(105,132506923425986),(106,1053966021688713330),(109,581894384839842749094849404950),(110,1471367844483062391823111058424232162542313634981291999247),(112,116561924391106),(116,71032029548008154830471199),(118,708186330525489717430808944659),(119,103669853657478479409840153),(121,16174678131),(122,66495089511375361496399886),(123,36574286084320138245832736),(125,11142914320168420458531),(126,8855450501034159759384),(127,716157013214765191),(128,1917143),(131,111612645425267),(132,105563720744993),(133,93696215596118192817561625),(134,113643491678320666228826199),(135,26296165943667166837727246),(136,61146942257474661218891827075759939618),(137,74962293205220157346357362),(138,15705063571),(139,7895927125810066169971),(140,136905372819682),(141,968361341395017863),(143,8301908637060728823841),(144,1008911879848075288),(145,596758430023459518457370312736),(148,16175161437),(149,4605615709386669192257265234823796636101754935),(150,16711598166),(152,123708078497937),(157,9150512885652033036366),(161,136353267671197),(162,86446867004453584793501727),(164,129207717519554),(165,1058459724771377216),(166,8892389095004089237568),(167,1072086299564922611997035716622),(174,13758709875),(175,977399330331181209),(176,98968060395688),(177,14161666199),(179,8892398096707329785910),(180,129207046324394),(182,6715330999843625779233),(183,123708078530713),(185,69520835506116806979215399),(186,1072090532207275337998464704534),(187,12214255649),(189,247723820377620494),(190,8265105228602035347534),(191,9150670557277851402392),(192,1058463570847686771),(194,103669853607938883508887577),(199,8671005661868689211506),(200,1035927981128998959),(201,1035927981061619759),(206,56829527426906984994210541569772888146),(207,1053936882281431087),(209,299607786041985620508739362830),(211,7084346956007787855919),(217,8855446074957484990599),(218,113812943544455),(220,6715330995445109481526),(221,1042382087327481035551121268761),(222,1013429226861772953),(225,91277847448042775972798509),(235,12987503189936136970272),(236,67707446668608470952304655),(237,16174653495),(241,8633846428353745231919),(244,7084346955458032042031),(245,1053956123802296367),(252,106394327558604793578184736),(255,119309226369078),(257,1085490670330953761),(259,19442231328228242143259605249863049250),(265,264949393471234821048244518918),(269,1823976541990764550),(273,113809789444211),(275,64684246689392452439253131),(276,1841990940500246534),(278,74962293205202012048613423),(279,14430134386),(281,1499250),(283,3689767695691845009436),(285,70728469887029035943395375),(286,2028448957264014182868043046445090),(287,97021979058146242017361942),(291,873796743262683250),(292,194621209395299),(293,1837523629186318408),(294,873792345753075846),(296,124804368777350),(306,932339691537219631),(310,819754100241612915),(313,255045873156951779398740230154),(314,1917109),(315,10847144912192706764806),(316,14295916658),(317,1121520017038999746),(323,132506923581613),(324,1581170),(326,15089589791726120427526),(336,14161436786),(342,1117019165787865203),(345,14942074387581001416719),(348,1342130966025822218),(361,918844288166740082),(367,5030631862445970836595770831593519),(369,1008911880117485601),(371,11142342363015744405542),(376,195611150781995882031524077590),(378,8855256894083166822423),(379,4206091864025759563782),(381,8782530966035846037480816169443342),(387,30226687643573136355033104),(389,1013429226190348403),(393,67707963330589666195898401),(398,15436898419),(405,8782530970267713599941270992846879),(411,31133418915283602346598425),(415,8855365004116005830790),(416,13557194866),(421,9150593972440189042721),(422,9150670557277314531480),(424,1745010),(426,2398328957002448101393),(427,1892466),(428,115462278545602),(433,1761394),(434,9150449851754554531870),(438,833265996957630579),(443,118211795763354),(444,136355281010803),(450,9150666047630171045977),(454,279794095989347741577211330592),(462,115462144278682),(467,14765154418),(468,129207717453971),(476,100067639115891),(479,9150666030035837517881),(483,1117025214175748296),(492,2332724718724998253256490438705158),(493,136355616964813),(495,30225396227354094496661532),(518,873782999367336050),(522,129206979240051),(523,71636418373601597629653014),(525,100617327837352),(527,1103481976277581939),(533,2039922),(534,1085497268072325314),(537,16442933362),(542,1035947225669820618),(546,8265069173412978876431),(547,963881381267652723),(548,14765432946),(562,41210936217151951820151936521968410656),(565,129206509101195),(567,1053955576194228362),(568,950359589014364275),(571,115462613713011),(572,932332544376094855),(573,111611974221965),(576,98967590625448),(578,61146921975065661993044060364001869858),(583,9150670554528199803074),(591,103367622153040725921095702),(595,13892771975),(599,8855364983772758269967),(606,1085466478256726161),(607,918844288166781075),(616,123708078547097),(618,299615645498780756036223762457),(631,1695927),(639,1058469622054404249),(645,124528251295933721028591641),(653,132506923507906),(657,72846082657523057020125360),(659,66495384587222947348234278),(660,13097638680886774136866),(668,1117015867454570648),(670,1892545),(700,129206509035667),(727,108202698242195238399959087),(745,123709823836313),(769,36574175471421784959868953),(807,8855473096552094556231),(851,7637861873705840361526),(852,14315123789751604543522),(857,3449143),(858,31435871654542306642878486),(859,3514655),(860,3547439),(866,3449113),(869,1008911880117420065),(870,3383583),(874,9150593972441799458873),(875,3547423),(876,14794739135668052885538),(880,26844479594),(882,3186983),(884,3186987),(885,911198830801286066893874798640),(886,2271889873847502041422045460684834),(888,3481903),(891,1013396787845799966),(906,3547457),(917,257522661221303457866307723295),(918,3383631),(921,3514703),(927,711649014735487006),(929,3383639),(932,3514711),(939,3023201),(942,1080944184179867760),(947,7852630109),(953,11142297321521979711530),(954,1116972981198831736),(957,3481969),(958,927825095786635288),(963,1916979),(968,2040035),(992,9150296712869919252510),(1016,824246703410593939),(1052,864771402066083904),(1060,1008886590141939808),(1064,4464630027627306311705),(1068,23879015370781403396653070),(1075,9150512907648506642489),(1079,8486430102296889712670),(1084,111611974123661),(1138,15101214874),(1171,1080969473349263407),(1172,11142342353119804121105),(1178,9150621011627119288416),(1183,2941215),(1184,19647110820264355939172366),(1185,3449209),(1191,1843360),(1192,3383599),(1199,1400672816600907808),(1200,36573843430029008950460454),(1207,11806425149669892284448),(1208,14206428078128464511811598),(1210,13892116495),(1212,1008911880251637793),(1215,11437526296992653131814),(1217,14508844018487257410519054),(1221,121508920557632),(1227,19647258394216945615552526),(1233,3514721),(1235,1261619),(1238,13893214362),(1242,1802435),(1243,3383607),(1244,36574286156372784414244886),(1246,2629943),(1247,19647073926779507122053142),(1249,195611453197918226425913270294),(1251,3449175),(1252,2810143),(1260,9150593984536427307062),(1266,10671538318),(1271,1581239),(1276,118208238706835),(1287,19647110820264355939139598),(1289,116560246309013),(1291,14508844000472858901004302),(1310,15771844747),(1324,16175169585),(1334,36573843362457421347078166),(1336,1116998270905163831),(1342,13208332681418425950255),(1348,15772278926),(1352,36572404367797585294180384),(1363,1116999922856960055),(1373,279794095952431733781381193750),(1384,1802349),(1385,132506990731465),(1393,1843416),(1399,963870386419859479),(1402,3449191),(1408,118208171499662),(1427,15772262554),(1428,15705161875),(1432,19647110851799450076315670),(1433,6715263390866586460175),(1436,26599578134303431016529942),(1438,1053957775351300234),(1441,16926990841650492131688462),(1442,299615645461891771489036132384),(1445,12618009843414642122777),(1454,16926990841650492131721238),(1460,12618036865563303231567),(1468,72846488039968136470396960),(1472,13893156879),(1478,15101296729),(1483,10551929453568162258970),(1487,61056435924611024069853206),(1492,11437373169657520209951),(1494,14765211731),(1496,819734304602578998),(1499,1080977172481572918),(1508,1544855626588028984),(1514,15772385453),(1522,14764630091),(1531,1008906379673067574),(1533,130305953980587),(1541,1080987069697146934),(1544,53801368229771473083162638),(1545,16175161564),(1546,1392799),(1547,819754099772031030),(1548,569517707961641409315949715604),(1566,1116992773347090489),(1571,10551929453568162258958),(1576,16175161520),(1577,1080977172481187894),(1578,11437274089914821189654),(1580,122105197422654854925770786),(1581,14094516383),(1583,1392797),(1589,37222278560231238344995998789048336520),(1590,87421443268750),(1606,7637771781922016583734),(1613,222109201236019),(1622,131956429406352),(1628,129207784562858),(1633,326709291443578763060133405436107263696928),(1635,116009148244110),(1637,963870386017198219),(1641,8486511180284925698087),(1648,927847083938684992),(1649,1080987069697228864),(1650,927828394320977935),(1655,12617969311018801094687),(1658,1008893185533534238),(1659,1080987069696950302),(1664,26296202859679909463449614),(1666,1080977170870575134),(1667,1008911880251703329),(1669,8855365002462174257199),(1670,7600923336362504347663),(1681,927828394321518622),(1693,87421443252359),(1705,1080977173152276544),(1736,111225640025577860217970735),(1738,123709555220625),(1739,16712040629),(1743,1121528809910419486),(1748,16376537323),(1750,14765670557),(1754,9150404799260976144438),(1755,74959009283906837427200087),(1756,1117015863091470423),(1757,1117015867252736089),(1763,127004197142558),(1773,7600878300365559554063),(1786,824246703410593945),(1796,15772278919),(1798,1237139),(1801,1933537),(1803,16175038637),(1813,9150548930945954291766),(1819,1008911879848984609),(1824,9150666050926625734753),(1825,87421443268753),(1835,8486430115490425069607),(1837,963870386016215063),(1844,9150620988537844391975),(1845,12322780866295170981919),(1846,100949106358957323512569887),(1855,11806425149670160719904),(1859,23878056036510077672480790),(1860,2398328957001978265617),(1868,106663366615197),(1910,14508844018487257410486286),(1915,16175161393),(1922,15100797073),(1924,11142189240628413808657),(1932,14508844000472858901004305),(1939,26296202859679909463449626),(1942,7416383835288028430476),(1948,12987052816778924843040),(1954,10551893420373096783894),(1955,86441406191725022686732313),(1980,11806208971939774726173),(1987,240186664156269352916145717279),(1998,132504641413265),(2005,113643491624268673533354039),(2008,9150512902143969075257),(2009,132506923581595),(2013,7600716159789227188321),(2016,1843233),(2045,11409809565),(2054,8486466127797655748697),(2065,873798943359713414),(2073,873782999904239750),(2092,34154552733070276633559054),(2094,13577312604388730609711),(2097,13020430495),(2102,64684246680382504472526987),(2105,1080951332146298992),(2109,1058472919917772935),(2111,1116998272919207993),(2123,1008911880251736097),(2124,16926990787607296603275286),(2128,96723215973969593341706272),(2135,8855473083357954695207),(2136,72544035498842526474166311),(2137,123709554942097),(2144,255039526444008785631066185753),(2153,1044953874698936455),(2155,4665484102188652763256395961466894),(2174,1085462078800461854),(2183,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x128425280c1103d 0x9c482c83990f96 0x1440a8e091036 0x1cfc4148e0901ba) (w 0x20540d681af1f66 0x14028882500f6 0x3eca028c01b063a 0x41c0b4407b863a)) (q (w 0x36545fb4081800e 0x20415889290f5e 0x22040e886d30de2 0x624003804b0062) (w 0x3042025c00503fe 0x177c18e805304da 0x223c187888b03fe 0x12c43d8057000a))) (q (q (w 0x204c03d888f035a 0x6c18e800500a2 0x91407d88368037 0x6e00d805c8097) (w 0x20740918ae3103d 0x43f42ff851b0cd2 0xd9429e881503b6 0x17429e81db1b3e)) (q (w 0x6f467a40518036 0x14e40d88290afe 0x1f2c57788511575 0x207c2ae805300af) (w 0x574334881d1a0a 0x1c344a882e90562 0xc3c1b2882d12de 0x14f440a80511052)))) (q (q (q (w 0x9ea029c0050036 0x1974029407b8aba 0x382405b40538036 0x6c02e80530103) (w 0x207c098805680a7 0x339440a882d1a0a 0x20a429e8031103a 0x14c00d800500a2)) (q (w 0x15c03d81d880af 0x17440d8031082a 0x14c00280511052 0x14483d80b680a3) (w 0x6c02e80530116 0x14e77b8a0e80a3 0x6c02bc42d1825 0x6a03dc05d0bfe))) (q (q (w 0x1444376408d8cd2 0xd1c490867b0cf2 0x3404507896f0c52 0x1c343688943027e) (w 0x384a047cc470d9a 0x128424288fd0bf6 0xc3c73f8eed05a2 0x3ec41df839b0726)) (q (w 0x1b343bd870d011e 0x4fc623817b0da6 0x14f42d3808d0046 0x1403d80510036) (w 0x18a45c6867a811f 0x311c36889431a02 0x29c4185857e8137 0x354c44e898b0136))))) (q (q (q (q (w 0x23c455808d0046 0x1ec028801b0a7a 0x143409888d0811b 0x1c3c09f80790276) (w 0x219c01883e90046 0x34346728d0b11be 0x6c29e808d013e 0x1974002807b00a2)) (q (w 0x197400d40318036 0x1ee040805c80a3 0xae2018c0310036 0x1b9437482770002) (w 0xa541d082d10d52 0x3a1c50789971dda 0x22140988bb08003 0x19a40008e5b18a6))) (q (q (w 0x177c2d3888f061e 0x14f443d88871066 0x20600288811126 0x2b8a046c1291e71) (w 0x8c046888503fe 0xc0417d875b1126 0x376c040866918a2 0x221c4198813000a)) (q (w 0x6c02e853d10f6 0x6c03d803100a2 0xc60a18c5e8037 0xa3411481371671) (w 0x154c254824b07b2 0x14628680950aaa 0x6a03dc66b0035 0x198400d40818cda)))) (q (q (q (w 0x116c2fd85f0811f 0x1cd43c08e6b20ba 0x23c4470814f0846 0x27c250893511ea) (w 0x256002830f063a 0x15ec37587670219 0x14343ad87810f2a 0x4443ab80508137)) (q (w 0x1c540a78e7f012e 0x143400e8b450136 0x237c46787fb1c82 0x235c469883f11a2) (w 0x177c002830f012a 0x1464f78ce30062 0x39b45b481f917c9 0x25639a874b0eb6))) (q (q (w 0xcaa04dc3a11ef1 0x63410d809b18b2 0x1b5c7a281d1026e 0x32400e80950e2a) (w 0x23ac1c289131012 0x214c25788db1242 0xec6718051120a 0x6c4f780050062)) (q (w 0x146047808100f6 0x15fa04ac0c31cd9 0x3d1c3e980a789fe 0x226c04a87350dae) (w 0x27bc00288a31132 0x417205bc55d0036 0x16fc0a7878115a2 0xc3c47788e711c6)))))) (q (q (q (q (q (w 0x409780c4817f 0x15d442588ff122e 0x6002809f061e 0x1cb40a787770151) (w 0x2fc00080950e6a 0xc3c2ae837b013e 0x29c3ec4001800a 0x237c46785bf09aa)) (q (w 0x1405b800111ae 0x23c040807b0bbe 0x6028855d0036 0x1b5c0a78f4701f9) (w 0x23ac48980950e6a 0x241425788db114e 0x6c4f7855d0002 0x144040807b000a))) (q (q (w 0x348a028cd050003 0x207426a87cb0dee 0x198441681490b7e 0x2054414807b104a) (w 0x207c002801b13de 0x602e800100a2 0x127a028c41b07a5 0xde2040cf451392)) (q (w 0x3ecc2ff805104be 0x23c000801b050e 0x13bc02e807b063a 0x68408b40018036) (w 0x1467e080008037 0x14484b801b1a0d 0x1c000800d03ce 0x4b2000c001001a)))) (q (q (q (w 0x28c819401b8cc2 0x28c836405183c2 0x14602890330432 0xaba03dc17319a5) (w 0x120434b85d70d0a 0x316c1dc82c117f6 0xf4c1a783d308e2 0x7940ef80d701b2)) (q (w 0x64c81984bf1c1a 0x451e865d000a 0x9b41e9408f964e 0xf542238bfb1b2e) (w 0x6c276808f0016 0x32b4000805d0356 0x89c0f0401b8cc2 0x67a047c0a303ca))) (q (q (w 0xf4c1ea826d04c6 0x40cc0aa81e4812b 0x451e8005018e 0x29e07f8cac8147) (w 0xf5451e82bf03d5 0x2a600d80052066 0x32e42bc82c104c9 0x1405480b780ba)) (q (w 0x197418e801b0002 0x11e40b184768153 0x6c00080a9017f 0x40ca00dc0010356) (w 0x1b2c171808f1c86 0x78401a800d1d32 0x3600081e703be 0xd68198a3d00b9))))) (q (q (q (q (w 0x9483f807b20b1 0x2c0405182190116 0x14594866913f2 0x250c09540258002) (w 0x1c3438788df1102 0xc3c6dc90a10942 0x390c0638c6c80f7 0x6ec3ee40a98022)) (q (w 0x1ec38788fd110a 0x338c1878db92142 0x4054806f0036 0x9401140a9800a) (w 0x6c01a806f0152 0x284c1b68182804b 0xf4c016824102be 0x77c0188b2706ee))) (q (q (w 0x40ac811b03ca 0x1ea016c05d0016 0x1e203dcce30366 0x79469d81271b72) (w 0xba4784808b0f76 0x25bc386870f12a2 0x234447e86d5110a 0xc3c016802300f6)) (q (w 0xac400d8ce3000a 0x1e6000802507aa 0xb600d802d0049 0x154c850809b0479) (w 0x126c027823f0aaa 0x214c48282f50fca 0xc440481b31242 0xefc0168023070a)))) (q (q (q (w 0x1403c88db11f2 0x400d802519c6 0x1c411190328037 0x400d80bf0036) (w 0x408a00dc0010356 0x9600d805d0076 0x940ab8479014d 0x40d5801b0002)) (q (w 0x6c0d5800c8037 0xfc00b400d8002 0x79c0f087f11bea 0x6c00081ab001a) (w 0x395c62a87d8801b 0x6e3c88118802f 0x9600680351652 0x3ca016ca3d2065))) (q (q (w 0x27e40f280c701b2 0x12fa008c01102aa 0x42ff8b2715a6 0xab402e8035001a) (w 0xd4012800d0022 0x32008c0050002 0x97c0d3401b8036 0x46c0028c510086)) (q (w 0x9600083d50582 0x17b400680570559 0x9400583d5088e 0x17400d800d0022) (w 0x1200dc66d0023 0x3fc0068661045a 0x6c0c0902302ae 0x4602e80110002))))))) (q (q (q (q (q (q (w 0x17400880d30019 0x462118048801b 0x3600081ab0019 0x4051821f13f1) (w 0x1740068007005a 0x6c08d8cac8037 0x107c34b40258002 0x944f785ff07a6)) (q (w 0x344f78005012a 0x1c00d800b0012 0x2600081ab001a 0xb429e831d016d) (w 0x2405d800d000a 0x2004c05d0002 0x3400380090356 0x28c11089f88013))) (q (q (w 0x360048001005a 0x414063822103bd 0x1401688e5198e 0x400681810012) (w 0xb41d48008801b 0x9a006c05d001a 0x2400083d50176 0x2cc472401b801a)) (q (w 0x24006800b0036 0x10ac000c0010356 0x221419b87d08013 0x8ca006cb4321ae) (w 0x41b1401b8002 0x9e0008356804b 0x12bc44790af0149 0xb7c23284a11052)))) (q (q (q (w 0xd5c683907f19c6 0x400280250046 0xcdc451402d8012 0x205444e88990fa6) (w 0xee04f8052806b 0x21bc41680ef1695 0xfe3e5881f1026 0xfc01d8b7911bd)) (q (w 0x2bbc6dd8027006a 0xb42ff80250046 0x41fc00080051a0e 0x4304451402d8012) (w 0xd640a887b1132 0x1dd201dc1490059 0x1f4a021cdb71986 0x42c45074035806a))) (q (q (w 0x4ec6da809f1386 0x27c00b40498f82 0x1c3450789b71bb6 0x2aa027c96f061e) (w 0x12bc490888f215e 0x2d14416404f809e 0x1240278829104a 0x422024d07f006a)) (q (w 0x5fc024404f815a 0xec0118aef009e 0x24002802d004e 0x2202016c0010466) (w 0x1f8201dc7d90732 0x1acc00283990022 0x222a008caf5138e 0x4444287d1066e))))) (q (q (q (q (w 0x30f40028f450da2 0x228c0c280b88023 0x10ac83f40498fa6 0x40028027006a) (w 0x1e1c55d40359a0e 0xc1a2800c80a7 0x8c002809f0022 0x25c03f400d95de)) (q (w 0x5c0528705136e 0x220472b803b02fa 0x34469883f0fb2 0x9c012802315de) (w 0xd4683802d000a 0x367c1ab803e801b 0x2bbc029882903b6 0x1f2c40980250046))) (q (q (w 0x46838035001a 0xa006c005005a 0x34016800101aa 0xb404c80250046) (w 0x5b4005840c801b 0xb8c71b8195011e 0xd5c024400b8002 0x9401180091156)) (q (w 0x4643d80050002 0x5e0d5822f11c9 0x482008c01b0021 0x24c490402d841a) (w 0x128444787e50c9e 0x1416f800108ca 0x8c1ab82df005a 0x440008009004a)))) (q (q (q (w 0x10cc6d4402d800a 0x340d5802d0002 0x3054039819e806b 0x6ac0028133173e) (w 0xdf42a8895e8077 0x1fa43f082710a4e 0xc1a280050076 0x23d421180928077)) (q (w 0xec3ee88d111fa 0x36ec01181db0002 0x9401a800b004e 0x44016800920fe) (w 0xbc11d400b801a 0x6e4047805113ca 0xc48318c150482 0x240d58b290016))) (q (q (w 0x340128035000a 0x6ac4d3837e8017 0xbd4099877c805b 0x42844de802c805f) (w 0x41fc0088927005e 0x8c7828005001a 0x2c004800106c6 0x41b1817f001a)) (q (w 0x7a2016c0090016 0x76c014861d2166 0x142ff8113069a 0x3f0401640298002) (w 0x5fc447402d8016 0x141b18e2b168a 0xd5c445889302ee 0x2483f802d0002)))))) (q (q (q (q (q (w 0x2792008c00b0022 0x10442378ccb00da 0x1574015857f0a76 0x40d58087002e) (w 0x44005800d0012 0x180c455400b8036 0x1f4c43d88a71146 0x3b41598c9a801b)) (q (w 0x1f8427984cd141e 0x9c480680f7104a 0x20c1bf83811cd2 0x1d0c4a186c50096) (w 0x1c3c3668951136e 0x2bbc187896f0e1a 0x46011907f001a 0x42bc04989750155))) (q (q (w 0x20a444787e51242 0x8c004800d0022 0x41198005004a 0x20b2008c00b004e) (w 0x5e2ff881f0246 0xae00580d30021 0x9c420e8b810149 0x227445188ab003e)) (q (w 0x205441b87d310f6 0x1754869401fa0fe 0xc13a8161048e 0x59a016c00103b6) (w 0x1ebc5bc8f9d04ea 0x14744802d1126 0xb603880010466 0x20b428589b70215)))) (q (q (q (w 0xb43e58813104a 0x8c1a8848f003e 0xac002801115de 0x2c119907f004e) (w 0x9429c8dbb0002 0x1d6c0eb401f8012 0x2bc34c402b8a4e 0x8e443c81a10892)) (q (w 0xe9c226849101b2 0x10f429d8e170a46 0x9457183510aba 0x400f83db129e) (w 0x4400480270016 0x440278d068023 0x7e000814a8023 0x6ac03884792065))) (q (q (w 0x7e00f800a805b 0x6ac03880bb048d 0x3401180010196 0x400582330022) (w 0x3600280270012 0x4c0d580b51139 0x443c7fd87f50006 0xd8c0ed802303d6)) (q (w 0x44002801f001a 0x8cc43d87d3113e 0x2445580010016 0xd0405e80428007) (w 0x400284671512 0x2401380110016 0x94011801108d6 0x36000800b0466))))) (q (q (q (q (w 0x39a43e3830d137d 0x8c2ff813316f2 0x1fa409187dc8027 0x17fc0118dbb0026) (w 0x141b180b10052 0x9c004907f0022 0x2c00180010466 0x2d14031400d801a)) (q (w 0x222c44983631c56 0x2483f8005001a 0xc0008233004e 0xb4253840c8007) (w 0x4408a81ab00e2 0xe00180010016 0x2f4128824d1971 0x42338a890682))) (q (q (w 0x2e005801108d6 0x2c08a81ab02d9 0xc00880010466 0xa22001c0010512) (w 0x36c669400b8002 0xd04032400d9cd2 0x285a008c07108ce 0x334c22288f9061e)) (q (w 0x395a009c81f113a 0x7e7c38a0f013e 0x244c623893f14f9 0xa641484af0c9e) (w 0x92416783930a51 0x844b88e871386 0x2414014813f188e 0x12bc42988db215e)))) (q (q (q (w 0x140008829114e 0xe6c7348e868043 0x3384187801f10ce 0x8c002813f0026) (w 0x94011802119ee 0x302c00480270bbe 0x1c341c9807c8027 0x1b4c36690990de2)) (q (w 0x243442d89210312 0x36c07481451156 0xa609f85df000a 0x741b5809705ed) (w 0x2941c690991372 0x23e449a8849013a 0xa444e86d511fa 0x1c4002813f001a))) (q (q (w 0x8c00084670682 0x14345a2400d804a 0x207c4128829105a 0x1a9a014c81506ca) (w 0x940118029001a 0x4c23380710682 0x240138001000a 0x22ac04088a2801b)) (q (w 0x81c33d40139132 0x14340d18fab003e 0x5ec24d89170736 0x3d143688943013e) (w 0x15427a4029827e 0x9c421185af1386 0x271c57a84950052 0x4fc0028f450da2)))))))) (q (q (q (q (q (q (w 0x3bdc00f40298046 0x14009802910ce 0x94011813f0c26 0x7e0138009001a) (w 0x1b5466989c311a1 0x8c002813f003e 0x7e0138009004a 0x7c40a8365002d)) (q (w 0x2400680250046 0xcac3ad808c802f 0x20cc00285ff14b2 0x22144498881110e) (w 0x8c00b881310f6 0x34c0068009004a 0x360008233001a 0x1acc35b8059172d))) (q (q (w 0x400286ef0de6 0x3a1c46f4017827e 0x395c1c0401f9cd2 0x283c386809f136e) (w 0xc3c00f839b12de 0x1b841ca86d8803f 0x3c640528297060a 0x1ec409f82710122)) (q (w 0x227c43d88ab1146 0xa60008005106e 0x17fc08981a70c39 0xc0988001000a) (w 0x1400f8020805b 0x63c2bf401f827e 0x86013855d0002 0xb4010801f176d)))) (q (q (q (w 0x8c5ea80270052 0x409883630aba 0x2400685df0006 0x861cd8e68803f) (w 0x42014ca0f142e 0xb441440118002 0x1ea40048bd5094a 0x206c00181310aba)) (q (w 0x8cc00f800d0022 0x53401e400d8002 0x4084889d00d6 0x80c34d4011801a) (w 0x11d4183401f8bfe 0x1c0c284877b1b22 0xe04536872b0842 0xcc66989350d6a))) (q (q (w 0x7ec1cd88f1004e 0x25e4067813f0022 0x241a5808502ee 0x14006801f00d2) (w 0x1dcc02d80a08023 0x4e421186b905d6 0x29b44b087950282 0x143413885bf1f56)) (q (w 0x207c4128365061e 0x4440688151b8e 0x241a5801f00d2 0x25e40678001000a) (w 0x46006808502ee 0x6c008816f0005 0x2d0a006c00d0212 0x4604f82f10042))))) (q (q (q (q (w 0x92c35b828d172d 0x10842398705046e 0x3ce41c1801d0996 0xd1441c8cef09ea) (w 0x454038874b0eb6 0x143413881750196 0x227445588a30026 0x40028837113e)) (q (w 0x75c2934013827e 0x5d4286802a8037 0x235c72b88df11a2 0x1406583450022) (w 0x84a008c13f0002 0x2e5c73f83df0316 0x1adc38681c305ce 0xe4c38289b7002e))) (q (q (w 0xe341c18029072e 0x24744908e69061e 0x14486891710b6 0x5e0658345027e) (w 0x268c67781f91759 0x1c140c4830f0e92 0x14345d48f271662 0x4fc00280170736)) (q (w 0xa200bc0cb068a 0x6d430f80610602 0x58424785d5085e 0x7400b81db06a2) (w 0x40658275048e 0x5e038813f000a 0x91c4d681b505a5 0x426406587bb0312)))) (q (q (q (w 0x5c66986d51d12 0x4fc009801100e2 0x400280250046 0x460048027001a) (w 0xe45e4875303ad 0x9ca009c023033a 0xc0c22e870d0136 0x250442c87f30d9a)) (q (w 0x221c0c481a103a2 0x1b40338f2c802f 0x7659e839d0a9e 0x128c3d78017097a) (w 0x21ec00180130962 0x108c6ed89d9111a 0x220404081371816 0x222c0048893110a))) (q (q (w 0xd8c0118005004e 0xd1413a80010022 0x9ca009c00d0196 0x744243830300be) (w 0x1d2c368872f029e 0x8c211819d0072 0x260c22e8088802f 0x62400e401f90b2)) (q (w 0x128c3d784bd003e 0xe8410980170962 0x20cc001826f0026 0x376c446887b110e) (w 0x4dc09e84231816 0x224c44288810102 0x14013888b0012 0x400883630046)))))) (q (q (q (q (q (w 0x34065834504ea 0x16f425e861e8027 0x21ec1aa89610f5e 0x220421189d91126) (w 0x8c0048c0b1116 0x9c002801106c6 0x3406582750002 0x179424340178026)) (q (w 0x1bcc57a87330b62 0xe8410982ed0dde 0x221c00980170746 0x376c006888d10f6) (w 0x20409b813d0846 0x2444988851102 0x8c00280271116 0x4e000801106c6))) (q (q (w 0x5e1ea81890199 0x38c073822508f5 0x64401b829f04ba 0x760018047000a) (w 0x14dc60c8c5f0249 0x7e001800104f2 0xd6422f835101c1 0x49c020842f003e)) (q (w 0x11c11d801d002e 0x12ac1c887af191a 0x22140018005168a 0x2764011888b1126) (w 0x91c08a827506c6 0x5e03880010196 0xa846d68a1318d5 0x305c2ea861f054a)))) (q (q (q (w 0x1d6c79c85511c2e 0x6d402687af00ea 0x223c1a884a7091e 0x32c13a8247002e) (w 0x3400280270006 0x221443d88871066 0xd8c01180091126 0x4c03880010022)) (q (w 0x8c286801a8023 0x25fc38289a3004a 0xd14013882504e2 0x3440980050196) (w 0x4440f882d102a 0x3404c40118012 0x78c62f40118022 0x140d085670626))) (q (q (w 0x444bc800d0212 0x4e2e980028023 0x244009810f0045 0x228c3d8855d04e2) (w 0x32c1a2800510f6 0x4401380030262 0x105c7094017801a 0x4fc2bf8505037a)) (q (w 0x157400980230006 0x178c07a40138022 0x6e00285bf1b22 0x15fc0de8531078d) (w 0x1d43c0801b111e 0x1ebc59988931116 0x4c4198887111a 0x4c4002855d0012))))) (q (q (q (q (w 0x3400880270006 0xd5c4124013802e 0xc344168a9104e2 0x204c09887a90012) (w 0x32c1a28013102a 0x340018001000a 0x44001811f0022 0x11e2002c00d0132)) (q (w 0x26038840d028e 0x34ec839808f0eb9 0x6ac004400d80de 0x3eea004c0030002) (w 0xc7218d3b011e 0x340d5808f1092 0xc69d8e43004a 0x140048cad000a))) (q (q (w 0x6ac2198696801b 0x342ff80050002 0x316c0398c14801b 0x40d582a1167a) (w 0x2400680cb000a 0x13440014009800a 0x411980050012 0xe20380018016)) (q (w 0x2002c00f0001 0x10040004009880a 0x3600a80008017 0x2007c0190001) (w 0x3c19f40118806 0x16000800d000a 0x142a78fb30201 0x4400080031166)))) (q (q (w 0x11400040038012 0x2d740038aa6801b 0xc10184ed027e 0x21fc02e842b136a) (w 0x62406583450132 0x2064002800d0a9e 0x1dc00880090002 0x442a781ab0002)) (w 0x2c008848b0012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h40 h59 h61 h93 h94 h95 h109 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3953,(R u1 Z8 1),(R u1 Z8 1)⟩,Z790,(R u98 (R u65 Z1689 65) 98),Z2782⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,Z960,(R u98 Z1950 98),(R u123 Z3099 123)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u123 Z2212 123),Z3575⟩,⟨Z614,(R (R Z1366 u31 31) u59 59),(R (R Z2484 u111 111) u128 128),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,Z812,Z1754,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z322,Z4072,Z322,Z322⟩,(R u82 Z998 82),(R u40 Z2019 40),Z3317⟩,⟨⟨(R Z507 u66 66),Z4163,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1212,Z2256,Z3639⟩,⟨(R u109 (R u93 Z654 93) 109),Z1407,(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z829,(R u34 Z1802 34),(R u123 Z2954 123)⟩,⟨⟨Z346,Z4094,Z346,Z346⟩,(R u93 Z1058 93),(R u109 Z2102 109),Z3412⟩,⟨Z532,Z1231,(R u109 Z2309 109),Z3706⟩,⟨Z719,Z1439,Z2654,Z3913⟩⟩,⟨⟨⟨Z218,Z4019,Z218,Z218⟩,(R u82 Z909 82),Z1881,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z401 u104 104),Z4115,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1121 82),(R u98 Z2154 98),Z3495⟩,⟨Z561,(R u18 Z1293 18),(R u126 (R u109 Z2361 109) 126),Z3773⟩,⟨(R (R Z774 u95 95) u111 111),Z1606,(R u61 Z2705 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,(R u34 (R Z1729 u2 2) 34),(R u126 Z2793 126)⟩,⟨⟨(R Z299 u66 66),Z4043,(R Z299 u66 66),(R Z299 u66 66)⟩,Z964,Z1997,Z3112⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1187,Z2226,Z3602⟩,⟨Z618,Z1381,Z2488,Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,Z1769,(R u61 Z2919 61)⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,(R u82 Z1009 82),(R u40 Z2028 40),Z3323⟩,⟨Z513,Z1216,Z2261,Z3649⟩,⟨(R u109 Z659 109),Z1421,Z2604,Z3897⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2969⟩,⟨⟨Z350,Z4098,Z350,Z350⟩,(R u93 Z1069 93),(R u34 Z2119 34),Z3439⟩,⟨Z544,Z1251,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3722⟩,⟨(R Z723 u94 94),Z1444,Z2673,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4023,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R Z916 u66 66) 82),(R u109 Z1893 109),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R Z405 u104 104),Z4119,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3517⟩,⟨Z565,(R u18 Z1305 18),(R u126 Z2367 126),Z3791⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),Z2732,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,Z804,(R u98 Z1735 98),Z2802⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,Z970,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R u61 (R (R Z3149 u29 29) u45 45) 61) u62 62)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1192,Z2231,Z3617⟩,⟨Z645,Z1394,Z2537,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,Z1781,Z2932⟩,⟨⟨Z335,Z4081,Z335,Z335⟩,Z1023,Z2064,Z3328⟩,⟨Z520,Z1223,Z2267,Z3684⟩,⟨Z671,Z1427,(R (R Z2620 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R u126 Z2998 126)⟩,⟨⟨(R u40 Z363 40),Z4105,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u18 Z1081 18),(R u34 Z2131 34),Z3463⟩,⟨Z548,(R u93 Z1268 93),Z2329,Z3758⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2690,Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,Z935,(R u40 (R u34 Z1906 34) 40),Z3071⟩,⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1158,(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨Z595,(R u82 Z1323 82),(R u126 Z2374 126),Z3800⟩,⟨Z782,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,(R u18 Z982 18),(R u40 Z2015 40),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,Z1200,Z2252,Z3632⟩,⟨(R u93 Z650 93),Z1400,(R u34 (R u18 Z2557 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,Z1791,Z2946⟩,⟨⟨Z342,Z4090,Z342,Z342⟩,(R Z1048 u29 29),(R u109 Z2091 109),Z3339⟩,⟨Z528,Z1227,Z2272,Z3691⟩,⟨Z702,Z1433,Z2636,Z3907⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4012,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z902 82),(R Z1850 u104 104),Z3015⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,(R u82 Z1108 82),(R u98 Z2145 98),Z3488⟩,⟨Z556,(R u93 Z1280 93),(R u109 Z2356 109),Z3763⟩,⟨Z752,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2695,Z3928⟩⟩,⟨⟨⟨Z275,Z4032,Z275,Z275⟩,Z948,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2199 123),Z3559⟩,⟨Z606,(R Z1337 u94 94),(R u40 Z2453 40),Z3828⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,Z791,(R u98 (R u65 Z1692 65) 98),Z2783⟩,⟨⟨Z293,Z4039,Z293,Z293⟩,Z961,Z1958,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1184,(R Z2218 u111 111),Z3577⟩,⟨Z615,(R (R Z1367 u31 31) u59 59),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3842⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,Z813,Z1763,Z2912⟩,⟨⟨Z328,Z4073,Z328,Z328⟩,(R u82 Z1000 82),(R u40 Z2020 40),Z3318⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1213,Z2257,Z3641⟩,⟨(R u93 Z656 93),Z1412,(R u98 (R u82 Z2586 82) 98),Z3881⟩⟩,⟨⟨⟨Z158,Z3995,Z158,Z158⟩,(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1810 34) 40),(R Z2963 u125 125)⟩,⟨⟨Z347,Z4095,Z347,Z347⟩,(R u93 Z1063 93),(R u109 Z2103 109),Z3417⟩,⟨Z539,Z1234,(R u109 Z2311 109),Z3716⟩,⟨(R Z720 u94 94),Z1440,Z2665,Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),(R u109 Z1886 109),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z402 u104 104),Z4116,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1126 u94 94),(R u98 Z2157 98),Z3496⟩,⟨Z562,(R u18 Z1296 18),(R u126 (R u109 Z2363 109) 126),Z3784⟩,⟨(R (R Z775 u95 95) u111 111),Z1617,(R u61 Z2709 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u98 Z1730 98),(R u126 Z2794 126)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,Z965,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3113⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1189,Z2228,Z3613⟩,⟨Z619,(R u123 Z1382 123),Z2499,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,Z1777,Z2922⟩,⟨⟨Z332,Z4077,Z332,Z332⟩,(R u82 Z1011 82),(R u40 Z2031 40),Z3324⟩,⟨Z515,Z1217,Z2262,Z3651⟩,⟨(R u109 (R u93 Z660 93) 109),Z1423,(R (R Z2615 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨Z175,Z4005,Z175,Z175⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),(R Z2990 u62 62)⟩,⟨⟨Z351,Z4099,Z351,Z351⟩,Z1072,(R u34 Z2122 34),Z3445⟩,⟨Z545,(R Z1260 u29 29),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3724⟩,⟨Z724,Z1445,Z2678,Z3919⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4025,(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,Z1894,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3524⟩,⟨Z588,(R u18 Z1306 18),(R u126 Z2369 126),Z3792⟩,⟨Z779,Z1649,Z2733,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3964,(R u65 Z29 65),(R u65 Z29 65)⟩,Z805,(R u98 Z1736 98),Z2859⟩,⟨⟨Z309,Z4048,Z309,Z309⟩,(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R u126 Z3220 126)⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1196,Z2233,Z3618⟩,⟨Z646,Z1395,Z2538,Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z821,Z1782,(R u123 Z2940 123)⟩,⟨⟨Z336,Z4082,Z336,Z336⟩,Z1026,Z2067,Z3333⟩,⟨Z522,Z1224,Z2268,Z3686⟩,⟨Z678,Z1428,(R u123 Z2622 123),Z3904⟩⟩,⟨⟨⟨Z187,Z4009,Z187,Z187⟩,(R u18 Z894 18),(R u98 Z1839 98),(R u126 Z3003 126)⟩,⟨⟨Z380,Z4106,Z380,Z380⟩,(R u18 Z1087 18),(R u34 Z2134 34),Z3464⟩,⟨Z550,Z1271,Z2342,Z3760⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2691,Z3925⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,Z936,(R u40 (R u34 Z1916 34) 40),Z3086⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨Z599,(R u82 Z1328 82),(R u126 Z2375 126),Z3813⟩,⟨Z783,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3969,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z809,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z317,Z4068,Z317,Z317⟩,(R u18 Z983 18),(R u40 Z2016 40),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z491,Z4159,Z491,Z491⟩,Z1202,Z2253,Z3633⟩,⟨(R u109 Z651 109),Z1401,(R u34 (R u18 Z2560 18) 34),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,Z825,Z1794,Z2948⟩,⟨⟨Z343,Z4091,Z343,Z343⟩,(R u93 Z1051 93),Z2094,Z3363⟩,⟨Z529,Z1228,Z2273,Z3697⟩,⟨Z704,Z1436,(R Z2643 u119 119),Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z903 82),Z1852,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3489⟩,⟨Z557,Z1285,(R u109 Z2357 109),Z3764⟩,⟨(R Z771 u95 95),Z1512,Z2697,Z3929⟩⟩,⟨⟨⟨Z281,Z4035,Z281,Z281⟩,Z949,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2204 123),Z3560⟩,⟨Z610,Z1341,(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2753,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R u1 Z12 1),(R u1 Z12 1)⟩,Z792,(R u98 (R u65 Z1694 65) 98),(R u126 Z2787 126)⟩,⟨⟨(R Z296 u66 66),Z4041,(R Z296 u66 66),(R Z296 u66 66)⟩,Z962,(R u40 Z1959 40),(R u123 Z3101 123)⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1185,Z2223,Z3578⟩,⟨Z616,Z1369,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,Z1764,(R u61 Z2917 61)⟩,⟨⟨Z329,Z4074,Z329,Z329⟩,(R u82 Z1007 82),(R u40 Z2021 40),Z3319⟩,⟨(R Z510 u66 66),Z1214,Z2258,Z3642⟩,⟨(R u109 Z657 109),Z1413,(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩,⟨⟨⟨Z159,Z3996,Z159,Z159⟩,(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1811 34) 40),Z2965⟩,⟨⟨Z348,Z4096,Z348,Z348⟩,(R u93 Z1064 93),(R u109 Z2109 109),Z3434⟩,⟨Z542,Z1235,(R u109 Z2320 109),Z3719⟩,⟨(R Z721 u94 94),Z1442,Z2670,Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4021,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z912 82),(R u109 Z1887 109),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z403 u104 104),Z4117,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1129,(R u98 Z2158 98),Z3498⟩,⟨Z563,(R u18 Z1297 18),(R u109 Z2364 109),Z3787⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),(R u61 Z2717 61),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,(R u98 Z1731 98),Z2795⟩,⟨⟨Z302,Z4045,Z302,Z302⟩,Z967,(R (R Z2006 u104 104) u111 111),(R Z3123 u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1190,Z2229,Z3614⟩,⟨Z620,(R u123 Z1383 123),Z2513,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,Z1778,(R u61 Z2930 61)⟩,⟨⟨Z333,Z4079,Z333,Z333⟩,(R u82 Z1012 82),(R u40 Z2033 40),Z3325⟩,⟨Z518,Z1218,Z2265,Z3680⟩,⟨(R u109 (R u93 Z663 93) 109),Z1425,(R (R Z2616 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z176,Z4006,Z176,Z176⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R u126 Z2992 126)⟩,⟨⟨Z352,Z4100,Z352,Z352⟩,Z1076,(R u34 Z2125 34),Z3460⟩,⟨Z546,(R u93 Z1262 93),(R (R u109 Z2327 109) u125 125),Z3745⟩,⟨(R Z746 u47 47),(R u93 Z1490 93),Z2679,Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,Z922,(R u109 Z1898 109),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4121,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3536⟩,⟨Z590,(R u82 Z1316 82),Z2370,Z3794⟩,⟨Z780,(R (R Z1653 u94 94) u95 95),Z2736,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3966,(R u65 Z30 65),(R u65 Z30 65)⟩,Z806,(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z310,Z4065,Z310,Z310⟩,(R u18 Z972 18),(R u40 Z2013 40),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4155,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1197,Z2242,Z3619⟩,⟨(R u93 Z647 93),Z1398,Z2539,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,Z1789,(R u123 Z2941 123)⟩,⟨⟨Z340,Z4085,Z340,Z340⟩,Z1027,Z2080,Z3335⟩,⟨Z524,Z1225,Z2269,Z3688⟩,⟨Z690,Z1430,(R u123 Z2629 123),Z3905⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4010,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u126 Z3004 126)⟩,⟨⟨Z382,Z4107,Z382,Z382⟩,(R u18 Z1094 18),(R u34 Z2135 34),Z3465⟩,⟨Z551,(R u93 Z1273 93),Z2344,Z3761⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2692,Z3926⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,Z940,(R u40 (R u34 Z1917 34) 40),Z3091⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1167,(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨Z600,(R u82 Z1329 82),Z2435,Z3823⟩,⟨Z784,(R (R Z1657 u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z3970,Z88,Z88⟩,Z810,Z1746,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z318,Z4070,Z318,Z318⟩,(R u18 Z985 18),(R u40 Z2017 40),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1210,Z2254,Z3635⟩,⟨(R u93 Z652 93),Z1403,(R u34 (R u18 Z2561 18) 34),Z3869⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,Z826,Z1796,(R u123 Z2952 123)⟩,⟨⟨Z344,Z4092,Z344,Z344⟩,Z1053,(R u109 Z2096 109),Z3384⟩,⟨Z530,Z1229,Z2274,Z3703⟩,⟨Z706,Z1437,Z2647,Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z906 82),Z1868,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z396,Z4111,Z396,Z396⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3491⟩,⟨Z558,Z1288,(R u126 (R u109 Z2358 109) 126),Z3765⟩,⟨(R Z772 u111 111),Z1514,Z2699,Z3931⟩⟩,⟨⟨⟨Z282,Z4036,Z282,Z282⟩,Z950,(R u98 Z1948 98),(R Z3095 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1180 u95 95) u119 119),(R u123 Z2210 123),Z3561⟩,⟨Z612,(R (R Z1363 u31 31) u59 59),Z2474,Z3830⟩,⟨Z788,(R u34 (R u1 Z1668 1) 34),(R Z2778 u62 62),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,(R u98 (R u65 Z1695 65) 98),(R u126 Z2788 126)⟩,⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,Z963,(R (R Z1984 u47 47) u55 55),Z3111⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1186,Z2224,Z3579⟩,⟨Z617,(R u123 Z1371 123),(R (R Z2487 u104 104) u128 128),Z3848⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,Z1768,(R u61 Z2918 61)⟩,⟨⟨Z330,Z4075,Z330,Z330⟩,(R u82 Z1008 82),(R u40 Z2025 40),Z3321⟩,⟨Z512,Z1215,Z2259,Z3644⟩,⟨(R u93 Z658 93),Z1414,Z2594,Z3896⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1812 34) 40),Z2968⟩,⟨⟨Z349,Z4097,Z349,Z349⟩,Z1065,Z2114,Z3437⟩,⟨Z543,Z1239,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3721⟩,⟨(R Z722 u94 94),Z1443,Z2671,Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4022,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z914 82),(R u109 Z1892 109),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z404 u104 104),Z4118,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3505⟩,⟨Z564,(R u18 Z1299 18),(R u126 (R u109 Z2365 109) 126),Z3789⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R u61 Z2718 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,Z797,(R u98 Z1732 98),(R u126 Z2799 126)⟩,⟨⟨Z305,Z4046,Z305,Z305⟩,Z969,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,Z1191,Z2230,Z3616⟩,⟨(R (R Z643 u29 29) u45 45),(R Z1388 u95 95),Z2525,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,Z1779,(R u61 Z2931 61)⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,Z1021,(R u40 Z2034 40),Z3327⟩,⟨Z519,Z1222,Z2266,Z3683⟩,⟨(R u109 (R u93 Z664 93) 109),Z1426,(R (R Z2619 u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R u126 Z2997 126)⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,(R u18 Z1077 18),(R u34 Z2126 34),Z3462⟩,⟨Z547,(R u93 Z1267 93),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2680,Z3922⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,Z924,Z1901,(R u123 Z3068 123)⟩,⟨⟨(R u1 Z414 1),Z4122,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1156,Z2174,Z3539⟩,⟨Z594,(R u82 Z1322 82),(R u126 Z2371 126),Z3799⟩,⟨Z781,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2745,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,(R u98 Z1740 98),Z2898⟩,⟨⟨Z314,Z4066,Z314,Z314⟩,(R u18 Z981 18),(R u40 Z2014 40),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z486,Z4156,Z486,Z486⟩,Z1199,Z2250,Z3620⟩,⟨(R u109 Z648 109),Z1399,(R u34 (R u18 Z2551 18) 34),Z3865⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,Z1790,(R u123 Z2942 123)⟩,⟨⟨Z341,Z4086,Z341,Z341⟩,Z1039,(R Z2089 u45 45),Z3337⟩,⟨Z525,Z1226,Z2270,Z3690⟩,⟨Z701,Z1432,(R u123 Z2635 123),Z3906⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,(R u82 Z901 82),(R u98 Z1841 98),(R u126 Z3010 126)⟩,⟨⟨Z384,Z4108,Z384,Z384⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3467⟩,⟨Z555,(R u93 Z1274 93),(R (R Z2354 u45 45) u62 62),Z3762⟩,⟨Z751,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2693,Z3927⟩⟩,⟨⟨⟨Z249,Z4031,Z249,Z249⟩,Z941,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3553⟩,⟨Z605,(R u82 Z1334 82),(R u40 Z2450 40),Z3826⟩,⟨Z785,Z1659,(R Z2751 u125 125),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3972,(R u1 Z89 1),(R u1 Z89 1)⟩,Z811,Z1751,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z320,Z4071,Z320,Z320⟩,(R u82 Z997 82),(R u40 Z2018 40),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1211,Z2255,Z3637⟩,⟨(R u109 Z653 109),Z1404,(R u98 (R u82 Z2577 82) 98),Z3870⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z827,Z1799,(R u123 Z2953 123)⟩,⟨⟨Z345,Z4093,Z345,Z345⟩,(R u93 Z1057 93),(R u109 Z2097 109),Z3385⟩,⟨Z531,Z1230,(R u109 Z2307 109),Z3704⟩,⟨(R Z718 u94 94),Z1438,Z2652,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4017,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z907 82),(R u109 Z1880 109),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3493⟩,⟨Z559,(R u18 Z1290 18),(R u109 Z2359 109),Z3769⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1525 u29 29) u62 62),Z2700,Z3933⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,Z951,(R u98 Z1949 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1181 u95 95) u119 119),Z2211,Z3572⟩,⟨Z613,(R (R Z1364 u31 31) u59 59),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3831⟩,⟨Z789,(R u34 (R u1 Z1669 1) 34),(R u126 Z2781 126),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
