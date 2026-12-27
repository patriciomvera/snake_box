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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 792729753094504590) (lf 860261) (lf 11677319196)) (node (lf 113809185431687) (lf 175926222979120) (lf 16443662563) (lf 136351119769646)) (node (lf 100615985488007) (lf 15906480331) (lf 3522841) (lf 131956428636256)) (node (lf 417827) (lf 1777753) (lf 3309923) (lf 417827))) (node (node (lf 10134560903) (lf 62126769446929) (lf 66527500755017) (lf 10603724830)) (node (lf 82208726765350394861289480) (lf 1679561) (lf 16712114389) (lf 13825065024)) (node (lf 10671579283) (lf 5302198289) (lf 3440943) (lf 133056611369066)) (node (lf 56628003266567) (lf 136903762043081) (lf 3342709) (lf 56628003266567))) (node (node (lf 92919001391241) (lf 7852171315) (lf 7181459499) (lf 12215148598)) (node (lf 10403111059) (lf 118211393151111) (lf 1693419988130267192) (lf 1876163)) (node (lf 87971601760398) (lf 14430134419) (lf 3506497) (lf 87971601760398)) (node (lf 3825606697) (lf 14832722075) (lf 100065222246416) (lf 3825606697))) (node (node (lf 13691363466) (lf 66524279136309) (lf 1657386792527921200) (lf 16241279011)) (node (lf 30238650327059) (lf 1044953874296258696) (lf 3227907) (lf 128656685744206)) (node (lf 53328528777233) (lf 14832803989) (lf 3162451) (lf 53328528777233)) (node (lf 10994736873683535806474) (lf 15101305037) (lf 95667712540696) (lf 10994736873683535806474)))) (node (node (node (lf 1597575) (lf 96218677297294) (lf 1941733) (lf 1597468)) (node (lf 96217938911371) (lf 1597507) (lf 134706483585203) (lf 113261912113206)) (node (lf 7896026205551422750854) (lf 1695823) (lf 3473695) (lf 15704342629)) (node (lf 1466531) (lf 53332287348761) (lf 3506535) (lf 1466531))) (node (node (lf 11208351879) (lf 132503030800529) (lf 108807751488355205353373736) (lf 117658348077086)) (node (lf 792713258540826760) (lf 1026937276964864194) (lf 2040023) (lf 1876032)) (node (lf 1302683) (lf 7584096333) (lf 3277107) (lf 136355683172466)) (node (lf 127005338443943) (lf 123709622493337) (lf 3449251) (lf 127005338443943))) (node (node (lf 1812062219) (lf 30239992635415) (lf 129758144512202) (lf 1597603)) (node (lf 14161436819) (lf 1646665) (lf 16711884985) (lf 15705071722)) (node (lf 18144022470673) (lf 5973385299) (lf 3195205) (lf 18144022470673)) (node (lf 12416524455) (lf 14765605018) (lf 113259361976336) (lf 12416524455))) (node (node (lf 43433863553039) (lf 66524279136281) (lf 132506990739632) (lf 11677466670)) (node (lf 47832447049751) (lf 129206509478091) (lf 3350935) (lf 123159664394326)) (node (lf 53330676293657) (lf 1540279456911474758) (lf 3424599) (lf 53330676293657)) (node (lf 15771984011) (lf 1585320401323098144) (lf 13087473688) (lf 15771984011)))) (node (node (node (lf 1335443) (lf 35737416622121) (lf 1612345848116297798) (lf 1875996)) (node (lf 113810124955783) (lf 811075) (lf 133605898215603) (lf 15369420854)) (node (lf 6789122479188201341064) (lf 13893189774) (lf 3195173) (lf 16241279077)) (node (lf 10773348927599370633250) (lf 66526963769417) (lf 3285391) (lf 10773348927599370633250))) (node (node (lf 13356032135) (lf 1466419) (lf 136905372803241) (lf 126454441230366)) (node (lf 3422724115) (lf 47834057990151) (lf 1990839) (lf 16241279040)) (node (lf 1302559) (lf 1728595) (lf 3424567) (lf 1302559)) (node (lf 127005338427527) (lf 136904298930329) (lf 3277179) (lf 127005338427527))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 129207784521898) (lf 14362632278)) (node (lf 14228299922) (lf 598025) (lf 16443613405) (lf 16241942642)) (node (lf 53328528793625) (lf 7852433429) (lf 3342661) (lf 53328528793625)) (node (lf 11879653513) (lf 53332555702301) (lf 126453501706256) (lf 11879653513))) (node (node (lf 43432789794823) (lf 101717107875993) (lf 1990771) (lf 117659421818926)) (node (lf 87421443301511) (lf 13893197963) (lf 3547567) (lf 128657222615126)) (node (lf 123705863954577) (lf 14564384979) (lf 3244381) (lf 123705863954577)) (node (lf 1433647) (lf 15101264032) (lf 15369175064) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 35737416605713) (lf 15504007335) (lf 16643981340)) (node (lf 7600770206283894702214) (lf 1859779) (lf 66528306159669) (lf 133053121708086)) (node (lf 7969822190145161576584) (lf 7583948877) (lf 3309863) (lf 131956831289446)) (node (lf 1368103) (lf 119311441764505) (lf 3539313) (lf 1368103))) (node (node (lf 92918464454791) (lf 16308953267) (lf 1925227) (lf 136350046027806)) (node (lf 5570453523) (lf 127007486189767) (lf 1117025763931635894) (lf 14362001475)) (node (lf 1288046537603203086) (lf 14430150867) (lf 3375425) (lf 1288046537603203086)) (node (lf 8486285992611741450374) (lf 9150562459341049888920) (lf 9663905808) (lf 8486285992611741450374))) (node (node (lf 11476885643) (lf 12282388631) (lf 15906726093) (lf 15704342563)) (node (lf 30238650343447) (lf 15638012103) (lf 16376496348) (lf 123159127523406)) (node (lf 18143888220177) (lf 14295916693) (lf 3440975) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 1843421) (lf 136349106503696) (lf 8560118009301034123400))) (node (node (lf 96216999387275) (lf 1466523) (lf 64329148424243) (lf 126455514972206)) (node (lf 118207768879239) (lf 1679437) (lf 3457297) (lf 15033213024)) (node (lf 123156108132496) (lf 118211661586583) (lf 3490145) (lf 123156108132496)) (node (lf 1360113478899417102) (lf 8634112179769926238370) (lf 133051108442136) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 958565) (lf 12214255644)) (node (lf 96217938927759) (lf 175926222979104) (lf 16443662547) (lf 12214337590)) (node (lf 118208171532423) (lf 13758980237) (lf 3391773) (lf 133055940280416)) (node (lf 811043) (lf 53332287348821) (lf 3359079) (lf 811043))) (node (node (lf 11208302727) (lf 97318524493969) (lf 66527500754985) (lf 10603749406)) (node (lf 97317584773263) (lf 1745097) (lf 1117027414004498644) (lf 14362001472)) (node (lf 10671579283) (lf 7584096335) (lf 3457327) (lf 136355146301546)) (node (lf 88859811084653856798556166) (lf 119311441666201) (lf 3252619) (lf 88859811084653856798556166))) (node (node (lf 110511187435657) (lf 7852204085) (lf 130307900334283) (lf 524323)) (node (lf 12013723795) (lf 127007486173319) (lf 1693419988130136120) (lf 15435874371)) (node (lf 87421510402190) (lf 16309182611) (lf 3522881) (lf 87421510402190)) (node (lf 7046832169) (lf 14161633435) (lf 9664200720) (lf 7046832169))) (node (node (lf 1171471) (lf 35737953558553) (lf 132507057856689) (lf 16241680498)) (node (lf 47830836371475) (lf 1663051) (lf 3285391) (lf 131955220676686)) (node (lf 53330676293661) (lf 16443416725) (lf 3277139) (lf 53330676293661)) (node (lf 11745452171) (lf 1843297) (lf 100065759117336) (lf 11745452171)))) (node (node (node (lf 1204363) (lf 1450033) (lf 2007269) (lf 13825064988)) (node (lf 113810124955787) (lf 581699) (lf 16309313747) (lf 117659958689846)) (node (lf 1253401) (lf 1504245711217672206) (lf 3490079) (lf 15705350250)) (node (lf 1859747) (lf 66526426882121) (lf 3539303) (lf 1859747))) (node (node (lf 13355835527) (lf 97318457376912) (lf 132506789404873) (lf 123155906297886)) (node (lf 792721505079378060) (lf 1630279) (lf 2039991) (lf 15435874368)) (node (lf 1269907) (lf 6510190609) (lf 3309875) (lf 1269907)) (node (lf 100616656707719) (lf 136903762026649) (lf 3539321) (lf 100616656707719))) (node (node (lf 2885804043) (lf 1396146674501828646) (lf 129758144512170) (lf 13825064995)) (node (lf 29139004497941) (lf 7047028807) (lf 1121530463204868280) (lf 16107044931)) (node (lf 35736342749213) (lf 6241820755) (lf 3227973) (lf 35736342749213)) (node (lf 11342766217) (lf 14094516378) (lf 117657408552976) (lf 11342766217))) (node (node (lf 25840603750411) (lf 66524816023605) (lf 16175169712) (lf 11677491246)) (node (lf 87421443301523) (lf 15772262603) (lf 3449251) (lf 14362124374)) (node (lf 53330676293649) (lf 1540279456911474710) (lf 3473751) (lf 53330676293649)) (node (lf 1053937981793255562) (lf 15101296856) (lf 113259898847256) (lf 1053937981793255562)))) (node (node (node (lf 1597587) (lf 35737416622097) (lf 1612345848116297766) (lf 15704342556)) (node (lf 113811198697607) (lf 1630403) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 7969714099905612644488) (lf 13893157006) (lf 3260709) (lf 16242221170)) (node (lf 1384611) (lf 66526963769369) (lf 3375473) (lf 1384611))) (node (node (lf 7305658333200028598407) (lf 63225610018867) (lf 132506789159081) (lf 128653464518686)) (node (lf 3422740499) (lf 98530627489893313900199942) (lf 1892567) (lf 16643981376)) (node (lf 1288047087694594070) (lf 63227757764691) (lf 3506487) (lf 1288047087694594070)) (node (lf 127005875298439) (lf 136903761928345) (lf 3416479) (lf 127005875298439))) (node (node (lf 10403045515) (lf 12416639155) (lf 1941613) (lf 15033172003)) (node (lf 1237015) (lf 7047159881) (lf 2007277) (lf 16643981379)) (node (lf 35736342749201) (lf 14564368595) (lf 3162439) (lf 35736342749201)) (node (lf 15637815465) (lf 1567303803253391388) (lf 128652524994576) (lf 15637815465))) (node (node (lf 43433863667727) (lf 136901614182553) (lf 7852679267) (lf 123156980039726)) (node (lf 100615985504407) (lf 129206509461643) (lf 3383707) (lf 131955757547606)) (node (lf 123705863905425) (lf 14564384967) (lf 3318163) (lf 123705863905425)) (node (lf 26941189316623) (lf 1859683) (lf 126454038577176) (lf 26941189316623)))) (node (node (node (lf 2617368583) (lf 62126769446957) (lf 1044962122311188646) (lf 10940039198)) (node (lf 7600842263877932630150) (lf 11953940565911115726914) (lf 13724904574675183108148) (lf 136351656640566)) (node (lf 1269787) (lf 5302231057) (lf 3244331) (lf 133056342933606)) (node (lf 30239724216359) (lf 123709622509769) (lf 3359091) (lf 30239724216359))) (node (node (lf 110510650499207) (lf 16308920467) (lf 7315742819) (lf 11677319203)) (node (lf 10403094675) (lf 113812943986823) (lf 2039929) (lf 14362894422)) (node (lf 88521357615247) (lf 16309199059) (lf 3408193) (lf 88521357615247)) (node (lf 8486322021408760414342) (lf 9150593986187843141784) (lf 86871082516496) (lf 8486322021408760414342))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 16175177933) (lf 15704809578)) (node (lf 47830836387863) (lf 13490512009) (lf 3162371) (lf 13825253454)) (node (lf 35736342732825) (lf 14832836821) (lf 3457359) (lf 35736342732825)) (node (lf 1400875) (lf 1810645) (lf 10200776728) (lf 1400875))) (node (node (lf 113809185431691) (lf 1400987) (lf 7718330419) (lf 128654538260526)) (node (lf 118209782161559) (lf 630859) (lf 3326229) (lf 15369764960)) (node (lf 123156108083344) (lf 14430134423) (lf 3514795) (lf 123156108083344)) (node (lf 1360113478899384334) (lf 8929260084949279064226) (lf 136349643374616) (lf 1360113478899384334))))) (node (node (node (node (lf 1204359) (lf 96768768688270) (lf 1876195) (lf 524316)) (node (lf 113810124972175) (lf 175926222913568) (lf 16443662515) (lf 12214362166)) (node (lf 118209782210711) (lf 15906611405) (lf 3359007) (lf 136354475212896)) (node (lf 1368227) (lf 53332287348809) (lf 3424615) (lf 1368227))) (node (node (lf 13355786375) (lf 132503030849705) (lf 66528037642313) (lf 13087522846)) (node (lf 6493974569610265067656) (lf 1745101) (lf 2040051) (lf 15033172032)) (node (lf 10671579275) (lf 6510206993) (lf 3506479) (lf 133057014022256)) (node (lf 100617059377319) (lf 136903762043033) (lf 3375481) (lf 100617059377319))) (node (node (lf 110512261177481) (lf 7852171285) (lf 130307900137643) (lf 1335360)) (node (lf 14161207443) (lf 8486466154191170060422) (lf 1693419987324829752) (lf 15436636262)) (node (lf 1318945) (lf 8929188018558074372242) (lf 3547567) (lf 1318945)) (node (lf 7046897705) (lf 14765670602) (lf 9664225296) (lf 7046897705))) (node (node (lf 25840603766799) (lf 66524816023607) (lf 16175169768) (lf 16644333688)) (node (lf 30238650327047) (lf 58829174300683) (lf 3293443) (lf 133054732320846)) (node (lf 35736342700049) (lf 1761367) (lf 3293523) (lf 35736342700049)) (node (lf 15772016811) (lf 6510321697) (lf 10201071640) (lf 15772016811)))) (node (node (node (lf 1335435) (lf 35737416622125) (lf 1892455) (lf 14362001436)) (node (lf 113811198697611) (lf 614467) (lf 16309313715) (lf 123157516910646)) (node (lf 84628054252200188107210772) (lf 13893189830) (lf 3522847) (lf 16107044965)) (node (lf 434217) (lf 66526426882073) (lf 3211625) (lf 434217))) (node (node (lf 11208417415) (lf 131953275027624) (lf 132506789404841) (lf 10604027934)) (node (lf 792721505079378056) (lf 56630687899719) (lf 1990887) (lf 15704342592)) (node (lf 1269899) (lf 7584096329) (lf 3326259) (lf 1269899)) (node (lf 100617059360903) (lf 136904298930377) (lf 3187075) (lf 100617059360903))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 129758144315562) (lf 13825761358)) (node (lf 46731190542357) (lf 729161) (lf 942187) (lf 16107724912)) (node (lf 53328528793629) (lf 7852433491) (lf 3260741) (lf 53328528793629)) (node (lf 15637749927) (lf 1810525) (lf 123154966773776) (lf 15637749927))) (node (node (lf 43432789794827) (lf 66524816023593) (lf 16175136944) (lf 13087653934)) (node (lf 100615582834835) (lf 13758980235) (lf 3482023) (lf 15369683030)) (node (lf 88521357598865) (lf 1540279456911376406) (lf 3490135) (lf 88521357598865)) (node (lf 3288703019) (lf 123709823844512) (lf 117657945423896) (lf 3288703019)))) (node (node (node (lf 873787397950750854) (lf 62126769446959) (lf 1612345848116068390) (lf 16107044892)) (node (lf 113811198828687) (lf 1663171) (lf 2007157) (lf 128655075131446)) (node (lf 7969822190145161576596) (lf 113813011087502) (lf 3309861) (lf 16644874360)) (node (lf 1876137) (lf 123709622509781) (lf 3457393) (lf 1876137))) (node (node (lf 9740205152083657170950) (lf 11289920812058490978322) (lf 136904835670185) (lf 131951999451166)) (node (lf 5570224147) (lf 98531217785703672605851654) (lf 1892535) (lf 13825065027)) (node (lf 1288047087694594062) (lf 63227757748243) (lf 3522871) (lf 1288047087694594062)) (node (lf 6715398561535624495238) (lf 9150593986187843240136) (lf 3383707) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 100617327796375) (lf 16175177963) (lf 15033720928)) (node (lf 17044108140563) (lf 7047028745) (lf 2007261) (lf 16644595832)) (node (lf 53328528793617) (lf 14832804051) (lf 3211591) (lf 53328528793617)) (node (lf 12416524425) (lf 15101305045) (lf 131951059927056) (lf 12416524425))) (node (node (lf 81605370651179753903570950) (lf 136351858360472) (lf 7852679251) (lf 11677769774)) (node (lf 118208171548823) (lf 15772246155) (lf 3211529) (lf 133055269191766)) (node (lf 88521290481808) (lf 14564384919) (lf 3375457) (lf 88521290481808)) (node (lf 25841409253391) (lf 106994141370980030466244642) (lf 128653061865496) (lf 25841409253391)))) (node (node (node (lf 4764917767) (lf 35737416572945) (lf 1908841) (lf 95668115193886)) (node (lf 7600842271574514024582) (lf 1646787) (lf 16712114419) (lf 548928)) (node (lf 17044376608787) (lf 6510207049) (lf 3309867) (lf 136354877866086)) (node (lf 56628003282983) (lf 136904298930391) (lf 3277173) (lf 56628003282983))) (node (node (lf 92919001325703) (lf 1089971177395601554) (lf 7315742763) (lf 11678277678)) (node (lf 12013707411) (lf 118210990497927) (lf 66527500640313) (lf 15033172035)) (node (lf 87971601793174) (lf 14295916691) (lf 3440961) (lf 87971601793174)) (node (lf 8486322024707295297670) (lf 14832787659) (lf 10939924496) (lf 8486322024707295297670))) (node (node (lf 13624500363) (lf 1515577) (lf 1080994218402152652) (lf 16107044899)) (node (lf 30238247673863) (lf 15638143177) (lf 3187075) (lf 15369617486)) (node (lf 53328528777241) (lf 16443449557) (lf 3490127) (lf 53328528777241)) (node (lf 58827026571307) (lf 1810637) (lf 86871619387416) (lf 58827026571307))) (node (node (lf 87420906365063) (lf 12013887643) (lf 7718199347) (lf 131953073193006)) (node (lf 100615985488019) (lf 761933) (lf 3424537) (lf 126458870415456)) (node (lf 319523) (lf 14430036119) (lf 3539297) (lf 319523)) (node (lf 1360112928808026126) (lf 8929278099347788546210) (lf 10603446300) (lf 1360112928808026126))))) (node (node (node (node (lf 1335431) (lf 96768768655502) (lf 1908965) (lf 548892)) (node (lf 113811198713999) (lf 1441187618644951072) (lf 134706483716307) (lf 13087719478)) (node (lf 7896026202252887867526) (lf 15906480269) (lf 3440927) (lf 15436914790)) (node (lf 1400995) (lf 66526963769431) (lf 3457383) (lf 1400995))) (node (node (lf 10134610055) (lf 132503030849681) (lf 108807456308923179341512744) (lf 113260301500446)) (node (lf 720655664502898824) (lf 1876173) (lf 2040039) (lf 827456)) (node (lf 10671579275) (lf 7583948817) (lf 3522863) (lf 136355548954736)) (node (lf 96218610196615) (lf 136904298930389) (lf 3424633) (lf 96218610196615))) (node (node (lf 110512261243017) (lf 1499191) (lf 129207851638955) (lf 1335363)) (node (lf 14161240211) (lf 8486466157489704943750) (lf 16712114393) (lf 15704342595)) (node (lf 18144022470681) (lf 1744981) (lf 3178821) (lf 18144022470681)) (node (lf 11879653543) (lf 14765670554) (lf 13087408144) (lf 11879653543))) (node (node (lf 43432789811215) (lf 66524279136297) (lf 132506990739632) (lf 100067235512366)) (node (lf 47830836371463) (lf 13893214411) (lf 3326211) (lf 136353267253326)) (node (lf 53328528744465) (lf 48934106587159) (lf 3359063) (lf 53328528744465)) (node (lf 129204361715851) (lf 6510288929) (lf 10201096216) (lf 129204361715851)))) (node (node (node (lf 1597579) (lf 26941189365777) (lf 57731273252903) (lf 15033171996)) (node (lf 96217938911367) (lf 680003) (lf 16309182643) (lf 12214640694)) (node (lf 84628054252200188107210760) (lf 113813011087502) (lf 3178789) (lf 16108003440)) (node (lf 434221) (lf 66526963769429) (lf 3309929) (lf 434221))) (node (node (lf 13355901063) (lf 131953274978448) (lf 136905372803273) (lf 15369224222)) (node (lf 1812111379) (lf 56630687948871) (lf 1990871) (lf 16107044928)) (node (lf 10477894764999764770828) (lf 7584096273) (lf 3359031) (lf 10477894764999764770828)) (node (lf 127005875364007) (lf 123709622395033) (lf 3219847) (lf 127005875364007))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 1062978719843958954) (lf 14362001443)) (node (lf 10182981059645284720658) (lf 860233) (lf 25368084586) (lf 16241279043)) (node (lf 35736342749209) (lf 7852499029) (lf 3293509) (lf 35736342749209)) (node (lf 12416589993) (lf 53332555767837) (lf 15369109520) (lf 12416589993))) (node (node (lf 25840603750407) (lf 66524816023577) (lf 132506990739632) (lf 113261375242286)) (node (lf 118207768879251) (lf 15772278987) (lf 3514795) (lf 126458199326806)) (node (lf 123705863954585) (lf 1540278906820018198) (lf 3539287) (lf 123705863954585)) (node (lf 3020251149) (lf 15101296800) (lf 123155503644696) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 1612345298024710182) (lf 16241279004)) (node (lf 6420178585566483398790) (lf 1728707) (lf 66528306159701) (lf 131953610063926)) (node (lf 7969822186296669536392) (lf 6510207053) (lf 3326245) (lf 128658296356966)) (node (lf 15302197410) (lf 136903762043093) (lf 3482023) (lf 15302197410))) (node (node (lf 84122371432583) (lf 12282388627) (lf 9150634525732254580904) (lf 133051511095326)) (node (lf 3422773267) (lf 118211393167559) (lf 1761463) (lf 13826023502)) (node (lf 1288047087694561294) (lf 12470512450370236071954) (lf 3350935) (lf 1288047087694561294)) (node (lf 8486322024707362447522) (lf 9150593986187843240088) (lf 83572547584016) (lf 8486322024707362447522))) (node (node (lf 13624270987) (lf 12282388647) (lf 132507057873101) (lf 15436374118)) (node (lf 30238247673875) (lf 14564270279) (lf 1941725) (lf 117661569302606)) (node (lf 53330676293663) (lf 16443416787) (lf 3359055) (lf 53330676293663)) (node (lf 15637749897) (lf 15101305037) (lf 133050571571216) (lf 15637749897))) (node (node (lf 87420906365067) (lf 1466539) (lf 7852679219) (lf 15369355310)) (node (lf 100615582834823) (lf 8634004080183119200394) (lf 3244303) (lf 136353804124246)) (node (lf 123156108132504) (lf 14430134471) (lf 3440993) (lf 123156108132504)) (node (lf 1360113478899417126) (lf 133606435250403) (lf 131951596797976) (lf 1360113478899417126)))) (node (node (node (lf 9597689991) (lf 62126769446953) (lf 66528037642343) (lf 100066161770526)) (node (lf 1187857) (lf 1679555) (lf 16443662549) (lf 1597504)) (node (lf 17044376608779) (lf 7583948873) (lf 3359023) (lf 131957099724906)) (node (lf 56628540203047) (lf 123709622509721) (lf 3309941) (lf 56628540203047))) (node (node (lf 110511187370119) (lf 3825639475) (lf 7181459531) (lf 12214255651)) (node (lf 14161191059) (lf 127008023109831) (lf 1693419988130267224) (lf 15033983072)) (node (lf 87971601793166) (lf 16309215443) (lf 3473729) (lf 87971601793166)) (node (lf 1384489) (lf 14832787611) (lf 95667175669776) (lf 1384489))) (node (node (lf 24740957888523) (lf 35737953558581) (lf 1974385) (lf 16107462768)) (node (lf 47832447000599) (lf 14564270217) (lf 3195139) (lf 126457662455886)) (node (lf 35736342732817) (lf 16443482325) (lf 3539279) (lf 35736342732817)) (node (lf 58827026554891) (lf 15101305045) (lf 10939990040) (lf 58827026554891))) (node (node (lf 96216999387271) (lf 11946770586) (lf 13651113095330339110962) (lf 133052584837166)) (node (lf 118208171532435) (lf 14832738507) (lf 3490073) (lf 128657893703776)) (node (lf 352291) (lf 972895731106496662) (lf 3162467) (lf 352291)) (node (lf 97318524477583) (lf 827491) (lf 1335324) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x85e10b82210cd1 0x85c2df82150b85 0x1cae19186e6842f 0x14122c1c5b50b05) (w 0x1cb629c85058b6a 0x16a4290472f8266 0x1cce02a83108e63 0x1cd637e841f0e09)) (q (w 0x25a39bc5b50a71 0x13c42a1473980aa 0x141a39dc2870a87 0x150239ec5850b52) (w 0x1cfe285828709de 0x14f43a0c5a90b4d 0xa1c3a2c4c10e87 0x130c27885aa8e8f))) (q (q (w 0xe8c15447498a1a 0x1d2e2da851e8747 0x15da3a6c5050b49 0x12fa3a7c5a70b52) (w 0x14142ba4751883e 0x1d562da85a48ea7 0x169e27585a70985 0x17423abc5830b49)) (q (w 0x14523acc719065e 0xa6c0c8854f0ae6 0x1d762d4853c8eb7 0x147a2c3c4ed0b0d) (w 0x1d54297475f8e6e 0x1d8617783c48eab 0xc4215fc2bf0619 0xbc41e4876380a6)))) (q (q (q (w 0x1436278850c8ecb 0x7da3b3c1e50411 0x121c2244769833e 0x1db63a585928ed7) (w 0x14223b7c215050d 0xc4a3b8c5230b2e 0x1dd603187738556 0x1dde0ab81530b99)) (q (w 0x1de60c4823b0029 0x50a3bdc1710281 0x994125477d820a 0x1e063b881348eff) (w 0x13cc3c1c5390505 0x36409b44f38a3e 0xf64352451f82a2 0x1e1e22a84648f0b))) (q (q (w 0x11223c4c4550899 0x1cb409b478b88aa 0xebc1f8478d850a 0x1e4604a813e8f1f) (w 0x1e4e35d86510029 0x1e5633380950d11 0x15042bcc57b0af1 0x156e2cb855a8f2f)) (q (w 0x14942aec57b0ab9 0x13ae27585308f33 0x191634f86450029 0x195632a86bf0029) (w 0xea415483e107dd 0xaa235fc3f1075e 0x1e761f0879b87be 0x1e7e1ee82e70791))))) (q (q (q (q (w 0xfba1ccc3990745 0x13b429143a387b2 0x1e8629f81fb0a47 0xf123d1c1270029) (w 0x14ba3d2c295052e 0x1d0c261452f8b6a 0x1ea629785388f4f 0x13bc29947ab849e)) (q (w 0x1ebe285824f0f5b 0x1ec6204840b09b1 0x141c3d9c5a90ad1 0x159a3dbc36d0f6b) (w 0x1eee2d287b98b6a 0x9423dec4eb0a0d 0x523d6c50b0f5a 0x149a320c6870c82))) (q (q (w 0x1ecc2ac44f189e2 0x1a2c13286f68a4f 0xf7415447bf8d46 0x1a2c1c3869a8f83) (w 0x13bc28547c38d1a 0x142e39b856689df 0x159e35282650e09 0x138c29447378d1a)) (q (w 0x65a271c513046a 0xa6a294c6ed0ca2 0x13a428b47c58a8e 0x3141e344e98322) (w 0x484075813c8a2f 0x194435d87a28f8f 0x1e8e3cb82848ca3 0x19123e4c1290285)))) (q (q (q (w 0x79410147cb8116 0x49404481428f9b 0x1f2e3e586a08f9f 0x50a3e8c1e50899) (w 0x1e8414247d3812a 0x1f5e091813c8fab 0x14222abc5b50aad 0x161c2b547d98ab6)) (q (w 0x1cc639885308fb7 0x4da3eec2930589 0x187433887df8f6e 0x1f8e2d485588fc3) (w 0x10523f2c2f10789 0x1cfc09b47e7883e 0x18f433680148fd3 0x2ec1b080d08c7b))) (q (q (w 0x1adc32680148177 0x19360f1820486c3 0x1fae0fd8771026d 0x11b20dcc1850371) (w 0x13b42ca47ed85ba 0x19c41c3868089db 0x1fbe16183128b2b 0xa1a3f8c41d08d9)) (q (w 0x1db423047f38426 0x166e2da859a8edb 0xb042dac0930625 0x1fde0e7822a8feb) (w 0xc323fcc2c10065 0xaa23fdc293052a 0xddc1e547fd8672 0xb0418a47ff861a)))))) (q (q (q (q (q (w 0x12cc257871a9003 0x1bbc25686f49007 0xbc18948059006 0x1cc639881fc900f) (w 0x143c404c5ad09b5 0x77c405c1910002 0x107426041dd83ba 0x20361c984c283bf)) (q (w 0x203e25384a90ddd 0x1bd2408c43108d9 0x1bda409c4a50952 0x204c3948815895e) (w 0x1a2c25886f4902f 0x12dc25786989033 0x1d7c14248199032 0x136c000481b83f2))) (q (q (w 0xbc418844db89ba 0x2076018831289bb 0x145e09185170285 0x1d5612787550989) (w 0x207e0c281870411 0x208613182650bf5 0x19a20dbc185036d 0xf1a411c66704ca)) (q (w 0x9a426148258252 0x1b5c25486e6904f 0x2036134880c9053 0x105a415c0d30285) (w 0x10141fd482d833e 0x16c228482f8316 0x114c225405980b2 0x20ce17783149063)))) (q (q (q (w 0x1ffa41ac2ef0621 0x15c22847ff85de 0xcbc2e4483780aa 0x20ee3d4877e9073) (w 0xcbc371483d850e 0x210620f84c4907f 0x1362421c4550895 0x7443fc4845892a)) (q (w 0x115426c47f9838e 0x21261328620908f 0x1b52425c4d70891 0x172a426c69f04ca) (w 0x12941fd484f865e 0x12d41fd4851894e 0xf6c3e048538962 0x7e242ac3c50f83))) (q (q (w 0xd041e5476d8eda 0x4f242cc12b10af 0xadc186485b818a 0x217e3d4824c90bb) (w 0x3bc1bf48618506 0x2112431c0130732 0x4ac1e3484588a6 0x219e0e3820490cb)) (q (w 0x8240e3802d0375 0xf344224869840a 0x50c1bd83ca90d7 0xf6c19d83c490db) (w 0x21c61ab834490df 0x1192439c223040d 0x1d7414148758856 0xcbc39245318a62))))) (q (q (q (q (w 0xa5414b83ca8ebb 0x15862d6856090ef 0x104243cc4950985 0xf641f5487b883a) (w 0x24404a863c90fb 0x220617783ca90ff 0x1752441c2bb0619 0x854442c67d0426)) (q (w 0x85c442488783e2 0x22261a983ea910b 0xfaa445c2690d65 0xf2a446c35306aa) (w 0x16a42c2488f867e 0x224e1eb82a89123 0x1f2a44ac35b0551 0x170a3e5c6a10122))) (q (q (w 0x50a44bc6af064e 0x74c21b48998246 0xaa244dc46508d6 0xaa244ec3950736) (w 0x169443c489f875a 0x22861c684c290f3 0xc52451c23104fd 0x177c00a48a5812a)) (q (w 0x20242a345df8bd2 0x522a3c29b0002 0x1dc09f41938326 0x229e11c827e9013) (w 0x1362237c20b08dd 0x5c409f48a986ba 0x10141fc48ab80ee 0x65402282a887f3)))) (q (q (q (w 0x1e8e3d183e8915b 0x22be1ee82eb0791 0xc32458c16f0f8d 0xe241f448b385de) (w 0x9343d48286916b 0x22e603285c0916f 0x90423b84e30321 0x4cc3da836a89c7)) (q (w 0x22f63a983e89177 0x22fe1e582ff078d 0xfea460c0db0265 0xbda1fdc4af0966) (w 0x230e1e383c500b6 0x231612687bd026d 0x9fa463c7a70505 0xea415448c9888e))) (q (q (w 0x82c3f848cb875e 0x1fc61378287098a 0x1ff244fc3a7113d 0x219c10447fd852a) (w 0x16e02d876290cf 0x5023b1c4590891 0xbd422848cd82da 0x23463de824c919f)) (q (w 0x1ed409b48d38266 0xc8c33e48d586d6 0x1ede3db813291af 0x7a445348d981d2) (w 0x23760e381b891b7 0xa6a46fc14d0c01 0x237c09945518aa2 0xfac33948df8236))))))) (q (q (q (q (q (q (w 0x238e137866891c3 0x15b2472c0fb0bc1 0xd7c1f5456d8af6 0x5cc1f8435f86ba) (w 0x23a60b783f091cf 0x14d2475c3230cdd 0x1fc433445358a8a 0xc44015830c91db)) (q (w 0x23c60a283ee91df 0x15a42d485070266 0x23ce1c083ea8ad3 0x15a6074856906d9) (w 0x15a447ac1290c39 0xf541e3811b11e6 0x199c33e83230ce6 0x19c433782af0962))) (q (q (w 0x21bc1778455095e 0xb122b4c4ad0cf2 0xfaa162c30d11de 0xc041e2486f873a) (w 0x19b42b482a9060a 0x3a409945698cee 0x23e618283ea91ef 0x167a47dc3270b7d)) (q (w 0xa6c24d854f0ae6 0x23fe19d82a891fb 0xdaa480c41f0821 0xa6a481c5770f66) (w 0x116447f454b8a96 0x15a62b4866d0cee 0xb12482c49d09b1 0x23ae475866d05d2)))) (q (q (q (w 0x241e17583d70789 0x1782475c8eb0cf9 0xa6a484c36d01b6 0x208c141454f8a9e) (w 0x243614286689217 0x932487c12d0795 0x242c334491181d2 0x244e44d867c9217)) (q (w 0x239248ac3db09b1 0x2396334882304de 0x131448bc7430505 0x19bc17782c49233) (w 0x16163f185849237 0x127c1efc3df09b1 0xf7e2b483de8fc7 0x24761f7835b07e1))) (q (q (w 0x19cc33688d71235 0x19dc44d84af07be 0x13621efc4a50ad2 0x241c154491b8f3a) (w 0x19dc33683df123f 0x19cc44d88ea9243 0x19dc1ef82a91242 0x129425785690cda)) (q (w 0x19dc1af891e87bf 0x19ba1afc3df0cda 0x19cc489832305de 0xf7c240844906be) (w 0x12b425285690cee 0xf7e08d827e86bf 0xa1a475c0670269 0xa64417491384c6))))) (q (q (q (q (w 0x247e05e80d0905f 0x6d21fcc18b07f1 0x6140de41b5830a 0x128e20584a2837b) (w 0xb1a1fec18b07f9 0x62411e42c78526 0x7ae0c381ea847b 0x6ea1a2c2970689)) (q (w 0x102422e41bb830a 0xbde14a82f688bb 0x21fa21bc407086d 0xa5c438487f8116) (w 0x21460c5885090e3 0xfea429c18b10a5 0x100421343fb8316 0x126e201849a884f))) (q (q (w 0x10a20f0c17f03c1 0x60411a44298802 0xcde1478336846b 0xad20d1c17d0345) (w 0xa2c15942b58516 0x60e0c183f48567 0x138a1fac81f10d1 0x5fc0ee44e38806)) (q (w 0x1396272800083bb 0x2273c4e70001 0x138400044df89be 0x138628781908003) (w 0x642287c5110321 0x14540c845118a26 0x144e2a4829a8323 0x133a14dc54d0535)))) (q (q (q (w 0x16cc28144cf8b62 0x13f62d484fc8a07 0x13fa27cc59709f1 0x151428044ff8af6) (w 0x14562d6857e8a03 0x137a2a2c5ad0aa5 0x16bc28744df8b5e 0x144e2d785128a1f)) (q (w 0x152a000c5a30001 0x164428845498b46 0xa6e2c8829a8a23 0x13922a5c5730ac9) (w 0x15cc2a744e58ae6 0x13ee29b84fa8a9b 0x139a296c5370a59 0x61400a44e78a6e))) (q (q (w 0x62e0c58014830b 0x520c3c1870029 0x191c00a41898312 0x153e30d80148a6f) (w 0x522a9c6570029 0x197c00a45658cc6 0x15ee2ff80148ae7 0x522bfc6650029)) (q (w 0x16f400a45918cb6 0x1e0038196802b 0x65a006c00d032d 0x19240cb40118022) (w 0xffc1488182832f 0xffe14c83f88307 0x21421fec40507f9 0xa6442945978532)))))) (q (q (q (q (q (w 0xfee14c83fa8b47 0x14da0c5c2990315 0x1b040cb45378512 0x153e312854e832f) (w 0x15922a9c6c50aa5 0x1b342b945658da2 0x15ee304857a8ae7 0x16422bfc6d50afd)) (q (w 0x171c00a45918d92 0x138e0c084e2802b 0x19dc33688ff06bd 0x16062c081828b53) (w 0x122c2d6c2eb0891 0xd7e1af85690b52 0x15a600680070311 0x108621084230eb5))) (q (q (w 0x9fa211c027020d 0x2c06385af83d6 0x16ce03387e08b63 0xdaa2dec4e50a55) (w 0x19a22e3c4c30f76 0x15bc29a824d04c6 0x8e433380df06d6 0xb9c16245ff8462)) (q (w 0x107c476867c8c37 0x14bc29e85a5098a 0x37c118824d09d6 0xea41ae85e10926) (w 0xfac0a288230702 0x19c41fc8679123a 0xd7c2528681095e 0x19dc15483d50676)))) (q (q (q (w 0xd7e25886670cda 0x16ca323c45b1135 0x5cc30e85bf01d2 0xe041dc82af02de) (w 0xfbc1f5866f028a 0xd7c15283d70c36 0x12bc25286670ce2 0xd7e33c866d0962)) (q (w 0x16ce18587d90269 0xd7a324c1350c39 0x9bc48c435f895a 0x196e0b888fa8caf) (w 0xa1232fc05503d5 0x1d0c26246638416 0x1074360c2870ccb 0x1b1623584650416))) (q (q (w 0x3400880070c79 0x1d6e03181348e87 0x18023f0c495118d 0xcc41e3481f82b6) (w 0x214e1b5811b10a3 0x21fa434c0db1175 0x37c2e348ed8686 0x19b433b879a8b8f)) (q (w 0xdaa47dc3eb0f37 0xa40c248ff81be 0x171e13485c6923b 0xa0a490c54d0b1d) (w 0x24962b789238a86 0x143c2c6c58d084d 0x249e03e81408a1f 0x21a428384750b4d))))) (q (q (q (q (w 0x23bc31e45a79182 0x130a494c3c300b6 0x23d2495c24d08f2 0x46c137881f0b4e) (w 0x19ea40fc3c70cd2 0xe0440f48f5899a 0xd4c1d486710bc2 0x19dc15488fb072a)) (q (w 0x19fc340879b0cda 0x3e431e479b86be 0x34c0a0481f90c6 0x49c091863c925b) (w 0x24c622e84d8925f 0x46c1e349338942 0xb8c08d83c8926b 0x24e625084d8926f))) (q (q (w 0x24ee19882e30789 0xaa43cd83a711f5 0x13623cdc66d0cee 0x19dc3a148fb8946) (w 0x24f603885468e87 0x23ec454c35b1151 0x144e289858c927f 0xc2a2c6c2d908c9)) (q (w 0x66158836d0032 0x12fc26282430935 0xdb405a83368487 0x58c33440b586d2) (w 0x250618082f68563 0xf4e2a4857107a5 0x19a22a4c4570b59 0x1e1a2b8c20b0f46)))) (q (q (q (w 0x1e5c1f445ad8856 0xf1a4a1c2830f2f 0x207c1bf494584f6 0x19b44a287c10b1a) (w 0xef447d481f8cee 0xbac17a881f0672 0x12cc41784490896 0xefc47d481f88aa)) (q (w 0x252617a83c8928f 0x10b43a1494b825a 0x2536191867d0f0e 0x1d0a4a7c47506d5) (w 0x16fc22a846b0452 0x16fe19183250cfa 0x112c47d83571289 0x19ea4a2c455108e))) (q (q (w 0x16fe33f84cd0b7e 0xc0426c84890b5d 0xbda244c2f70786 0x240c1f4495180ba) (w 0x254e25685be9207 0x19f43c384330e85 0x120422549558646 0x12c446c86668903)) (q (w 0x4a4300861d029a 0x19e415783c70236 0x19c42ca85bf12a6 0x256643d878692af) (w 0xac4219857108cd 0x1f0430084d70e86 0xc8c33e86770cda 0x15c62ca8957079a)))))))) (q (q (q (q (q (q (q (w 0x16a645789550b51 0x235c22a876b108d 0x16a633d85a90786 0x19a441182b10505) (w 0x122402e88a70c02 0x15bc2a183090792 0x151e03685468913 0x4d417e83cf063a)) (q (w 0x237c0a680e307d2 0x18f4300861d002e 0x122408d812d0252 0x19ac33a85a90872) (w 0x15bc28683430c76 0xcc41b487b30aee 0x1192244c679055e 0x1a022d4c89b0866))) (q (q (w 0x16542b885bf0912 0x1802244c67112a6 0x1d0e1f485bf8562 0x1ecc2bb8489079a) (w 0xabc2b8833106d2 0x165433889530cf2 0x19dc1fd89448913 0x19fc266867b11ae)) (q (w 0x8f413f45718912 0x122425785708aef 0x239415886c48ae3 0x1e1c16e837f0cd2) (w 0x1e1a158c4550b1a 0xac433d42dd85ba 0x20ba158c67f099a 0xac41de8449129a)))) (q (q (q (w 0x1f0422a86010d02 0x19ec33686770ae2 0xe4c244867f099a 0x1a0416e881f0bc2) (w 0x1f04266867b0912 0x19b433b85710cfe 0xac624484af11ae 0xd12244c7410485)) (q (w 0x241c2b8c3c9018e 0x180615283d705d6 0x1dae1c083af1211 0xda240fc2af06d1) (w 0x3242d848df8662 0xfaa472c3450b63 0xe8c33949098736 0x116447a49458562))) (q (q (w 0x1e6c152867f11f6 0x23823cdc2b10ce6 0xbdc1e448e18562 0xd1400580c7129b) (w 0x214c2d349539186 0x196c30e45a781b6 0x19a413789250b4e 0x1e6c1d785e1028a)) (q (w 0x23841c082b10ce6 0x19f433f8681128a 0x19b447d895308aa 0x1e6c15182a10612) (w 0x19cc3cd89090ce2 0xac433983d90562 0x17fe19885fe8b4f 0x19a61e4895104fd))))) (q (q (q (q (w 0x46c334479b8252 0x17fc3cd861d10d2 0x19c42f088c30662 0xe041cd83af05ba) (w 0xa84184866d07d6 0xac433985a706be 0x13122ffc945028a 0x1dac3dc85a511c6)) (q (w 0x196c30e841f055e 0x25142ff867d0702 0x17841cd86710d02 0x169c1af88e1075e) (w 0x19e22ffc2b10ce6 0xf642d385ff095a 0x2432158c2b10ce6 0x169e22a846b0416))) (q (q (w 0xc8c33e842f0f0d 0x136232dc7c10bff 0xd5c423466988b6 0xc8c2ff867d0552) (w 0x22bc1e386770cda 0x19ec32d82b10252 0x19dc336861d099a 0x17fe339867f0562)) (q (w 0xdba32dc45708c9 0x151a19ac33501c6 0xc2c199831d062e 0xabc00c833506d2) (w 0xe841cb82a88033 0xecc1d582a88667 0xcc449a88f6872f 0xe0c036893c8743)))) (q (q (q (w 0xabc19a80190616 0xf1200cc317063a 0x16fc2d3406d8ae2 0x15b42ae8018866b) (w 0xece17587628033 0x622a3c4a70561 0xcd4224854105c6 0x18ec335867508aa)) (q (w 0xcd603080a88033 0x19fc338801911ad 0x19cc2a3882f0cf2 0x133415884a90cf6) (w 0x21f400cc5ff0cfe 0xe7430088f48a8f 0x19b400c8547113e 0x6633f82b10cee))) (q (q (w 0x21ba2a3c1cf08d9 0x274054457185fe 0xac42528018813b 0xac628a84e08033) (w 0x169e18682d70589 0x169a2ffc3530ec1 0x21fc32445a785de 0xb9c036463b80c6)) (q (w 0x19e617482a88ceb 0xf2c08d892f0c91 0xaac03183690662 0x1926186831111de) (w 0xaa23b1c38911fd 0xa9433a476b9266 0x1f0449c82a88ceb 0xbc01281168f37)))))) (q (q (q (q (q (w 0x135c03648538fba 0x112433682c50546 0x129c00c866f05de 0xb1633b85970952) (w 0xb14437c8f50cfd 0xda400e82b4858b 0x116447d401d86d6 0x1ccc228487f8552)) (q (w 0x22a41da473385e6 0x17fa46bc45505ba 0xae418645ff86b6 0x23bc42c863c91c3) (w 0x24a231ec2ef0e66 0x1d841e488e3818e 0x1d3c1f4476185de 0x6431e866e91ff))) (q (q (w 0x13a231ec67707f6 0x23d233bc21b043e 0x93231ec67f0c7a 0x3a409b447988f2) (w 0x165432486709213 0xbbc33982c50c7a 0x19bc33f84cd0cf6 0x1ee42be850d0032)) (q (w 0x1d0c33985bf0aea 0x19cc162863d0b2a 0xdb43ba8136858b 0xbfe17f88948c7b) (w 0xf2a179c2f30621 0xaa2324c3430256 0x19ee22a82dd1152 0x11aa3a1c23b04fd)))) (q (q (q (w 0x9e41e3489588aa 0xcec494c493121b 0x150c485492f893e 0x165425883e90afa) (w 0x16fc2528681095e 0x167a162c673058a 0x1ee431e45bf8a9a 0x18f62d585a50a1a)) (q (w 0x19bc16283cd0ec1 0xcf41e349338032 0xa9422d88fa926b 0x4d4091861c9273) (w 0x18ee031811b0c76 0x23d633f893311e9 0x23d20dac1c70369 0x12b447a493d895e))) (q (q (w 0xf2417885ae928b 0x19bc494848f11c6 0xfe416283cd0032 0x251447a89330cda) (w 0x18f6074863c91c7 0x187431e88230985 0x120c33383c70252 0x19bc16283cd0962)) (q (w 0x125449e86710032 0x23d4471849d0d02 0x208e15d83128c7b 0x24f431e84a50b29) (w 0xb141f2867311ea 0x3f409e42c58ce6 0x16563ce887e87cb 0xb141ec876110dd))))) (q (q (q (q (w 0x242a31ec0190cde 0x1872339c5050a72 0x18ec09b83c711da 0x12c433380df0ce6) (w 0x19c434083ef028a 0xebc2f083ad0736 0xd7c16b831300c6 0xb141ec83eb0c7a)) (q (w 0x93a00cc0190cde 0x60c20842c58a6a 0xeb6194855086bf 0x1a222f0c3250d11) (w 0xc9c2e0461d8646 0x1a3231ec6890c77 0x1a5a339c6970646 0xc942e047618646))) (q (q (w 0x199e33387950106 0x9fa3cac26f0d35 0x187434b486f83ca 0x238e0f4827e90ff) (w 0x23b61c9826f1285 0x64247ac75f03f1 0xf2a0c8c20d0422 0x3432042118252)) (q (w 0x6d2485c6910022 0x242a0dac02903fe 0x232c0ba41ff800e 0x24a603f82069217) (w 0x442499c82f08a1 0x3ac0a1493d82f2 0x6ec10449458246 0xfbc346495190ce)))) (q (q (q (w 0x255e018820892ab 0xf12449c35b1125 0x1f7a063c3c9018e 0x124c25c47df81b6) (w 0x48432043f987f2 0xeea4aec12512b7 0x90a1dbc3b70546 0x1a440ff42438b7e)) (q (w 0xeee043820683ff 0x16fe10a841f0d81 0x1b0626287570829 0x19023abc1cd0375) (w 0x80a4afc08100f6 0xae415449618352 0xd5c25149638f3e 0x167c24d49658906))) (q (q (w 0x1f041e349678482 0x76c27881f892d3 0x226607f889892d7 0x6223d5c7ab050d) (w 0x3fc3eb40c38186 0x25b619385cc8faf 0x8224b7c1e30aed 0x22924b8c187030a)) (q (w 0x1eaa452c293052a 0x49c09f47ab84c6 0x25d6177845092e7 0x6860d0819d1015) (w 0x7dc12881db1145 0x228e10a89129017 0x92a3afc75f03ed 0x206a489c5390a5e))))))) (q (q (q (q (q (q (w 0x3140a14977842a 0xd541e449798246 0x41a4bdc90f068a 0xd124bec0030016) (w 0x67c37e497f86aa 0xaa419d89689303 0x26160cc81f69307 0x11923eec2d70fb9)) (q (w 0xc04228442f885e 0x8543b649878896 0x262619186a08edb 0x1cc2dd498b8d4a) (w 0x1942e4498d80d2 0x1a924c6c98d0c4e 0xc8c357498f8646 0x26064c0868c9323))) (q (q (w 0xdaa4c9c2af0fbd 0x262c357499581d2 0x18840aa85c29317 0xc8c31541558d4a) (w 0xf224ccc627132f 0x1ba24cdc2eb07ae 0x267e379899d8646 0x1fa2339c6730d11)) (q (w 0x266431a49a181b2 0x268e07488c49333 0x269631a83230c4d 0x1b8c38c82af0615) (w 0x26a610a86a0934f 0x26ae35080730c41 0x1c4c00680070ac9 0x26be094827e935b)))) (q (q (q (w 0x81410180531239 0x26c61938626923b 0x18bc003800d0a9d 0x19124d9c62f0022) (w 0x78c00389b58022 0x344da49b78d52 0x19124dac6a9000e 0xc9435249b9811e)) (q (w 0x26e24dec5c31377 0xc9435049b98112 0x130a4dfc5c30d4a 0xe1c35148ff91fe) (w 0x48409286449383 0x271616180329387 0x271e35582af0d45 0x80a4e4c4ad095e))) (q (q (w 0x249a0e4c1cf0392 0x25417b49cb82da 0x50a4e6c3cb117e 0xc9441f49cf8cce) (w 0x27460b78140907f 0x524e9c45508cd 0x275604780830112 0x17524ebc9890d5d)) (q (w 0x22fc17b49d98646 0x23c0a149db8796 0x22624efc10313bb 0x277c0c38341139a) (w 0x7940f1812910ee 0x278619286fe939b 0xc2a4f1c3011139 0xac0a149e58aae))))) (q (q (q (q (w 0xcbc2eb49e78206 0x27ae157868893d3 0x11424f6c3270bd5 0x12b41fc49ef83ca) (w 0x1b644b6870093e3 0x20fc4ec85c892db 0x276a4b6c96d107f 0x24a242dc00b10b6)) (q (w 0x1fc1004929834e 0x81a4ecc223034e 0xfc24f9c027005a 0x2042a749f5828a) (w 0x18943ce49f780f6 0x107c23049f98c5e 0x26ca4fec21513f7 0x133431949ff8452))) (q (q (w 0x18dc21887871403 0x8942364a03894a 0x28065008636940b 0x265a501ca031365) (w 0x82c0544a0787d6 0x171e1c685c69413 0x282e2f184b70bd9 0x283634d838d0bc5)) (q (w 0x283e2ef838d0afd 0x28461c3838d0bdd 0x28442fd83890e09 0x1ba41c985ec9423) (w 0x1b5a509ca110dee 0x1e4a50ac5eb0712 0xe242fa4a17896e 0xe243814a198dfe)))) (q (q (q (w 0x1541014a1b8bf2 0x12dc4e086b2943b 0xe1c31449c18956 0x287e25584b70c72) (w 0xfc250eca1d040d 0x7341034a219196 0x2243264a2383a6 0x289e1e683c6944b)) (q (w 0x1ddc2dd816b0c55 0x28a602880608eef 0x22ca515c0730d11 0xe6c4494a2d8572) (w 0x28be0b883ee9127 0x165a1fec29907f9 0x10142d14597880a 0xfee20283fa8b47))) (q (q (w 0xbfa0aac77702a9 0x2144fb42ff852a 0x245624f89148eef 0x259a2b4c0110ad1) (w 0x3c44e5496788ee 0x230e3d288c29397 0x216a4b1c29312c5 0xa8430d485b8246)) (q (w 0x24be1ed892e8c37 0x10820d0c17d0341 0x1e944a944218802 0x15a60cb856892a7) (w 0x23b24b7c00b12dd 0x121425148ed82d2 0x27de113846c890b 0x1052415c0631055)))))) (q (q (q (q (q (w 0x10242334a31855e 0x1741884a33880e 0x28de0ae8604946b 0x1bf251cc3270bb1) (w 0x4f251dc6df0646 0x2444114a3d81e6 0x3f40808970947f 0x1dee041877a9483)) (q (w 0x1ca2521c093100d 0x25c2522c71b083e 0x442bf4a478022 0x292638a8007001a) (w 0x23ba525c3eb0d49 0xc1c0304a4d85de 0x293e04380a8860f 0x1b92528c43308d9))) (q (q (w 0x62a529c5d7064e 0x1014003800d0022 0x295e008818494ab 0x16ea52cc89f07d5) (w 0x283434549b19362 0x297620f84c094b7 0x47608f811d09cd 0x243a52fc1ab04b5)) (q (w 0x89c1024a6185ea 0x299603f820894c7 0x9fa18cc3190aa1 0x6b41044a678256) (w 0x29ae41b876694d3 0x11b2513c331144d 0x4ac48e4a6d885a 0x29c6157862694df)))) (q (q (q (w 0x9a41c680df0ea9 0x29ce3d082808eab 0x4400680070b21 0x1c0c34a758e16) (w 0x1c1b04a778022 0x29e636e8011001a 0x29ee36f819f0d11 0x29f626683e90e05)) (q (w 0x101e203840908c9 0x1b92214c9210851 0x3642f6492180d2 0x36c3454a7f81d2) (w 0x5253fca7f0bc6 0x1c2a94a81801a 0x1c1e383800d0022 0x1c724d6c0111359))) (q (q (w 0xc2a541c69b033e 0x2a1e1578a8580e6 0x1eb2544c0e9049d 0x11cc2094a8b81d2) (w 0x85414244738982 0x98c0a78282951b 0x2a4603986d8951f 0x1fa2549c0730fd5)) (q (w 0x168254ac21300ca 0x85c357452d8a5a 0x73c1164217910e 0x16861398a78845b) (w 0x217e131885f1145 0x81a531c08314c5 0x1943144a97834e 0x2a6e02581e09533))))) (q (q (q (q (w 0x7ea54ec2230a51 0x20d254dc1f71536 0x31c3c94a9f80c6 0x2a8e06981329543) (w 0x1fba552c34310c9 0x19dc1d64aa78102 0x193603c864c875b 0xf2a554c2ef018d)) (q (w 0x111e1a18493088e 0x14a2555c0930621 0xba42264aad844a 0xbac22642e988ae) (w 0x20c222bc457155f 0x664128483187e6 0x2ace0cc82009563 0x1efa55ac3270dad))) (q (q (w 0x39426d4ab7894a 0x274e21689d29573 0xfaa55dc4d708d5 0xa43ab4abd9196) (w 0x141429c8a8e8eaf 0x294652882a8957f 0x2b0613984310995 0x77a561c4a50de9)) (q (w 0x38455c41df8e82 0x16762ce849a9573 0x2b16037806b09c9 0x1e6a563ca7f0c51) (w 0x3b43c94ac98a92 0x2b360e987869597 0xaa2567c20b1129 0x21c426c4ad18866)))) (q (q (q (w 0x2b4e0b983ee90e3 0x7e256ac1710745 0xa0a56bc21300d2 0x16f411a4ad984ca) (w 0x2b6e48486828b7b 0x2a2256ec0630f19 0x4b413f47bd8f7a 0x4dc3b881fc95bf)) (q (w 0x2b8603287ea8ee3 0xd605082d10069 0xdba050c72d0269 0x62168c28b051e) (w 0x2dc2de4ae383ca 0x247400c45bd8302 0xcae195855095cb 0x234607488d111ed))) (q (q (w 0x1e32573c08d10cd 0x97c0c84ae980ca 0x2bb6191872495d7 0x20b2577c0430151) (w 0x8a44084af1855e 0x29960f28a6495e7 0x2ac257ac0930411 0x84c5744ab189d6)) (q (w 0x2ac6558850695d3 0xfa257bc09310cd 0x7941ef4af9870e 0x22f61c388bc87bf) (w 0x2bee37283250bad 0x2bf613180df10c1 0x178a515ca2b0c3d 0x17923cac8210f2a))))))))) (q (q (q (q (q (q (q (q (w 0x1772410c8211116 0x222e1b28a7f01be 0x36c57fc073026d 0x65c0068a769603) (w 0x2c0e037811c94ef 0x2c160208273022d 0x19e622482950cf1 0x15a2583c4550d89)) (q (w 0x2c2e44a8b098452 0x1b92586c2410b79 0xc8c587c6e1099a 0x2c4e26687249623) (w 0x13344d6c7131359 0x1a440d4b1594ea 0x9942e04b178426 0xa0c1098b198bb2))) (q (q (w 0x11144a04b1b850a 0x13342c8494180ba 0x1c7a58fc565163b 0x13343564b21899a) (w 0x8a44e94b2383d2 0x2c96266870a93a7 0x2c9e1e883cf0aa1 0x250a594c4cd0de1)) (q (w 0x12fa595c38704ca 0x2a22201c4030802 0x55c1438b2d8f52 0x2040d989c4965f) (w 0xd824e2c03701ee 0x1c3a598c12d0256 0x445404b339466 0x2bac1414a81800e)))) (q (q (q (w 0x1cc6398825095d7 0x2cd60b1816b0b71 0x28c259bc0ed0a9d 0x9943734a31833e) (w 0xe1c4a14b398d12 0x250e0b189429677 0x3400380110ae5 0x182e0b1860a967b)) (q (w 0xd8259fc3230dc9 0x116433c4b418646 0x53430246798552 0x1ab426686b09687) (w 0x2ca659486f4968b 0x2d1e14a82f50325 0x2d260ab81510bc9 0x2d2e0ab81690bb9))) (q (q (w 0x1c6259ec70f1679 0xe4c3734b4d855e 0x173c5404b4f8bd6 0x264e03989928b9f) (w 0x1142540c3010791 0x1c52b4b5183d2 0x114252bc00d032e 0x1e040fc4b53830e)) (q (w 0x2d561ac81168f03 0x1bca5abc4cd0bf1 0x1bc25acc5f70712 0x1dc4b94a199432) (w 0x2d6e09183e492e7 0x85a490c9210bad 0x91c445421783e2 0x186e14f861a9117))))) (q (q (q (q (w 0x2a52574c15315d1 0x100c1214a9582a6 0x100e02b897a8487 0x3f608080fd030d) (w 0xd141aa82a51299 0x62413f494d93b6 0xf94013840301fa 0x4a443b813f027a)) (q (w 0x2d7e005840296bb 0x1b9a538ca710c61 0x51c30a4b61855e 0xf5c5104b638c6a) (w 0x27b42db43d795a6 0x288616886b893db 0x2d96378838d0be9 0x1ec25b3ca390e4d))) (q (q (w 0x6943e64b6987b2 0x2db611b818896d7 0x2dbe377838d0be5 0x17da5b8c0c70ac9) (w 0x1140544b6396c6 0x1bcc1c3870096e7 0xf645544b758e4e 0x28760d28a1c96ef)) (q (w 0x177c5bcc26f0b7d 0x2dee2a986450ae6 0x2df6322826f0bbd 0x2d2e5a48b4b0c41) (w 0x170a0dcc1cb0371 0x5ac4ea416782ce 0x5a42ef41cb9372 0x72c09f81251386)))) (q (q (q (w 0x2d2c5ad8b4b028a 0x72c0a049b9828a 0x1f1a0e5c14501e6 0x58c30a49d582da) (w 0x5143e381ca96ff 0x2e0604188cc8397 0x9fa5c1c07b05e5 0x22944b84b85936e)) (q (w 0x72e0e589b8970f 0x11324dcc1e315bd 0x252c17a844d89ae 0x1ac426686ad1646) (w 0x31a356c6450962 0x2c8e1778adf9096 0xc8c350812b0b5e 0x20bc356800b046e))) (q (q (w 0x2d0c31046ad8962 0x16da5c4c9c31687 0x1d642df832f04de 0xbcc26685f48eb3) (w 0x9bc19185eb00f6 0x16fc13785f90b7e 0x133439987169717 0x2e2c38d83230dbe)) (q (w 0x64258882f0eb2 0x3144324b8b8d5a 0x7540564b8d879a 0x96c0bb822d04ea) (w 0x7dc0cc8b8d0286 0x206c29c80630e96 0x76c3ac82850f46 0x2e2c5bd823704fe)))))) (q (q (q (q (q (w 0x64356821507c6 0x4b40958b7a815b 0xaa2056c019015a 0x282a13ac2b70f3e) (w 0x91c05683870726 0x58c0b485da815b 0x206a056c6ad015a 0x282e13f875983b6)) (q (w 0x25ec17a82f11621 0x21144fe4b8b8016 0x12dc5c548458ea2 0x12dc4bd4b8b8962) (w 0x16c417786de971b 0xf2442285530646 0xf343a084ed078e 0xa143d1853d0a7e))) (q (q (w 0x6435682151716 0x1db25c5c12d108b 0x1144229806303b6 0x2c7417784490622) (w 0x12c42b2832306c2 0x4ac0c58553083e 0x6435688451716 0x211659287128edb)) (q (w 0x2c4bd82f51651 0x1db41c384b1096e 0x3ee07d8aca963b 0x14e412d874b1309) (w 0x76c53b828504e2 0x8dc25b827f0dda 0x85458e80fb142e 0xe1c05680190d5a)))) (q (q (q (w 0x4ac50b40fb8eda 0x1db41c380fb025a 0x2b451e85fc81f7 0x3ec0ab8163028a) (w 0x4942fe40ad8d5a 0x26160798b368edb 0x17f450bc1210af5 0x58c0ab80ad0eda)) (q (w 0x2c82056c6ad01f6 0x1c94005897b05ea 0x3ee05684b1096e 0x12541e4844509b1) (w 0x9bc47688c7079a 0x18c44387d48d5b 0xa12565c14313aa 0xbbc04e475f8ebe))) (q (q (w 0x1843af888715be 0x23740dc8acb115e 0x3b412d85a30332 0x29dc35685f704e2) (w 0x16bc13f8b7503b6 0x3ec2b98237096e 0x1c3c357801907c6 0x4ac2b9409d815a)) (q (w 0x2b404e80fb825a 0x27605686af16fe 0xf2419883cd1205 0x59c2f240ad8796) (w 0x51451e880902cf 0x153c4c2813c8373 0x5742f246ad8bbe 0x5140a0860501e6))))) (q (q (q (q (w 0x3cc2ed488780a6 0x694204800c91bb 0x240e0f18a6b0896 0x21140068ae71621) (w 0x9fc11c882f1206 0x12c438d498583c6 0x233e0f388ce94d7 0x261609689850139)) (q (w 0x794565c23704fd 0x2c460c3827e95bf 0x17d258ec8770312 0xf344768b2596ae) (w 0x2cde07680c510ca 0x2cdc12d825d1231 0x6945a28387046e 0x12c4594884514ee))) (q (q (w 0x246611b8adf04fe 0x13345354b37883e 0x12dc59b8adf0e2e 0x29ae4c2809d163a) (w 0xc8c22882ef1661 0x1594266859103ca 0x29ac095818b0962 0x17f24c2c09d130a)) (q (w 0x29ae5a1816302ae 0x29aa356c1690d59 0x72e04e89850396 0x20bc39289031641) (w 0x8e60f1827f0472 0x240e38f84b11625 0x27411c857315be 0x2760e580fb0396)))) (q (q (q (w 0x1c8a07dc0890ef9 0x1ca44bd84cd05ea 0x1caa0e5c00b0962 0x8545058063106a) (w 0x8e613f868103d6 0x1c8c26684b10e51 0x15fc11b823915be 0x27439386b30396)) (q (w 0x4942bf41cb896e 0x4b42bf42398242 0x72e0e5809d0256 0x1acc0e581630c31) (w 0x104054409d813a 0x114414a81888397 0x1a0656f81e504fe 0xaa2076c0ed04b5))) (q (q (w 0x89450e46478c8e 0x8940d282028e57 0x1a0417a897a8efb 0x28c44a498595be) (w 0x2d7417787c90136 0x12dc22481e901fa 0x16ba50ec4551086 0x72c2fc4b138312)) (q (w 0x82c55d41cb8bae 0x211a59bc3cd0f46 0x271c3504b4392ca 0x16362c6830c96af) (w 0x10cc26b846f0f45 0x11be42283cd001a 0x2d762d782371639 0x2dfe1c384b71651))))))) (q (q (q (q (q (q (w 0x2d141548b5d08de 0x2d5c4f2446f908a 0x2cdc2ba86a11356 0x282a4f2c3cd07d2) (w 0x1b5c0398abb0416 0x27941c389c1143e 0x12dc50e82ef04ee 0xf6c171846f1086)) (q (w 0x21dc1e388bf0796 0x11be00c809d105e 0x1c5e38d84cd0e2d 0x105432c86c70841) (w 0x8340f981cb099a 0x9bc142830b0416 0x150c2ad858704d6 0xc5c2b7856b124a))) (q (q (w 0xabc1a38369064a 0x12dc1988b29068a 0x2c3c5a283c905c6 0xbc4006871716fe) (w 0x2d742d8805700a2 0x1ec41e4846f0032 0x7ce237809d1686 0xef45ae85b11719)) (q (w 0xef43c5846f03e6 0x20bc04e846f03e6 0x1056395800c83e7 0x2464008841d1409) (w 0x12dc4228415163a 0x12dc4c2809d03e6 0xb820f9c82f03e6 0x7ca20ac433115a)))) (q (q (q (w 0x1e945a941f38962 0x112414a81868843 0x2c7c22a884300b2 0x20bc0f9812b025a) (w 0x16da0f9c4b1013a 0x20240b5c16b02d2 0x3ce0a281b901e6 0x4f407986ad0c89)) (q (w 0x3ce0a2813107ca 0x2e240928163142d 0x58c0b488dc8373 0x51402988870282) (w 0x11be3bb831287cb 0xf9432281630af5 0x29ac0a28b5b01e6 0x5842e140f383e6))) (q (q (w 0xe8a0b0cb350c0a 0x116448d41f3828a 0x2545c343e58542 0x1dde11b85ae8d5b) (w 0x4b44bd48098256 0xbb41e248878016 0x23760918934915b 0x2466152830100d9)) (q (w 0xf2212cc25904fd 0x1e8248dc2ed025a 0xbca49ac76f042a 0xd0443242f38116) (w 0x22b645688c292f7 0x7f24c2c21508c1 0xdc448349c189e2 0xbc44434371913a))))) (q (q (q (q (w 0x222e4458ac693cb 0x1dfa31ec63d0d2d 0x57c2db4a17833e 0x249e0818926943b) (w 0x165444e833f120d 0x9fa50fc3950f62 0xe342f54ac7939a 0x56c0b285b8963b)) (q (w 0x1a5c50b8718966b 0x287650e85da942f 0x252259bc97d0285 0x1840534949824e) (w 0x19f650b867c814f 0x285e09081250ae5 0x22aa5a1c1e312a1 0xb0c4194b5d824a))) (q (q (w 0x2e1e068811296ff 0x28725c4c27b0895 0x20843414a1d966a 0x54c0a585b89717) (w 0x2e3619186548b73 0x18142f281470c41 0x2e3e0a785da828f 0x2e4654780d90e5d)) (q (w 0x5ac2f781650b99 0x2e3e0a58b8e82d7 0x525c9c3230e09 0x54c2e4401580d2) (w 0x28ca2e4c6a10c4e 0x52c3154a338416 0x2e5653586a50c1e 0x13825cbc7af0265)))) (q (q (q (w 0x85414044e184d6 0x5ac0b386a49733 0x5ae30586a082cf 0x16da305c795050d) (w 0x56c0af85df16ba 0x1db44558b348b6f 0x4c42db85db0af6 0x17740ad85fc8b6f)) (q (w 0x50403e8a1c8bbf 0x16de3eb85b70206 0x51e0a38b8f0bbd 0x17022efc19f0fa9) (w 0x16ba3b6c5d1033e 0x89454b4b358ef2 0x2e6e3ca8a72971f 0x17ac0b487971145))) (q (q (w 0x1b6435086e30d12 0x2e7606c8afe8f2f 0x1a5a5cfc1e3030d 0x8545d0c719033e) (w 0x1ebe3d78afe9747 0x27ea5d2c17107e1 0x13f429e443b8876 0x2ea606c87ae974f)) (q (w 0x17f62fe815f0b75 0x1b62466c0f51199 0x58c380416b82d6 0x67c5d44bab8c2a) (w 0x2ebe3968a8c975b 0x2aca2dcc5b90bf9 0x4dc127820b00c6 0x150c2868535050e)))))) (q (q (q (q (q (w 0x62401382088bfb 0x29a2559c23704aa 0x81400c4a69804e 0x29fc445861e9763) (w 0x2ece0cf87309117 0xdba3efc0730fbd 0xabc1b74bb58f6a 0xac00f82e0976f)) (q (w 0xb16162856e9773 0x8125ddc98d1345 0x172a3abc2030eae 0x19c09b4a999532) (w 0x2efe1918702977b 0xc443f782f10ac9 0x2960bb80a49783 0x175a4f4c08713d1))) (q (q (w 0x9bc3f44bc38442 0x1dbc5d3810c978b 0x2f1e2a18284974f 0x35408680af0265) (w 0x1f403b8564815f 0x2f260b1861681ab 0x15925e5c4a70e35 0x1ac25e6c0f101d6)) (q (w 0x7cc3814bc99792 0x1e741f74bcf9792 0x5143c786d10e26 0x44a3c7cbc90e06) (w 0x238a05dc3ed0176 0x2a9c5224113824a 0xcb419486e50486 0x1d0419785d70646)))) (q (q (q (w 0x90e39486cf0a0e 0x9bc471c5050f05 0x2f4606c8818954f 0x1fbc02d81230ac9) (w 0x5b42fc8b790e36 0x2145e781430282 0x91419488fc97a7 0x130c1f48425069e)) (q (w 0x15043a08579098a 0x9bc3b78ba70a7a 0x5b44b98bcc848b 0x2f4c06982450bf2) (w 0x19fc5e786cf0e22 0x2332122c729167e 0x17e419186e5010a 0x9141c383930dea))) (q (q (w 0xfac38142458e52 0x14b411a44258646 0x12cc38d452d8936 0xe0439483b716f2) (w 0x122429e48fd8216 0x27142cf8a8d148a 0x19434c8ac50bae 0x4d437a80e901c6)) (q (w 0x18dc1cc82430266 0x209408d85f90aca 0x25a439488fd10ca 0x1c4c2ff87e50ed6) (w 0xa8c33086cf0da2 0x117c1a98347054a 0xd6c19186e507c6 0x18da121cbc90702))))) (q (q (q (q (w 0x2f3c1f78b0102e2 0xa0429c850514a6 0x17e42ff826f0dca 0xea449886f50e52) (w 0x90c381889d074e 0x1b44389845f042a 0x90e1ae835b054a 0x209408d88c10c6d)) (q (w 0x1b4438988e312d2 0x1ca42fc8bcf04de 0x22741d383a90dea 0xa9415186d10e26) (w 0x20621a3c35b06a6 0x209408d86371722 0x5a41db836512d2 0xa8c36887130216))) (q (q (w 0xd1c381835b06a6 0xb3c59343a78976 0x1ac26283e909ce 0x4d43a0857901c6) (w 0x238c29e85410266 0x3dc52f44898506 0x122412e82650d32 0x46c13c8565002e)) (q (w 0x25a430b89ad0fca 0x1b3c38888651186 0xd4c15183810cc2 0xd6c1218725108e) (w 0xd1c3c7870306ba 0xe9c2fc83990dea 0xd1e3688713054a 0xd4c1a388250c6d)))) (q (q (q (w 0x36c574434786b6 0x209457986370bae 0x90c3928353135a 0x1c4c19986f506b6) (w 0xeac2fc86d1054a 0x2efa121c3470e52 0xb5c459434787b2 0x1ac41058adc86b7)) (q (w 0xeae09483c8874f 0x622244c77306d9 0x9fa30bcaf5011a 0x276a330c2370182) (w 0x1aca3b9c12b018a 0x95c57a478f81e6 0x228212bc2370312 0x94c13f47bb8f76))) (q (q (w 0x78c433800c84a7 0x271625686aa91fb 0x191a52fc7d313b5 0xa84152865b085a) (w 0x196e5688786885b 0x291a568ca030c71 0x612523c00d000e 0x1441834add83c6)) (q (w 0x28d2579c3110152 0x151a51ac1eb0cbe 0x151e21884cb0862 0x4ca5d3cbb91045) (w 0x82400c4bb99116 0x7ac02e88869793 0x2f4e3cc81fc979b 0x27c624985a313e1)))))))) (q (q (q (q (q (q (q (w 0x2f562f280df0d05 0x254a5c5c7951715 0xf8449c4bd787b2 0x2f660a78b0087c3) (w 0x230a5edc7670031 0x15da5eec45b08aa 0x2f860058bdf80ba 0x156c1b7893b0615)) (q (w 0x3a428385090f66 0x46c2d94be39212 0xf144b482e317cb 0x11545644be78f4a) (w 0x2fa6171830a9593 0x237615487c111b9 0x2c525f5c42f0f35 0x129422a84d30a8e))) (q (q (w 0x129c254861b17d6 0x2c3a2a3c7fb080e 0x2b2636e86b71592 0x2b2258acbdd09b1) (w 0x165c22a84a5085e 0x12945874ac98a8e 0x151e2a38ac917bb 0x79450a87970cdd)) (q (w 0x12a4265844b0b42 0x29e436c84350956 0x151c26c83cd07b2 0xecc36e86b70f36) (w 0x5141f6816a8b43 0x1a8426a875f02d7 0x7943378a7b042a 0x1a84255844b03b6)))) (q (q (q (w 0x2f742d085470dc6 0x3640a787aa8b43 0x754054883e8f2f 0xfac26586d9039e) (w 0x18c2768461083a 0x85414287d50a7e 0x75625586e314f6 0x132c0e981cd0f99)) (q (w 0x5ac0ea866f0392 0x134c53c894b060e 0x114c350854709ae 0xf220b5cbdd0b42) (w 0x5ac22284d704f6 0x129c2cb8bdd0b42 0x1ac55c813282d7 0x53c5c841cd8296))) (q (q (w 0x168659c86a083ab 0x19be1c680db06d5 0x80c55683d9133d 0x1b5c13f80c9078e) (w 0x23c3c98121012a 0x2a74101483f8112 0xbbc594499f8132 0x2c064899f0796)) (q (w 0x4d408d827f000a 0xa1429c85050c52 0x2ada4cfc0630d46 0x2d743c94a158962) (w 0x1ba431488b11396 0x56c0b1814b0bda 0x183255cc60d0d46 0x2ae42e586a302be))))) (q (q (q (q (w 0x1cfe39f81349573 0x1e325aec02f05c1 0x4dc282853915d6 0x7ac32f8b3695d7) (w 0x21841188a0a966f 0x4f409f80d300c6 0x2f7654b89709723 0x1d23cbc2150f2d)) (q (w 0x27c00084f70646 0x5040fb817b0096 0x34c06e80d70e96 0x17b445187ab0a72) (w 0x18c55c86b90c9e 0x12e10a813107c6 0x5b44e58651027d 0x12c4278075928a))) (q (q (w 0x18c338868b033e 0x13c429a880a8097 0x12e02586a2813f 0x2a6c125818f0469) (w 0x1dbc29c874b0a5e 0xcb415940d7842a 0x24ca06ec441082e 0x1bc406b82ef08e2)) (q (w 0x1474295855501ba 0x76c0708ac509be 0x14bc2c181f7049e 0x193c3b785390e96) (w 0x67c2068ab90d72 0x1cc36b806f00d6 0x20d4594406b842a 0x1ac3df8ac308e2)))) (q (q (q (w 0x1b5c031868b0d46 0x19c4025862900e6 0x5bc3d585ec8097 0x2ae40a1813f01a6) (w 0x35e0b786be80d7 0x18c54c812900d5 0x1eaa035c6a3042a 0x1d40a085ed01a6)) (q (w 0x16fa03acab902e2 0xe041d886f70f7e 0x1e5c2f6817307e2 0x85403580750c52) (w 0x18c02586e90d46 0x19c4345819f1572 0x1ae10a87d48097 0x1a2c0cf8ab90d46))) (q (q (w 0x2ad2025c04b0ce2 0x4a41ec83c905de 0xe8c0b885cb1652 0x1d602586ef095a) (w 0x1b5c2e580851069 0x12b45948323065e 0x1d4374804b0dde 0x3761ec899c80eb)) (q (w 0xf1c0c7c0c90479 0x141409a811b1416 0x129c3df876f0a72 0x85403a86291572) (w 0x1bbc25686710d46 0xb0c55042358096 0x2794594883305de 0x8d403180730dae)))))) (q (q (q (q (q (w 0x12b403a86290ce2 0x1b5a03ac04b0dde 0x2ca43e080dd145a 0x12b403a86ed0d76) (w 0x1afa025c04b0dde 0xebc473407582e6 0x138c48b84c082e7 0x104a10dc21f0436)) (q (w 0x14fc2c184ed0876 0x107c10d82870a72 0x2ae405984a50dee 0x87e37786f10dea) (w 0x86c209883113f5 0x14fc20f858309da 0x79414188170a72 0x92c12780b3043e))) (q (q (w 0x2ae42988ab90dde 0x1a2c37a84ad142a 0x1f42059c6a30096 0x1ba210dc45905d6) (w 0x86c1cb832310fa 0x12c37686bb1652 0x98c2f687bf08e2 0x25d210fc6a30d16)) (q (w 0x1b5c02581e50b2e 0x11c459487bf043e 0x2ae43c1421f8166 0x1d9a11ac6a3043e) (w 0x18a40e3813500c6 0x21bc08d812914de 0x92c0f282310a52 0x8d4282852f1652)))) (q (q (q (w 0x12c3458ab90d76 0x2ce10f80b308e2 0x18a210fc1b115e9 0x2ae41414235826a) (w 0x23e44ce42b38d46 0x117c06e84d91262 0xb0e30d893081bb 0xcbc2e58a9d0775)) (q (w 0x1b5c16183d90dd2 0x131424a838101ba 0xacc29e87410982 0x107c059819908be) (w 0x10e459484ad0dde 0x9e454040dd8096 0xace24e89051262 0x2adc26680dd102d))) (q (q (w 0xf7a06ec4391652 0x18a44cf8135047a 0xa1429c883f0a0a 0x18c3518ab9094a) (w 0x794101820b0ece 0x37437880b30332 0x135c22543df8096 0x18a221dc1e50827)) (q (w 0x21bc08d8135107e 0x7943b380631572 0x8f441f899e8883 0x80c10587671572) (w 0x1bc4059819903ca 0x1234271c04b01ba 0x141405981990882 0xf7c3df82830a72))))) (q (q (q (q (w 0x12c35180dd0de2 0x23c31444419572 0x46c02981350f26 0x1d9c031823d10de) (w 0x14e428280b30332 0x1bc41ef87bf0506 0x2ae402586a301ba 0x46c0908234891b)) (q (w 0x138c43742359572 0x1bbc256848d046a 0x1104225845313f6 0x14e429f850509da) (w 0xf7c37b87bf0506 0x1d9c10180630416 0x1a8c06e86f103ca 0x2ae402580b30332))) (q (q (w 0x2ce0f288428097 0x1d1a06ec1c30a1d 0x11ac232820b083a 0x77e0ef853c8387) (w 0x22543c381d30a51 0x8d6594804b0de6 0x6d620d81b50625 0x4d409b80e50239)) (q (w 0xffc4978a5087bf 0x1aec4238669095a 0x1bcc11a8aad0dda 0x1bcc5568abb0096) (w 0x77c14144418096 0x134c37b87bf08ce 0x2ab42208495093a 0x12c3798ab90a52)))) (q (q (q (w 0x70a0efc6a3046a 0x1efc24a8ab909a6 0x12c379849d0dee 0x16a20e1c6a3046a) (w 0x12ec37684d7095a 0x11b40e781168883 0x17b41c08465808e 0x10cc55c88ed07d2)) (q (w 0xe042328a1288cf 0xf3c2a689670986 0x1bac374846707a2 0x15e429e87410d72) (w 0x2ae414184bb0a82 0x1f22232c4330592 0x222c5cd846780c6 0xfac23688cb0416))) (q (q (w 0x344069843308ca 0x24bc3bf824f0552 0x2a9437783ff033e 0x1bb434586bb095a) (w 0x183411a804b0de6 0xa0c29c84bb0a5e 0x211c33486a31572 0x1bcc11a86710882)) (q (w 0x8d423888170096 0x8d429481c3156e 0x67c402404b83be 0xe0c1c285508387) (w 0x8d6449893e83bf 0xc25484a51299 0x133434c4441800a 0x1a4a246c69508cb))))))) (q (q (q (q (q (q (w 0x1fc224ec69b1082 0xc62271c5390b4a 0x133434a4319863e 0x1236256848c863f) (w 0x1d9c437802d0185 0x3fc4b7864089ef 0xfd2287c4af0206 0xfd60f1896f095a)) (q (w 0x12944f884d51049 0x30c32080c508ca 0xfd427b86950a1e 0x1a1c4ae87d3012a) (w 0x4a452187d288cb 0x12543dd446588ca 0x296c5c583f906da 0x12c2f186870d36))) (q (q (w 0x145e1ec851687f3 0x19044ae83f50f9d 0x1cec2b745178a2e 0x110452d8b8b06da) (w 0x1a4c157804b0d06 0x1a2434384f7091a 0x12c06981450006 0x5bc08189f30416)) (q (w 0x145c232813f0286 0xabc25686928883 0x11060948440891b 0x1104047808912b5) (w 0xc7e437831e8a2f 0xf1a28ec37110f9 0xc7c34c452b87b2 0x145c29583430192)))) (q (q (q (w 0x1104044808f0c82 0x1a3423285e0863f 0x1dcc4a64441863e 0x4a43e4896f09ee) (w 0x1a1c22085c10106 0x11061b2847108ca 0x110402581030f91 0x143c4e744f7811e)) (q (w 0x110402584f712ba 0x110618f868d03e2 0x50c06980c507f1 0x8ec0f28667128a) (w 0x1a340f881210e86 0xabc18f84af094a 0x1a2434c84ad0d26 0xfe6220881908ca))) (q (q (w 0x10dc05482a100c1 0x11b432081a70046 0x298c11381e3040e 0xc9419185c10d2e) (w 0x119434481f10cce 0x1294256831f0d1a 0xc7e1fc84410d32 0xa0c10c821d09c1)) (q (w 0xb5c17f4219850a 0x287a10ec3110626 0x4b42b942ff8736 0x10de0d28b3c87f3) (w 0x110610480530805 0x2c21b84b1096e 0x72459e446583c6 0x1c943e68b2089c3))))) (q (q (q (q (w 0x269c171845089ef 0x14e426685570e3e 0x23c31a8153050a 0x9dc57a820900c6) (w 0x13dc10582230baa 0x1bcc59e882f0e4a 0x10dc25884b5096e 0x1abc23282370ae6)) (q (w 0x1194270825a88cb 0x7944814437886e 0xa0a21bc43708cb 0x14c2b944e18e5e) (w 0x13de21b820914d2 0x9fc27b81ad07f1 0x1e321fcc4370cc2 0x1754357863502a6))) (q (q (w 0x18c03c820b0112 0x95410482031566 0x10dc06986cd07f2 0x8741f8425588ca) (w 0x18621fcc085145e 0x242221bc6b30296 0x119634c8637179e 0x1ac439482650edd)) (q (w 0x2d2435244f78d32 0x145e43780188a1f 0xf1a2aac23d0225 0x178624185a989aa) (w 0x17b617b8af70311 0x17b62f6805710cd 0x25820fbc21503ed 0x19ec564460d844a)))) (q (q (q (w 0xdbc1a483368c9f 0x1d45df465186da 0x28605082848cc3 0x2ac054804302ed) (w 0x10e1ec87c100c2 0x141447586610bad 0xa140ea85390bf2 0x19865e786d10e26)) (q (w 0x276a333c2750625 0x19c6005812b0b62 0x45a345c36517a1 0x2b3444a46bf807e) (w 0x31405f81168d9b 0xe5c13984a9068a 0x2fe15182a1008e 0x1d9a375c2631341))) (q (q (w 0x1bb60f28205038e 0x18da378c2651079 0x2ebc09a4245848a 0x1cbe10a8a0b0236) (w 0xea61d483af0b29 0x171e23b847d0b8d 0x1fca39dc263049d 0x1d1e10980650f42)) (q (w 0x11ce2c585ab08e5 0x1dce0748bb51211 0x8423d0c77d0ad1 0x1f7a3ddc295052e) (w 0x143a0a8c2af02a2 0x2d2c2f7862b029e 0xc0e1818a288a1f 0x1c023dfc89f10f9)))))) (q (q (q (q (q (w 0x26a437147df96b2 0x2bfc3ec8a848fe3 0x202e03986308fb3 0x2a2418c1e50895) (w 0x1fec35b483d860e 0x20fe2828aa28ff7 0xe24420c0df06d9 0x1e440608140909f)) (q (w 0xa5418a48e7812a 0x28f42fa48eb8526 0x5140a5815b0c66 0x23e65768b0e8c67) (w 0xc4a481c3dd0ce9 0x24164298117003e 0x24123a2c7450edd 0x97413785f901ee))) (q (q (w 0x8223a2cbcf0e8a 0x6404981ad04f6 0x25a443285650e8a 0x12541b1835706ba) (w 0x21143928931148a 0x2d1448189e50da2 0xa8c1b284ab0e52 0x24c4114357896a)) (q (w 0x1d1611289ac86bb 0x29ba218c4311409 0x10c44d6490584f6 0x24ce1128a6c922f) (w 0x81c00280931299 0x1df40d280f304f6 0x89449984b90e56 0x25760948ac692b7)))) (q (q (q (w 0x159417b8093171d 0x12e24cec96f0792 0x24144ce897b1266 0xe8a499c6d1044a) (w 0x25443e890b9216 0xbdc10383bb0e06 0x12dc39581a512b6 0x1ca442283c91266)) (q (w 0x89448289171272 0x23da1ddc6d1135a 0x245e132872b91c6 0xeee1dd87451575) (w 0xf4448887b03b1 0x17e421f850704e2 0x1cc4c985b3026a 0xabc08d81291402))) (q (q (w 0xc3908b0f129a 0x9e44b44745800a 0xaa4121811706b2 0x3dc12d81d90866) (w 0x21ee3688271007a 0x175c235808115e5 0x13142d585430fe6 0x9bc236841d03ae)) (q (w 0x1d14481887b164a 0x206438b8b45135a 0x6442284b5096e 0x26b23a2c2470776) (w 0x21ea3a2c7450356 0x17e44d683e10356 0x2d141c3838d0e06 0x6442287451032))))) (q (q (q (q (w 0x12ac39482470776 0x21ee1ec88f28e8b 0xf6436888451579 0x46c3bb81929267) (w 0x2a9c58788c113ca 0x21ec4998b251326 0xeec00c86d11402 0x1f223bbc4b50e2e)) (q (w 0x16c412c85650806 0x26b43bb88250252 0x1c0c5e683d907c2 0x3cc25b8819168a) (w 0x1ca45e78745096a 0x100e1dd82470956 0x1d1602e823d0b5d 0x4a41d585b10aee))) (q (q (w 0x16c43a24777904a 0xfaa3a2c3c70792 0x21f23f6c2a90fda 0x1fb41dd80190486) (w 0x211436883d907c2 0x1940e5495b8d62 0x75409a806100c6 0xeec00c811b025a)) (q (w 0x11b40eb8af29327 0x18c03285d708d6 0x12c4bd857683af 0xbc40f581d708ca) (w 0x72a0ebc3c90eee 0x1cc02b851f064a 0x28a40eb8b0f05ee 0x14e428289930792)))) (q (q (q (w 0x2d144d682650506 0x6449c87771402 0x2f3c20186990776 0x2aec4ad87030e52) (w 0x72c40889ac8397 0x1a6437586b08397 0x75e0e5820b179e 0x1ca45a280db1789)) (q (w 0x75c12384ab1032 0x75e0e5820b179e 0x1942eb82291359 0x72c00c81d70807) (w 0x100c00c41d78776 0x240a201c3bb0396 0x2c3c2a38397074a 0x3a440943a5908a))) (q (q (w 0x129c38b819f1526 0x2f3c00c86d1074a 0x17e41dd81cb0416 0x7ea28fc69903ae) (w 0x14e4074874b0386 0x6413282870fd2 0xeec0e5820b179e 0x147c39486990806)) (q (w 0x14142ba8a7c8387 0x1c0c5e78465070e 0x70e0e186b08807 0x1c0a232c3dd1271) (w 0xf341ec8a7d070e 0x44412180d08a3f 0x1407b81790232 0x3cc11481d1039e)))))))))) (q (q (q (q (q (w 0x24e44998703135a 0x2d145e3857d0a3e 0x12d425588190e52 0x75c2fc81c3048e) (w 0x2f3c00c87210262 0x4461dd81cb0416 0x4f41f5811702f5 0x94c12c822903a2)) (q (w 0x2f345a28243135a 0x209425b88e506b2 0x18dc09480190eee 0x4661dd81cb0222) (w 0x23940018a3f13b5 0x4a425a84b701e6 0x19c45ef82f68387 0x7444b181b483a3))) (q (q (w 0x12e4472842b0796 0x2e6c5a241b587fa 0xc4c2b2806310c6 0x217415b82f1077a) (w 0x6d4401819f147e 0x1a6400c812907ba 0xf6438187290386 0x211408c87c107b6)) (q (w 0x82c08886370da2 0x21b20ebc3bb0396 0x19c40e885770cbe 0x1ca40e181b503ae) (w 0x72c08886370252 0x21143e083dd0776 0xf6438183db0da2 0x135c5f541118232)))) (q (q (q (w 0x211408c83dd0222 0x4b42b241118da2 0x1fac10a86b08233 0x15dc22e8946836b) (w 0xe641bf881303d6 0x3a42fc804b057a 0xc36880d301b2 0x91c15182a1000a)) (q (w 0x1c9425384f68387 0x14e438b8bcf0222 0x4dc0da8505033e 0x70c1238bcf0e4a) (w 0x6d6422811103e2 0x2c3a0e1c3870ea1 0x6d403180731046 0x1fc1898b0e836b))) (q (q (w 0x1c9419785d70646 0x134c47d41cb8222 0x74615182a11262 0x7441ec81cb0e05) (w 0x4440da80191026 0x72e123804b057a 0x1c94191835d161d 0x211436887bf0e06)) (q (w 0x44415081b50032 0xc8c5e08b0e836b 0xf64201870300c6 0x1ca40e884b9079a) (w 0x91c0e58365036a 0x1408887250e42 0x44447c41b58262 0x620e5c3d90e06))))) (q (q (w 0x72c15d85b5151a 0x1c8428f857d0a86 0x2ca45e781110e4a 0x1a642558b450e52) (w 0x10f44fe41cb836a 0x6640d981f70e2e 0x13b408887250e42 0x121449841b38a46)) (q (w 0x9bc2fc80f704b6 0x1ca415182a104ba 0x18c01f803283a3 0x4cc09a85f901a6) (w 0x1dbc29c85051182 0x746088872503a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,15302197383),(6,15302197387),(8,15302197395),(10,44131105699797614385815567),(12,1425454),(14,846849518089030855946956030024),(26,45199106531676837930013731261190864902),(33,4624936620792319924508571489910922),(37,14362787926),(44,129207784136843),(45,13892804747),(53,4169256920475211399182),(54,1089992070465749194),(58,1026944423118971025),(78,9150666050926625734753),(79,130871901818182681642713110),(80,2398292919958622126094),(82,554650336165769160998196969608),(83,7526992237737999941768),(86,61056435924611024069853206),(87,708186330525489717430808944659),(89,132506923581615),(90,103375628089503363965288518),(93,68010047067423896402837640),(95,616567287988871729611703394457),(97,873796744135131270),(99,14765605011),(106,8928940284290255675506),(107,1026944423119020185),(110,2271889873848535090615370587144226),(118,6789226075724599992467),(121,9150620989088540336225),(125,7932924206644854997131),(126,7158160953350030549130),(136,133057082114162),(137,129204562944139),(140,1089956331773804658),(142,123615100178952994481725446),(163,10604445729),(168,255044967790932804961032200217),(170,123155906691105),(176,9664471073),(179,123155504037921),(181,136903694860366),(185,123708548259985),(193,194621209395299),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,133055068422323),(200,122105197422654854925770786),(201,873791246241448070),(203,1597608),(208,2089335797133173826439968242941962),(209,10847144907794660253702),(217,70620146198608992355883256346527146031),(218,73148646068209310927085599),(219,1035927981531660455),(220,716157561896443937),(221,1035927981128999046),(222,1035927981531652230),(225,113643491678320666228826199),(228,101716571013289),(229,599233709328996270267754758175),(230,529526884168629542562048714466003387629583),(232,12455253473810418870213640331225291613186753044872988937412634),(234,292764214429433881),(238,2170465435547780508135207559380998),(239,123314123386405015691821122),(240,1342130966025822218),(245,128654538793098),(249,1843233),(251,11142342363015744405542),(255,12215189558),(264,14094516383),(267,131951059410991),(268,960738189015586725192555298833),(269,15772262575),(270,1026942225639661710),(271,1040445325121503367),(278,131953811923118),(282,614091408205525448630606684354),(284,1116980129165262968),(286,133053122240658),(289,8929201529900201680943),(290,5030636797278251611682200802041886),(297,101717107884186),(298,131953677688944),(299,62569069326014808942002314),(300,100616723710103),(314,68916704772862491877720218),(333,14794739153262386675778),(344,13097638680886774136866),(345,9187573055373908345011),(346,12027736546106405347334),(351,127008023109834),(353,73753330487616531649446095),(354,1544765462204956694),(355,1035945575865442438),(360,188022327369750),(366,132506923507913),(372,1085496716705767594),(377,129206509101195),(379,1053955576194228362),(383,74962071799252529322844354),(385,1663117),(387,15905955978),(396,15053052125886106165314),(399,100067303481398),(405,123314123386402265906036753),(409,9187505488733838868674),(410,7527064295332037869704),(411,1522279351851835410),(418,1089988771796639890),(419,1089992613509865551),(427,4908937406032839199355957679112279),(429,129207180583113),(431,108211921663782136115421254),(432,927821796849270862),(440,8670996659068152242370),(459,9187505488733100589209),(460,8412692696941886718105),(464,86446313061697219199238175),(465,1843360),(466,75264561580638507625553998),(467,73146542878164579275497494),(468,614091408168631960483187409049),(469,14765605023),(470,18777373921608059592012769921887248418),(473,15772434637),(475,1117015867454570648),(489,30226576963107594317611036),(491,8412728714191080464529),(495,8296213649545309759541139105619982),(496,1117025764669923533),(498,9003069579242119995586),(506,6715403057437596565643),(508,8412728721337906094225),(509,1859799),(511,15705358563),(515,1974501),(521,129207784677546),(522,4888595568657619472939853511205009),(528,71032730821583759226257542),(529,7896026202252887867535),(530,8929215042348351627343),(531,13282160193960348811304),(532,2434166482744992868098160277864488),(534,74962293205221807352201385),(535,136905372827849),(536,136905372328105),(539,136347495178271),(541,129207784677551),(544,73147908081372017177280651),(547,73753441172555982942978195),(550,129207448977578),(555,132506923409578),(558,131957302051020),(562,136355684163789),(563,10671538191),(567,932353984315924510),(569,130568453148416927244681254),(572,93696068076206599713513494),(576,1103515515208163498),(580,12618505269611430862870),(582,8965937322789081505846),(589,1675403390463148084),(590,931005871429744064899861381174),(593,136355885498580),(615,26844479594),(621,14351864145614343323654),(622,13892698251),(623,14499438098204019736582),(624,2398328948755641090070),(625,124528251295934270784405529),(626,14942159955973048975366),(627,15089733908562725388294),(628,15089887040847405711394),(629,3449143),(630,3481969),(631,3514655),(632,3547439),(633,166580374143008),(635,792356587472503332431622168608),(636,3481873),(637,3350805),(638,3449113),(639,3514649),(640,3547417),(641,3416349),(642,3383583),(645,2810177),(646,3547423),(647,123155906756641),(648,14794739135668052885538),(649,2271889873848535144671761798807592),(650,3187043),(651,129204562903086),(654,1058471271858888898),(655,871582935823000277407930966048),(657,3481903),(659,2810191),(660,14362673238),(661,15101214874),(662,4317051569788533760018),(663,3383607),(664,170978420654112),(666,3547447),(667,80273610948675),(673,3547457),(674,3187015),(675,136905372663886),(676,132506923581645),(677,3318099),(678,14942313105852063088706),(679,711649014735487006),(680,15052993570294320398402),(681,1035908187906162790),(682,8929282577654084681867),(683,3383631),(685,3481935),(686,3514703),(688,3187027),(690,1089951383434608754),(691,1117015859333111863),(692,15302287528),(694,3514711),(696,1121520016703463627),(697,1080944184179867760),(699,1089971176791556242),(700,3514721),(701,80273610948636),(703,1116972981198831736),(704,222109000089699),(705,3383655),(706,2941263),(707,3481959),(710,1085497266461556937),(712,1053922586415644778),(714,614091408168631960482851913922),(715,2040035),(717,3383667),(718,1801504180029521972),(720,1117005969499996217),(721,1859767),(723,8671005661869159080130),(724,16443392154),(726,132506923622601),(727,1053940181017772170),(728,128657021845651),(729,23879015370781403396653070),(730,113812742463623),(731,68010010173937947939184673),(732,86871082803233),(734,34456821063449881121734662),(735,299615645461891771489036132384),(739,4464630027627306311705),(740,927828394321231905),(743,11275468816),(751,31132238179530654429216782),(752,16443662490),(758,4746588988150662802739397542617234),(766,8782716688776668839248514517295126),(767,129207180632271),(768,1090000317541171405),(773,96723215973969593341706272),(774,1085494515534741673),(779,512565815771121345115649622159),(781,126458200187085),(782,927841586380546102),(793,70728912649399405509877789),(797,819734304602578998),(798,1080977172481572918),(800,819735405792378934),(802,80273610948672),(803,74962293182703809685160130),(804,16309108883),(806,96768768483467),(807,75264524660125464578768974),(808,103375628089502813068115986),(810,1008886590141939808),(811,4464580488581831983129),(813,72846451628433328230121641),(815,128654538793103),(816,4908625408567730591739047676469274),(817,175933739245600),(818,1445722007819452472),(819,68916704772862491541848206),(820,134156593627341),(823,12618117929806504124441),(824,128656686301331),(825,1080987069697146934),(826,1089992070465708237),(827,123616834470152191827386402),(828,71032804635587153480974530),(829,8892389114799325806786),(830,6288141257870824840332470433357874),(832,71032730654935730143445126),(837,968336594128019479),(854,7637740263871517638790),(863,65289410679054060817121415),(864,36573843430029008950460454),(866,72846488039968136470396960),(870,16175161513),(885,19647073926776208520060942),(886,129204361699470),(888,36572404367797585294180384),(899,15436415078),(907,133056612319334),(917,26296534905579584641818650),(918,2629919),(919,53801368229771473083162638),(920,16624574905800796888285198),(921,129207784562827),(922,9150621011627119288416),(923,1117015865104793657),(924,6420237140058287759494),(925,11437274089914821189654),(926,2941215),(927,19647110820264355939172366),(928,3449209),(929,133602072543379),(930,73148646153803546397859994),(931,19647110815764054913835025),(932,1292599621294161976),(933,3383599),(934,3088671),(935,3088737),(937,2892063),(938,4464580488031405129753),(939,8597218666330316988586),(940,6309079233575879180302),(941,1288108110657085466),(942,1090003058870198289),(943,2398292928205697630240),(944,1080963972637253686),(945,12618009843415447429145),(946,14765645963),(947,129204361674894),(948,11142297321521979711530),(949,616566683747399422821327765698),(950,8486322008206566809616),(951,11806425149669892284448),(952,14206428078128464511811598),(953,26297162157928485549760526),(954,13892116495),(955,8929278094946721972383),(956,1094481374092542086),(957,1013406134097330321),(958,1085468127255675049),(959,11437526296992653131814),(960,14508844018487257410519054),(961,226503757856800),(962,14831845440),(963,16175161576),(964,132506923385002),(965,132506923581642),(966,2398292919958622093326),(967,9150620989088540139584),(968,932341340871843994),(969,963850593868234838),(970,1116992773347090489),(971,34154552728566677006180377),(972,2744623),(973,9187541523577433555138),(974,1026944424931295426),(975,13893214362),(976,8892357564860372213930),(977,3579082729848245190688),(978,1802435),(979,1445722008624758840),(980,2629943),(981,19647073926779507122053142),(982,1292563332980850710),(983,195611453197918226425913270294),(984,1876188),(985,3449175),(986,2810143),(987,26599578080260235488083990),(988,3383639),(989,1597599),(990,10588822942266880737311),(991,1121521666641985730),(992,125359158264002),(993,9150593984536427307062),(994,14315123807345938333762),(995,87971601784979),(996,10671538318),(997,716152614697943104),(998,129204428857510),(999,96217938968715),(1000,129758144315567),(1001,932341340804694166),(1002,2398292928205429145614),(1003,118208238706835),(1004,23879015370789649801011222),(1005,2941271),(1006,1035947225669755014),(1007,8855446079355061403737),(1008,9039449580055466278944),(1009,133606502310101),(1010,120960373612683),(1011,13208413754460270542886),(1012,19647110820264355939139598),(1013,14508844000472858901004302),(1014,596756016009297068013580206256),(1015,127007485706375),(1016,1080977165501472815),(1017,11806208971939372072977),(1018,118211392954503),(1019,101716705263760),(1020,64987400553562886739443847),(1021,1597518),(1022,8412683687543608795336),(1023,129207046365338),(1024,968387732895285383),(1026,7651246166),(1027,113809588076679),(1028,1053942929796784266),(1029,8486213898727913283599),(1030,13872496542762679066649),(1031,16710942806),(1032,136905372336297),(1033,16711041110),(1034,136355750281302),(1035,8053997654),(1036,7651115062),(1037,2398292928205697581070),(1038,113810661818503),(1039,12618036865563303231567),(1040,136349642858551),(1041,113812943519879),(1042,14765670559),(1043,13872496542762075086873),(1044,113257751429198),(1045,87421509361679),(1046,13208332681418425950255),(1047,16242229475),(1048,129758144512175),(1049,129206509420686),(1050,15772278926),(1051,129207784038539),(1052,927820695659618382),(1053,11843354666614263267366),(1054,8744549404196868276360),(1055,1860069661379649562),(1056,12617969311017995788313),(1057,132506923581610),(1058,16242262245),(1059,134156593750236),(1060,711635265403674654),(1061,129207784677578),(1062,136352528539703),(1063,12618009843414642122777),(1064,14765211731),(1065,569517707961641409315949715604),(1066,1026936177319018690),(1067,118211057238163),(1068,14430060691),(1069,1053955573241077907),(1071,279794095952431733781381193750),(1072,2398328961401299927062),(1073,68916704763853643288092819),(1074,14765670547),(1075,96218677321870),(1076,26599578134303431016529945),(1077,7852630109),(1079,129204563075226),(1080,8929287102148124500114),(1081,788222854663643278),(1082,132506990731465),(1083,1597594),(1084,1855617744771940408),(1085,1843289),(1086,1843416),(1087,1080977172481187894),(1088,129206710821018),(1089,113813011112071),(1090,1080959577744744497),(1091,133055269912715),(1092,123709823819987),(1093,963870386419859479),(1094,15101239507),(1095,133605092835482),(1096,3449191),(1097,8412728729038313152706),(1098,16175161520),(1099,131951059656768),(1100,118208171499662),(1101,9150670557827942875336),(1102,8412728726839155589314),(1103,9187505493132019597506),(1104,13872496542762007986201),(1105,96718234826095207838384153),(1106,113812541137055),(1107,133602945089690),(1108,15839469781),(1109,1013397337668722827),(1110,1053963273178300555),(1111,15772262554),(1112,123705729687699),(1113,15772278982),(1114,12986944727638752886809),(1115,19647110851799450076315670),(1116,6715263390866586460175),(1117,26599578134303431016529942),(1118,10588976087196683132960),(1119,14094540954),(1121,1053963273178300620),(1122,16926990841650492131688462),(1123,4464634531777360625696),(1124,1058470720626376858),(1125,8412728726838417309849),(1126,968361341327909006),(1127,129207784300683),(1128,26296202859679909463449626),(1129,16926990841650492131721238),(1130,26599578134303431016497166),(1131,9150670557277784318166),(1132,26599578080272879938953242),(1133,1094503914349478027),(1134,8412634141899722317971),(1135,1540347076943732806),(1136,127007486197961),(1137,157784281120800),(1139,932341340871843987),(1140,123709554942105),(1141,13893132430),(1142,544988887400325145),(1143,13893189767),(1144,15101296673),(1145,15101296729),(1146,1445681871819456526),(1147,10551929453568162258970),(1148,8929305124242677710945),(1149,1117025764334338260),(1150,125356070781067),(1151,36574286124867380446691360),(1152,13208413754460270772294),(1153,133055269953741),(1154,106664440488091),(1155,129207717478605),(1156,10551929453568162258958),(1157,68917073730260314602324112),(1158,14765670579),(1159,14094516363),(1160,11437373169657520209951),(1161,1445686270402904102),(1162,16309387477),(1163,36573216069575572493426714),(1164,1090001416717254861),(1165,14765629579),(1166,7158129430352400441490),(1167,14228545685),(1168,8929151952371149299727),(1169,238048629948448),(1170,188570606698528),(1171,968361891486376071),(1172,792729753027223687),(1173,7626953570371634206016490371997718),(1174,87971601694743),(1175,16309305557),(1176,1099010266179010764),(1178,34154552733070276633559054),(1179,14764564507),(1180,1117025764669882573),(1181,14764630091),(1182,554652754017412896605355507848),(1183,1117025764334338265),(1184,130305953980587),(1185,3579082729848245256221),(1186,87421443268750),(1188,129207381516427),(1189,15772385419),(1190,73148646126795141430788234),(1191,12618099930801560543254),(1192,8486322025257252274310),(1193,73148646153821141134328012),(1194,990891984317841462),(1195,896312544523829383),(1196,13208954253485764526150),(1198,118209446797471),(1199,7637771781922016583734),(1200,1040428282691272873),(1201,8523422699330979029146),(1202,16645005523),(1203,222109201236019),(1204,1026936177184751770),(1205,1950152650117210126),(1206,131956429406352),(1207,1089971177127100555),(1208,7158124910807975280774),(1209,87971601719435),(1210,129207784562858),(1211,4169256920475479834638),(1212,116009148244110),(1213,14765711507),(1214,963870386017198219),(1215,1089992620221554834),(1216,8486511180284925698087),(1217,8966144552701491953818),(1218,13577312604388730609711),(1219,129207784546474),(1220,113257281757248),(1221,131956429406272),(1222,927828394320977935),(1223,123152886259776),(1224,131947905540160),(1226,12617969311018801094687),(1227,1008893185533534238),(1228,1080987069696950302),(1229,129207717437594),(1233,26296202859679909463449614),(1234,1080977170870575134),(1235,827016490278240978391219650574),(1237,927828388952268815),(1238,16241721458),(1239,11946770591),(1240,927828394321518622),(1241,11275583518),(1242,1376320),(1243,96218744422464),(1244,11946811531),(1245,123150604435473),(1246,123154966634560),(1247,123159127916608),(1248,1950084479993561102),(1249,87421577379904),(1250,16308289600),(1251,1035945567341568064),(1252,133595964956736),(1253,87421443252359),(1254,118209245438111),(1256,1013397337601654926),(1257,1085496718316085393),(1258,87421443268753),(1259,131955220553792),(1260,788223404620783751),(1261,1053957775351300234),(1262,788217356300238983),(1263,968370137823658119),(1264,1053965465221193745),(1265,71637267540893617756922050),(1266,133055269953675),(1267,968383331963191431),(1268,73147649826940138346651745),(1269,7600878270131204579382),(1270,927825095786635288),(1271,129207784521903),(1272,614092012926716688527108096178),(1273,96768768532615),(1274,15101263905),(1275,132506721837201),(1276,1013431425616298014),(1277,13577348635934797389872),(1278,111225640025577860217970735),(1279,1085464827579736094),(1280,133056611729438),(1281,136905372188702),(1283,8117540256820717281310),(1284,653100020690649137),(1285,53802880862786068028850190),(1286,9150404799260976144438),(1287,74959009283906837427200087),(1288,1117015863091470423),(1289,1117015867252736089),(1291,1080951332146298992),(1292,8634085150470546735193),(1293,8929233021562488823895),(1294,83572547919905),(1296,188030850195478),(1297,128104850071694),(1298,96768768598155),(1299,10335526995),(1301,7600878300365559554063),(1304,108202698242195238399959087),(1305,16175112241),(1306,128656753410219),(1307,53330609184793),(1308,1116971880479072335),(1309,1035951073422876774),(1310,824246703410593945),(1312,58639654547857848767987850),(1313,113811198763143),(1314,9150675058121249792105),(1315,1026927379413794958),(1316,16644374648),(1317,120960775356480),(1318,15772278919),(1319,7637744776267170939016),(1320,72846193301954303540723881),(1321,1089984369185931377),(1322,1859752),(1323,15302197415),(1324,9187505493132220924098),(1325,9150548930945954291766),(1326,13872496542763753201720),(1327,70729908868184121032229002),(1328,15772303499),(1330,1058442130840756359),(1331,11946770579),(1333,10603995169),(1335,873795096478564507),(1336,8486430102296889712670),(1337,2398328957552807952398),(1338,15704850538),(1339,15302221992),(1340,13825802318),(1341,8486430115490425069607),(1342,106394401359084189374939168),(1343,963870386016215063),(1345,9150620988537844391975),(1346,12322780866295170981919),(1347,100949106358957323512569887),(1348,11437373169657520111647),(1349,10588822941716789379103),(1350,1441214007527989280),(1351,1441187618577702937),(1352,8265069139324829949967),(1353,23878056036510077672480790),(1354,2398328957001978265617),(1355,792729753027199111),(1359,15772278799),(1362,16309256339),(1363,1292599617871151129),(1364,129207381909651),(1365,113813010899079),(1367,129758144340138),(1368,1292624905967648790),(1373,16175046832),(1375,1292568830874476569),(1376,9187577559522083152025),(1378,122406174417886809864421391),(1381,100616723710099),(1383,16175161393),(1384,132501755330590),(1385,123709823328401),(1386,15100797073),(1387,11142189240628413808657),(1388,1441218405574565920),(1389,86444911109137170369339406),(1390,7158124924553548415110),(1391,1058446529491320979),(1392,14508844000472858901004305),(1393,15771983918),(1394,7158129427602614665262),(1395,932341341543014539),(1396,292759816382890001),(1397,67128042189047446319950871067619409934),(1399,7416383835288028430476),(1400,108202661326189092844003375),(1402,932341341542989959),(1404,12987052816778924843040),(1405,1089984369185931361),(1406,3210026233041166532633),(1407,10551893420373096783894),(1408,86441406191725022686732313),(1409,1012654901145611788609271324687),(1410,75263602025642968384438417),(1411,72846451146479989051293728),(1412,1085492866535792785),(1413,1085496718114840721),(1414,35365286378642323902906374),(1415,133056612122702),(1416,7158138426005172338822),(1417,70729318567867413383168134),(1418,1099010814995218638),(1419,2914878323463230324753),(1420,9150404794861318774800),(1421,96723215973965195295186976),(1422,7600743172038122463310),(1423,1089999762483134598),(1425,129207784562835),(1426,133056611680280),(1427,123314123386407213708361757),(1428,133056612188246),(1429,36573585126071831024295968),(1430,11843201539279130247199),(1431,240186664156269352916145717279),(1432,113260100632654),(1433,15369371760),(1434,73450877491609213990944902),(1435,579420622632305914497991917720),(1436,9150512902143969075257),(1437,36573585126071831024304160),(1438,16107503728),(1439,1089984367172657249),(1440,7600716159789227188321),(1441,8486322025255373201542),(1442,16242262080),(1443,1058457524204880006),(1446,8855473044873370263623),(1447,9150512885652569923662),(1448,129207784521867),(1449,71032730740514567887077510),(1450,65289853522526062416937096),(1451,1035945575864393792),(1452,8855401009271242760281),(1453,100616052662419),(1454,8560262138231797121159),(1455,1089988767903768715),(1456,9150512868060786516039),(1457,1080950782188978209),(1458,8634040080387332194393),(1459,1117024658647875663),(1460,1876193),(1461,1058446529558601897),(1462,873798945037435014),(1463,8486466127797655748697),(1464,8929215034653381017714),(1465,7416383844084121452684),(1466,9150666047630171045977),(1467,129207717453971),(1468,299615645461891771488432029721),(1469,39881505204134218898388170430679998496),(1470,5608467799828595679289),(1471,1058472919917772935),(1472,788217356233130129),(1473,129206508986507),(1474,801736952214929472),(1475,65289816399337291370348680),(1476,129758144512155),(1477,136351656902713),(1478,8264798946442771046479),(1480,3245579248062802402883602519285792),(1481,1117015860944183375),(1482,15033679905),(1483,16926990787607296603275286),(1484,1441214007528063023),(1486,86441110935733452277014553),(1487,873794546454118534),(1488,8855473083357954695207),(1489,72544035498842526474166311),(1490,123709554942097),(1491,1044953874698936455),(1492,195611453197918226425913270297),(1493,1080987063387955233),(1494,255039526444008785631066185753),(1495,1292595219824762912),(1496,96768432914478),(1497,31131869222130632009891854),(1499,12618036865013211848726),(1500,708166386717913395039578611738),(1501,34230825868731988208249214549339930655),(1502,10551893412126692392977),(1503,1089994262777307215),(1505,8928872712701510950961),(1507,238048629882912),(1508,93469629595694),(1509,136905438937190),(1510,1089999767046832299),(1511,16241279009),(1513,1508731716511252494),(1514,819738700904136727),(1515,73148646176339139271180492),(1516,86441406191734919298015257),(1517,129203757498414),(1518,58639396293446314056859786),(1520,1089982722468954251),(1521,544719914337044784998907109390),(1522,46848790428935384109146126),(1523,4624934146725851007201300017569806),(1524,1504313881274138638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7440d9853f1519 0x6ce39481110e4a 0x46c0d985b50031 0x72c4a983c70576) (w 0x2ca41a284ab168a 0xa8c1508005179e 0x1a6425b81b50d32 0x12dc4a641b3836a)) (q (w 0xc08081430122 0x7aa0dac129000a 0x290c4a641cb8006 0x72c04789cd0286) (w 0x18dc09481b50aee 0x6ce00280030366 0x1f04002887112d1 0x6d636888450366))) (q (q (w 0x46c094872b1401 0x1ca45a28265036a 0x2f3c088876b08ba 0x1b4442281b30f82) (w 0x26b20dacb290d32 0x175c0e8c27b13b2 0x2c3c0ebc94d064e 0x44439281b50cea)) (q (w 0x6cc3e080050006 0x1e320dac6d1108a 0x280410a80e900e6 0xd145878825168a) (w 0x44439282a50cea 0x6cc3e08005179e 0xd6659486d1108a 0x4a40e5c1cb0aed)))) (q (q (q (w 0x140e5435d800a 0x141429c84f68397 0x28040e5811b11ee 0x641ac876b06ba) (w 0x4443928b29036a 0x21140d987c1179e 0xdfa0dac6990da2 0xb041218539107e)) (q (w 0xce44618b4509ee 0x44439282a90ed6 0x21140d987c1179e 0x280400c81b50da2) (w 0xb9c18741cb86ba 0x1cc58782438582 0x8f439742c180c6 0x72c160c2c1168a))) (q (q (w 0x145e781110e4a 0xd745008019036a 0x15c45df41cb8236 0xb0415443598946) (w 0x28040e589690672 0x444392801906ba 0x21140d98005179e 0xd620e5c1b50da2)) (q (w 0xc0458784d9054a 0x44439283c90f3e 0x1b4442281b30f82 0x2f0c33042c1836a) (w 0x444392811b03a2 0x4a450081cb0d32 0x7461608b0f168a 0x744121c0930485))))) (q (q (q (q (w 0x230a0e8c1cb036a 0x74415483390fea 0x6cc3e081b50396 0x2ca20dac6d1108a) (w 0xaa40e5c4b706ae 0x1b4442287c10222 0x744121867483a3 0x1b4442281b30f82)) (q (w 0x12dc0da41d1836a 0xc088872503ae 0x7460e88b0f000a 0x280413c80730e5d) (w 0x2c3c25b894d0252 0xc5e781110e4a 0x74400c81b5000a 0x12dc33a41d1968a))) (q (q (w 0x21140d987c103a2 0x7420ebc1b50da2 0x75c0da82a90396 0x211436881b30f82) (w 0x20242b241b38222 0x23e425b89e4836b 0x4440d981f1036a 0x246c4b289308397)) (q (w 0x1c0c0e8c3d9078e 0x6d409681110396 0x7420dac1b303e2 0x12ac0da41cb825a) (w 0x4660958118836b 0x132a0e8c4351359 0x244c3b741d789aa 0x75c1cb85f88487)))) (q (q (q (w 0x744121825d04c6 0x21944b48717033e 0x16c425382310f3e 0x1b4442285af0ce2) (w 0x7c45e781110e4a 0x159408c81b50d32 0x2f8444341d18366 0x6d40d981190952)) (q (w 0x10f43b441d183a2 0x27920ebc21513fa 0x91438142c18966 0x282c0e580731242) (w 0x8f40f881b30232 0xb0458782150016 0x14fc27681d70e2e 0x2f3c27b85390e96))) (q (q (w 0x1c940da86990e52 0x72e08881d10e42 0x20142d8851f10c9 0x72c2b28bcf0e42) (w 0x1d2c276857903ae 0x13dc29c853f0a82 0x6d434c81d10e52 0x2f3c08887250e42)) (q (w 0x6d635881f10366 0xf220e5c3470e49 0x2c3c0e5891b0bda 0x78c006827f15ce) (w 0x44436888450016 0x6d400c81b30232 0x2c3c2638424801b 0xcf425181110e4a)))))) (q (q (q (q (q (w 0x4640068565078e 0x142c54741cb8366 0x2fc3818b250ec6 0x1f4c15487bf1402) (w 0x12ac34c81cb0f3e 0xcc436888450946 0x25ec59480c5067a 0x342b283c7135a)) (q (w 0x6cc08c81b50032 0x24c448c84d88397 0x15944bd81110396 0x1c5a0e5c1b3001a) (w 0x27a418841d1855e 0x1c941de8323161e 0x1c0c0da80190222 0x2dca0ebc1cb07b2))) (q (q (w 0x82c11085d7010e 0x9164d6828500c2 0x2544021822314ed 0x175c25589d5010e) (w 0x29f419787291436 0x1c8436888450a3e 0x645e781110e4a 0xf741e68565036a)) (q (w 0x72c59483d90e06 0x345a281d713b6 0x912021c1b30232 0x276c021857d0a86) (w 0x2f3c088872503ae 0xf740d9800d0232 0x72c36888450f82 0x10e0da8019168a)))) (q (q (q (w 0x147c13289230af9 0x12d425386990e52 0x2f3c3908b290086 0x29f2021cb450396) (w 0x29141c984c50e9e 0x205c40c8b251042 0x276c15b88631026 0x10c1b283410966)) (q (w 0xf743e083d90e06 0x21145a281cb079a 0x44439287210da2 0x342b28119179e) (w 0x2c404400d8366 0x2f5c44483c68087 0x1ee44a7411187b2 0x231c23a88688367))) (q (q (w 0x2d9408d8a0104de 0x3dc12c8101164a 0x13342558723168a 0x6d625b8b29001a) (w 0xd20e5c0910285 0x13d428d81e103de 0x4d408f84df0002 0x14e429f850509f2)) (q (w 0xa1440d80e301b6 0x2042e9821315d2 0x2d14363865900c6 0x133453a81bf0c26) (w 0x2d52000c017001a 0xaec154896906a6 0xd63cf803d0066 0x19bc5b28475118d))))) (q (q (q (q (w 0x9bc14185390f72 0x28040008035164a 0x96c13c894d0396 0x1c8c5a28845036a) (w 0x2f3459480190956 0x1b240c981ab096e 0x342668a750086 0x52c0948a008003)) (q (w 0x13343098b450c66 0x44437f4035801a 0x221c4f280f305da 0xd40008003025a) (w 0x12ac39184b7096a 0x94a000c00d099a 0x25a201ec4b7179a 0x1bfa088c2a30672))) (q (q (w 0x6ae1e683d911da 0xf6096803d0001 0x34c09481cb1299 0x11d4337836b1402) (w 0x13345948b651142 0x64c25b8b25001a 0x14f43dc8741007a 0x2c940ad82830a72)) (q (w 0x10c000825d04e2 0x184c53a8b450d92 0x3426684ab0e46 0xf611b80ec8003) (w 0x9e413b82571299 0xf40c980f704b6 0x1102021c1a504e2 0x9c401e804303c6)))) (q (q (q (w 0x29d400081a50d92 0xf625b800d099a 0x1f4c25a81d1161d 0x19bc0698a010252) (w 0x14e43dc836906d6 0x9bc463828308ea 0x2ca401e8b2516ca 0x1c8c5a28035096e)) (q (w 0x400684cd0956 0xe0443e8a188003 0x2bf406f847d06d6 0x14e43dc810b1652) (w 0x434a82630506 0x34266861302b6 0xf62548035968a 0xe04021c3eb0dfd))) (q (q (w 0x218423b88c7101a 0x8f44ae8a0101b2 0xf439181ab12f6 0xa0c29e8741006a) (w 0x56c000869504c6 0x2d1400684cd0c26 0x6ac1c98042806b 0xe0400684cd168a)) (q (w 0x21f42548a188087 0x42c1c080430e46 0x2802021c00d099a 0x11dc43080d90eee) (w 0xf439181ab118e 0x98c0ad80350086 0x434a8613168a 0x2c4a01ac00d099a))))))) (q (q (q (q (q (q (w 0x20941d585b117c2 0x1c5a01ec12906ba 0x1dfc025819f0966 0x14e4430852f01d2) (w 0x52c463828308ee 0x434a82650c26 0x10e5a2800d099a 0xf341ec89430dfd)) (q (w 0x342668613168a 0x10c01e8a0081db 0x99407686c90032 0x3426680010d2a) (w 0x27845874043968a 0x4f43e985d302de 0x11dc43080d31702 0x10c01a85f5118e))) (q (q (w 0x434a82650252 0x10e5a2800d099a 0x5140b183a30dfd 0x42e1cf83ea81ef) (w 0x139c067805f025d 0x2c9c27d84e9023a 0x42c37f83e9059e 0x38407484c50096)) (q (w 0x140c3a0857901ca 0x14f42a08a0110c2 0x11dc24c84970a76 0x3dc46382830086) (w 0x1c24391826501da 0x184c5a286c70cb2 0x434a8a75037e 0x3426680350bea)))) (q (q (q (w 0x276c15788de8087 0x184527405f961e 0x10402f8903019f 0x88448285d312de) (w 0x150c3dc82850416 0x2d14364857d0aea 0x12a4594800114ea 0x1c7c01a85f50086)) (q (w 0x33a02fc00d099a 0x19d4111804113ca 0xc8c1e685d30dc2 0x1c7c02f83e9065e) (w 0x2d14309816314ea 0x133401a85f50952 0x10c2538717001a 0x342668a750862))) (q (q (w 0x2364500405f8086 0x15dc157811b0252 0x2f3425386710e2e 0xe9425483091652) (w 0x10c00086950d92 0x17c5a2861302c6 0x3426680350bea 0xf7c58181cc819f)) (q (w 0x28041968b270f8a 0xf3c1e88505007a 0x2a343d18539079a 0x64067871f042a) (w 0x1964384816300be 0x184c5a286c90d8e 0x3426680010d2a 0x84c03285de80bf))))) (q (q (q (q (w 0xf641d883ea819f 0x17d4021805f0dfe 0x10e00684cd006a 0x10a02fc2af17c5) (w 0xf7c19540e190f6 0xe3c14185390a0a 0xe92072c2650722 0x1e34110871f064a)) (q (w 0x1c8c2548b2901d2 0x174c07086ff01ca 0x1b2436386590e12 0x434a8613168a) (w 0x3426680350bea 0xca40ef40ed8086 0x1c24408871f0cee 0xa0c12f86c70cb2))) (q (q (w 0x24243c685050a72 0x2d142548b2901d2 0x10c000869514ea 0x4be00684cd0dfe) (w 0x1b8438f82b70829 0xbe418b83290552 0xf7c08d85510222 0x12c29c8505026a)) (q (w 0xe1c1c8838f0506 0x1bfc097872304ca 0x1b1c32c8709108a 0x1a543098b450d92) (w 0x88c02183810002 0x1d400684cd14ea 0xd42fa86c9108a 0x3b6076800d099a)))) (q (q (q (w 0x12cc39183871651 0x10c00684cd094e 0x12e40888666825f 0x1e6c05f83c6834b) (w 0x151c265845d09aa 0x1e7c09781a504e6 0x1b844338a2304f6 0x453a86c9108a)) (q (w 0x3426680350bea 0x1c7a097c0430702 0x88c511832308da 0x18c09780670ba6) (w 0x342668a7501da 0x3b443e86fe81db 0x10c1c0800d099a 0x2514078819281db))) (q (q (w 0x22c44f0412f8286 0x20c2c88b0f0ba6 0x25bc097808f012a 0x1b240768a010252) (w 0xd42fa800114ea 0x184a076c00d099a 0x19407240f781ee 0x21d40cf871681cb)) (q (w 0xcbc031871f14e6 0x3d43e084d70286 0x39450081290eee 0x1b1c32c87090426) (w 0x3b400c86130d92 0x38437f83870096 0x3dc000869504ca 0x133401a85f50086)))))) (q (q (q (q (q (w 0x3965a28845001a 0x4a407a816d0279 0x247c00585ae825f 0x9d443141a581a2) (w 0x44433885b10f3e 0x45c1bc82e08357 0x243c05481cf03a6 0x1d140278be10f82)) (q (w 0x8f42bb85af0cbe 0x1b2408881a50356 0x1bfc1c3804b01da 0xe0407b800101c2) (w 0x1045a288450086 0x17d453a80e50ba6 0x13e00684cd006a 0x1b8417c87f90669))) (q (q (w 0x18c03980d30f8a 0x4d409981cd0b22 0x1c2408d812b025a 0x1a5430986c70cb2) (w 0x3dc07680190002 0x17d453a8041168a 0x13c00684cd006a 0x3942e9812f1402)) (q (w 0xa0c02585390a0a 0x9941c38391071e 0x38437f80010d2a 0xd42fa804301ee) (w 0x10600684cd168a 0x133402084a90e45 0x247c533404f801a 0x2b043b540e581a2)))) (q (q (q (w 0xa8c15283db0942 0x11c3e087768223 0x2c1408a811702f2 0x1cc575411584e6) (w 0x240c500854d161e 0x1f04154803d05f2 0x1a5436386590e12 0x2ca41c183850032)) (q (w 0x39408a80d30dfe 0x1c8c0278bcd0222 0x3dc07680e10082 0x17d40218381168a) (w 0x1b2453a8001006a 0xf6422800d099a 0x21941788b5d163d 0x132c26a806d12a6))) (q (q (w 0xa8421a80bf008e 0x4440728115007a 0x1c8c139804f179a 0x436480e10082) (w 0x10c1c080f701da 0x2d1453a80350bea 0x6422800d099a 0x4a404781010285)) (q (w 0x2a401b8176801b 0x20441140358156 0x1062588000807b 0x10e0a580730ee1) (w 0xc2a023c40914ed 0x14342ad8135126e 0x13e1b4856f0ad6 0x173403b808303d5))))) (q (q (q (q (w 0x4a40af813f04fe 0x183c0a28b950d4a 0x216a070c1450746 0x9c32f81870f22) (w 0x21dc09e813f00aa 0x5145ca812904fe 0x170a070c0e107c6 0x16e430286210292)) (q (w 0x3b615383e481cb 0x22b207bc3051231 0x53c37541118fca 0x4be0a98746822b) (w 0x16da0d2c4071135 0x65432d41ab828a 0x6fe153842c836b 0x3720cbc197148d))) (q (q (w 0x65405f40dd8802 0x7361d883a8817f 0x1052067c153019d 0x2c2aa41d18546) (w 0x77e0ab891683af 0x8120f0c0850621 0x12ec07941eb83ca 0x3b614f80ec81e7)) (q (w 0x2fa0dfc29f037d 0x4b45af40bf853a 0x8861ce82fe83df 0x282122c08911f9) (w 0x12a129c0650426 0x12940004257895e 0x109c19182b484b3 0xcdc05c8251081e)))) (q (q (q (w 0x1f142c785630a8a 0xf441a5854d0536 0x2c3205cc2cb07d2 0x2a2448884c30036) (w 0x1cc00c401b8092 0x9ce256800084e3 0x1dca13ac5e10925 0x277214ec2af00ce)) (q (w 0x107c4e242a781e2 0x1acc11284c50d5e 0x150c2d28283136e 0xad61b5856f0f72) (w 0xad41c0887d1425 0xd940708001040e 0xcc40208b8b04fe 0xd9400085e113e2))) (q (q (w 0x50c016800901a6 0xd940838001094a 0x27c215ac1430082 0xad400980c50b52) (w 0x425283650286 0x276c1a18186856b 0xad404a808f10ee 0xad613f81e30002)) (q (w 0x9041a880b10a59 0x9a4413810d049a 0x14d4280838d01be 0x2c63dc85a50ade) (w 0x9fa15ac1290569 0x10415a8129166e 0x12b454142b586ca 0x12b437e42b7870e)))))))) (q (q (q (q (q (q (q (w 0xdac0cf82b70583 0x14e429787b9049e 0xe1c05642cb8506 0x1d7a176c6b30f0a) (w 0x2c640568213056e 0xdaa15bc2cb0ace 0x14e43dc82b70f86 0xcc425282ed1636)) (q (w 0xf24069816f02da 0x1740a1813f0422 0x400c85af0cbe 0xad41b280e10082) (w 0x176094827f03b6 0x61c075834314bd 0x9fc02e81e3054e 0xad4000812910ee))) (q (q (w 0x27c414c849280bb 0xad6492836a81d7 0xade0cf841f0ea9 0x1b9a165c38711fd) (w 0x6451a819f0086 0x21ca021c1db0e3a 0xa743b985d900c6 0x2aac373429d855e)) (q (w 0x78c0c381a7053a 0xef413f8a490086 0xcc414b80e1077e 0x17431c80e90d66) (w 0x1c741a180410d36 0xbe60008619095a 0xb0c334822514a1 0x71c56e82048587)))) (q (q (q (w 0x17c14e8063034e 0xa5c1b282c30dce 0xcec1a187150662 0x17e524871d0002) (w 0xbc1b7831516c1 0xe408b87b3004e 0x15fc2fd850704ba 0xf0c0ea88f7172e)) (q (w 0x9fc2ec811b025a 0x64021819f019e 0xbe452480d100be 0x384256871d0c32) (w 0x18e407486b30662 0xd0c020869b00ba 0x41c082590676 0x15fa021c0010906))) (q (q (w 0xc4c15482f10576 0x2bfc373879f0622 0x198c54b405f8e2a 0x644dc857f1492) (w 0x1434484806300be 0x22ec2b7811b0a86 0x3a44ca83430676 0x431c869b0d66)) (q (w 0xa5c02e80e10082 0x2652021c0430662 0x1294021405f924a 0xf0444140438002) (w 0x33e36a87150f82 0x176454182130fd5 0x18c04980810032 0xb9c15482bb0626))))) (q (q (q (q (w 0x18e438a80cf078a 0x230a067c6d50d66 0x292214ec2a109aa 0x642ec827b13b2) (w 0x1f045f3807300ce 0x33c37382af053a 0x1c74096812b0afe 0x3a424f84ad0bc2)) (q (w 0x18e434d86d501d6 0x402184a50e2a 0x1741b280e10082 0x269c54689c88087) (w 0x12b418480730fb2 0x88c14289b4819f 0x33c00c89050416 0xa7c42a82e30c8e))) (q (q (w 0x14e4284855b095a 0xb0e08d81330a0a 0xf341ec82cb0ca9 0x230c0048687109a) (w 0x225a17cc4bb0552 0x64482820b050a 0x156c29c82c3019e 0x46c09985090a0a)) (q (w 0xa7c42a864705c6 0x276413840cf895a 0xc9c15785c117ce 0x1a5c34981ff0c82) (w 0x9ec32380cf01d2 0x12ec17c829f07ba 0x4ac09684ad0612 0xc240708041053a)))) (q (q (q (w 0x178424f840b092a 0x10c25d836501d6 0xb2c31540cf8002 0x266214ec3cd07b2) (w 0xa8432388c711e6 0x1884132829d1186 0x12b4067861f0c4a 0xc2402e80e10082)) (q (w 0x3ac24f840b092a 0x402184bb06ca 0xa76424861e819f 0xbb206ec20d01b9) (w 0x18aa14fc68301d2 0x2eda161c6211676 0x1a3437e82ed81d2 0x15043dc857915f2))) (q (q (w 0xa0c14f42f98a72 0xf3425d82c305f2 0x3840208001095a 0xefc198804300ba) (w 0xa7e06783bd07b2 0x1ee4161c48d06d1 0x2be4056857501d2 0xa7c39b829d070e)) (q (w 0x17407080410002 0xf3419880430976 0x33c1de83d9077e 0xe041c38a4a853f) (w 0x146415781a285f3 0x13940c68a8906de 0x2dc2de852f0f72 0xa0c43085390302)))))) (q (q (q (q (q (w 0x242447b804900e2 0x1f0a038c0e915fe 0xd940c6c38107d6 0x449282c28347) (w 0x1a0c067833101c2 0xd94020818d0082 0x63614f80430976 0x1c2160c2af0581)) (q (w 0x1af41b7856f0a1a 0x11c41f586a50582 0x4067833101c2 0xe040c680e9053e) (w 0x1a72038c043070e 0x1694484801b00be 0x15bc3dc850d0a6a 0x3a403889951176))) (q (q (w 0x3840008471031a 0x6e06783310086 0x1ee41b484ad14e1 0x188419883090f06) (w 0xe1c1f5862a80e3 0x38400d80710702 0x4067804300ba 0x9940d1401b853e)) (q (w 0x123402740718976 0x12ec58c807100ce 0xc1c01a407184ca 0x26e4113864108d6) (w 0x13c03180730032 0xcc42568693055e 0x1d434687610686 0xa7c02e829d00e2)))) (q (q (q (w 0x1a4400080e10662 0x33c14b84bb1716 0x104021801b04ca 0x1a4403880750f86) (w 0xa5c1b280e104ca 0xa7c00080cf0662 0x6c14e84bb1716 0xd6020805d0086)) (q (w 0x26e45c2822717b9 0xc8c03180190d5e 0x46c286890915fe 0xe1c4ca88bb0ade) (w 0x3a435480750d4a 0xe1c1f58736809f 0x141c3d989950702 0x3a402785c3177a))) (q (q (w 0x2e2c14e80350d06 0xcc41a1829f0036 0x10400080cf052e 0x10c25d805d01c2) (w 0x17943cf88ca8037 0x265445d80b10236 0xe04074869f0d52 0xf14173890a806b)) (q (w 0xf641f580350662 0x174070800108e2 0x1aa402086830086 0xd600d86a10d3e) (w 0x130c25f82670171 0x14143a084eb0aea 0x23dc46c80170a0e 0x1254302811b0c8a))))) (q (q (q (q (w 0xcc407583c70222 0x12ec1b280e108e2 0x1a0c07486a70d3a 0x2a9402183870082) (w 0x1e7c4c1404f8002 0xbc403186451046 0x46c28683c91212 0x1c64ca88bb0ade)) (q (w 0x3840008aa5009e 0x1a0c074869f0d52 0xe1c00d86a10082 0x2e602180350d4a) (w 0xcc4067c5e101d5 0x1ee447b89950236 0x2be42be85750a1a 0x1a941c380b9079a))) (q (q (w 0xd940708001006a 0x10434180430976 0x24243ba836c806b 0x15f42ba850d0f72) (w 0xf343c28af9070e 0x1a0c074804301c2 0x2e600d86a10082 0x23dc5c583810e91)) (q (w 0x125408d807507d6 0x13c07583c70d4a 0xd9407080010662 0x10434180430976) (w 0x2e401a869f0d52 0x1aa40708070806b 0x10434180e90d3e 0x6c35080b9154a)))) (q (q (q (w 0x2e417c80350002 0x18c41140358086 0x1043e180e11212 0x238c1b280430976) (w 0xf244c182f10caa 0x2a9401a80e10f3e 0x1e941c083eb0e6e 0x12ec02083870002)) (q (w 0x46c395404f8086 0xfac3e18737009e 0x12ec1b280e10082 0x10c1c38381006a) (w 0x13c1f586d8809f 0x10c1c083870f62 0x238c1d0404f8036 0x3aa038c0e9056a))) (q (q (w 0x415a83310fc2 0x10c25d836501c2 0x2ce403840b981d2 0x12ec07080410d12) (w 0x13c01a801b0086 0x130c3a688f680e3 0x3ac1e384950236 0x384000805f0662)) (q (w 0xd402184bb06ca 0xcec075405f809e 0x12ec1b28001093e 0x23bc32041118086) (w 0x1e7c08d81df031b 0x2a9448d8043006a 0x1c417380410002 0x2c9c08e82528347))))))) (q (q (q (q (q (q (w 0x84c5e3857d15f2 0x208c2e080930032 0x1d943208017007a 0x1a3c31f86850592) (w 0x10c07080410c06 0xaa40008aa5006a 0x1e943d881110346 0x99405c41a380e2)) (q (w 0x13c01a80430346 0x10c132805e8173 0x232c5dc405f806a 0xf141e382e70236) (w 0x46c3ad41a38f4a 0x232c173879f061e 0xda41b582ab14fe 0x249447181a30662))) (q (q (w 0x6320d1c7a506ca 0x2e2c46582e71236 0x17c34683eb0346 0x1e9455280b90f62) (w 0x104000804f00e2 0x10c25d805d01c2 0xf04067404f806a 0x13c000805f877a)) (q (w 0x1c602183650976 0x38c08f84db0431 0x4dc09a85c101ce 0xc44324806312be) (w 0x1c4347863f0d0a 0x2be42be85430a1a 0x4344868d0c06 0x6c02180e10082)))) (q (q (q (w 0x13c1ec83cd006a 0x18c02f831080e3 0xd9407080011212 0x13c02180710976) (w 0x17c13288e280bf 0x10c01a807101c2 0x17c59d86d880bf 0xf341ec807104ca)) (q (w 0x10c0708035009e 0x20ec14140358036 0x126c00e8241081e 0x15842cf8331016a) (w 0x1f142a680eb0a8a 0xbf41a782cf092a 0x16ac57c84c50986 0x4238856f0afa))) (q (q (w 0x6c25d836501c2 0x18b431186210c3e 0x10402e8035053a 0x18844918043070e) (w 0x1740218035053a 0x11ba00ec0e10082 0x232c154817505ae 0x12b4312862f0c36)) (q (w 0xf641f58aa50746 0xd4313801d0c56 0xd94000801b0222 0x10412b801b80ba) (w 0x278c1e4401d8002 0x1f6201ac3d9046a 0x1eb457f4043855e 0x140058098809f))))) (q (q (q (q (w 0x17e14e863880bb 0x1a5c35782650e4d 0x2d62d0832300e3 0x18aa05cc2170f01) (w 0x2d3c5bc40cf9522 0x1b7c37185eb0dce 0x38403989a481c3 0x18d403986e281d7)) (q (w 0x68e11285688223 0x4ac11d844704fd 0x866132886083bf 0x14c211ac6170411) (w 0xf2a120c77f04ca 0x1142129c3c912fe 0x1b8a023c449008e 0x3a43184257969a))) (q (q (w 0x37c2f942678d26 0xa7e40f836b0d26 0x183c352815f0b99 0xf9c1b6416182c2) (w 0x26544f582668583 0xda4538836b06d2 0x1b7c4fd86e68587 0x5cc4fc42c98646)) (q (w 0x6c410442cf95a6 0xbfe52d849c85f3 0x1a7a180c2310039 0x138a182c6090296) (w 0x1f8c0da4329871a 0x9f400e41b588aa 0x18e41c685dc8657 0xa6414a8450866b)))) (q (q (q (w 0xdaa1a3c1e5066f 0xd3e3dc852f08f2 0x176c2f781630bc9 0xd5e0ad860e86a3) (w 0x1e141acc22107d5 0x19ea1aec6a50d3e 0xd6c154438588ca 0xfec228438f8bfe)) (q (w 0x2254366822a8723 0xd0c09188808743 0x2d5a1d2c6a10f96 0xc8c18586af0b5a) (w 0x129435943a98612 0x15d41ddcaf90763 0xf961b283a90aae 0x157c0cf81db1381))) (q (q (w 0x13441d486ab0896 0x1f0424984af095a 0x1aba1f3c6a90d3e 0xff635483231616) (w 0x1a8c1d4858515e1 0xfcc1fb86ab095e 0xff4258868307ce 0xd0c1e582e30f82)) (q (w 0x20c32289c30032 0x1aa44de807d00ee 0xea635280630d3e 0xf8c3c243e7874a) (w 0xe1c1d843e787ce 0x207c1c083eb0d4a 0x271c18585590f66 0xb8c19884ad0d56)))))) (q (q (q (q (q (w 0x18c1f383c9078e 0xea21d8c3a50d46 0x12bc1d843a987b2 0x170c1f789ba8763) (w 0x270c09d807d0752 0x22ca09dc3a50762 0xf341dd43a58056 0x12c434143a9878a)) (q (w 0xcc41ddc7730763 0x6454382e30752 0x15d419285c300fe 0x4d428485050ab6) (w 0x1a8c09d862100c6 0x12bc5ab86a10d56 0xfa21d4c3a5095a 0x14342ba813706ce))) (q (q (w 0xf34185855f0aae 0xcc41e583c705c6 0xea408d83bb07cf 0x1a8c09d862100c6) (w 0x12b42578b570d42 0x12c456d43a9874a 0xb8c185855f0a1a 0x12bc35180630796)) (q (w 0x46c46c83b087e7 0x18c1dd833107e6 0xec625786a30c42 0x1f1420e851506bd) (w 0xbec166879d05c2 0x16cc44882e3078a 0xfcc09b811b0a0e 0x18c19883670692)))) (q (q (q (w 0x1a7c354843908e2 0x188400f869d0d4e 0xe0435286ab0d46 0x12bc5ab83a90762) (w 0x12b409d83a50d42 0xe945ab83bb0056 0x1a8c09d862100c6 0x2e1a166c4ad095e)) (q (w 0xf543ce8147075e 0xfbc0a2869f0d52 0x3a416042fb828a 0xb3417d8b948583) (w 0x14013801f0276 0xbee3bc886e859b 0x39445982ab0775 0x4ec310806300f6))) (q (q (w 0xd2602b83cb0662 0x2e540a381730f39 0x229c341877301ca 0xf24198834916ae) (w 0x18c02a80570796 0x4ec310869f0d52 0xf9202ac40d06ca 0xb8c3c287c114d6)) (q (w 0xf1c1e586a1079a 0x15432283431102 0xb3434f86a900c6 0x4ac32240558276) (w 0x2714166805500a6 0x15425786a280ab 0x210c3668a7680ab 0x1aa4000835d1322))))) (q (q (q (q (w 0x4ee35084af07f6 0xb3625788350001 0x270c42b82ef0001 0x12bc16680910f96) (w 0x1ffc00043498612 0x2e21aec13b095e 0x76c22a808101ca 0x4ac22884490c8a)) (q (w 0x18c1fd800105de 0x14c08d84af0c42 0x4ec166813b06ba 0x2041a4813a8103) (w 0x295c49487788103 0x7ac103801d0002 0x84c5e340b98c9a 0x81e52680408277))) (q (q (w 0x201a166c38706d1 0x219c00c4349804e 0xe34332876e86bb 0x1fec0c3435f84de) (w 0x2d4415f882e86cf 0x2b2a1d2c2ef13ca 0xea6228818b0256 0xf241d8c5a31095)) (q (w 0xeee258800105de 0xea41dd812b06cd 0x12c400082ef074a 0x2d0a103c2070612) (w 0x1842046c003011a 0xe7c4fa43678296 0x1aa41b3862e874b 0x19140a5857a86cf)))) (q (q (q (w 0xaac03187728753 0xf9615c879c8777 0x1a342f787550e09 0xfde092856487e7) (w 0x2f2a1fec8810001 0xfdc09f4403833e 0xfde3e380d51396 0x101e3b282ef16e1)) (q (w 0xc8c1e686e5149a 0x1504000857907d2 0x9bc0b4867f0ede 0x2dc2205c3930d62) (w 0x211a207c2ef149a 0x23b400083cd0fc2 0x9bc1c9840b0e4a 0x102e35885f902d2))) (q (q (w 0x5a420acacf050d 0x1a62212c0010d62 0x1094213c2630956 0x81c59f44258d62) (w 0x109439288a30d32 0x19fc1f4857d0a86 0x204a212c6b102d2 0x17e41f184251436)) (q (w 0x1b92212c40b0e52 0x37c162442b881e 0x209419888170ec6 0x19fc2018ba90c6e) (w 0x1ac413183cd02d2 0xf344a5842b0e52 0x109425586990002 0xb162fc840b0e52))))))))) (q (q (q (q (q (q (q (q (w 0x9be13784270e51 0x103a201c6b10bf2 0x67c179871b07ca 0x18c08a81fb0c6e) (w 0x81c41a88b30d32 0xb1438186d10e26 0x1fcc29c874b0426 0x1ac42fc81650806)) (q (w 0x144a1f2c5d70cfe 0x37c1b584c5069a 0x1ca437a838d104e 0x67c38d84a70966) (w 0x1ee438886cf0336 0x1fcc29e87410a72 0x175c33f86b102ca 0xabc5f484508817))) (q (q (w 0x12d440c85a30e36 0x7ec0ed840b0d32 0x248418d832103f2 0x155c1f286e514a6) (w 0x100c3f985390e96 0x19fc2eb821302ca 0x2c1a0b2c5f90d62 0x12ac3948819071a)) (q (w 0xc6e2fc86b1048e 0x1a645ce8ad50c6d 0xa1c29c85050636 0xb1438185f90d62) (w 0xfe218dc67f02ca 0x12dc37a432182e2 0x4543f4869901b6 0xfc41f7821d00c6)))) (q (q (q (w 0xc8431b86b1179e 0xb64236421d8e26 0x20d4459879d0146 0xb1438187130da2) (w 0x2e0c10e840f02ca 0x17e45e7831b0dca 0x2b3c162870302ca 0x2bfc34586f4843b)) (q (w 0x1dbc29c850517b2 0x2f3c33f821d0e4a 0x159218dc6b10bf2 0xc864b987d7124e) (w 0x48c5ad8b910d31 0x1ac45e7867f042a 0x50401080a687cb 0x18041f280d50aca))) (q (q (w 0x18dc0b889730642 0x87439281650636 0x18da06ac2c50e06 0x1a640f08063022a) (w 0x1b9410382ef106a 0x874392821501aa 0x59435885f90cfe 0x435885f904de)) (q (w 0x5960e6800081ab 0x35438986d107d6 0x8765df81e187b2 0xd0419887730de9) (w 0x4642b282ab07fa 0x29344598b8300c6 0x1a640008bcf106a 0x87610e86e5040e))))) (q (q (q (q (w 0xf9c5438527103d 0x9be03982af070e 0xb16157838706d9 0xc6e00086cd1359) (w 0x1e2210ec21d0e4a 0x20d41778a4d0e72 0x1c0c197872515f6 0x8742eb813103c2)) (q (w 0x5b41fb41318002 0x356098863701aa 0x175c00083a10eb9 0x3560f0870301aa) (w 0x71416984bd0851 0x71620c882e8263 0x2daa0f0c0930fdd 0x15dc2b486ed074e))) (q (q (w 0x2c069871310de 0x1c9210ec0d503c6 0xb4e57d8323044e 0xb601680270ecd) (w 0x159406180c110dd 0x30606a802d0da2 0x1c4c122821d0c6d 0x1d9a10ec0c101aa)) (q (w 0x8740298059038a 0x45e780d50182 0x306134824e80b3 0x4da0e2c38d1081) (w 0x18c10182311562 0x405c81e510de 0x21ba10ec0e90173 0x88c4d643218462)))) (q (q (q (w 0x12d407943a781aa 0x6b40d780f287cb 0x81c0c78880835f 0x90434c43e78002) (w 0x21bc0cc81af0462 0x1b440f28a6f0406 0x1ca406a8001179e 0xfde35883651026)) (q (w 0x2bec041821d0c6d 0xf9c2b28adf0d32 0x29bc101827f0052 0x1bd40f581e503de) (w 0x2f3c368871307ee 0x3520f7c0d50002 0x7be0f7830905a6 0x87c08c83e710dd))) (q (q (w 0x1b9417789ef105e 0x35400081e503de 0x141c3d984888233 0x8760d88a6483df) (w 0x46438183d9080d 0x294a0f0c0d503c2 0x7944d68961074e 0x78639281e101aa)) (q (w 0xb4e1f0867b07e1 0xb4a0f0c31b03c1 0x78400042d3894e 0x233c1ec840e83c3) (w 0x46438180d514a6 0xc8218dc1e1105e 0x3640ea88610236 0x1dec2fc863704c6)))))) (q (q (q (q (q (w 0x164358831b02e6 0x43928bcf01aa 0x12e202cc1190e06 0xb7443e41738a3a) (w 0x464381805903ab 0x7840b940598002 0x1c0c38986d10976 0x5ce00082470232)) (q (w 0x1e740f2898714b1 0x78441786d10e26 0x1ca402c80d50002 0x16608c870302e6) (w 0x69206ac4630ead 0x5ce22a81d50956 0xa8418dc45b0349 0x1c9420f86568643))) (q (q (w 0x5cc39483810bf2 0xecc25583eb1196 0x1b44389800107b2 0x1c6c08c8703179e) (w 0x1a6435881e1105e 0xf641e4405980b2 0x17a42f885948233 0xe741ca839b095e)) (q (w 0xd419f896882e7 0x7413c839b073a 0xd62f885e902e6 0x21f20b9c79d1271) (w 0x12bc0004035806a 0xb7445483b883c3 0x12b402c42dd88aa 0xe762528058872b)))) (q (q (q (w 0xfca1d3c4af00b1 0x260437e8701083e 0x37c34b43e18e0a 0x7bc09943f38bee) (w 0x2a240e081fa83df 0x148c28384eb0336 0xc4c4c6419b8a12 0xf643d243f780c6)) (q (w 0x100e24084d887f3 0x4ac3a183e704fd 0x219c57380930afe 0x88c5b344079492) (w 0x2d9a205c9610c1a 0x82410180790346 0x1c5413f84070dce 0x8263d68bbc80f3))) (q (q (w 0x824074888f0ded 0x9fc11886e702a6 0x1a6c38a82450c72 0x176410280570332) (w 0xc0dd81c70c9a 0x1acc2038079114e 0x816105820280f3 0x2052104c1a71491)) (q (w 0x814031878d01d2 0x229c34d82090402 0x29244ec8a388403 0x1c5410081a30e4e) (w 0x9fc31c84070dce 0x80631c86b3086e 0x80404788671491 0x1b5413f80790ef2))))) (q (q (q (q (w 0x6b43b3800080f3 0x80403f8a388403 0x1c5411e87a10e4e 0x1403c84070dce) (w 0x3a411180b88403 0x1bb431c80990dee 0x1c14412897b02c6 0x135c30c8a490d66)) (q (w 0x1c54000844b0a56 0x1e441784070daa 0x15fc11b869b0192 0x233c00040b98402) (w 0x9fc03c882f0172 0x2e6545890880f3 0x1b9c524840b00f1 0x282100c1e5080e))) (q (q (w 0x247410586b302a6 0x1b54031863900ba 0x794100811b080e 0x23c11c40a18bb2) (w 0x1fc095857e840b 0x80410280530142 0x743bc800080a7 0x162050c00b000a)) (q (w 0x18941eb42018e86 0x2e540728367028a 0xc141eb4205828e 0x3941b38145040a) (w 0x1cc2102cb95028e 0x6060bf818102fa 0x1ada00ac01506c1 0x33a104c62500e6)))) (q (q (q (w 0xcfc02c42398646 0xcfe2588058860b 0x1621b3c4710945 0x124402c43d78ef2) (w 0x102e2458058880f 0x8f2207c48700b1 0xcec02c423d88e2 0xd1623883448677)) (q (w 0x1621a1c34300b1 0x11c425c4425891e 0x8ee11d8058884f 0x20ba214c88f00b1) (w 0x236c02c442b88e2 0x10c623888fa885b 0x1b221bc91500b1 0x192402c406d88e2))) (q (q (w 0x111e23886008883 0x24e222dc471127d 0x24bc02c445d88e2 0x11964c1805888c7) (w 0x162237c47112dd 0x11c407b44759392 0x11e6238888681ef 0x162240c47113c9)) (q (w 0x229c02c4483966a 0xace1598058890b 0x75a243c5e100b1 0x11c405f41d788e2) (w 0x12262388576817f 0x732000c4710001 0x9d402c41cd88e2 0x94e238825284eb))))))) (q (q (q (q (q (q (w 0x1620dac1b500b1 0x15402c41df83be 0x596238816480ab 0x63a17dc2fb00b1) (w 0x11c41fe418f88e2 0xe16238838487fb 0xb4a1f3c47107cd 0x11c40b942d388e2)) (q (w 0x166201805882e7 0x277a201c86f0141 0xc144ed44718252 0xd1c24482fa8917) (w 0x12dc320448d83ca 0x28456f831e891f 0x4a4238848f0026 0x12cc215843a863f))) (q (q (w 0x4c05082fb12f6 0x122a21dc12908e2 0x10ec356848d0002 0x4a4238831f048e) (w 0x1f3c04483f4863f 0x3ee094831f01f6 0xc04481e712a1 0xc7e3d6813883cf)) (q (w 0x21fa196c32d0759 0x1f041ee867b06b6 0x1a44449868d0002 0xe3c30e435b8d0e) (w 0x88410d86970d1a 0x1a1c3488001070a 0x86c000422186b6 0x1a1c34882210666)))) (q (q (q (w 0xcce0ad86828443 0xe045bc81730d2d 0x12a434d82210032 0xccc1cd84b30d26) (w 0x1a4444e839f006a 0x5ce34186030d0e 0x2de434b867b0001 0x1a1c34883990bc6)) (q (w 0xcce341869b0702 0xc8c34486790001 0xa84152845d0d2e 0x1a3434181630666) (w 0x12cc349842b02e6 0xd6c11080190952 0x5ce30186870d22 0x1a1c348867b0ec1))) (q (q (w 0xf7403642218002 0x1a22152c2a505d6 0x4152838f0442 0x886348868702e6) (w 0x1b2199c0750b81 0x26ba1adc3c506a6 0xd4c1a280c9088a 0x222c44f882508b6)) (q (w 0x1a440008165088e 0x1a341ec835b0d0e 0x187a1a9c1730442 0xf1c412811b0266) (w 0x56c55382b50662 0xf6402586831716 0x3dc46585e30d36 0xe04343869108b6))))) (q (q (q (q (w 0x88434683d90c06 0x207bc35302e6 0x1a3407b889f054a 0x5cc34386910442) (w 0x56e0ae860281ef 0x178c0ad83d90d19 0x57c199868c82b7 0x1a0c343869102c6)) (q (w 0x56e301815b02bf 0x25520afc15f0c05 0x56c0a2860302ba 0xd5a0adc15f0bc6) (w 0x28dc352415d82d2 0x19520aec35102ba 0x57e49389730fae 0x21920b9c3d91729))) (q (q (w 0x14ac5ca422189ae 0xcce092846e856b 0x295a17cc08f05f1 0x106400088310812) (w 0x295442141a98352 0x20c21abc22f06a7 0x14ac4b6435b8442 0x21bc0648357044a)) (q (w 0x20c04a81e50242 0xd5c0c489ae86af 0x7941a3876705f2 0x6a425a83330f9a) (w 0x1c3a0d4c0190002 0x3ec00c42f99466 0x82c10a8b3281f7 0x14a459586908667)))) (q (q (q (w 0xe9c19f871506af 0x58c3d883cd073a 0x26d45b486fb0c22 0x26ca1c7c4cd032a) (w 0x3cc29489cb04de 0x173c1e082e3096e 0x58c22581db162e 0x1b7441880190c22)) (q (w 0xe3c385804705de 0x102447685f1080a 0xf344da8b690df6 0x9be0ca87070f62) (w 0x67c19182f90ebd 0x58c383826f0d22 0x76c4da86fb0c22 0x1b7441880190896))) (q (q (w 0xe3c385804705de 0x2da42048405032a 0x12cc1ab40478e2a 0xf3438a8047096a) (w 0x1bec30881630f62 0x11e0ca89b516d2 0x1a440cf83330ebd 0x11c25384ab0e0e)) (q (w 0x112c41881db0032 0x18440b1838f0e16 0x10240ca8405136a 0x1dea023cb690df6) (w 0xfe403a419581a6 0x30c588426f808e 0x31414b80270116 0x3141a4810885f3)))))) (q (q (q (q (q (w 0x62c2284333840e 0xde44594357830e 0x418243798666 0x72199c3790666) (w 0xd2408343798186 0x41d38207018a 0xbc41bc410785de 0xa5c08380f105de)) (q (w 0xccc17c83110666 0xaa2083c3330252 0x11c1cc42a9808e 0xc4602387c085f3) (w 0x1ff2199c0471139 0x11c44f4379808e 0xe6602388ca871f 0x1a008c0470021))) (q (q (w 0x11c3cd4007808e 0xe5e02383968737 0x11921d6c0470ad1 0x11c42a43dd808e) (w 0x1016023896887eb 0x29da204c04712c5 0x11c3234419808e 0xdc602383708877)) (q (w 0x2c22222c0471125 0x11c3ce4447808e 0x65e02381968897 0x2372122c0470489) (w 0x11c06b445d808e 0x1d6023807481af 0x732232c0470c9d 0x11c0d141cd808e)))) (q (q (q (w 0x59602381648347 0x1fb21c2c0470709 0x11c1694471808e 0x30606f80c0808f) (w 0x2882169c7371221 0x9ca245c6b901d2 0x12cc35c42738872 0x99420a448d8ee6)) (q (w 0x7ac031848c882b 0x9cc363828f0516 0x52e34e86070296 0x99451085fd0add) (w 0x129c35c86d301d2 0x9cc36381e50966 0x1a7411385c502a6 0x53435e414b8296))) (q (q (w 0x1ae422587730c0e 0x18c18682bf0572 0xa2c17788350792 0x9cc363828f0512) (w 0x4ac526853683d7 0x9cc36381eb0902 0x15ac2ad8a850d6a 0x12cc35c80e91442)) (q (w 0xa34145814b0cd6 0x58c35e414b872a 0x150c1ec84150c0e 0xa3c14583690ade) (w 0x1a7435c84a70da6 0x7ae13986c70966 0x179c35e816f008d 0x11e144838d070e))))) (q (q (q (q (w 0x7ac3dc8879108d 0x1a74132804706d2 0x129c369828f0516 0x188c1ca84b30d72) (w 0x11e13986c70296 0x239c0a083490a6d 0x7ae04a81450297 0x1a720a5c0950295)) (q (w 0x1074236820b050e 0x1ee42a185a5098a 0xa2c1c383690ade 0x1ee41944273851e) (w 0x5bc2f3869d038a 0x7ac0a582730d7a 0xa2c0f3839d0da6 0x1dca0a5c047048e))) (q (q (w 0x5be147828b153e 0x21c2e281530d39 0x52c311816f106a 0x27dc2e240878d72) (w 0xc2c2088067083a 0x28842b5855b0b0e 0xa44146828b01d2 0x52e02386c30d72)) (q (w 0x5be2b5858712b1 0x1b0c148828b1442 0xa2c0b741eb808e 0xe74369416f8522) (w 0x9ce4e886bd070e 0xc2c2ac889112b1 0xa44146827300c6 0xa2c147816f06d2)))) (q (q (q (w 0x7ac06980df0bce 0x21c35a814b0c46 0xe9c02386c30d72 0x21c21580b2810f) (w 0x1f243114087808e 0x18c41a86b5150a 0x188a0b7c28d0516 0xe9c35c80e9135e)) (q (w 0x76c17784510856 0x5bc18581fd0d6a 0x8c42c4855d051a 0x14d4125824f01a6) (w 0xa4420b858b09e2 0x21c335819f0516 0x1b4a043c0470d86 0x20c434e82650b2e))) (q (q (w 0x794023824701aa 0x1da206ac0870f0e 0x105c2c584f1159e 0xa2c06a866b033e) (w 0x5be02386c30522 0x28820f5c2650d39 0x9ce466816d125a 0x9cc2f382630d39)) (q (w 0x18c03486230b8a 0x1574146830b150a 0x67c20b85890ada 0x1b0c14582910cd6) (w 0xa242324273808e 0x7ae0f586d28573 0x76c35a82e90572 0x354043827302de)))))))) (q (q (q (q (q (w 0x4a421289da810f 0xe9c0a58623144a 0xc2400e80010346 0x2a5c00340d5810e) (w 0x41eb81a30126 0x2340438289003a 0x11c06a86b5048e 0x92c1ce81ea81ab)) (q (w 0x162c29a801d0462 0x19ac0cf84cd082e 0x1b0c04386c701aa 0x11e148828b008e) (w 0x21e1ec8425078d 0x1b0c06ac9010da5 0xa441458395073a 0xa1429c85830297))) (q (q (w 0x181c04386bd02c6 0x402386cb04f2 0x1b2c34e8215003a 0x20b20b7c439008e) (w 0x179a0f5c2910516 0x92e2e286bd00ea 0xa240a98157029e 0x7ac25986c282a7)) (q (w 0x1ee4245853f0b0e 0x8540a982870a72 0x122a0abc0470d96 0x7ac36187b90966) (w 0x12cc51042738b06 0x26bc0ed81f70492 0x11fc11882730c46 0x11c365828f0522)))) (q (q (q (w 0x1b0c2cd87b90e96 0x1ad2124c58303d6 0x5141858a0b07ce 0x4a40a1813d00c6) (w 0x188a139c28d0516 0x934069827302ae 0x14bc2ab824908ee 0x1b4c13282810a72)) (q (w 0x55e02386cb042a 0x1f6403188350d69 0x12a435c80e90ee6 0xa3c146828b02a6) (w 0x92634e86230cd6 0x13c404f882b03f5 0x1b0c0cf81eb0b16 0x55c1248129094e))) (q (q (w 0x11c365869d042a 0x27e335816f0d8e 0x150c5cc4157873a 0xa4414589010b16) (w 0x5be13280470d96 0x1b4c0b783950d85 0x27c335869d02ae 0x55e19186bc813f)) (q (w 0x23a435e416f87b2 0xe041c386230bce 0xa2c1b4848b038a 0xb320f5c6b9051e) (w 0x352124c28f0516 0xb442b58587073a 0xa4414587d301a6 0x1ae402386cb0d86))))) (q (q (q (q (w 0x7aa06ac09f074e 0x7ae36989010fb6 0x52a06ac12901a9 0x188c245856b0b0e) (w 0x11c36583a701aa 0x417789ee81ab 0x354215809f0297 0x28840ca862281ab)) (q (w 0xfaa0cac09f0916 0x410d83d90666 0x9ce04f8289074e 0x55a140c3230d95) (w 0x1ad402386cb04e6 0xacc00e415781aa 0xa44145816f03d6 0x17120b7c0470d96))) (q (q (w 0xc8c35e8327032a 0x1ad402386cb0ada 0xbea0cac15701aa 0x79c04785370242) (w 0x15643d9848b0c46 0xa343b380630616 0x1ad404f82470512 0x105c0cc815701aa)) (q (w 0xa2c14881950b12 0x1ad4361816f0d86 0x14da090c15701aa 0x171453282230022) (w 0x233c0f28203064e 0x664090842b0002 0x1ad40ca8589082e 0xa4414586c301aa)))) (w 0x35604f80470d96 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917043),(3,1376391),(6,100617059295367),(8,1376403),(10,62265066808017147323080719),(12,1425454),(13,15704932439),(14,1917106),(22,129204361552007),(26,123709487775768),(30,113812943544455),(32,1917111),(33,255041945144283810672975011862),(35,16173785143),(37,14362787926),(39,195611150781995882031524077590),(41,1117021911949369464),(42,129202213765184),(44,1062978719441043570),(45,13892804747),(46,927828394523099279),(47,1116992773749678110),(53,4169256920475211399182),(54,990909579994415219),(56,1117024661197946937),(58,123708078497937),(60,9150620984692910014584),(64,14428930095),(67,123707071873138),(70,1035941725963935883),(78,9150666050926625734753),(79,11677491255),(80,15705063571),(82,554650336165769160998196969608),(83,7526992237737999941768),(86,61056435924611024069853206),(87,708186330525489717430808944659),(88,103669853657478479409840153),(89,132506923581615),(90,9150666037732418789433),(92,26296165943667166837727246),(93,68010047067423896402837640),(95,9187428918740993122419),(96,11437526309087280939033),(97,873796744135131270),(99,14765605011),(103,8265069173412978876431),(106,15435587639),(107,123708078547097),(110,2271889873847502041422045460684834),(112,41210936217151951820151936521968410656),(114,10604380193),(117,337599989490908791126102620826409952870415),(118,134156191015117),(121,1035928528602734689),(123,119309226369078),(125,14429708334),(126,7158160953350030549130),(131,14161666199),(133,123709823836313),(136,8855364983772758269967),(137,129204562944139),(138,2398324453952106733582),(140,15101149338),(142,123615100178952994481725446),(151,2398328957002448101393),(152,277330306792439746886575341625),(157,1950094375933706257),(163,10604445729),(165,124258706907251),(168,255044967790932804961032200217),(169,36838001877023),(170,123155906691105),(173,12214255649),(174,15033630753),(175,8265109706913365500000),(176,15033565217),(178,1013429226190348403),(179,123155504037921),(181,136903694860366),(185,14832353313),(192,247723820377620494),(193,194621209395299),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(198,7637861873705840361526),(199,116010692010099),(200,122105197422654854925770786),(201,873791246241448070),(203,11745427598),(205,86743637538542289527496718),(208,2089335797133173826439968242941962),(209,132503165083823),(210,1117025214578606280),(212,127004264259630),(213,8302003194510558371873),(215,824254950284402785),(217,15237537589268316872726),(218,72846451614918130630205554),(219,1035927981531660455),(220,716157561896443937),(221,1035927981128999046),(222,1035927981531652230),(223,1117025214511292585),(225,113643491678320666228826199),(226,12618117929805699014681),(228,101716571013289),(229,932332544376094855),(230,8670983143869679607923),(232,596752388456989396940082192529),(234,132506923573449),(235,1058445978661642355),(238,2170465435547780508135207559380998),(239,134156190376050),(240,1917143),(243,8671005642625087955083),(247,512550096377762540878668447766),(249,1843233),(251,11142342363015744405542),(255,12215189558),(256,93468824330354),(258,1294369),(259,1695927),(260,927848736225615887),(264,14094516383),(267,131951059410991),(268,4464404830053416042518),(269,15772262575),(270,1058472917770313863),(271,1040445325121503367),(272,15906521235),(278,131953811923118),(282,62569069307998211073687698),(284,67707446668608470952304655),(285,12013690994),(286,100067571810419),(288,4464404830053416091680),(289,279794095989347741577211330592),(290,11745353867),(292,1540297599524462659),(293,873751108764499984),(297,963881381267652723),(298,131953677688944),(299,8855473096552094556231),(300,2040042),(307,8486322015906839584791),(311,15100747921),(312,95662813470735),(314,1017928976453288050),(320,131947905540163),(333,14794739153262386675778),(334,819742001720664094),(335,846820506821127387566534443087),(338,129206979240051),(339,788217356300263559),(340,116561924391106),(344,13097638680886774136866),(346,115459325378593),(347,36574175471421784959868953),(351,127008023109834),(352,103366736637252748269854751),(353,846820507706706249576388157522),(354,103367622153040725921095702),(355,1035945575865442438),(356,911198830801286066893874798640),(357,36574286124867380379582496),(359,1013396787845799966),(361,6288161063098064325695458599387167),(366,9150670557277314531480),(374,103366957998188231465033759),(377,129206509101195),(379,1053955576194228362),(380,977399330331181209),(381,71031550027274669767311474),(383,7626800098753644282063944331755574),(384,1916979),(385,1663117),(386,14430134386),(387,15905955978),(392,14832697538),(396,15053052125886106165314),(397,1117025214175748296),(399,16624574865262352122691598),(400,136355616964813),(405,15704875163),(406,2292159902540046309893472935878690),(409,1013429227600052418),(410,9150296712869919252510),(411,15772180650),(413,14295916658),(415,1499250),(417,14161174642),(418,963886882650996851),(419,15772180655),(420,13892771975),(423,1022573837773095336522956595222),(424,123155503128600),(425,132506923122856),(427,8670879548430645018758),(428,1058469622255902914),(429,1058470171340300435),(430,93469830922286),(431,299615645498780756036223762457),(432,927821796849270862),(435,136355885252723),(440,1058469622054576322),(444,968389932053258440),(450,9150670557277314367603),(455,1121520016837673154),(456,129207046324394),(458,1892466),(459,1121515617918664857),(460,1013429226861772953),(461,1121526063279177922),(462,2039922),(464,132506923155600),(465,1843360),(466,123709487783969),(467,1761394),(468,657601420891267103),(469,14765605023),(470,1466536),(472,129207448977591),(473,15772434637),(475,1117015867454570648),(477,60149335686491133622616095),(489,30226576963107594317611036),(491,873796743262683250),(494,918844288166740082),(495,8296213649545309759541139105619982),(496,5030631862445970836595770831593519),(498,100614307520609),(499,113811467223155),(505,8855256894083166822423),(506,115462278545602),(507,891799597302013967),(508,1843395),(509,1859799),(510,115462613713011),(511,15705358563),(513,873796195990061203),(514,115462144278682),(515,124808731189362),(516,1040448076048294042),(517,15235440754),(519,134705409843314),(521,129207784677546),(524,1401000),(528,71032730821583759226257542),(529,7896026202252887867535),(530,14161436786),(531,1117019165787865203),(532,118211057238130),(533,15436898419),(534,1058446528081911922),(535,136905372827849),(536,1117022464725647475),(539,15839436914),(541,9150670554528199803074),(544,13557194866),(546,1013431426757615810),(547,132503165083793),(550,129207448977578),(555,132506923409578),(557,1117022464725688435),(558,918844288166781075),(561,15168348274),(563,10671538191),(567,819751349784764531),(568,72846082657523057020125360),(569,130568453148416927244681254),(570,62677464965184),(572,117661301301363),(577,70729318567867412846264434),(578,100616723710066),(579,16442933362),(580,819748601005752435),(581,1540348724801626143),(615,26844479594),(622,13892698251),(624,2398328948755641090070),(626,14942159955973048975366),(629,3449143),(630,3481969),(631,3514655),(632,3547439),(633,166580374143008),(638,3449113),(639,3514649),(642,3383583),(646,3547423),(647,123155906756641),(648,14794739135668052885538),(651,129204562903086),(657,3481903),(661,15101214874),(663,3383607),(666,3547447),(667,80273610948675),(673,3547457),(676,132506923581645),(677,3318099),(678,14942313105852063088706),(679,711649014735487006),(680,15052993570294320398402),(681,1035908187906162790),(683,3383631),(685,3481935),(686,3514703),(694,3514711),(697,1080944184179867760),(700,3514721),(703,1116972981198831736),(704,222109000089699),(705,3383655),(710,1085497266461556937),(715,2040035),(718,1801504180029521972),(720,1117005969499996217),(723,8671005661869159080130),(724,16443392154),(727,1053940181017772170),(728,128657021845651),(729,23879015370781403396653070),(734,34456821063449881121734662),(735,299615645461891771489036132384),(739,4464630027627306311705),(740,927828394321231905),(766,8782716688776668839248514517295126),(773,96723215973969593341706272),(774,1085494515534741673),(781,126458200187085),(797,819734304602578998),(798,1080977172481572918),(800,819735405792378934),(802,80273610948672),(808,103375628089502813068115986),(810,1008886590141939808),(824,128656686301331),(825,1080987069697146934),(830,6288141257870824840332470433357874),(832,71032730654935730143445126),(863,65289410679054060817121415),(864,36573843430029008950460454),(866,72846488039968136470396960),(870,16175161513),(886,129204361699470),(888,36572404367797585294180384),(918,2629919),(919,53801368229771473083162638),(921,129207784562827),(922,9150621011627119288416),(923,1117015865104793657),(925,11437274089914821189654),(926,2941215),(927,19647110820264355939172366),(928,3449209),(933,3383599),(937,2892063),(939,8597218666330316988586),(940,6309079233575879180302),(943,2398292928205697630240),(947,129204361674894),(948,11142297321521979711530),(950,8486322008206566809616),(951,11806425149669892284448),(952,14206428078128464511811598),(953,26297162157928485549760526),(954,13892116495),(958,1085468127255675049),(960,14508844018487257410519054),(962,14831845440),(963,16175161576),(965,132506923581642),(966,2398292919958622093326),(967,9150620989088540139584),(968,932341340871843994),(969,963850593868234838),(970,1116992773347090489),(971,34154552728566677006180377),(972,2744623),(975,13893214362),(977,3579082729848245190688),(978,1802435),(979,1445722008624758840),(980,2629943),(981,19647073926779507122053142),(983,195611453197918226425913270294),(985,3449175),(986,2810143),(987,26599578080260235488083990),(988,3383639),(989,1597599),(990,10588822942266880737311),(993,9150593984536427307062),(996,10671538318),(1000,129758144315567),(1001,932341340804694166),(1002,2398292928205429145614),(1003,118208238706835),(1006,1035947225669755014),(1007,8855446079355061403737),(1011,13208413754460270542886),(1012,19647110820264355939139598),(1013,14508844000472858901004302),(1016,1080977165501472815),(1019,101716705263760),(1021,1597518),(1024,968387732895285383),(1029,8486213898727913283599),(1030,13872496542762679066649),(1031,16710942806),(1037,2398292928205697581070),(1038,113810661818503),(1039,12618036865563303231567),(1040,136349642858551),(1041,113812943519879),(1042,14765670559),(1043,13872496542762075086873),(1044,113257751429198),(1046,13208332681418425950255),(1048,129758144512175),(1049,129206509420686),(1050,15772278926),(1051,129207784038539),(1052,927820695659618382),(1054,8744549404196868276360),(1057,132506923581610),(1059,134156593750236),(1062,136352528539703),(1063,12618009843414642122777),(1064,14765211731),(1065,569517707961641409315949715604),(1068,14430060691),(1071,279794095952431733781381193750),(1072,2398328961401299927062),(1074,14765670547),(1077,7852630109),(1079,129204563075226),(1082,132506990731465),(1083,1597594),(1086,1843416),(1087,1080977172481187894),(1090,1080959577744744497),(1093,963870386419859479),(1094,15101239507),(1096,3449191),(1098,16175161520),(1099,131951059656768),(1100,118208171499662),(1106,113812541137055),(1109,1013397337668722827),(1111,15772262554),(1113,15772278982),(1114,12986944727638752886809),(1115,19647110851799450076315670),(1116,6715263390866586460175),(1118,10588976087196683132960),(1119,14094540954),(1122,16926990841650492131688462),(1123,4464634531777360625696),(1124,1058470720626376858),(1127,129207784300683),(1128,26296202859679909463449626),(1129,16926990841650492131721238),(1130,26599578134303431016497166),(1131,9150670557277784318166),(1136,127007486197961),(1137,157784281120800),(1141,13893132430),(1142,544988887400325145),(1144,15101296673),(1145,15101296729),(1146,1445681871819456526),(1147,10551929453568162258970),(1152,13208413754460270772294),(1154,106664440488091),(1155,129207717478605),(1156,10551929453568162258958),(1158,14765670579),(1160,11437373169657520209951),(1167,14228545685),(1170,188570606698528),(1172,792729753027223687),(1173,7626953570371634206016490371997718),(1178,34154552733070276633559054),(1181,14764630091),(1182,554652754017412896605355507848),(1184,130305953980587),(1186,87421443268750),(1188,129207381516427),(1189,15772385419),(1192,8486322025257252274310),(1195,896312544523829383),(1199,7637771781922016583734),(1200,1040428282691272873),(1202,16645005523),(1203,222109201236019),(1205,1950152650117210126),(1206,131956429406352),(1208,7158124910807975280774),(1210,129207784562858),(1211,4169256920475479834638),(1212,116009148244110),(1213,14765711507),(1214,963870386017198219),(1216,8486511180284925698087),(1218,13577312604388730609711),(1219,129207784546474),(1220,113257281757248),(1221,131956429406272),(1222,927828394320977935),(1223,123152886259776),(1226,12617969311018801094687),(1227,1008893185533534238),(1228,1080987069696950302),(1229,129207717437594),(1233,26296202859679909463449614),(1234,1080977170870575134),(1235,827016490278240978391219650574),(1237,927828388952268815),(1239,11946770591),(1240,927828394321518622),(1242,1376320),(1247,123159127916608),(1253,87421443252359),(1257,1085496718316085393),(1258,87421443268753),(1259,131955220553792),(1260,788223404620783751),(1261,1053957775351300234),(1267,968383331963191431),(1270,927825095786635288),(1271,129207784521903),(1273,96768768532615),(1277,13577348635934797389872),(1278,111225640025577860217970735),(1279,1085464827579736094),(1281,136905372188702),(1283,8117540256820717281310),(1284,653100020690649137),(1286,9150404799260976144438),(1287,74959009283906837427200087),(1288,1117015863091470423),(1289,1117015867252736089),(1291,1080951332146298992),(1294,83572547919905),(1299,10335526995),(1301,7600878300365559554063),(1304,108202698242195238399959087),(1306,128656753410219),(1309,1035951073422876774),(1310,824246703410593945),(1312,58639654547857848767987850),(1316,16644374648),(1318,15772278919),(1322,1859752),(1325,9150548930945954291766),(1326,13872496542763753201720),(1328,15772303499),(1330,1058442130840756359),(1333,10603995169),(1335,873795096478564507),(1336,8486430102296889712670),(1340,13825802318),(1341,8486430115490425069607),(1343,963870386016215063),(1345,9150620988537844391975),(1346,12322780866295170981919),(1347,100949106358957323512569887),(1350,1441214007527989280),(1353,23878056036510077672480790),(1354,2398328957001978265617),(1359,15772278799),(1363,1292599617871151129),(1364,129207381909651),(1367,129758144340138),(1373,16175046832),(1375,1292568830874476569),(1378,122406174417886809864421391),(1383,16175161393),(1384,132501755330590),(1386,15100797073),(1387,11142189240628413808657),(1388,1441218405574565920),(1392,14508844000472858901004305),(1393,15771983918),(1394,7158129427602614665262),(1399,7416383835288028430476),(1400,108202661326189092844003375),(1402,932341341542989959),(1404,12987052816778924843040),(1406,3210026233041166532633),(1407,10551893420373096783894),(1408,86441406191725022686732313),(1410,75263602025642968384438417),(1411,72846451146479989051293728),(1416,7158138426005172338822),(1417,70729318567867413383168134),(1418,1099010814995218638),(1421,96723215973965195295186976),(1422,7600743172038122463310),(1425,129207784562835),(1429,36573585126071831024295968),(1430,11843201539279130247199),(1431,240186664156269352916145717279),(1432,113260100632654),(1436,9150512902143969075257),(1438,16107503728),(1440,7600716159789227188321),(1443,1058457524204880006),(1448,129207784521867),(1449,71032730740514567887077510),(1451,1035945575864393792),(1452,8855401009271242760281),(1457,1080950782188978209),(1462,873798945037435014),(1463,8486466127797655748697),(1466,9150666047630171045977),(1467,129207717453971),(1469,39881505204134218898388170430679998496),(1470,5608467799828595679289),(1471,1058472919917772935),(1475,65289816399337291370348680),(1476,129758144512155),(1477,136351656902713),(1478,8264798946442771046479),(1481,1117015860944183375),(1482,15033679905),(1483,16926990787607296603275286),(1486,86441110935733452277014553),(1487,873794546454118534),(1488,8855473083357954695207),(1489,72544035498842526474166311),(1490,123709554942097),(1491,1044953874698936455),(1492,195611453197918226425913270297),(1493,1080987063387955233),(1494,255039526444008785631066185753),(1495,1292595219824762912),(1496,96768432914478),(1497,31131869222130632009891854),(1501,34230825868731988208249214549339930655),(1507,238048629882912),(1508,93469629595694),(1513,1508731716511252494),(1514,819738700904136727),(1517,129203757498414),(1522,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c03383230495 0x54c2b785fd0ee6 0x1a74311848b01d2 0xa2414586b90352) (w 0x7c402386cb051e 0x354259809f01aa 0x11e04f800103ca 0x11e429b84d71551)) (q (w 0x87c17784b30fa2 0x40f280470d6a 0x1af2023c0d5013e 0xe52033c32310fa) (w 0x1a12023c0d5008e 0x259204fc047067e 0xc8c36588470956 0xf3435a8129078e))) (q (q (w 0x15d41f482070002 0xa3c14583690f72 0x11c342869d02c6 0x12ac36940d5813e) (w 0x11c34280d5070e 0x11c25b868481ab 0x181c06a86b90243 0x92436940d58d7a)) (q (w 0x1a1425b84ab0d72 0x2cc1404153808e 0x1a1410386b50002 0x54a0abc09f008e) (w 0x19ac54285590f66 0xa2c10386b502ae 0x1a1406a8623051a 0x27c21586bd008e)))) (q (q (q (w 0x3560238685096a 0x54e02384b50d09 0x81c1c080670d69 0x24042c4856d06d2) (w 0x1ae414782910516 0x1b0c25586d30242 0x19e023868502a6 0x422a81d50349)) (q (w 0x54c04f84ab01aa 0x19c36580470d0a 0x1a040958184808f 0x10ac0d688cf068e) (w 0x22341a24067881a 0x1429584b7013f 0xe8c05185ca81ab 0x18c18582af064e))) (q (q (w 0x233c59886808243 0x342e4828482a7 0x484350815314ca 0x16642c985430aae) (w 0x12dc255805313f6 0xb8c41884530ece 0x82c206842b13de 0x14e03381e50406)) (q (w 0x1b640a98a651071 0x2e545f2862a8243 0x1fc04182af0d02 0x484191896d0dd2) (w 0x1d9c171806300a6 0x233c03389ef096e 0x14e206842b08be 0x19e00081e50911))))) (q (q (q (q (w 0x1fe0a782630f5d 0x20e0a78abf1739 0x40c090c07d0285 0x54e1ec8358829f) (w 0xd842a7897104e1 0xf0c244415780c6 0xaf4218837f1282 0x25ec00082ef0546)) (q (w 0x164c504846082df 0x29ec20f87e70b06 0x65641486df0dc6 0x6540398a070c69) (w 0x2634031845308aa 0x943b380191712 0xdfc03082ab0062 0xd940b78379080a))) (q (q (w 0x12a425b82eb00c6 0x25ec0ab84b30856 0x119c14a800105de 0x6dc0e380a4804b) (w 0xe400340a58066 0x18c00c898d014a 0x5be37681968073 0xbe41b980610072)) (q (w 0x25ec0ab802506e2 0xbac14a846700c6 0x425984b705de 0x64052898c804b) (w 0xe6031800500ce 0x18c4c68177014d 0x1d9c37681ba80cf 0x19c053c019014b)))) (q (q (q (w 0xdfc17c82df0072 0x12dc177846700c6 0xa5418883d90782 0x12cc0128061077a) (w 0x29ea01cc00105d6 0x1d7c0cf81779016 0x45c48f827f03b6 0x2a4105822d0102)) (q (w 0x644c68a2b00ce 0xb6c16c8787014a 0x18401c8373057a 0xf6418883db02e6) (w 0x12cc25b80250782 0xbac14a846700c6 0x10aa012c00105de 0x1d9c4b889ef0362))) (q (q (w 0x71c41e4039868e 0x10ac22484b7036e 0x642338801131a 0x18c01288590072) (w 0x18625980230002 0x241bb82bd07e9 0xaa419c83f4814b 0xecc05280330076)) (q (w 0x2403084b30856 0x642338801131a 0x18c01288590072 0x23ac5a9403b8002) (w 0x62c2a7807306c2 0x216401c80190076 0x18c0008467004a 0xe642c8356804b)))))) (q (q (q (q (q (w 0x6141b0876704e1 0x3aa01dc0630a9e 0x12a41ba837d03a2 0xc444d584190966) (w 0x104c4c683d9019e 0x641fd897b01de 0x4ac4bd886f02e6 0xe417582ef0076)) (q (w 0xe601280010186 0x23ac336807306c1 0xe40098625068e 0x122201cc0630002) (w 0x4a443b8061830e 0x9401c810501fe 0x19c00483588073 0xbc419802d0032))) (q (q (w 0x40c01080f900c6 0x2960008039004a 0x3ae0008459155d 0x3ac05283c10721) (w 0xf1a052c27b0002 0x3be01280a506f6 0x3e4010810300cd 0x64031802f1066)) (q (w 0x2944578025005a 0x3bc1ec80390002 0x7a4226894a8043 0x4010802585ea) (w 0xbe47a82868043 0x8545d084f303f9 0x12dc2598081005e 0xe608181ca805f)))) (q (q (q (w 0x19e31289090d0d 0xcb2052c2230031 0x250421840ef808e 0x2424031816e81f3) (w 0xfcc3ef80ac820b 0x1c020c2c70106ca 0x6561e683d915f2 0x66627584b30cf9)) (q (w 0x175203fc0d900fd 0x5340a4870100ea 0x52630a863516c6 0x16ba0a6c20b1035) (w 0x232413a41bb84aa 0xf2c009800507ae 0x746005812b0686 0x74413a839507fd))) (q (q (w 0xd0c009800507ae 0x5220e8c00b0256 0x7420eac145027a 0x2b620f5c12b07ce) (w 0x7541ad81990a7a 0x10ac4ed86970026 0x1c9c0e8800b0966 0x8c4357812b0952)) (q (w 0x8dc00280130186 0x666064800b03d6 0x17dc39383971609 0x1a5c59e8afd1656) (w 0x58c1e688bf0462 0x1854357852b0e02 0x14ac38083250baa 0x7ac37181990de6))))) (q (q (q (q (w 0x30c0648865046e 0x2c0098005017a 0x132417040bd8256 0x2e843af820b03b2) (w 0x129c21a82c7037a 0x58e0ed80190956 0x66659583e50d2d 0x2cf402281630e4e)) (q (w 0x101400286f304fe 0x1c0419285d50d5e 0x21bc43283cd0a56 0xff437180130142) (w 0xba022c1d10256 0x12a4038827f03b6 0x74402284b70042 0x4c050886f0032))) (q (q (w 0x612017c12b017a 0x66439380bf0956 0x1362022c3e3077a 0x58e1e48aa91282) (w 0x1bcc0e88005008a 0x4c19e82a90682 0x58a022c12b115e 0xf340b1418587b2)) (q (w 0x2cf40c28701008a 0xbc35780bd04fe 0xbe00980a10256 0x9fc0c28bab0d5d) (w 0x28405e812b005e 0x1f4c2d8402f8026 0x4c2014045818a 0x16c20b1c0c90256)))) (q (q (q (w 0x2c0028097106a 0x1354017409782c6 0x25c09580451552 0x20d41dd88b2808b) (w 0x1f2204bc3310b62 0xec45544185810a 0x4ac00581bb05de 0x52404b41998192)) (q (w 0x31400981850c6a 0x1a5c0b183410de6 0x4ac1fe80450332 0x16a4017404583a2) (w 0x12d438c40978256 0x36c04180430d2e 0xaa417180bf0bee 0x6437982a50792))) (q (q (w 0x2f4c4d3404390de 0x18c0ed82e31742 0x26bc1d584a70956 0xd04379804512f2) (w 0xcf4017836709aa 0x2844378019012e 0x20e0e8812b0026 0x20c31a81490085)) (q (w 0x13541b386af167a 0x4ac00980a1005e 0xd0402286e303a2 0xbe05e8097067a) (w 0x2422021c19f0181 0x772022cad90e5a 0x11c2724083808e 0x2f602383d2812f))))))) (q (q (q (q (q (q (w 0x15320a4c0470535 0x11c2a84163808e 0x66602381a0830b 0x2b1208ec0470239) (w 0x11c2de41a1808e 0x6f602383de8377 0x4c20e8c0470631 0xbc2b94047808e)) (q (w 0xc4014830e8263 0x11e20080468053 0x5420dcc1b914d5 0xf640aa41518712) (w 0x1ec04582f10792 0xbc41e4415589ba 0x1ccc00041d587b2 0xbc421482bf0856))) (q (q (w 0x2b446a862a83b3 0xe745c3888b1422 0x18c20487dd05b6 0x42402581d502aa) (w 0x137404582070006 0xcc40ec800b04a6 0x3c18883cb06aa 0x5e418682f10792)) (q (w 0x75426e808b00f6 0x108202dc05b05e2 0x16c0c5805b1552 0x994495407b818e) (w 0x7940e480068117 0x27c1ec890c818f 0xcfc063825b096e 0x1d9c0d68005004e)))) (q (q (q (w 0x289c1f440c7835a 0x15043dc857906d6 0x9a42f541098a72 0xbbc03d41558dce) (w 0x22f447b4179949a 0x1b5408d8a6b079a 0x129c43b87a50f26 0xfe42a786550966)) (q (w 0x61c14a82970422 0x2e320d6c4b50c82 0x84410441d587f2 0xa4c14b883303b3) (w 0x7760318019052a 0x79614a818b0f15 0x7562b981d506c1 0x5cc09a41e583ca))) (q (q (w 0x1ec08d84ef0a9e 0x7f41fe85250422 0x40f281dd033e 0x154c14b81db0c82) (w 0x61c14a8019035a 0x3cc25586d482e7 0x6b40b983f90caa 0x9f443b40f3830e)) (q (w 0x7760c38173803a 0x76614a829703b1 0x2dc32841e58612 0x153c0748bb30272) (w 0x13bc2a581e50f76 0x2aa05bc2af0ada 0x82400a8171060e 0x1da40fe820b00c6))))) (q (q (q (q (w 0x560cf858b09e2 0x1e4c57880b70b01 0x112400a8439074e 0xcfc320830903ba) (w 0x64079818b052a 0x76c0c381ad0aa6 0x14940ec81fc802b 0x19040cf81db002a)) (q (w 0x640d68553067e 0x560c380f30612 0x19e15782c100cd 0x13bc03383a70f25) (w 0x7f429085250f66 0x19040cf854f0412 0x84432a83090032 0xcfc14b81db002a))) (q (q (w 0x154c0798187052a 0x560c387fb035a 0x540c3834702e5 0x2ae3d3828680cf) (w 0x58205bc39f0175 0x4f400f80b700fa 0x5140a081450206 0xefc09e40b78206)) (q (w 0x2ee081837f07da 0x5141f780090889 0xac0b380bb02ce 0x1f605b814500fa) (w 0x28742e181590c09 0x51403e8140816f 0x2ee5ca807d8206 0x51405d844507e1)))) (q (q (q (w 0x1f45ca88f10012 0xd605b803480fb 0x2e5205bc2270031 0x6aa05dc147074a) (w 0x1f5c03e8645074a 0xd2079c0bb028a 0x494455813d01ea 0xd60a280bb01e6)) (q (w 0x3d40af81b90279 0x1f40a2815d02c2 0x167201ac0350176 0x32c16a82fd0292) (w 0xfa441384c5019a 0x15e42d2810d021e 0x934299852f09fe 0x9a400e80010462))) (q (q (w 0x6cc2ba407d8726 0x6205dc8b50596 0x2c1c34b40cb820a 0x3ce0b78018819b) (w 0x13ac3d9808b06d5 0x14c00c408b8e82 0x3d64f7801880a7 0x642082c8e30209)) (q (w 0x1ef4484410d812e 0x4960e285e4821f 0x5e209cc31102f1 0x7dc32e4141879a) (w 0x9bc2fb414982fa 0x56600c8215110a 0x6d208bc399022d 0x1d42e8415f837e)))))) (q (q (q (q (q (w 0x6920b3c6fd0be6 0x5be22a878705b2 0x4e20a0c14115f1 0xe1c36241398b1a) (w 0xbbc22a813882e7 0x4cc08d80ac8273 0x5e654f8908815b 0xeca0bec0551069)) (q (w 0x3b648380ed081e 0x2b20d2c3970bd5 0xbbc0a083870ea6 0x6ae58e86e6815b) (w 0x6b618a895712a1 0x6ea0d9c32314f5 0x1bc128824f047e 0x4cc09b8049033e))) (q (q (w 0xfaa024c50d0a6a 0x94a037c3d905ba 0x49e005812705ea 0x10e2b785350085) (w 0x240078067066d 0xd3c40641378026 0x5562f5815501be 0xa7a0dac3a70b4d)) (q (w 0x7c40db41b98662 0x24e0498018836f 0x620d8c1b10031 0x23c00c41a7834e) (w 0x26e0f8809a811f 0x620ddc2030031 0x7c411541bf844a 0x7760f1801883b3)))) (q (q (q (w 0x62044c0890031 0x7c43fb4095812a 0x7964b8801883c7 0x620f5c46f0031) (w 0x258400c4203914a 0x88e4ec80188413 0x620e4c1c90031 0x290400c42258fa6)) (q (w 0x8ae4f98018844f 0x62116ca6f0031 0x1df400c423795ea 0x91e0f88b12847f) (w 0x16ba124c8cf0031 0x7c4241424b83e2 0x96e3ab801884a7 0x62134c1f11469))) (q (q (w 0x91400c4197832e 0x9c63c88018848b 0x6212ac2550031 0x2cc00c42739062) (w 0xa060f886708167 0x62144c60d0031 0x86c00c421f843e 0x3600680188437)) (q (w 0x62145c9050031 0x8d400c428d854e 0x68e0d18018846b 0xe82147c9290031) (w 0xbec00c429183e2 0x23604680188537 0x62016c02d0031 0x1e400c421d843a))))) (q (q (q (q (w 0x6be0d7801880f3 0x6214fcb9f0031 0x52c00c41e783ce 0x560f880148297) (w 0x62063c0c70031 0x7c40ac4105820a 0x660d6801882b3 0x51409e8423027d)) (q (w 0x5bc18941ad806a 0x2d5c092416f810a 0x1dbc2a18472824b 0xe3c1f541f1883e) (w 0x1154217839a8547 0x11a153c1370a92 0x37c04540478706 0xae636689b48567))) (q (q (w 0xc4215ec16d12f9 0x89203dc07b11c2 0x16c11381e50246 0x1ea091c203012a) (w 0x25b203dc13705de 0x58c0c842039396 0x1144177898a82c7 0x275a113cae30856)) (q (w 0x2f2405380311066 0x89c57186a500aa 0x6bc11b89d68063 0xc435986a5013a) (w 0x125c077403195c6 0x13b452e82c90932 0xa0c29e853f0e82 0x1b9c32586db0db2)))) (q (q (q (w 0x9cc2298b390dc6 0x8439f40558856 0x46c116804b0416 0x18d40388489020a) (w 0x29e5718697005e 0x6f452e849703a1 0x14f401085050e82 0x414141804b0a72)) (q (w 0x1be4329860f0e6e 0x2e54191868d0c56 0xbbc05380551726 0x2b8c2158b9508a2) (w 0x2e540538a3b0062 0x2b8c215845105de 0x24c0c540558062 0xbbc00c844101ea))) (q (q (w 0x1b5a00ccae3011a 0x1a243138105074e 0x1bca046c0190b42 0xe9c31a8071020a) (w 0x41402540a78d2e 0x1a343158737074e 0x2e5404680a70646 0x952018c0550062)) (q (w 0x11441778a3b00a6 0xc412a8ae30856 0x62018c031067e 0xbbc07a842b067e) (w 0x1a2406586268033 0x8f4064822080ab 0xec1118196811b 0x2b8c185896d00c6)))))))) (q (q (q (q (q (q (q (w 0x29c413381328077 0x155c02a803b055e 0x82c14285390a0a 0x9fc145811b0256) (w 0x12a4025898b011a 0x92422882e3172a 0xc4571842b04e6 0x12ac018839d0032)) (q (w 0xd740cb40318062 0x15601880008077 0x24c3cf882307b9 0x28400e806704fa) (w 0x32e0ee80550062 0xa7c1eb834304e9 0x25b4052828e81df 0x32c05080670832))) (q (q (w 0x2072033c03103ba 0x741eb82350126 0x19c02a80310142 0x1541d340cb80b6) (w 0x2d605a88d0820b 0x46c03c821913ad 0x21fc4d280b501d2 0x1e6025801d0462)) (q (w 0x1c1435280e90431 0x8c403c868d0c56 0x4141ce804b003a 0x32c03380550062) (w 0xc60188041040a 0x18e438e82ed0dcd 0x12c16187c3070e 0x208c30d82a880ab)))) (q (q (q (w 0x2b8c00e40678126 0x2d6571800080f3 0x2ca03cc27700f1 0x1882059c0310856) (w 0x1434142868311ee 0x6fc1a940cb8a86 0x2d42082c27f0516 0xa6c5a38a610816)) (q (w 0xeb40dd8ae5034e 0x2cc082823b0346 0x4059c0790062 0xf2426b8468820b) (w 0x96c0d3819300ae 0xeb40dd8ae51762 0x41400e823b0346 0x1e601880790166))) (q (q (w 0x104571823f06a5 0xc603c80310167 0xea03cc0a70d5d 0x80413f81890126) (w 0x29e13c801c8127 0x3ee01880fb084d 0x79c14d808f01e5 0xa34052817a820b)) (q (w 0x9d41eb81970456 0x16c1388225020e 0x4a408283ff012a 0x276a04ac03101f6) (w 0x4a400e8425048a 0x3ec09481050267 0x71204ac0950062 0x10b414d40fb8162))))) (q (q (q (q (w 0x27437e804100a6 0x4a409180b304aa 0x3604a8031001a 0x145c047808916d9) (w 0x135c1e3405381e6 0x145c215818f04e6 0xc4044c129020a 0xc412c800c8063)) (q (w 0x23e07e81428063 0x3600684ab0061 0x276a018c42b0295 0x256571829f0682) (w 0x25424483410a55 0xc4006842703d6 0xf6407c83c88063 0x1405a8488812b))) (q (q (w 0xcec1e340318062 0x19c077409d87aa 0x6404983ff074e 0x19e006809d00b6) (w 0x24e00680870a2d 0x9fa059c1dd01dd 0x24c1ff80b3084a 0x15c01d40ef8062)) (q (w 0x9fc0c480ef0796 0x24c1ff80b30402 0x24c00e403b8062 0xc4ed84250062) (w 0xc403380930076 0xee03a85ba8063 0xf040068359084d 0xc4000842b08a2)))) (q (q (q (w 0x29c01840b3816a 0x11d435040ef8032 0x222c5c584e10f6e 0x12c1f583810732) (w 0x18c44fd863881f3 0x114c06580f90b32 0x3b403c804b00b2 0x46c00683a707b2)) (q (w 0x8b410580ef0166 0x5d202cc03115c6 0xf041f583ef0732 0x8b405b845708a2) (w 0x8c5ed407995c6 0x295403c401f803e 0x2b8c018822d037e 0xc4053800d00b2))) (q (q (w 0x2341394023840a 0xc621580010a2e 0x11444c383c10545 0x8c006800115c6) (w 0x8c1ce80310856 0x24c03381328047 0xc601181290166 0x1aca02cc2ff0d2d)) (q (w 0x145c00e4067824a 0x8e044802280f3 0x8e01182590061 0x12145b6842b106d) (w 0x3406380f30a2e 0x1cfa018cae30046 0x12ac524826f16fa 0x79404c820b0752)))))) (q (q (q (q (q (w 0x153c0ab81930c8a 0x31c095812d045a 0x645718023001a 0x8c02080310236) (w 0x8c0298040801b 0x360068129001a 0x1a5c3578ad90e4d 0x3405a83948033)) (q (w 0xc6169868c8047 0x82405283e700b9 0x1224079800d0022 0xe5400080790046) (w 0x2cb41414011801a 0x14e132810e8047 0xb8c1e2888d00d9 0x2b8c195801080bb))) (q (q (w 0x4b40c580f480db 0x87c00882ef0256 0x191203cc06d001a 0x153c259804b008a) (w 0x342bf81570c82 0x226008812d0256 0x13642188363022d 0xf141f7844302ea)) (q (w 0x12cc4b683d9013e 0x8bc0e481d30836 0x44116812b0436 0xac00f802d043a) (w 0x3403681b11792 0x4600080790112 0x1b4008828906a5 0x392008c001001a)))) (q (q (q (w 0x445ca814700ea 0x3425a800d072a 0x340d4800d094e 0x25da006c00d072a) (w 0x4621380810042 0x13ac3d980550061 0x44006401f8096 0x7f2008c1db040a)) (q (w 0x8c3a5804b0042 0x6435780710a72 0x4431a86971742 0x460ed800d040a) (w 0x2d5c31087730d05 0x5da015c04b1356 0x8540fb81f90ed2 0x3a4040804a805b))) (q (q (w 0x1a0c4d5819f0ee2 0xc600686210d56 0x1d2c036c5391519 0xb62158975005a) (w 0xb403cca2b1035 0xc410a842b12ea 0x10ac008800d12ea 0x1d2c29c8018805b)) (q (w 0xb45d0811103fa 0x10ac008800d12ea 0xb6137898e8033 0x1a0c0cf8ba90bca) (w 0xb45c54031801a 0x1aac35088970062 0x10ac00889750c42 0xc61938166805b))))) (q (q (q (q (w 0x24d453d819f0646 0x3410a811504ca 0x22454187d48113 0x3410a842b12ea) (w 0x2cbc13786d88113 0x12c3cb85a10bd6 0x263401081f500e6 0x10ac00889750112)) (q (w 0x3401682150032 0x22643e868c8033 0x25d400c80f710fe 0x7c200cc42b0022) (w 0x187c31c829d033e 0x3401680190c62 0x6401784888033 0x9fa00cc0010022))) (q (q (w 0x4400c82b5031e 0x36405f85e48023 0x18c1e487710622 0x341fe883505de) (w 0x12a402540198002 0x1dc4046c0e9005b 0x26d400c89ab0127 0x67c310801103b6)) (q (w 0x6600686830d56 0xaa046c08d0d05 0x13ac128847d0952 0x1a840468aff0a0e) (w 0x1a0c0cf801912ea 0x10ac00686210d56 0x1d7a00cc0010022 0x2360068215033e)))) (q (q (q (w 0x45418880bf0be5 0x20d417780630792 0x206a04cc00107fa 0x23404c86df00e6) (w 0x85400881db0832 0x32046c00d0032 0x6940b540998faa 0x22bc3cb809900e6)) (q (w 0x26600682150002 0x1cc40780e90f19 0x25d404c8a7b033e 0x4008842b011a) (w 0x2360068019042a 0xf9c41a80630e5d 0x76c03c8001001a 0x2340068019042a))) (q (q (w 0x1a24191808880f3 0x23407b807912ea 0x1d7a03cc0010856 0x67c00c821503b6) (w 0x3403c861f0c62 0x1ae035800c8113 0x14e423d85831059 0x2360cf876f0486)) (q (w 0x98c2ee80751331 0x26340258a71011a 0x25d4035808d8042 0x18c430f819f0112) (w 0x10ac000801900f2 0x4440494019801a 0x76c0f48015149a 0x2e8434b86350022))))))) (q (q (q (q (q (q (w 0x122400c800d005e 0x8140008019005e 0x109c0a680808023 0x34421889503b6) (w 0x109a00cc0010856 0x200cc0190042 0x442158019054e 0x2040064011840a)) (q (w 0x1ae44a80008033 0x1e603188351455 0x4ac4ba8a4d0029 0x56215800d025a) (w 0x1aaa044c27b1085 0x14e40068719151a 0x85412b40938a0a 0x7ec23e802b06de))) (q (q (w 0x34049819f063e 0x3a42158089002a 0x142429185070f66 0x4408d804b11ee) (w 0x44454689aa8057 0x23dc28285390056 0x5408d800d0096 0xae21580110112)) (q (w 0x17dc06982f906fd 0x1abc038807f172e 0x854040407f801a 0x1fc454282ab00fe) (w 0x114417183c30952 0x67c0fd81fd03b6 0x1424291855b0126 0xecc0158021026a)))) (q (q (q (w 0x22400a811b001a 0x153a00ac42b0022 0xec315402b949a 0x98c2ee8323064e) (w 0x2934313819f126a 0x2934046800d0c42 0x4b4044854f0c6a 0x5431886210256)) (q (w 0x56008842b001a 0x1cba01dc42b0111 0x1e40068697047a 0x187c01d812b0d06) (w 0x46008800d002a 0x560bf81490c85 0x18aa008c0110001 0x12cc314817310fa))) (q (q (w 0x2b445018455070a 0x4501805f0c42 0xe644cb403b8022 0x1e6313863507d6) (w 0x177444585c710bd 0x18ac1ec807900ff 0x3ac2598629134a 0x14e43a581f903b6)) (q (w 0x85402f86390ede 0x44310803b0c6a 0xf641514079801a 0x442538078811b) (w 0x24e526807a80f3 0x1e6008800100f2 0x2694315807500fd 0x18a44c686210c72))))) (q (q (q (q (w 0x3401d86350042 0x23411c407f80f2 0x189c01082a500fe 0x3401d86350002) (w 0x2dfc03d403b80f2 0x403c80630076 0x2b3c142403b8022 0x1fa203cc5050a72)) (q (w 0x1e4484407b959e 0x4415c84b30096 0x29e203cc0010076 0x1e4039898d13a6) (w 0x401d8011001a 0x1fe259801080f3 0x130c260838b01b9 0x1dbc23b82330e4e))) (q (q (w 0x1d0407489a30fd2 0x242428285390a0e 0x2345468070811b 0x24240c085050a72) (w 0x103403f804b01d2 0x3403c803b0022 0x11dc47984c2811b 0x242428387411346)) (q (w 0x20840b283ea8133 0x275c35287850132 0x234359807f0096 0x1b6203fc0790076) (w 0x22c0d5838700ea 0xa1c025853d01d2 0x1fc437385a10042 0x1fc03989ab131a)))) (q (q (q (w 0x129c00680790076 0x24c000403b8022 0xee01d801100f3 0x21fc34680750c75) (w 0x854259878d14fe 0x3434486830d2e 0x23636681fe80ff 0x187c0068a2b00fe)) (q (w 0x1e401d80110002 0xee25a80118022 0x4203cc4b70021 0x114c224407f8956) (w 0x1664542898505c6 0x1ba45e382af0abe 0x10ac19187350dfa 0x70a049c00d042a))) (q (q (w 0x16ac1f482c910d6 0x2f1c1c3857d0b32 0x1b7c36c86e70dae 0x262c00682150126) (w 0x207c0ca893a8127 0x157c2b7857d150e 0x29613582828133 0x25c0528191178d)) (q (w 0x2bfc09a80e3023e 0x5c04c85430a1a 0x2dd438c86150262 0x44437187270de6) (w 0x262c049870d0cba 0x1e401d800d004a 0x174543409380fe 0x25e0e683ea80bb)))))) (q (q (q (q (q (w 0x157c2868b010bca 0x1aac35086a300ba 0xfaa04cc3d9001a 0x16644c2845308b6) (w 0x1bdc377841f178e 0x36c01840a7842a 0x1cc10a83e30f1a 0x2f1c2af4031801a)) (q (w 0xf64053803100ba 0x17aa018c00d042a 0x1b5c20f835f012e 0x26401886df0dce) (w 0x1fc03c803b001a 0x562018c09307b2 0x157c2868bc71602 0x1abc379871900ba))) (q (q (w 0x341ec80310dc6 0xc604980790076 0xb3c4d8405d934a 0x107c314835f0bba) (w 0x18c4255863902a6 0x4431086350076 0xc402e862b001a 0x1e640fc40318002)) (q (w 0x2254351820b150e 0x210c25b82e303b6 0x4350800d0f16 0x444d586ab0856) (w 0x17601d800d0062 0x210c44a81db0299 0x1ed41624079801a 0x1cc03c407f95fe)))) (q (q (q (w 0x206a049c00d0856 0x82c53c8229131a 0x24c421889503b6 0x3401d842b0062) (w 0x263202ec00100ba 0x188403c889513fe 0xec215800d00ba 0x1a92018c0010062)) (q (w 0x81c018403b8f1e 0x2e540f980118022 0x12ac01640118022 0xc60d98980805b) (w 0x26bc0ed805d8ebe 0x1e600682150186 0x1f52049c759135d 0x50c03182150062))) (q (q (w 0x184017898b00f2 0x440eb84a7001a 0x17610a805c80f3 0x2d6413181090505) (w 0x17438085f70d2e 0x1224069898b03b6 0x1e400281211396 0xb41b28011001a)) (q (w 0x440008129094e 0x4fa016c4ab12da 0x17603b8143057a 0x50a03bc23d0495) (w 0x3404d806101fe 0x25b203cc01103ae 0x18c04940978242 0x9a204cc8350192))))) (q (q (q (q (w 0x34030848903ae 0x2053c02d0022 0x10ac01680a71646 0x41c1fe40a7894e) (w 0x4405380b38396 0x81c0088129005a 0x2754030402d805a 0xd40b0815d00ba)) (q (w 0x51409e813f004e 0x12ac01680278022 0x2016c0110252 0xd6008806103ae) (w 0x2045c580311269 0x226403c816d00c6 0x3414084b30fae 0x1d040aa40318022))) (q (q (w 0x14e429e86e70d12 0x854508860b0646 0x275404d89448103 0xacc2f740a78016) (w 0x20429e87050d1a 0x262c10a8a110c16 0x44053802f005a 0xc402540a7801a)) (q (w 0xb401a802f014e 0x8411e80928063 0x29e0028011001a 0x2064c582030101) (w 0x272c0698a110115 0x2b5c03185cd0286 0x14e429e874b03f2 0x1c1439b868d0ede)))) (q (q (q (w 0x29c02580810db2 0xb44c5800d042a 0xc4002848903b6 0x85c05340818022) (w 0xc44c5800d029e 0x2940b1408b8022 0x4241e883cf0c16 0xfcc2fb831d0176)) (q (w 0x80c393865d0e1a 0x22c0258b750c2a 0x204371870100e2 0xb4018898b001a) (w 0x85c4b540318022 0x18c042857d135e 0xff441a81410192 0x184008800d0002))) (q (q (w 0x64025803100b6 0x66352802d0d66 0x34000809907f9 0x18401782150022) (w 0xc400c800d00b6 0x4a400880310166 0x12d401d40198022 0x24a016c019005a)) (q (w 0x34010802516da 0x23a010c0010022 0x2db404989af00c6 0x440068021024e) (w 0x942b940218002 0x40108215005e 0x860168019001a 0x8408081cb012d))))))))) (q (q (q (q (q (q (q (w 0x4409480190022 0x6409480268033 0x28f40ae40218022 0x440948021028a) (w 0x1cec2f540198032 0x165c153402194f6 0x3400c80350502 0x440eb8060804b)) (q (w 0x26c051806a804f 0x2c07f87d70286 0x22bc43a845c8017 0xd400c801108aa) (w 0x6400584270002 0x340088035004a 0xa4411480068017 0x2c00c800d112a))) (q (q (w 0x2e25b80078002 0x2db44d786cd0831 0x64148800c804b 0x49c01281010242) (w 0x1c00c80110016 0x4e400c40078002 0x440948001000e 0x1e40b887d6800f)) (q (w 0x12dc0038011004e 0x26c0b8813c8017 0x14ac4bc80c50033 0x49c003800d004e) (w 0x50a012c0110016 0x2db413f80fd0032 0x340058127004a 0x1a005c0070022)))) (q (q (q (w 0x81c005802716ee 0x252005c0010016 0x266c199837f0672 0xc03b89e70072) (w 0x12a40028489001a 0x2c00380110206 0xc04f852a8007 0x354003800b000a)) (q (w 0x4409480070016 0xcfa002c39d0007 0xc1d340078006 0x4600183948017) (w 0x44434b8ba1021d 0xf8407083230c6a 0xe542878b8b1316 0xc006800b0096))) (q (q (w 0x5443554019800a 0x188435286a10bca 0x9e039807a804b 0x29c431c80b1109d) (w 0xb62ee862b0c3e 0xb401386c50dcd 0x222c5098011004a 0x6422a800b0096)) (q (w 0x2e2c001800d0a1e 0x2eb43554019800a 0x9631086830d42 0x15fa013c1530031) (w 0x1792016ca0f16f6 0x2e8c3f44025804a 0x6ac50680730f5e 0x1cc0104031866a))))) (q (q (q (q (w 0x14e43f4852f1456 0x14a01ac76f042a 0x44439386971742 0x16fc31c4035806a) (w 0xc401a86350c62 0x8140378b8b004a 0x44013804b1116 0xcfc002800d0032)) (q (w 0x98c34440198006 0xe743ca40258bd6 0x1aac0218066804f 0xe745c540318bca) (w 0xe6180885e806b 0x6c11880351189 0xc00686831356 0x2c445804b0032))) (q (q (w 0xc01388c4806b 0x3400d823100e6 0x2a9c1ce869a804f 0x3457f80270bc6) (w 0x8c443040278006 0x9c34480250036 0x222c0258019006a 0x3ea012c2050016)) (q (w 0x280c31c839514e2 0x12c44580390c6a 0x177400680030016 0x9431082050c3e) (w 0x6600c80410032 0x1435983950061 0x34001800b0096 0xc1429540258d06)))) (q (q (q (w 0x1c01240278252 0xc60b48350804b 0x17dc12b80fb0e4d 0xc07083230d2e) (w 0xf84018800d07c2 0x14005804b072a 0xc600680250006 0x1a3438289810181)) (q (w 0x14e43d1852f0bde 0x82c423860b079a 0x3444a848702ba 0x284c02580250006) (w 0xc4002800b0022 0x2bf201ac0190252 0x90201cc01b0462 0x17ec2f9803b833e))) (q (q (w 0x6c118800d0072 0xd40ae80110096 0xd601280050016 0xf343dc81b91629) (w 0x231c4768539092a 0x1a3434d83950506 0xc01a86890bc6 0x12c5c58031004a)) (q (w 0x2c0ae80051426 0x1db403480928063 0x934010824f0462 0x37c4f64021801a) (w 0x1ea4010403587e6 0x9410b80350c16 0x2b5400680191716 0x4400183a70096)))))) (q (q (q (q (q (w 0x1bc00c8031000a 0x140188003074e 0x11ac5d281d88043 0x3422a815f05ba) (w 0x7cc01040358006 0x1bc34b40218062 0x341d38a5b0b7e 0xe54349869b02b6)) (q (w 0x145c580210006 0x1f22010c031004a 0xa8417b897d00ae 0xf6408c83eb0772) (w 0xc094809d004e 0x840188019000a 0xadc3594007800e 0x179434186af0d56))) (q (q (w 0x2bc0d089668033 0x17cc1b5834d0fd2 0x67c5b780ab0c62 0x164126824f1506) (w 0x1ee43a084fd002a 0x14f4282874b0a5e 0x222c10a876f0a72 0x560258b8b0032)) (q (w 0x2e8407d877500a5 0x18d434b85f70e4e 0x12c0028019002a 0xc19f800d0016) (w 0x18e200ac0070022 0x6622a862b02e6 0x8600381390029 0xeb41eb8433174d)))) (q (q (q (w 0x10ec02d80030036 0xffc00a804b08c6 0x1c19f80110042 0x1400583b70006) (w 0xc4c0518174804b 0xf641dc847105ae 0xffc005887d08c6 0x8401283210746)) (q (w 0x1400880070006 0x5f200ac205002a 0x72c12340218006 0x96006812900b6) (w 0x1a92010c021000d 0x6c03e8129010e 0xe9c0258bd50c0a 0x179435380150042))) (q (q (w 0x1acc001833f0d06 0x244016401b800a 0x3417788350882 0x4400a80070006) (w 0x12c00a82f3000a 0xc003833f0016 0x176410987aa8043 0x115406f86c51506)) (q (w 0x5cc2f740278096 0x12c50980270bf6 0xe9c0b7803508aa 0x145c58015001a) (w 0x6c001833f0022 0x332010c021000e 0x1a6c1d38a5b0b7e 0x2e2c00680210d26))))) (q (q (q (q (w 0xc19f8011000a 0xd24129401b8036 0x284094805b004a 0xc0038015001a) (w 0x61c4ba401b8036 0x20d422080910316 0x86179800305de 0x6b2003c007002a)) (q (w 0xcfc00380a10252 0x1e00d80150006 0x5654180ad1301 0x16c17784410055) (w 0x1c0410a87ea8037 0x18ac3528981019e 0x1fa40398a7a804b 0x1cf44164027965e))) (q (q (w 0x44412b87191212 0x97c158402b8c6a 0x2a4c3d7818303da 0x3a4484819b0ee2) (w 0x1b8c5d0870d0056 0x18d435781110cba 0x2a4a015c00d0006 0x9c2d082651506)) (q (w 0x3a40128989042a 0xac4cc804b001a 0x4421c800b0096 0x1c9a012c673000a) (w 0x2b40bc86b3175e 0x8a016c0e9001a 0x5401686a50e6e 0x2c025800d01d2)))) (q (q (q (w 0x18e41c385be802b 0x17c31586310c6a 0x540c640238c42 0x1104005804b0046) (w 0x3401282ef00b6 0x5600280110006 0x1a84359807f0d55 0x1cc022871c8047)) (q (w 0x1ebc023836c804b 0x940cf82af1462 0x141c3d98891062e 0x12c074800d15fe) (w 0x16845678026804b 0x117c0068023004a 0x54005804b01d2 0x1b62012c011000a))) (q (q (w 0x9439b89810f5e 0x2c025800d01d2 0x62012c011000a 0x12c012862100be) (w 0x23400280150016 0xcfc00a8139002a 0x2a4c37340158006 0x29ec12740199506)) (q (w 0x1fa429c80730a5e 0x85400c82650ede 0x133c13085108033 0x2b8408781c1041e) (w 0x170c074819f00ca 0x1a9c34186b30d56 0x96001800d0c86 0x11540af81d908d5))))))) (q (q (q (q (q (q (w 0x1c03a8003001a 0x3400c802a804f 0x6d41f5401981d2 0xae00883d90006) (w 0x9c01580190c79 0xe9c0258011004a 0x10e4003800300ea 0x2a0a00cc005002a)) (q (w 0x1fa43f5802584ca 0x6e001801a8057 0x1419380270c69 0x189c00380750b76) (w 0xcfc00c80150036 0x2eea00ac2050006 0x9446240198b42 0x23da00dc073009e))) (q (q (w 0x2f40c284ef023a 0xd2c15682fd0a66 0xdb457c8251002e 0x15f41188645132a) (w 0x74050805b0ade 0x8c1c3819f0092 0x1a9c35286b30d56 0x3a4001800d0c86)) (q (w 0x29ec12086e6802f 0x3400e82310036 0x14bc036402381d2 0x343938a8304a2) (w 0x9600e823101d2 0x15e44ca819510a1 0x14cc08d82150ada 0xe1c48888d1116e)))) (q (q (q (w 0x3a4006802504ca 0xaa012c01d0462 0xf423683f70416 0xeb421d84330576) (w 0x741eb802508c6 0x3a400683ff0006 0xf41ee402580b6 0x173408d83d70f3e)) (q (w 0x1cdc54a8b97003a 0x8c02d80251302 0x2c02580e9002e 0x4400a8003001a) (w 0x249402a4017800a 0x14e405281988047 0x16cc282820d05ca 0x1a3c08d81350e7e))) (q (q (w 0x15c0288aee804b 0x9e4ed84050796 0xc942e08025088e 0x1a0c00380230662) (w 0x19cc1578a2b0d2a 0x1a34344807f01c6 0x4434980050d36 0x5c1d3804b001a)) (q (w 0x8e00a801d0006 0xc2c106804d0331 0x141c2ac8bc7026a 0xabc02a801f0ade) (w 0xb94086401f8096 0x9a012c5b30f02 0x170422380250236 0x20c00f8331064a))))) (q (q (q (q (w 0x1c0ce802304d6 0x1a54341868f0c7e 0x39c15786731456 0x1a34344807f01c6) (w 0x4434980050d36 0x5c1d3804b001a 0x5400e82310006 0x1074223846c803f)) (q (w 0x1a0c09786c10b82 0x1a2415787c30d36 0x12c00286730d26 0x440068017074e) (w 0x7c00a801d0006 0x105c21f830a8047 0x148429288910aba 0x9b4135808303fa))) (q (q (w 0x1a0c347801f0046 0xabc51580150d2a 0x1a2403f80e301ce 0x1a4c002869b0d1a) (w 0xe9c025800d0022 0x2a3200fc003002e 0x7ba011c00d0212 0x2a2011c0230236)) (q (w 0x6dc01481c70606 0x960038037001a 0xcec1da80d110a5 0xaa2013c0070006) (w 0x9c1fa82e708c6 0x8c06980330576 0x17044af8037004a 0x342df832f04ba)))) (q (q (q (w 0x1a6c34683ff000e 0xe9c3e1804b0d26 0xc00e83d70142 0x247c49e402380b6) (w 0x7fc219846d039e 0xd2421d803d007e 0xf5c011869708c6 0x441ff8007003a)) (q (w 0x5c0028683002a 0x5e00f805b0006 0x8c4008803b0c61 0x5430f800d003a) (w 0x1400b86390c42 0x5c00a8040802f 0x42c0034017840a 0x7c05c804a803f))) (q (q (w 0x170c1ec819f00ca 0x8c400686830d56 0x440038075003a 0x1e7a011c015002e) (w 0x641f5839904f2 0x8c400680e90036 0x8c0038075003a 0x4400a801f0096)) (q (w 0x6600b83d9000a 0x344fe843d12ed 0xe641d7831a8037 0x166400d869707d6) (w 0x22e434d86930276 0x1400c86950b82 0x1c03a800d07b2 0x8c00a80170022)))))) (q (q (q (q (w 0x67c1ca86308033 0x1410986390de2 0x188430f80750b76 0x3400e82310032) (w 0x5c00a80070006 0x5600a8041040a 0x16c12980f10395 0x285c02e8572802f)) (q (w 0x5a00cc02f1396 0x1c001800d0252 0x272c02e8b40802f 0x17432a800713aa) (w 0x275400580190252 0x6600a80071396 0x7a420384d7089d 0x44c53082f51292))) (q (q (w 0x6600c896c8037 0x6200fc0150042 0x6600a801f002e 0x4a402e83d71621) (w 0x27544e580030016 0x1afa00fc015000e 0x7640f1819301e2 0x22541ee81df01a2)) (q (w 0x22bc00d8487086e 0x1c001800d0252 0x2c46b8455002a 0x6400f8003073a) (w 0x14bc54182508037 0x1e8c29c87c3070e 0x1c12011c04b1636 0x82c011868d0432)))) (q (q (q (w 0xf340a18abb01a6 0x276c108882500ae 0x540018129084a 0x1400589bf0032) (w 0x8c40068011003e 0x84002c01b003a 0x540028017002a 0x1a002c01f02c2)) (q (w 0xcfc00a800501ae 0x1614c80038006 0xa003c0090005 0xa4c0014009852e) (w 0x3600780028017 0xa007c0130005 0x3c0ea4011852a 0x1e001800d000e))) (q (q (w 0x1c1e5808903c1 0x4400180050d76 0x4dc00140058012 0x3a442688d2800f) (w 0x41ce8005172a 0x7411880410d0e 0x189400383cb0236 0xfe400880090006)) (q (w 0x441e581290006 0x2c008830d0012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1176 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3943 u78 78)⟩,⟨Z333,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u123 Z2940 123),Z4032⟩,⟨Z555,(R u98 Z1937 98),Z3439,Z4137⟩,⟨(R u18 (R u1 Z838 1) 18),Z2223,Z3773,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z116 65),Z1202,Z2655,(R Z3966 u96 96)⟩,⟨Z374,(R u98 Z1735 98),(R u126 Z3003 126),(R Z4067 u96 96)⟩,⟨(R u93 Z656 93),(R u40 Z2018 40),Z3539,Z4159⟩,⟨Z936,Z2257,Z3849,Z936⟩⟩,⟨⟨Z184,(R u18 Z1297 18),(R u61 Z2718 61),Z3984⟩,⟨(R u65 Z443 65),Z1790,(R (R Z3093 u59 59) u64 64),Z4090⟩,⟨(R (R Z775 u95 95) u111 111),(R u109 Z2103 109),Z3618,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z981 18),(R u109 Z2311 109),Z3901,(R u18 Z981 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1398,(R (R Z2881 u55 55) u64 64),Z4011⟩,⟨Z524,(R Z1850 u104 104),Z3321,Z4109⟩,⟨Z792,(R u98 Z2161 98),Z3697,Z792⟩,⟨(R Z1048 u29 29),(R u126 Z2369 126),Z3922,(R Z1048 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z3948 u78 78)⟩,⟨Z340,Z1659,Z2948,Z4038⟩,⟨Z564,Z1958,Z3464,Z4143⟩,⟨(R u82 (R u65 Z864 65) 82),Z2230,Z3791,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2673,Z3970⟩,⟨(R Z402 u104 104),(R u98 (R Z1745 u66 66) 98),(R u127 (R u123 Z3050 123) 127),(R Z4072 u96 96)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u40 Z2025 40),Z3559,Z4165⟩,⟨Z950,Z2262,Z3861,Z950⟩⟩,⟨⟨(R u1 Z205 1),Z1355,(R (R Z2747 u119 119) u125 125),Z3992⟩,⟨(R u65 Z452 65),Z1799,(R u123 Z3107 123),Z4094⟩,⟨Z779,(R u34 Z2119 34),Z3633,Z779⟩,⟨(R u82 Z998 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3906,(R u82 Z998 82)⟩⟩,⟨⟨Z310,Z1404,(R (R Z2908 u104 104) u119 119),(R Z4019 u96 96)⟩,⟨Z531,Z1881,Z3328,Z4115⟩,⟨Z796,(R (R Z2191 u47 47) u59 59),Z3719,Z796⟩,⟨(R u93 Z1069 93),(R (R Z2458 u47 47) u64 64),Z3927,(R u93 Z1069 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1187,(R (R Z2615 u55 55) u59 59),(R Z3954 u78 78)⟩,⟨Z344,(R u34 (R u1 Z1669 1) 34),Z2958,Z4043⟩,⟨Z612,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3489,Z4147⟩,⟨(R u18 (R Z900 u2 2) 18),Z2240,Z3823,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2691,Z3975⟩,⟨(R u1 Z414 1),Z1764,(R u127 (R u123 Z3057 123) 127),(R Z4076 u96 96)⟩,⟨Z724,Z2064,Z3575,Z724⟩,⟨Z962,Z2268,Z3870,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z3996⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u40 (R u34 Z1812 34) 40),(R u126 Z3220 126),Z4098⟩,⟨Z784,(R u34 Z2137 34),Z3641,Z784⟩,⟨(R u82 Z1008 82),Z2344,Z3912,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,Z1428,Z2912,Z4023⟩,⟨Z543,(R u109 Z1893 109),Z3339,Z4119⟩,⟨Z812,(R u123 Z2199 123),Z3745,Z812⟩,⟨Z1129,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3933,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1196,(R u123 Z2635 123),(R Z3959 u78 78)⟩,⟨Z348,(R u98 (R u65 Z1695 65) 98),Z2969,Z4047⟩,⟨Z616,(R u40 Z2014 40),Z3505,Z4154⟩,⟨Z917,Z2253,Z3832,Z917⟩⟩,⟨⟨Z173,(R u93 Z1274 93),Z2700,Z3979⟩,⟨(R u1 Z426 1),Z1778,(R u123 Z3068 123),Z4081⟩,⟨(R (R Z750 u31 31) u47 47),(R u109 Z2091 109),Z3614,(R (R Z750 u31 31) u47 47)⟩,⟨Z966,Z2273,(R Z3896 u78 78),Z966⟩⟩,⟨⟨(R u65 Z237 65),(R u123 Z1383 123),(R u126 Z2787 126),Z4007⟩,⟨Z518,(R u98 Z1828 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4105⟩,⟨Z788,(R u98 Z2152 98),Z3683,Z788⟩,⟨Z1021,(R u126 (R u109 Z2358 109) 126),Z3916,Z1021⟩⟩,⟨⟨Z329,(R u94 (R u93 Z1479 93) 94),Z2922,Z4028⟩,⟨Z547,Z1905,Z3395,Z4133⟩,⟨(R (R Z827 u78 78) u96 96),Z2211,Z3762,(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2537,Z3937,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),(R Z3944 u78 78)⟩,⟨Z334,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u123 Z2941 123),(R Z4035 u96 96)⟩,⟨Z556,(R u98 Z1938 98),Z3452,Z4138⟩,⟨(R u18 (R u1 Z840 1) 18),Z2224,Z3784,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2656,Z3967⟩,⟨Z387,(R u98 Z1736 98),(R Z3015 u90 90),(R Z4068 u96 96)⟩,⟨(R u109 Z657 109),(R u40 Z2019 40),Z3540,Z4160⟩,⟨Z940,Z2258,Z3854,Z940⟩⟩,⟨⟨Z185,(R u18 Z1303 18),Z2732,(R Z3987 u96 96)⟩,⟨(R u65 Z446 65),Z1791,(R (R Z3094 u59 59) u64 64),Z4091⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z2109 109),Z3619,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z983 18),(R u109 Z2320 109),(R Z3903 u96 96),(R u18 Z983 18)⟩⟩,⟨⟨Z300,Z1400,Z2898,Z4012⟩,⟨Z525,Z1852,Z3324,Z4110⟩,⟨Z793,(R u98 Z2163 98),Z3703,Z793⟩,⟨(R u93 Z1063 93),Z2435,Z3923,(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u98 (R u82 Z2587 82) 98),(R Z3949 u78 78)⟩,⟨Z341,(R u34 (R u1 Z1663 1) 34),(R u123 Z2952 123),Z4039⟩,⟨Z565,(R (R Z1984 u47 47) u55 55),Z3465,Z4144⟩,⟨(R u82 (R u65 Z866 65) 82),Z2231,Z3792,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1229 u86 86) u96 96),Z2679,Z3972⟩,⟨(R Z403 u104 104),Z1746,(R u127 (R u123 Z3051 123) 127),(R Z4073 u96 96)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u40 Z2026 40),Z3560,(R u109 (R u93 Z663 93) 109)⟩,⟨Z951,Z2265,Z3864,Z951⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1363 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z3993⟩,⟨Z471,(R u34 Z1802 34),(R Z3123 u128 128),Z4095⟩,⟨Z780,(R u34 Z2122 34),Z3635,Z780⟩,⟨(R u82 Z999 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3907,(R u82 Z999 82)⟩⟩,⟨⟨Z314,Z1407,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4020⟩,⟨Z539,(R u109 Z1886 109),Z3333,Z4116⟩,⟨Z797,(R (R Z2193 u47 47) u59 59),Z3721,Z797⟩,⟨(R Z1072 u86 86),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3928,(R Z1072 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1190,(R (R Z2616 u55 55) u59 59),(R Z3956 u78 78)⟩,⟨Z345,(R u98 (R u65 Z1689 65) 98),(R Z2963 u125 125),Z4044⟩,⟨Z613,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3493,Z4148⟩,⟨(R u82 Z901 82),Z2242,Z3826,(R u82 Z901 82)⟩⟩,⟨⟨Z139,Z1239,Z2692,Z3976⟩,⟨(R u1 Z420 1),Z1768,(R u127 (R u123 Z3061 123) 127),(R Z4077 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),Z2067,Z3578,(R (R Z747 u31 31) u47 47)⟩,⟨Z963,Z2269,Z3875,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R u123 Z1371 123),Z2753,Z3999⟩,⟨Z512,(R u34 Z1813 34),(R u126 (R u94 Z3221 94) 126),Z4099⟩,⟨Z785,(R u98 Z2145 98),Z3642,Z785⟩,⟨(R u82 Z1009 82),(R (R Z2354 u45 45) u62 62),Z3913,(R u82 Z1009 82)⟩⟩,⟨⟨Z320,Z1440,(R u61 Z2917 61),Z4025⟩,⟨Z544,Z1894,Z3341,Z4120⟩,⟨Z821,(R u123 Z2204 123),Z3756,Z821⟩,⟨Z1135,Z2488,Z3934,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1197,(R Z2643 u119 119),Z3962⟩,⟨Z349,(R u34 (R Z1729 u2 2) 34),(R Z2990 u62 62),Z4048⟩,⟨Z618,(R u40 Z2015 40),Z3521,Z4155⟩,⟨Z922,Z2254,Z3833,Z922⟩⟩,⟨⟨Z174,(R u93 Z1280 93),(R u61 Z2705 61),Z3981⟩,⟨(R u65 Z437 65),Z1779,Z3071,Z4082⟩,⟨Z752,(R u109 Z2096 109),Z3615,Z752⟩,⟨Z967,Z2274,Z3897,Z967⟩⟩,⟨⟨(R u65 Z238 65),(R Z1388 u95 95),(R u126 Z2793 126),Z4008⟩,⟨Z519,(R u98 Z1829 98),Z3317,Z4106⟩,⟨Z789,(R u98 Z2154 98),Z3684,Z789⟩,⟨Z1023,(R u126 (R u109 Z2361 109) 126),(R Z3918 u78 78),Z1023⟩⟩,⟨⟨Z330,(R u94 (R u93 Z1481 93) 94),(R u61 Z2930 61),Z4029⟩,⟨Z548,(R u40 (R u34 Z1906 34) 40),Z3420,Z4134⟩,⟨(R (R Z829 u78 78) u96 96),(R u123 Z2212 123),Z3763,(R (R Z829 u78 78) u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2538,Z3938,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R (R Z3946 u78 78) u96 96)⟩,⟨Z335,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u123 Z2942 123),Z4036⟩,⟨Z557,(R u98 Z1948 98),Z3460,Z4139⟩,⟨(R u82 (R u65 Z859 65) 82),Z2228,Z3787,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1215,Z2664,Z3968⟩,⟨Z400,(R u98 Z1739 98),(R u127 (R u123 Z3045 123) 127),(R Z4070 u96 96)⟩,⟨(R u93 Z658 93),(R u40 Z2020 40),Z3542,Z4162⟩,⟨Z948,Z2259,Z3858,Z948⟩⟩,⟨⟨Z186,(R u18 Z1308 18),Z2736,(R Z3988 u96 96)⟩,⟨(R u65 Z447 65),Z1796,(R (R Z3096 u59 59) u64 64),Z4092⟩,⟨Z777,Z2114,Z3620,Z777⟩,⟨(R u18 Z985 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3904,(R u18 Z985 18)⟩⟩,⟨⟨Z308,Z1401,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4014⟩,⟨Z529,Z1868,Z3325,Z4111⟩,⟨Z794,Z2170,Z3704,Z794⟩,⟨(R u93 Z1064 93),(R u40 Z2450 40),(R Z3925 u96 96),(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1184,Z2594,(R Z3950 u78 78)⟩,⟨Z342,(R u34 (R u1 Z1666 1) 34),(R u123 Z2953 123),Z4041⟩,⟨Z588,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3467,Z4145⟩,⟨(R u18 Z891 18),Z2233,Z3794,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1230 u86 86) u96 96),Z2680,Z3973⟩,⟨(R Z404 u104 104),Z1754,(R u127 (R u123 Z3055 123) 127),(R Z4074 u96 96)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u40 Z2028 40),Z3561,(R u109 (R u93 Z664 93) 109)⟩,⟨Z960,Z2266,Z3866,Z960⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R (R Z2750 u119 119) u125 125),Z3994⟩,⟨Z472,(R u40 (R u34 Z1810 34) 40),(R u63 (R u61 Z3135 61) 63),Z4096⟩,⟨Z781,(R u34 Z2125 34),Z3637,Z781⟩,⟨(R u82 Z1000 82),Z2329,Z3909,(R u82 Z1000 82)⟩⟩,⟨⟨Z315,Z1412,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4021⟩,⟨Z541,(R u109 Z1887 109),Z3335,Z4117⟩,⟨Z808,(R (R Z2195 u47 47) u59 59),Z3722,Z808⟩,⟨(R u18 Z1077 18),(R (R Z2484 u111 111) u128 128),Z3929,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1191,(R (R Z2619 u55 55) u59 59),(R Z3957 u78 78)⟩,⟨Z346,(R u98 (R u65 Z1692 65) 98),Z2965,Z4045⟩,⟨Z614,(R (R Z2010 u111 111) u119 119),Z3495,Z4150⟩,⟨(R u82 Z909 82),Z2250,Z3829,(R u82 Z909 82)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1260 u29 29),Z2693,Z3977⟩,⟨(R u1 Z421 1),Z1769,(R u127 (R u123 Z3062 123) 127),Z4079⟩,⟨(R (R Z748 u31 31) u47 47),Z2080,Z3579,(R (R Z748 u31 31) u47 47)⟩,⟨Z964,Z2270,Z3881,Z964⟩⟩,⟨⟨(R u65 Z232 65),Z1381,(R u126 Z2781 126),Z4000⟩,⟨Z513,(R u34 Z1815 34),(R u126 (R u94 Z3222 94) 126),Z4100⟩,⟨Z786,(R u98 Z2148 98),Z3644,Z786⟩,⟨(R u82 Z1010 82),(R u109 Z2356 109),Z3914,(R u82 Z1010 82)⟩⟩,⟨⟨Z322,(R (R Z1446 u90 90) u96 96),(R u61 Z2918 61),Z4026⟩,⟨Z545,(R u109 Z1898 109),Z3352,Z4121⟩,⟨(R (R Z824 u78 78) u96 96),(R u123 Z2206 123),Z3758,(R (R Z824 u78 78) u96 96)⟩,⟨Z1141,Z2513,Z3935,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1199,Z2647,Z3963⟩,⟨Z352,(R u98 Z1730 98),(R u126 Z2992 126),(R Z4065 u96 96)⟩,⟨Z619,(R u40 Z2016 40),Z3524,Z4156⟩,⟨Z924,Z2255,Z3847,Z924⟩⟩,⟨⟨Z175,(R Z1285 u90 90),(R u61 Z2709 61),Z3982⟩,⟨(R u65 Z440 65),Z1781,Z3091,Z4085⟩,⟨(R (R Z773 u95 95) u111 111),(R u109 Z2097 109),Z3616,(R (R Z773 u95 95) u111 111)⟩,⟨Z969,(R u109 Z2307 109),Z3899,Z969⟩⟩,⟨⟨(R u65 Z239 65),Z1394,(R Z2802 u86 86),Z4009⟩,⟨Z520,(R u98 Z1839 98),Z3318,Z4107⟩,⟨Z790,(R u98 Z2157 98),Z3686,Z790⟩,⟨Z1027,(R u126 (R u109 Z2363 109) 126),Z3919,Z1027⟩⟩,⟨⟨Z331,(R u93 Z1490 93),(R u61 Z2931 61),Z4030⟩,⟨Z550,(R u40 (R u34 Z1916 34) 40),Z3434,Z4135⟩,⟨(R u18 (R u1 Z833 1) 18),(R u123 Z2216 123),Z3764,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2539,(R Z3940 u78 78),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3947 u78 78)⟩,⟨Z336,(R (R Z1631 u31 31) u64 64),Z2946,Z4037⟩,⟨Z562,(R u98 Z1950 98),Z3463,Z4142⟩,⟨(R u82 (R u65 Z862 65) 82),Z2229,Z3789,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1218,Z2670,Z3969⟩,⟨(R Z401 u104 104),(R u98 Z1740 98),(R u127 (R u123 Z3049 123) 127),(R Z4071 u96 96)⟩,⟨(R u109 Z659 109),(R u40 Z2021 40),Z3543,Z4163⟩,⟨Z949,Z2261,Z3860,Z949⟩⟩,⟨⟨Z187,Z1341,Z2745,Z3991⟩,⟨(R u65 Z450 65),Z1798,(R u123 Z3100 123),Z4093⟩,⟨Z778,Z2117,Z3632,Z778⟩,⟨(R u82 Z997 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3905,(R u82 Z997 82)⟩⟩,⟨⟨Z309,Z1403,(R (R Z2907 u119 119) u128 128),Z4017⟩,⟨Z530,(R u109 Z1880 109),Z3327,Z4112⟩,⟨Z795,Z2174,Z3716,Z795⟩,⟨Z1065,(R u40 Z2453 40),Z3926,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1185,Z2604,(R Z3952 u78 78)⟩,⟨Z343,(R u34 (R u1 Z1668 1) 34),(R u123 Z2954 123),Z4042⟩,⟨Z590,(R (R Z2006 u104 104) u111 111),Z3488,Z4146⟩,⟨(R u18 Z894 18),Z2235,Z3799,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1234 u86 86) u96 96),Z2690,Z3974⟩,⟨(R u1 Z411 1),Z1763,(R u127 (R u123 Z3056 123) 127),(R Z4075 u96 96)⟩,⟨(R Z692 u30 30),(R u40 Z2031 40),Z3572,(R Z692 u30 30)⟩,⟨Z961,Z2267,Z3868,Z961⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),(R Z2751 u125 125),Z3995⟩,⟨(R Z483 u2 2),(R u40 (R u34 Z1811 34) 40),(R (R u61 (R (R Z3149 u29 29) u45 45) 61) u62 62),Z4097⟩,⟨Z783,(R u34 Z2134 34),Z3639,Z783⟩,⟨(R u82 Z1007 82),Z2342,Z3911,(R u82 Z1007 82)⟩⟩,⟨⟨Z317,Z1413,(R (R Z2911 u104 104) u128 128),Z4022⟩,⟨Z542,(R u109 Z1892 109),Z3337,Z4118⟩,⟨Z810,(R (R Z2196 u47 47) u59 59),Z3724,Z810⟩,⟨(R u18 Z1082 18),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3931,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,Z1192,(R (R Z2620 u55 55) u59 59),(R Z3958 u78 78)⟩,⟨Z347,(R u98 (R u65 Z1694 65) 98),Z2968,Z4046⟩,⟨Z615,(R u40 Z2013 40),Z3496,Z4153⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2252,Z3830,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩⟩,⟨⟨Z172,(R u93 Z1273 93),Z2697,Z3978⟩,⟨(R u1 Z423 1),Z1777,(R u127 (R u123 Z3063 123) 127),Z4080⟩,⟨(R (R Z749 u31 31) u47 47),(R Z2089 u45 45),Z3613,(R (R Z749 u31 31) u47 47)⟩,⟨Z965,Z2272,Z3895,Z965⟩⟩,⟨⟨(R u65 Z233 65),(R u123 Z1382 123),Z2782,Z4006⟩,⟨Z515,(R u98 Z1827 98),(R u126 (R u94 Z3223 94) 126),Z4103⟩,⟨Z787,(R u98 Z2151 98),Z3680,Z787⟩,⟨(R u82 Z1012 82),(R u109 Z2357 109),Z3915,(R u82 Z1012 82)⟩⟩,⟨⟨Z328,(R u94 (R u93 Z1478 93) 94),(R u61 Z2919 61),Z4027⟩,⟨Z546,Z1901,Z3385,Z4122⟩,⟨(R (R Z826 u78 78) u96 96),(R u123 Z2210 123),Z3760,(R (R Z826 u78 78) u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2525,Z3936,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1200,Z2652,Z3964⟩,⟨Z353,(R u98 Z1731 98),(R u126 Z2997 126),(R Z4066 u96 96)⟩,⟨Z620,(R u40 Z2017 40),Z3536,Z4158⟩,⟨Z935,Z2256,Z3848,Z935⟩⟩,⟨⟨Z176,(R u18 Z1290 18),(R u61 Z2717 61),Z3983⟩,⟨(R u65 Z441 65),Z1789,(R (R Z3092 u59 59) u64 64),Z4086⟩,⟨(R (R Z774 u95 95) u111 111),(R u109 Z2102 109),Z3617,(R (R Z774 u95 95) u111 111)⟩,⟨Z970,(R u109 Z2309 109),Z3900,Z970⟩⟩,⟨⟨Z255,Z1395,Z2859,Z4010⟩,⟨Z522,(R u98 Z1840 98),Z3319,Z4108⟩,⟨Z791,(R u98 Z2160 98),Z3688,Z791⟩,⟨Z1039,(R u126 Z2367 126),Z3921,Z1039⟩⟩,⟨⟨Z332,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2936 u59 59),Z4031⟩,⟨Z551,(R u98 Z1936 98),Z3437,Z4136⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2218 u111 111),Z3765,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1161,(R u34 (R u18 Z2551 18) 34),(R Z3942 u78 78),Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
