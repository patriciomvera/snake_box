import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2360651 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 105565330604086) (lf 155659) (lf 155659)) (lf 10994466657705893576714) (lf 14027432081) (lf 3514795)) (node (node (lf 44533509398537) (lf 14362312790) (lf 44533509398537) (lf 44533509398537)) (lf 8855234388183685070992) (lf 48934106505241) (lf 3342661)) (node (lf 118209782145159) (lf 106115288703129) (lf 13060754226330580041762) (lf 3449251)) (node (lf 15100747921) (lf 15503794375) (lf 201218144911406) (lf 136349911810076))) (node (node (node (lf 319495) (lf 14362001466) (lf 319495) (lf 319495)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3490077)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 4094074901) (lf 119311441666201) (lf 3490135)) (node (lf 32437673631771) (lf 35738222026805) (lf 6913024071) (lf 95667175669776)) (node (lf 1859747) (lf 7047028745) (lf 132506990543024) (lf 131951999451166))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688294) (lf 7852433429) (lf 3309867)) (node (node (lf 117108525703317) (lf 16107143280) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 12765561280206010400794) (lf 3162467)) (node (lf 86871888846986) (lf 1441187618913452080) (lf 136905372803303) (lf 10200834072)) (node (lf 30239724199943) (lf 5436448843) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 15944059559947) (lf 16107044931) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783085) (lf 1540278906820018198) (lf 3440955)) (node (lf 84023517546404981246148614) (lf 35737953542169) (lf 105180088500219139439820828) (lf 3211631)) (node (lf 10671595665) (lf 1859779) (lf 1859755) (lf 10201563160)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 136904768684216) (lf 100067235512366)))) (node (node (node (node (lf 1335431) (lf 12214550582) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 16175079633) (lf 3244301)) (node (node (lf 936845489248239752) (lf 15435874394) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225610002451) (lf 66526426865689) (lf 3457353)) (node (lf 31337759301653) (lf 136902151184553) (lf 893029) (lf 3219847)) (node (lf 1008893188419813520) (lf 15503777927) (lf 7584194609) (lf 95668115193886))) (node (node (node (lf 4765048839) (lf 1876026) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 963886882651390098) (lf 3440927)) (node (node (lf 12013756563) (lf 933989) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 136903762026649) (lf 3440987)) (node (lf 50029725442059) (lf 68723570860085) (lf 128108608413863) (lf 9664225296)) (node (lf 1384611) (lf 15638012103) (lf 63228563054643) (lf 11677319203))) (node (node (node (lf 2885787659) (lf 136352327729216) (lf 2885787659) (lf 2885787659)) (lf 1450033) (lf 14832836821) (lf 3227955)) (node (lf 30238247673875) (lf 101167352135846) (lf 1810525) (lf 3309923)) (node (lf 51129237069845) (lf 12953559225) (lf 136904835915945) (lf 10201022488)) (node (lf 127005338443943) (lf 6241787981) (lf 136905641074869) (lf 15033720928))) (node (node (node (lf 112709673787531) (lf 16643981379) (lf 112709673787531) (lf 112709673787531)) (lf 97318524493969) (lf 118211661586583) (lf 3375425)) (node (lf 87421443301511) (lf 66524816023577) (lf 123160135041180) (lf 3482023)) (node (lf 12953313433) (lf 1679555) (lf 1941613) (lf 100066027552796)) (node (lf 7046897705) (lf 1704138) (lf 1711436585662906428) (lf 13087653934)))) (node (node (node (node (lf 1597579) (lf 126456051843126) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 132506252353737) (lf 3326229)) (node (node (lf 3422724115) (lf 1015898) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3342667)) (node (lf 10330573028832560988180) (lf 9150418326558640242840) (lf 1941733) (lf 3441021)) (node (lf 1335331) (lf 5436416071) (lf 13577312604388730732592) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 16643981370) (lf 13355901063) (lf 13355901063)) (lf 3288719403) (lf 5973385299) (lf 3195173)) (node (node (lf 1220629) (lf 1015909) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 136903761928345) (lf 3318163)) (node (lf 32437673615371) (lf 68723839311917) (lf 1044962122311188646) (lf 9664503824)) (node (lf 1876137) (lf 14027399305) (lf 1666395090623021106) (lf 475171))) (node (node (node (lf 614411) (lf 737347) (lf 614411) (lf 614411)) (lf 62126769446959) (lf 14832803989) (lf 3359031)) (node (lf 47832447000599) (lf 1515577) (lf 53332555816989) (lf 3211625)) (node (lf 10478164998020038606860) (lf 1597507) (lf 9150634525732254580904) (lf 10201284632)) (node (lf 127005875364007) (lf 7315496973) (lf 66528305946681) (lf 16107044899))) (node (node (node (lf 2080514055) (lf 14362034262) (lf 2080514055) (lf 2080514055)) (lf 132503030849681) (lf 118761685827734) (lf 3506497)) (node (lf 118207768879239) (lf 101717107974297) (lf 1585320401323098192) (lf 3506547)) (node (lf 15101075615) (lf 1876169) (lf 16175177933) (lf 13087506460)) (node (lf 11342766217) (lf 62128917192781) (lf 3195139) (lf 11677769774)))) (node (node (node (node (lf 1105927) (lf 12214829110) (lf 1105927) (lf 1105927)) (lf 7315234829) (lf 63228026200147) (lf 3490073)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 123709622509769) (lf 3342675)) (node (lf 14563877001) (lf 1414163272303001626) (lf 57731273482279) (lf 83572547584016)) (node (lf 811043) (lf 5973352521) (lf 132506789224625) (lf 123155906297886))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 3154468903) (lf 7852466261) (lf 3326245)) (node (node (lf 99516071190675) (lf 136354877866086) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796951) (lf 9150593986187708924056) (lf 3473761)) (node (lf 50031738707979) (lf 105565801316524) (lf 66528037642343) (lf 136349106503696)) (node (lf 1026919682631073954) (lf 1486229663507824650) (lf 66528306159669) (lf 1597475))) (node (node (node (lf 13624254603) (lf 1876035) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 48934106587159) (lf 3522871)) (node (lf 30238650327047) (lf 35737953558553) (lf 68725718605853) (lf 3244397)) (node (lf 2080595991) (lf 811075) (lf 1941707) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 1693419987324829752) (lf 16643981347))) (node (node (node (lf 1215997189231296518) (lf 126458199326806) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 132504104607913) (lf 53332287348809) (lf 3195205)) (node (lf 118209782145171) (lf 136902151184567) (lf 15101305049) (lf 3252619)) (node (lf 12953297041) (lf 1630279) (lf 1080994217999302828) (lf 15369207836)) (node (lf 15637881001) (lf 62128917192721) (lf 3326211) (lf 11677876270))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745468587) (lf 15101206729) (lf 3547567)) (node (node (lf 11879456905) (lf 15033172058) (lf 11879456905) (lf 11879456905)) (lf 8855301943827363070096) (lf 66526426882073) (lf 3162439)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 1035953273856082082) (lf 3506553)) (node (lf 15101075609) (lf 127008023060679) (lf 1974385) (lf 10469998620))) (node (node (node (lf 581639) (lf 737338) (lf 581639) (lf 581639)) (lf 11879686285) (lf 102158438020455122562727954) (lf 3522845)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 136903762043033) (lf 3539287)) (node (lf 50029859676187) (lf 35738222026797) (lf 6913024039) (lf 100065222246416)) (node (lf 368681) (lf 99135754527527676485877768) (lf 132506722107568) (lf 10604134430))) (node (node (node (lf 900812294652559497) (lf 126456722931776) (lf 900812294652559497) (lf 900812294652559497)) (lf 11812593834) (lf 14564368595) (lf 3326251)) (node (node (lf 117110136316053) (lf 16643981426) (lf 117110136316053) (lf 117110136316053)) (lf 101717107859607) (lf 1558296054712647706) (lf 3195235)) (node (lf 85772310036618) (lf 175926223011896) (lf 132506789404873) (lf 10939990040)) (node (lf 56628540137479) (lf 6241755211) (lf 112434528969722038816768052) (lf 737315))) (node (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526737) (lf 119311441748167) (lf 3506491)) (node (lf 87421443301523) (lf 66524816023605) (lf 123709890928797) (lf 3285391)) (node (lf 12953313437) (lf 630857) (lf 15235375275) (lf 86871887822876)) (node (lf 3825606697) (lf 14027415751) (lf 68727329235005) (lf 11677417518)))) (node (node (node (node (lf 1597575) (lf 123157516910646) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 15101206673) (lf 3244303)) (node (node (lf 1204243) (lf 16107044954) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 66526963769417) (lf 3162443)) (node (lf 48929945346069) (lf 136902151184537) (lf 958565) (lf 3375485)) (node (lf 1008911880251736208) (lf 127008023044231) (lf 7584161873) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 15435874362) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488486540) (lf 116562394103954) (lf 3490079)) (node (node (lf 14161240211) (lf 1876082) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 136904298930377) (lf 3490139)) (node (lf 50031738724379) (lf 68723570860077) (lf 127008828350631) (lf 117657408552976)) (node (lf 1482915) (lf 13490512009) (lf 1666395641519816786) (lf 11678277678))) (node (node (node (lf 5033271307) (lf 12885917760) (lf 5033271307) (lf 5033271307)) (lf 35737416622125) (lf 16443449557) (lf 3277107)) (node (lf 17044108140551) (lf 101167352135830) (lf 53332555817045) (lf 3342691)) (node (lf 51131384569877) (lf 12953559217) (lf 136905372803273) (lf 105563317338136)) (node (lf 100616656707719) (lf 7315529805) (lf 136355885383860) (lf 1876003))) (node (node (node (lf 918828891648401546) (lf 16644595832) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 118761685926086) (lf 3408193)) (node (lf 100615985504407) (lf 66524279021593) (lf 121510263619740) (lf 3359091)) (node (lf 15100797081) (lf 1745091) (lf 68727060930605) (lf 10469457948)) (node (lf 89464347826477860678582280) (lf 1704134) (lf 1711436585126035516) (lf 117659421818926)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 132506252353681) (lf 3211543)) (node (node (lf 5570207763) (lf 15033213024) (lf 5570207763) (lf 5570207763)) (lf 100617462112403) (lf 123709622509781) (lf 3211601)) (node (lf 10330573028832560988168) (lf 9150449853405299277976) (lf 2007269) (lf 3506557)) (node (lf 319523) (lf 5973286983) (lf 132507057856721) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 1015866) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 6241820755) (lf 3227941)) (node (node (lf 10182981059645284720658) (lf 1876092) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 8265118743802991411352) (lf 3375457)) (node (lf 50029859659787) (lf 68723839311901) (lf 127558852591782) (lf 126453501706256)) (node (lf 1482925) (lf 15638143177) (lf 2007157) (lf 1335354))) (node (node (node (lf 2885902347) (lf 1597530) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 16443416725) (lf 3408183)) (node (lf 30238650327059) (lf 35737953558581) (lf 68725718605909) (lf 3309929)) (node (lf 14832345243) (lf 581699) (lf 9150666052578913616040) (lf 123155503644696)) (node (lf 127005338427527) (lf 14027432139) (lf 1693419988130267224) (lf 16107462768))) (node (node (node (lf 3154370577) (lf 123159664394326) (lf 3154370577) (lf 3154370577)) (lf 132504104607917) (lf 118211594469526) (lf 3522881)) (node (lf 118209782161559) (lf 136901614297269) (lf 193520556802136) (lf 3539315)) (node (lf 10537345169) (lf 1745101) (lf 16175177901) (lf 117658213859356)) (node (lf 15637749927) (lf 53331750395921) (lf 3227907) (lf 15369355310)))) (node (node (node (node (lf 73735) (lf 12885426234) (lf 73735) (lf 73735)) (lf 11879686315) (lf 63228026216531) (lf 3522841)) (node (node (lf 3422773267) (lf 15033319520) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 136904298930391) (lf 3359063)) (node (lf 14564139161) (lf 1414163272302936090) (lf 7047274567) (lf 85771570872336)) (node (lf 1368227) (lf 7047094345) (lf 132506990739664) (lf 10604027934))) (node (node (node (lf 9740205152083120300038) (lf 12885639232) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 385067) (lf 5973385237) (lf 3309863)) (node (node (lf 117108257235091) (lf 15436054630) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828646) (lf 51133398278171) (lf 3490145)) (node (lf 87421711769747) (lf 103915929829532) (lf 66527500755017) (lf 9664692240)) (node (lf 1368103) (lf 1679563) (lf 68727329415253) (lf 1335363))) (node (node (node (lf 11476885643) (lf 1876163) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 1540279456911474758) (lf 3211577)) (node (lf 47830836371463) (lf 66524816023607) (lf 68725987057749) (lf 3309933)) (node (lf 157232243359766) (lf 1630403) (lf 1941675) (lf 131951596797976)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 136905574121688) (lf 16644333688))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 66526963769431) (lf 3227973)) (node (lf 100615985488007) (lf 101717107875993) (lf 15101272273) (lf 3375481)) (node (lf 15100780689) (lf 56630687899719) (lf 925799) (lf 126454307012636)) (node (lf 15637749897) (lf 12396716465226405969936) (lf 3350935) (lf 136351119769646))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 11745452171) (lf 16174948553) (lf 3383707)) (node (node (lf 114910844559497) (lf 827482) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 66526963769429) (lf 3211591)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 827491) (lf 3539321)) (node (lf 15101075601) (lf 15503909063) (lf 7584194665) (lf 10603487262))) (node (node (node (lf 2617434119) (lf 15033172026) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 118211795902611) (lf 3359007)) (node (node (lf 12013723795) (lf 16107044965) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 136904298930389) (lf 3359067)) (node (lf 32437539397651) (lf 35738222026781) (lf 6912794663) (lf 9664151568)) (node (lf 434217) (lf 14027399367) (lf 64329148555315) (lf 136350046027806))) (node (node (node (lf 1138699) (lf 131954281152576) (lf 1138699) (lf 1138699)) (lf 11812593830) (lf 14832804051) (lf 3211569)) (node (node (lf 1237015) (lf 1015922) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 1558296054712582170) (lf 3228003)) (node (lf 86871821664394) (lf 175926223011888) (lf 132506789404841) (lf 95667712540696)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 112434676543674628493180980) (lf 1335386))) (node (node (node (lf 42333143965709) (lf 933955) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849709) (lf 119311441748119) (lf 3522875)) (node (lf 100615582834835) (lf 35737953443865) (lf 123709890863261) (lf 3342703)) (node (lf 15100797085) (lf 11953940565911115726914) (lf 1663147) (lf 10469269532)) (node (lf 3288670217) (lf 13960298694) (lf 1711436585663037532) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 12214640694) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 16174948497) (lf 3178773)) (node (node (lf 1543675923) (lf 933978) (lf 1543675923) (lf 1543675923)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3195211)) (node (lf 48932092846103) (lf 136901614182553) (lf 1876195) (lf 3391869)) (node (lf 1008911880251703440) (lf 8486466154191170060422) (lf 7584161841) (lf 10603675678))) (node (node (node (lf 13355786375) (lf 16107044922) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 117661905731730) (lf 3522847)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 123709622395033) (lf 3539291)) (node (lf 32437673615379) (lf 68723570860061) (lf 127558852821190) (lf 9664413712)) (node (lf 1417385) (lf 14564335817) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 221195) (lf 14362001475) (lf 221195) (lf 221195)) (lf 35737416622121) (lf 14564368533) (lf 3309875)) (node (lf 30238650343447) (lf 101167352037526) (lf 53332555817037) (lf 3359079)) (node (lf 10478020865789331144716) (lf 12953526449) (lf 136905372803241) (lf 13087473688)) (node (lf 127005875314855) (lf 5436448781) (lf 134705476960436) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 1015875) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783057) (lf 972895731106496662) (lf 3440961)) (node (lf 118208171548823) (lf 94300641405253634983526424) (lf 1843297) (lf 3391859)) (node (lf 12953313425) (lf 1679561) (lf 68726792233005) (lf 105563585773596)) (node (lf 11879653543) (lf 1654982) (lf 3162371) (lf 11677679662)))) (node (node (node (node (lf 1597587) (lf 12214747190) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 8855446076609772716176) (lf 3375385)) (node (node (lf 1812127763) (lf 15369764960) (lf 1812127763) (lf 1812127763)) (lf 98968060313746) (lf 136903762043093) (lf 3244369)) (node (lf 10330573028832560971784) (lf 33539064487963) (lf 1892455) (lf 3539325)) (node (lf 352291) (lf 7047028807) (lf 132507057856689) (lf 117658348077086))) (node (node (node (lf 891803995751907463) (lf 12885450816) (lf 891803995751907463) (lf 891803995751907463)) (lf 3288719399) (lf 7852433491) (lf 3260709)) (node (node (lf 10182981059645553156114) (lf 131956831289446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 9150593986187843240088) (lf 3408225)) (node (lf 50031738740763) (lf 106115557138589) (lf 127008761233574) (lf 131951059927056)) (node (lf 1876141) (lf 15638012041) (lf 68727597867123) (lf 12885426211))) (node (node (node (lf 5033385995) (lf 15033172035) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 9003002018649834406036) (lf 3424567)) (node (lf 47830836371475) (lf 66524279136309) (lf 68725718605901) (lf 3342697)) (node (lf 8117414155484147122316) (lf 614467) (lf 1941731) (lf 10201374744)) (node (lf 127005875298439) (lf 14832738507) (lf 1693419988130267192) (lf 933923))) (node (node (node (lf 3154370571) (lf 14362124374) (lf 3154370571) (lf 3154370571)) (lf 132503030833297) (lf 1777753) (lf 3547567)) (node (lf 100615985488019) (lf 106115288719529) (lf 193520556802128) (lf 3309941)) (node (lf 12953297049) (lf 1876181) (lf 15906480301) (lf 10469720092)) (node (lf 12416589993) (lf 62128917192777) (lf 3260675) (lf 126455514972206)))) (node (node (node (node (lf 2617319431) (lf 548922) (lf 2617319431) (lf 2617319431)) (lf 12684992683) (lf 63227757748243) (lf 3375389)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 3825639445) (lf 123709622509721) (lf 3408215)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 7047274535) (lf 86871082516496)) (node (lf 1400995) (lf 5436416009) (lf 132506990739632) (lf 15369224222))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 385063) (lf 7852499029) (lf 3408169)) (node (node (lf 117108525670547) (lf 16107061360) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828630) (lf 51133398212635) (lf 3514795)) (node (lf 87421711769739) (lf 1581121) (lf 66527500754985) (lf 85772107743256)) (node (lf 30239724216359) (lf 1663115) (lf 68727329415221) (lf 1597603))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 1540279456911474710) (lf 3359035)) (node (lf 47832447049751) (lf 66524279136297) (lf 68725987057741) (lf 3342701)) (node (lf 10671571094) (lf 1663171) (lf 15906463915) (lf 10201481240)) (node (lf 1384489) (lf 15906611405) (lf 136905574121656) (lf 1015843))) (node (node (node (lf 3288473613) (lf 14362230870) (lf 3288473613) (lf 3288473613)) (lf 132504104607889) (lf 53332287348761) (lf 3260741)) (node (lf 118208171532423) (lf 136901614297257) (lf 123709823844560) (lf 3408249)) (node (lf 15101075613) (lf 12027736542807803314182) (lf 925743) (lf 131951865233436)) (node (lf 1400875) (lf 15101206733) (lf 3449251) (lf 11677958190))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14027399313) (lf 3211529)) (node (node (lf 14027202705) (lf 1876058) (lf 14027202705) (lf 14027202705)) (lf 63225878470707) (lf 53332287332377) (lf 3342663)) (node (lf 1253401) (lf 106115288604825) (lf 860261) (lf 3187075)) (node (lf 864778000343957648) (lf 14430036103) (lf 7584194641) (lf 10940039198))) (node (node (node (lf 4764917767) (lf 827450) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 117661972979906) (lf 3408159)) (node (node (lf 14161207443) (lf 16108003440) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 123709622493337) (lf 3391835)) (node (lf 32437539397643) (lf 68723839311931) (lf 13208337187768711561254) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 64329148424243) (lf 10604216350))) (node (node (node (lf 106507) (lf 12885835840) (lf 106507) (lf 106507)) (lf 11745444006) (lf 16443416787) (lf 3162419)) (node (node (lf 17044108140563) (lf 16644014200) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3260771)) (node (lf 1286173) (lf 175926222979120) (lf 136904835915977) (lf 100065759117336)) (node (lf 100617059377319) (lf 5167996941) (lf 112434676557187076642734132) (lf 15033172003))) (node (node (node (lf 9887797121270329483274) (lf 1597554) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751783081) (lf 119311441649815) (lf 3350935)) (node (lf 118207768879251) (lf 66524816023593) (lf 123160135106716) (lf 3457393)) (node (lf 10671562897) (lf 1646787) (lf 129757540335786) (lf 95667980976156)) (node (lf 7046832169) (lf 13960298694) (lf 1711436585663037500) (lf 11677491246)))) (node (node (node (node (lf 1335435) (lf 15369420854) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 132506252353741) (lf 3277077)) (node (node (lf 1812111379) (lf 16643981402) (lf 1812111379) (lf 1812111379)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3244363)) (node (lf 48932092846101) (lf 7084382990303170461848) (lf 1908965) (lf 3416479)) (node (lf 1008911880117485712) (lf 1646665) (lf 7583965233) (lf 105563719991326))) (node (node (node (lf 11208417415) (lf 933946) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 1744981) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 16644874360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443187381) (lf 136904298930329) (lf 3244381)) (node (lf 50029859659795) (lf 68723839311925) (lf 127558852821158) (lf 123154966773776)) (node (lf 1482921) (lf 15638077641) (lf 1666395641519685682) (lf 12215148598))) (node (node (node (lf 352267) (lf 14362894422) (lf 352267) (lf 352267)) (lf 35737416622097) (lf 16443482325) (lf 3326259)) (node (lf 47830836387863) (lf 100617260679318) (lf 68725987057755) (lf 3178857)) (node (lf 10478164998020038606868) (lf 106115490054320) (lf 8855486620552901755048) (lf 117657945423896)) (node (lf 100617059360903) (lf 7315628109) (lf 2039929) (lf 15436374118))) (node (node (node (lf 2080514059) (lf 1597564) (lf 2080514059) (lf 2080514059)) (lf 132504104607919) (lf 118761685926038) (lf 3473729)) (node (lf 100615582834823) (lf 106115288719541) (lf 53332555800657) (lf 3424627)) (node (lf 15100797073) (lf 1745097) (lf 13429734148748914294828) (lf 10469531676)) (node (lf 12416524455) (lf 1712209) (lf 3187075) (lf 123156980039726)))) (node (node (node (node (lf 873787397950750854) (lf 136351656640566) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 1728595) (lf 3424537)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 119311441764505) (lf 3162451)) (node (lf 14563877015) (lf 1414163272303001642) (lf 7047274595) (lf 3383707)) (node (lf 417827) (lf 4899528713) (lf 132507057660081) (lf 10603937822))) (node (node (node (lf 40133315338247) (lf 13087801408) (lf 40133315338247) (lf 40133315338247)) (lf 401455) (lf 6241853525) (lf 3309861)) (node (node (lf 86321931657363) (lf 15435972710) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 9150593986187843141784) (lf 3440993)) (node (lf 50031738707987) (lf 106115557073053) (lf 1908841) (lf 9664610320)) (node (lf 1876149) (lf 1663051) (lf 66528306159701) (lf 12886237248))) (node (node (node (lf 5033517067) (lf 15033983072) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 1761367) (lf 3506487)) (node (lf 47832446984211) (lf 35737953558569) (lf 51133398229021) (lf 3178861)) (node (lf 1302559) (lf 680003) (lf 15906660555) (lf 15369175064)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 1693419988130136120) (lf 1335410))) (node (node (node (lf 3154370567) (lf 15369683030) (lf 3154370567) (lf 3154370567)) (lf 106114751733905) (lf 53332287348821) (lf 3178821)) (node (lf 118208171532435) (lf 106115288719513) (lf 193520556769360) (lf 3342709)) (node (lf 15100780697) (lf 1026937276964864194) (lf 132507057627309) (lf 123155772080156)) (node (lf 15637815465) (lf 53331750363153) (lf 3293443) (lf 131953073193006)))) (node (node (node (node (lf 188423) (lf 1597498) (lf 188423) (lf 188423)) (lf 15906218155) (lf 63228026183699) (lf 3391773)) (node (node (lf 5570453523) (lf 15033401440) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 136903762043081) (lf 3424599)) (node (lf 1269787) (lf 1548349) (lf 57731273252903) (lf 9663963152)) (node (lf 1466531) (lf 7047159881) (lf 1085497268139327664) (lf 126454441230366))) (node (node (node (lf 900812294115631238) (lf 12885729344) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 6241820693) (lf 3244331)) (node (node (lf 99516339658901) (lf 136355548954736) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 1558296054712647754) (lf 3539297)) (node (lf 86871888846994) (lf 35738222010417) (lf 108807456308923179341512744) (lf 86871619387416)) (node (lf 56628540153895) (lf 1679437) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 15436636262) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 1540279456911376406) (lf 3391803)) (node (lf 47832446984199) (lf 66524279136281) (lf 68725987057693) (lf 3162479)) (node (lf 10671595673) (lf 1728707) (lf 1859787) (lf 136349643374616)) (node (lf 3288670247) (lf 15906480269) (lf 136905573990584) (lf 1335420))) (node (node (node (lf 44533509398541) (lf 136353804124246) (lf 44533509398541) (lf 44533509398541)) (lf 7084346957107568115856) (lf 66526426882121) (lf 3293509)) (node (lf 118209782210711) (lf 136901614297241) (lf 1859683) (lf 3424633)) (node (lf 12953264273) (lf 14430052551) (lf 843823) (lf 10469916700)) (node (lf 32438747504683) (lf 16174948557) (lf 3482023) (lf 12214288438))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x94e129825d0fc9 0x94c39082510e4d 0x23261d6837684a7 0x232e1f683a507d1) (w 0x233645a857d0fe9 0x23342bd857f0fed 0x233e0398732919b 0x1892366c7170d99)) (q (w 0x234633486258e2e 0x123c3ac48d382b6 0x235e38b866891ab 0x22fc44c848f0eb5) (w 0x236e09a815a91b3 0x19ca46ec40107d1 0x237e1a386738c06 0x235645c88d5112d))) (q (q (w 0x19b4470c7010dfd 0xd1c472c5d511c7 0x23a609a882491cf 0xdda475c3ad0971) (w 0x1c0435b44a18942 0x13dc477c6ff11db 0x14e42e948f18bae 0x222409a882a8a73)) (q (w 0x23d631286b291e7 0x197247bc7170df5 0x23e6359865d8e2e 0xfe439948fb8636) (w 0xfe438e48fd916a 0x1ac431b48ff8f42 0xd94480c1a70cfe 0x2416467879e9207)))) (q (q (q (w 0xfb247bc8f70ca1 0xb44165490786f2 0x242e0f985529213 0xfac486c3d31191) (w 0x24461e983ea921f 0x1006200840706ed 0xfaa316c6030c59 0x13443be491387de)) (q (w 0x241c22f49159116 0x246606e88da922f 0xfaa48dc3250ef9 0x247e22d891d86f2) (w 0x11c2490c0c50595 0x243c1f6492381e2 0x249620583ea921f 0x18bc323c7070c8d))) (q (q (w 0x572493c1a7051e 0xb6c15d492981fe 0xea429485509257 0x24be1938340925b) (w 0x24c62d183db0b39 0xdda499c02b0081 0x90a49ac3a507fe 0x19a249bc20304ca)) (q (w 0x24ee18b89398cba 0x166a49ec3270686 0x1be433d493f8812 0x250627083650d5e) (w 0x1ad24a1c1d10a5d 0x13d44a2c70d0e1e 0x213c3e08016928f 0x252e302870a9293))))) (q (q (q (q (w 0x19c44a6c6bd0d75 0x19524a8c4f5129f 0x23d427a46558bfa 0x1c34387866a92a7) (w 0x1a924abc34512ab 0x256e35989598e2e 0x197a4aec6010cc5 0x257e313865f8e1e)) (q (w 0x5a4aec95d0d55 0x1c2a3e2c8530f8a 0x25441a2496192b2 0x1f7c437801692c7) (w 0x20dc3db801692cb 0x1f2442b80168f6f 0x207c3d980168f93 0x183c37186348f67))) (q (q (w 0xf924b3c0b3034e 0x125c2504969870a 0x25ae4a783448943 0x4fe0a0800d027d) (w 0x19420a0c3fd06ed 0x238c2eb496d8e2e 0x25c6339834492df 0xafc4b9c96d0cd1)) (q (w 0x25de300865692eb 0x18a44bcc7010d3d 0x1a6a4bec45f12f7 0x260637d897f8e2e) (w 0x5a4c1c6550c51 0x21fa3d7c8050f5e 0x261641c880705b6 0x205a4c3c1d1059d)))) (q (q (q (w 0x2626405880708f6 0x1c324c5c97f0d65 0x1804315470d8e1e 0x1a6e46b869a8c57) (w 0x202c41e82db1139 0x196c3848630931b 0x1aec27a465b834e 0x1f040dc46018c02)) (q (w 0x19dc1b247c190ee 0x22cc3ef81b8931f 0x26462be88c08fbf 0x264e2be857f0a7d) (w 0x17ee0d385fb0c71 0x18e61b2829d1201 0x24060cd819f059d 0x26561ad835f08e5))) (q (q (w 0x194a4cbc26f069d 0x74412249998cbe 0x1a9a4cec26f1337 0x268634e899f8e1e) (w 0x150446049a38986 0xe141f549a59176 0x26a620d84c2934f 0x26ae43d854110f1)) (q (w 0x26b60e485450a65 0xe324d7c2d10bbd 0x15ec431438d86b6 0xff41f449b190be) (w 0x26d60e885329367 0x1e0a4dbc1d1048d 0x1dea4dcc327064a 0x20ba4ddc82b064a)))))) (q (q (q (q (q (w 0x211a4dec77f064a 0x270641d89bf8836 0x270e3b383330ff9 0x27161ad83610a69) (w 0x9942d0821f0481 0x196c17649c78812 0x1fa400b42ed915a 0x240400b465b8f56)) (q (w 0x99449847ab932a 0x80c2ba85669203 0x15dc2cd45758776 0x11ba2bbc377126a) (w 0x272624b8931884a 0x15420ecc19b03b1 0x272e2d0859d075e 0x9124e6c2ab0529))) (q (q (w 0x1dea4e7c1c704ce 0x2746415879f0242 0x274e28785130bb9 0x27561d683b30b45) (w 0xfb41d683d30829 0x17fc37349d787d6 0x1fac23d87fa8bff 0x227c26c88828dcf)) (q (w 0xf6c2bc49d98eee 0xdcc20a49db8a22 0xe241f549dd86de 0x2786127834693bf) (w 0x1984377c7010ddd 0x1c5e38b86ea93c7 0xe1c1f549e58cd2 0x27a60fa827e93cf)))) (q (q (q (w 0x17a44f5c9550685 0x1bb4387865293db 0x1bae4a586ea93df 0x1bfc2f485fd0e21) (w 0x1bfe38686fc8bfb 0x241a4a5c26f0b39 0x24e418c49f1876e 0x1c1c2f649f38686)) (q (w 0x69c001862f13eb 0x27e62db85d693ef 0x1e924fdc48f0bad 0x1c3c37649fd8b6a) (w 0x27f64fe87a68ddb 0x17b62f785ed0005 0xaf22f7c3a50719 0xfaa328c6050ca2))) (q (q (w 0x16d42d749ff8062 0xc5c4cc82c09403 0x281647b85d89407 0x17be1f685ef07d1) (w 0x91a503c02b0489 0x1d7a504c19b033a 0xc6a505c2d905b6 0xcec1a74a0d9272)) (q (w 0x6b40d78a0f84f2 0x284e20283769423 0x17a2301c6030cc9 0xb7c4fd46658b6a) (w 0x285607b815c93f7 0x140a50bc0f502b9 0x1c2a281c1a10a1a 0x137c2f24a198cba))))) (q (q (q (q (w 0x28761de83ec9437 0x91a50fc2db068d 0xaea510c1bb03fa 0xb6c3c749999332) (w 0x289614385b09447 0x289e1a189730579 0x1e64514c0730e5d 0x87411082429457)) (q (w 0x28b60f68242843b 0x91c0f6802f03b5 0xa1c18c4a2f8486 0x28ce17a834e9463) (w 0x166a51ac2690489 0x15a42cd45438a86 0x28e612485a2946f 0x1a5e33b87070d2d))) (q (q (w 0x13f2345c7070d15 0x14dc2984a3b8812 0x1fdc1278734947b 0x29061168251147f) (w 0xb2a51fc253147d 0xb7c4244a43850a 0x291e1c083ea948b 0xdda524c02f02b9)) (q (w 0x11cc237837f0926 0x12641bf84709497 0x13f41f18470949b 0x292c1bb8443088a) (w 0xe141f64a4f949a 0x294e196876c94a3 0x2956017803308e5 0xf9252bc44906ed)))) (q (q (q (w 0x16c1214a5986fe 0x29760d9828294b7 0x166c2d081f70aa1 0x124c24c837694bf) (w 0x298e1c3847294c3 0xdda532c4090b41 0x6b41894a678956 0x29ae222837694d3)) (q (w 0x176c2f082af0b99 0x29be24185d694db 0x153a538c05d07d1 0x29ce2ed85df03f2) (w 0x50253ac205048d 0x10241f241418806 0xb2c0f781d88807 0x1d0c00b4a77859e))) (q (q (w 0x1c2c2f547438e9a 0x27d433b46058c0a 0x5a4fac3650006 0x10441bb41a98352) (w 0x176c2898a6c8823 0x21c4095877294f3 0x25ae4b584f294f7 0x139e273837309d1)) (q (w 0x248a274c3f909ed 0x7e42ef49238942 0x1cc3914a7d8bb6 0x23d42794a7f8fc2) (w 0x2a0e067815a9503 0xb2a542c52b0a05 0x1c3c3134a878526 0xe417581129513))))))) (q (q (q (q (q (q (w 0x2a364af831a9517 0xd0a547c49b08dd 0x25bc1a14a918666 0x12fc30286a492df) (w 0x11a423384548c0b 0x2a5613c859c9527 0x13da54bc5410b45 0x206254cc45f1316)) (q (w 0x2a243534a9b864e 0x4d426288db0d4f 0x12b425383769513 0x92429b85a2895b) (w 0xba41a385d9153b 0x299e2528a66953f 0x13da207c40f0821 0x4840ad441191ea))) (q (q (w 0x2a861c2847291eb 0x91a551c4cf0989 0xedc1f44a2d945a 0x130c4ad84f2954b) (w 0x16ac35e86f0954f 0x199c3484aa98d56 0x2aae00183b90bf2 0xaf24bbc9770d41)) (q (w 0x2ab60ad89839306 0x1a7e34f88ed09e5 0x56a476c5250581 0x25f40ad44118822) (w 0x7342a2852e92fb 0x2ac60678410955f 0xd92061c0c30239 0x25542f546818d02)))) (q (q (q (w 0x2ad619383431567 0xfa255bc3ef09e9 0x25142f24ab98812 0x1f9419387e29577) (w 0x1a8635e86a0957b 0x2a4255fc8f909e9 0x1f92560c6bf0ce6 0x19d432c4ac382c6)) (q (w 0x2b1620483ea8cb3 0x2b1e235803108dd 0x177a564c3ef07c9 0xb442ea4acb85fe) (w 0x2b3e1968318959b 0x17aa568c03107d9 0x1aee35d86bd0e26 0x2b4e01980310599))) (q (q (w 0x13f256ac49b14e5 0xbc0ec4ad78936 0x13d256cc2c90596 0x3740ad4adb92b6) (w 0x1b04383867695bb 0x7d4166467786ca 0x2b864bc845c95bf 0x14ba571c0a70595)) (q (w 0x19ec1b24ae5839a 0x2b9e1c485348cf7 0x242e296890b0a69 0xfa2574c5410bb5) (w 0xfbc5524aeb877a 0x2bbe1dd83e895db 0x153a578c3770282 0x2bd62f08af383e6))))) (q (q (q (q (w 0x2bde17f80ef0595 0x12e257cc1350989 0x2bee235847301e6 0x26ca33fc67f06c9) (w 0xffc1f449b38776 0x2bfe1bb8afd8776 0x1aaa34bc69706c9 0x235c35246ab8d7a)) (q (w 0x235e06e82bc8d4b 0x13ca035c06b02a9 0x238c1a14ac19582 0xd3a581c5d91603) (w 0x14dc2ce4b05863e 0x2c2629b85d2960f 0x17a2585c38508d5 0x15042cd4b0d9432))) (q (q (w 0x2c460ae8788961f 0x177a589c2e912dd 0xd842814b1585f2 0x7c60f889328a07) (w 0xa52499c35b1509 0x66c0eb4295833e 0x10a61af842883af 0x10aa2e6c5130b99)) (q (w 0xd7c213442b86be 0x10b61af842c884f 0x24b20edc19b03b5 0x144c2e5492d8a1e) (w 0x24361ae890c8b97 0x154a2a7c50f0a9d 0x14442bc45538a1e 0x154628785508af3)))) (q (q (q (w 0x28fa4e6c19f1399 0x6541004a3f867a 0x14fe283853e8403 0xee22e2c50b0b89) (w 0x142c2e343b986aa 0x170e28585c28b8f 0xa3a148c1970521 0x65c146428f832e)) (q (w 0x15be284856e851b 0x1082211c3570845 0x64c0e2442186ae 0xdf61a9837c838b) (w 0x264a0ccc1990a01 0x39c4e445018a0e 0x24d61ad89349327 0x249a4e4ca09145d))) (q (q (w 0x1f641764927832e 0x28261aa8aaa85db 0x293a517c9951495 0x6d42bb4a4b932a) (w 0x17de2fb80028aef 0xa2fcc5f90005 0x17cc00145f18be2 0xe2fa80028be7)) (q (w 0x69a2fac62f034d 0x18cc0d3462f8c62 0x18ce31a81a68c63 0x7aa0d3c637034d) (w 0x19e41b241eb8c7a 0xd9633e83648c6b 0x16021d1c6890745 0x1b942c046378dc2)))))) (q (q (q (q (q (w 0x160636f85808c7b 0x185a30fc70f0c3d 0x1ba41d146178e02 0x186635e86188747) (w 0x186a310c6bd0c41 0x19d4311461b8cea 0x19d638386c08c47 0x160233cc7070d05)) (q (w 0x1c2436145818e0e 0x1a0e384868c8cfb 0x18ba2f8c7090be1 0x1c2431a462f8e12) (w 0x1a2637c86c48c6b 0x17ca324c6f90c91 0x1be431845f38df2 0x19ee37c867a8c63))) (q (q (w 0xa346c6e30d8d 0x1b8c31940038dc6 0xd9637183648c67 0x19fa2fbc6b10bed) (w 0x199c308467f8d62 0x190e33386428c23 0x17e2327c6670c9d 0x66c00b45f98cce)) (q (w 0x6ae0d580168337 0x5a0d0c1a1002d 0x67400b41918322 0x67e0cf8016833b) (w 0x5a333c7bb002d 0x1f3c00b46b18f0e 0x1b063eb80168d7b 0x5a361c7d3002d)))) (q (q (q (w 0x240dc40178fb6 0x3e00781b88013 0x6e2009c0130371 0xd640cc41b98f7a) (w 0x7cc49641998a0a 0x6861b081a08d8b 0x199a0c8c7b90321 0x216c0dc466786a2)) (q (w 0x1ac63c986b08373 0x1b0235ec85f0d79 0x218c36146c190ce 0x5e43580168d87) (w 0xf922bbc35b0aed 0x4ac56746c786f2 0x3c004819e8dbf 0x1e2409a8a828dc3))) (q (q (w 0x1b8e0bb81650e8a 0x2a42372c3250685 0xf742d046e985d2 0x14ec29e89028df3) (w 0x1c0538a768e03 0x1c262fb864c8e0f 0x1c3e2eb898108b9 0x17ea3c3c6590579)) (q (w 0x258426247b98662 0xcb426c812b0bd6 0x1ef617483428f77 0xf541f447cf864e) (w 0x1f5e20b8aa08fa7 0x10a23edcab30689 0x754166485b814e 0x24b62fc86ca9207))))) (q (q (q (q (w 0x293e1a388e30bb1 0x16842cd82490a6e 0x4c004865a950b 0x1c0a14aab801e) (w 0x1d9c0918a82959f 0x2c5e0c1817d0e8a 0x1684356824912e1 0x242258cc4c50ad2)) (q (w 0x9243ed4b1b850a 0x15042cd85a30ad2 0x18a42418ae08fb7 0x2c161688b0495c3) (w 0x179258ec1ed0591 0x130a58fc5ab0dd6 0x268422e4b2192c2 0x106c24180cf0986))) (q (q (w 0x1c3e068870e9647 0x1fcc18183091555 0x2c9e35384c2964b 0x1e243a281231506) (w 0x17a2594c1710306 0x2cae196812b1642 0x1f8a596cb0b0fd5 0x16d4597c41b1656)) (q (w 0x1f8a598c7f90ff6 0x2cb2599c5e9065a 0x112426488cd1662 0x1fb42718767088a) (w 0x1fa43f983770ffa 0x2cc62ac83e8965b 0x1fcc2048b3594be 0x2cbc3f54b2d965a)))) (q (q (q (w 0x1fb427187670992 0x1ff43fc87fb0b6a 0x2c2c3f487f306ee 0xddc2228449165a) (w 0x1f92596c7e90fe6 0xa1c3f082f91522 0x1ab433986030dbe 0xb443f1812b0986)) (q (w 0x2cde1c683ea965f 0x13243f5841b165d 0x1fb427187670ffa 0x113c59685df0ff2) (w 0x1fa43f983770892 0x1b7c2d384c29673 0x23441a14b3b8bd2 0x1fcc5858a72967b))) (q (q (w 0xd342b985a0967f 0x169c2f44b41964a 0x19ac32e870d0dbe 0x2d043f283430cd2) (w 0xb443f18b2f065a 0x132459c8b3f0812 0x138c3b387fd088a 0x2cb42ef87f90fda)) (q (w 0x1fcc1bb8449089e 0x1a6c1a34b2d8fd2 0x120c17480cf08ba 0x94c3f287450f12) (w 0x5ec0be817702ca 0x2cbe1438aac8d37 0x136419989570bd1 0x1ba43a249578b6a)))))))) (q (q (q (q (q (q (q (w 0x94c38a81810ce6 0x136419989570bd2 0x11c2374c5b50fca 0x33c5704b39818a) (w 0x1e2420d8b1715c3 0x2c5e0c1874502e2 0x248259fc0d108b9 0xb7c3874921850a)) (q (w 0x17f62fe85d68e1f 0x2d062da84d90666 0x1b4a5a1c5b30b55 0x33c22e46d38cfe) (w 0x1b6a5a2c97f0f12 0x85c5a3c56f0cfe 0x18bc368853e9693 0x24b649681988da3))) (q (q (w 0x116c5a5c5210b55 0x2d3e2418b12969b 0x2c5c5a8c6e90ff9 0x1fdc20d869b0ece) (w 0x1fac58588cc8d37 0x2cca34dca3b0d36 0x1ff42da84d91642 0x5c43b387890246)) (q (w 0xf145044b2182fa 0x1bc03880c71667 0x1c3446d84c70bce 0x19ac3a2862512b2) (w 0x1d9c1a281770cd2 0x16d43748135064e 0x1f943d487fd0fc6 0x102c12987210f12)))) (q (q (q (w 0x1ba651d87f709fa 0x1ba40b28b510ecd 0x105c51d87f71642 0x2cb43fc87fb0d36) (w 0x1364595469b8fda 0x1bec0b28b448dd3 0x16d45a085d70ece 0x1f943fe82e90836)) (q (w 0x1fac3a287ed162e 0x1a6c23a8493094e 0x1fec3f487f306ee 0x106c3f5469b8ff2) (w 0x2c8620b846e962f 0x177a595c5730b39 0x17a41688b418b66 0x56c4af86de968b))) (q (q (w 0x2d4609180cd050e 0x111c3748b0b162d 0x1f8417c85df0b66 0x1d143b3878916a2) (w 0x12940c1817d02e2 0x13640958b3a962f 0x236c1c28b389677 0x59437187890fd6)) (q (w 0x25643868b3b0ece 0x19a433586250cba 0x1f941298327068a 0x1fdc25288cd162e) (w 0x28ec3fe840b0fc6 0x129459684fd0ff2 0x1a6c3f487f306ee 0x136426142538fda))))) (q (q (q (q (w 0x2b4383469b8246 0x1c1e37786a88dc7 0x2aaa58bcaa9097d 0x7a429f4aab8fe6) (w 0x2cb6076846e83d3 0x10aa59cc70d0bc9 0x2d46238846b014e 0x17942f482170add)) (q (w 0x1b6636c856e96a7 0x174c2f28537146d 0xea41d2859a96ab 0x2d5e1a387e4874b) (w 0x7a62e981e90bad 0x16b42d5809f0841 0x2d4c1b181e8813f 0x10864a284f283d3))) (q (q (w 0x253c2794b598bd2 0x1b6c5a94b5b8686 0x1a5c04f4b5d8cfe 0x1a5e31d81c4813f) (w 0x2d7e29a83a90a5d 0x11c25b0c32512d5 0x254c0ad4b638716 0x2d9605482ca92a7)) (q (w 0xe0e1b7838316a1 0x2d5638688e116a9 0x17a416885b30bb9 0x1ad4339870d0686) (w 0x1f6c1f784f50d7e 0x18c431f82008fb7 0x2da607e8b6296cf 0x1f6a5b5c0fd08e1)))) (q (q (q (w 0xbe41a747db8a82 0x1aee35d84f496db 0x75a5b7c4df065a 0x2dc6297852d0066) (w 0xb3c16682a50529 0x3ec5bac1d516e7 0x2de6168834696ef 0x2b1c23780f70cb5)) (q (w 0x2436221890c8cb7 0x2dee24f849506ed 0x2d8a5bec5470a59 0x19cc5bc4b7f8202) (w 0x12c4254837696f3 0x2ba42278a6c8963 0xf644644b818a82 0x152c53648c98892))) (q (q (w 0x15c42cd4b8386de 0x2e1e0fa8aaa970b 0xd0a5c4c30b0bc1 0xc9c1a24b8b864e) (w 0xdbc1d78a6c971b 0x2e4615985cc971f 0x94a5a1c1991685 0x2b5a5c9c36f06e6)) (q (w 0x17321e9c3d307aa 0x131a56bc54f035e 0x4d45884b95876e 0x2e5e193896a9623) (w 0x2e125ccc95b0989 0xc9c3ed4b85881e 0x2e6e4a784f68fb7 0x240a5cec0cd02b5)))))) (q (q (q (q (q (w 0x253427b490381de 0x2e8623e84f6973f 0x13c42f283ef146d 0x28de26786b30e16) (w 0x166c2d18573170d 0x1b1e1db86c6970f 0x243a59dc32d1675 0x2bbc1ff88cd070a)) (q (w 0x1fcc3f48b7b092a 0x1aa44bc891e9747 0x116c36384be923f 0x13ca363c97f12b2) (w 0xa325d2c6c70d66 0x1d142d880d1062a 0xdf425485bd0a42 0x19341bb85e50bd6))) (q (q (w 0xefc1b183c50d0e 0x15450485f90bee 0x12fc2618027012a 0x1c5c386845b08ba) (w 0x1acc35a897f12b2 0x15c41bb464d89e2 0x106c23a8ba4974f 0xfbc1d6864c974b)) (q (w 0x2e8c3f5841b174a 0x1ea43f387f30fd2 0x19363f687f908ea 0x1fba5d1c3850a59) (w 0x243a326c7fd0c9a 0xd8c1be446388c6 0x2542fc8a090d0e 0x130c01380550d0f)))) (q (q (q (w 0x2e9622e845b097e 0x13c4359897f12b2 0x105c32d87889753 0x196e55184bf026a) (w 0x2aac5d5c5c90bbd 0x1f92592c273164a 0x1ab43398b25171a 0x16841bb82490cb6)) (q (w 0x269c4668b830a9a 0xfa41db8559077a 0x1ff43f987e90fc6 0x18bc322465b95de) (w 0x2e1c466425f84be 0x29b42e484471616 0x1fcc32d85db0bc2 0x19161db83ec8c5f))) (q (q (w 0x12fa32dc44706ed 0xfb456dc3b715b6 0x1fbc5858385082e 0x191425f4b2587de) (w 0x2b0a5c3c46b082e 0x1f841438317064e 0x31446d878901fe 0x47c5884ac383fa)) (q (w 0x2b0c23784170986 0x159c3f18b3b0ece 0x25643868b8707c6 0x1acc35a862d0c06) (w 0xf8e1f784f50d7e 0x15a459c45938b26 0xfbc27a83e30d6a 0x164c2ed85b307c7))))) (q (q (q (q (w 0x1fe45928503119a 0x1ff432687ef0c5e 0x18be34583b88b27 0x37c4fb468b931e) (w 0x1f842c8820704b6 0xbfc3fb8aab0fca 0x2ba429b83050616 0x16f42ed85df14fa)) (q (w 0x11842f280950b66 0x1a2c1bc83c50782 0xedc02a874507ca 0x130c23c847708fa) (w 0x1b1c2ff870d097e 0x1ae435a897f12b2 0x1ea43f387f10d66 0x164627a82078836))) (q (q (w 0x2c7a2ffc47d09e5 0x161c1fa867b0b76 0x1a0c34486370332 0xf0402a83b90d1e) (w 0x1f9c3f884bf0986 0xb441858b568d07 0x163c2f285b30bbe 0x19f45a146898b0e)) (q (w 0x14543fb863715d2 0x1bbc38586890d1f 0x1ab435489590ce6 0x16442ff87450d06) (w 0x1ff428a841b040e 0x11740138686840f 0x270a2c8c05508b6 0x177c18587e502e6)))) (q (q (q (w 0x10542f285eb0b66 0x1a2c3a283bf078a 0x164423c847708fa 0x130c34780550b06) (w 0x256438b870d097e 0x1fc435986b512fe 0x106c3f787a90fce 0x2e3c27a87fd0a2a)) (q (w 0xfbc3fc87ef0fe6 0x164c3f587f9040e 0x12fa103c7ef0c9a 0x17ea2c8c41b123e) (w 0xd0c1a3833104b2 0xfec168830b0fca 0x16cc2de86930bbe 0x1fc45ae86810c6a))) (q (q (w 0x16822ffc7a90fce 0xc14555857304ea 0x17942d985df14fa 0x17fc1f983cb0e42) (w 0x11e423e874509ea 0x19cc35a870b0b22 0x1ab44cf8959085e 0xedc1dd84bf06ee)) (q (w 0x1fa43fe8b8307d2 0x23343fc841b0fe6 0x16463f587f50af6 0xf142f583150fc5) (w 0x14841bd85b10d16 0xddc21787e70fe2 0x1fa43f9840507fe 0xc2c55e431580aa))))))) (q (q (q (q (q (q (w 0x17942f585b30bbe 0x11f43458745078a 0x15418a845b08f2 0x1c5c38684bf0986) (w 0x1acc35a897f12b2 0x10bc20d87e70fe2 0x1fcc20283ff06ee 0xfbc27a87fd0fd2)) (q (w 0x81c3fa88cd0b22 0x19342c987eb0ff2 0x11f459f40558fde 0x15602a87ec840f) (w 0xe34018802d0239 0x116c013837c805b 0x1aa44bc802788ba 0x1a141f483b7097e))) (q (q (w 0x162c2e985b70c6a 0x1bec27883f507e2 0x1b9c20d86c70d66 0x1f9c3f889a70fd6) (w 0x1fe402a87fb0fde 0x16142f243158a2a 0x2e921bdc5b50ba6 0xdec3fe45918836)) (q (w 0x1ad435b870d11c2 0x1fe43fd847509e2 0xfb22c9c3ef0fee 0xe141c1890b0abe) (w 0x106c5d445ff8fe6 0x164c2ff87eb0dce 0x1f9c28a831507de 0x1fb402a87ef0f52)))) (q (q (q (w 0xc5646687f70ff2 0x1b5c3fe85b503d1 0x1c3447085810d9e 0xfbc27886b50d6e) (w 0x14542c18475134e 0x17941e28b5283d3 0x16ac58b86ef0e22 0x18dc36b867d0332)) (q (w 0x164e3fe85b50b02 0x14540f48b0b082e 0x7a62c187f90fda 0x1ada2ffcb09146d) (w 0x193627986b516aa 0x1a0e3fc85b508ea 0x9cc14282b51555 0x1f942ce85ad152a))) (q (q (w 0xc9c29b851705a2 0x174c2eb8569063e 0x1c3447085e50bd2 0x1adc225844d0e2e) (w 0x13c41bb86b30d6a 0x1a0c1f783ad07fe 0x1fa43f187fd0b6a 0x1fec23a87f90fe6)) (q (w 0xdfc5a8444d8fea 0x1fcc59a468386de 0x1fe43fe85b507c6 0x1a0c22685030ff6) (w 0x1fb43fd81e9089a 0xf8e37d85fe83d3 0xf8c4bf87171699 0x164c3fe841b0b6a))))) (q (q (q (q (w 0x1fac373841b0b06 0x1fbc3f6831503d2 0x1563fc80550ff6 0x1adc38688e106f5) (w 0xd1a0f4c4f10d6a 0x16b218ac5d90b1a 0x27c425f437b9486 0x113647784f287c7)) (q (w 0x95e12b825b0bf5 0x162c2f286ff0ba5 0x7a62da81e90b0e 0x249a2c6c41b0d8d) (w 0xfbc4d342998532 0x19fc37a85c28b27 0x17ac2f282a30872 0x10e61dd88dc8547))) (q (q (w 0x15044b483d70b35 0xeec1f243d787fe 0x1a1e1ff8a128bff 0x101452c468987d2) (w 0x1a4e0fa85a28d1f 0x1ae62f585690b3d 0xfaa2a2c5451529 0xf5453546d7881a)) (q (w 0x25fc4ac859087ab 0x17aa373c4f30d66 0x11ec27b46ff8b0e 0x1ea62a08ba28e43) (w 0x117c27b83791225 0x1fd61c483ec8fe3 0x1fde1938287144d 0x13da46ec1d515cd)))) (q (q (q (w 0xe2429948ef9226 0x1acc477491f83aa 0x284e221842a91df 0x2c2a513c3851439) (w 0x28de1c28471014e 0x14ca2c9c59309ed 0xecc4854a4383da 0x2f40aa4a598a5a)) (q (w 0x152418685e0817b 0x29ae1c08b7c861b 0x1fb21edc3db06ed 0x1ff43f78055099e) (w 0x1fbe20d845c80ab 0x25ba53ec41b08b5 0xeec1294aab8b6a 0x5041f483eb074e))) (q (q (w 0x1fa43f980551726 0x1545c9814109fa 0x1f8a55ec7e90fe6 0xdfc3f580cf1512) (w 0x5041f483eb076e 0x94c3f487f31726 0x100a129c74500aa 0x94c3c4474586f2)) (q (w 0x13943f6816502ee 0x94e02a8abd0992 0x126c1c28a5f1199 0x1fcc02a8b930282) (w 0x1f4c27547898fd2 0x23341c285fe8fa7 0x1fcc02a8b930282 0x15c43c447e38fd2)))))) (q (q (q (q (q (w 0x126453087e307d6 0x1fcc02a8b930282 0x2bbc53347898fd2 0x17a42da87fb0fc7) (w 0x1b1c3f2870b1386 0x1e243f5841b1652 0x1545c9814108ea 0x1fb426c87e90fe6)) (q (w 0x1b1e12987670ffa 0x13f23c4c95d0635 0x2e4c0a086c70fa6 0x94c02a87e90fe6) (w 0x5041f440558ff2 0xddc1ee859a84a7 0x1b1e2a0852c87bb 0x17823e9c3fd14cd))) (q (q (w 0x112c2e647e98612 0x2d624e1c5dd0fe7 0x7dc2a94abd89be 0x4ac2614ac38766) (w 0xbc053819a95cf 0x2c4607e815c9613 0x2e5a58fc38708e1 0x24c4b34b25899e)) (q (w 0x84c087843b053a 0x5440a784c303c6 0x188c4ac8343068a 0xc9435f86b30ce6) (w 0xf3421d8638821f 0x5440a781e30426 0x10ee26f8ac08427 0x18e619984df12d5)))) (q (q (q (w 0x1d1a4b3c2e9102d 0x25445c64ac181da 0x123c5604b29899e 0x2b0627688171312) (w 0x90a59ac32d0bd5 0x2e3259cc31b03fa 0xba45ad4ab39566 0x4c42fc4b3f891e)) (q (w 0xcbc1a14b43825a 0xa7c2f44b4d85c6 0x17d25a9c32f0686 0x2e325aac24b049a) (w 0x17da5abc327141a 0x13025aec12f0266 0xdda260c4f512b6 0x13f45bec4e509c6))) (q (q (w 0x2d862688b60970f 0x2e4e19082e10685 0x2e5e125824d034d 0x203c009800f0f5d) (w 0x2ea62da85aa974b 0xdbc4078805121d 0x133c3264bad874e 0x1344553464d8b6a)) (q (w 0x2e960048ba4975f 0xc6a326c4750c99 0x133c3734bb1823e 0x2ed619386649767) (w 0x1ffa5dbc2710485 0x9bc40088191652 0x90a5dcc3ef0492 0xfb45dc8bbb8aca))))) (q (q (q (q (w 0xfac40484091016 0x3dc50e87ae9773 0x1644403847301fa 0x13c4359897f12b2) (w 0x15fc40a8819099e 0x1eb44018bb90fc2 0x102440583ef08ea 0xffc1bb88090886)) (q (w 0x20144078bad07d6 0x9b459488008b23 0x20643ff82430492 0x2eb427684150aca) (w 0x1f841f683eb07de 0x243c40483730afa 0x201440785911026 0x164427d880a8b23))) (q (q (w 0x236c3ff459187d6 0x106c22e86a30c5a 0x201c3a380cf102a 0x11d40a08493094e) (w 0x1e2c402880f07d6 0x2e642784bb98b22 0x20643ff84cf026a 0xfb41f78475076e)) (q (w 0x202c2c8878b07d6 0x165c12145919772 0x106c50484c69733 0x16462c888089773) (w 0x91a5dec0e302b9 0x8145dfca2d03b6 0x13c626784f09783 0x205c3a387cf1001)))) (q (q (q (w 0x1294253817d0f9f 0xfdc0b08722894f 0x4e41e0868b0f16 0x13c426184bf026a) (w 0x10bc253880b099e 0x19cc20d880d1006 0x2cec3b4897f0d66 0x267c38686a30c06)) (q (w 0xde423a8a7d0d3a 0x200c5d944a78b22 0x2f0e23a88070f5a 0xeec5e182531015) (w 0xe1440384a706ee 0x2eb440788051022 0x20543ff88190b22 0x102457742539012))) (q (q (w 0x298425388069787 0x203c4028bc306ee 0x20543ff8819175a 0x94c2bd88131012) (w 0x193632688169787 0xc9c29b894b1001 0x1c3447085e90ba6 0x2efc35a86b70ab6)) (q (w 0x16d432683ef09e2 0x201c5bd8387102e 0x203c4028377094e 0x1ffc2c88bad08ea) (w 0x15ec4098515102a 0x133c129857f0fc2 0x20644048bc31016 0x94c2bd881315fa))))))))) (q (q (q (q (q (q (q (q (w 0x29f420d89a284a7 0x13c60288a08894f 0x16462528b8514cd 0x1682326c2710489) (w 0x110c42d47e18ab6 0x13cc4ad84be90b7 0x131c4d0845a9297 0x12d41b784b692b7)) (q (w 0x12de4078ba4896b 0x9024d1c1f303b5 0xc1c25b4b858392 0x2b5c5394ba58602) (w 0x10141f24a6d94da 0x11ac584847095af 0x2f0e10f8242975b 0x2f160d682651395))) (q (q (w 0x1d4a5e3ca0d0689 0x25d41a34bc985b2 0x284e509847092eb 0x67a5e5c0fd0f91) (w 0x24342384bcd814a 0x298c1f6890d87d6 0xe144eb4bcf870e 0x2f4e0e882cc97a3)) (q (w 0x91a5eac26f0485 0xfb25ebc19d0336 0x2f3a5ecc35b06ba 0x9bc0c74bdb81fa) (w 0x25d616c897497bb 0x14b429a81f303ad 0x2f7e29e89f683af 0x11c25f0c3250689)))) (q (q (q (w 0x2f8e1c38a630886 0x1d0a4ccc9990631 0x14d25f2c74f01ee 0xe140eb4be7870a) (w 0x7bc14a82ca97d3 0x2fae5b981d9035e 0x16ba5f6c2ab0bb9 0x274c4574bef850e)) (q (w 0x2fce14382ba97e3 0x14342878ba31145 0x29444868aa097eb 0x110c231490d870a) (w 0x2fde1c2853288c7 0x19e2f9860900cd 0x11ba304c3f91179 0x93c5c64bf98972))) (q (q (w 0x3ec07a894897f7 0x2f325ffc15d17fb 0x300616682c901f6 0x14ba601c1670e5d) (w 0x10141c64c058a82 0x16d424785fc980f 0x27564ea8ba68bfb 0x13f2604c3a90719)) (q (w 0xddc53385df089e 0x30361d3838c9817 0x18e030806313ed 0x1172607c54b0b35) (w 0x4843be4c1181ba 0x13ca609c82d0f42 0x15f44224c1589be 0x13f40a984ea982f))))) (q (q (q (q (w 0x30662fb864082a7 0x306e39b826d108d 0x22ac00780090d81 0x99c1308008983b) (w 0x3c00487b2983f 0x66c1204c219052 0x6e40078009033a 0x309620d8aa69847)) (q (w 0x308a610c0131841 0x87610e8c238026 0x1e74004800f0d61 0x1eda613c79d0026) (w 0x2104004800f0026 0x30ae2da86e89853 0x46c5964c2d8836 0x30be22685d68237))) (q (q (w 0x91a618c41b0dd1 0x13443c14c338406 0x13644194c35899e 0x1e04247873c986f) (w 0x223c24787509873 0x103e20785a29877 0x30f641284d10ed5 0xb3a61fc0ff0f55)) (q (w 0x133c5534c41839e 0x311621283769887 0x22421f0c4e707c1 0x30d661a877509be) (w 0x16e43ee87011175 0x1cda623c5070b6a 0x1fba624c73b0b6a 0x74c123469f8d3e)))) (q (q (q (w 0xdb41b784ea9897 0x276661a89d886db 0x309a626c02f0489 0x159a627c26b04ca) (w 0xecc5794c518a06 0x2bd2629c5dd0bbe 0x314c2e6844b06de 0x31562a0859c95eb)) (q (w 0x178262bc54d0d25 0x92446f4c5985fa 0x31761d9855298b7 0x14ba62fc4cf0f2d) (w 0x15f43d04c618a92 0x1c3e241870e98c7 0xb22632c40b07d1 0x120c3a44c6785f2))) (q (q (w 0x120c3a34c699062 0x106c5734c6b902e 0x31be0198bac98db 0x1d4a638c2f90bc1) (w 0x2272639c47b0906 0x31d6639875f08fa 0x31de439848f0e9d 0xa5263cc48f0e7d)) (q (w 0x90a63dc2ab015a 0x31f61d7854f0b32 0x31fe63a8c7710fd 0x2522640c2ab0591) (w 0x1bac2f34c838f56 0x1d7423e889a8dd7 0x321e0528294990b 0x90a644c2cd0592)))))) (q (q (q (q (q (w 0xcd46134c8b8406 0x8141214c8d866e 0x177422589d4991f 0x7cc12249d58bc2) (w 0x31f41f54c9183ee 0x178463f4c099812 0x12cc2ed4c9388ea 0xdc428983750a1e)) (q (w 0x1a463218690992b 0xad264bc3ab007d 0x17a405882850b66 0x197c386814f0632) (w 0x258a15ac32d0c3e 0xd7c5844963864a 0x216e232885a9613 0x2ff2579c50f15e5))) (q (q (w 0xbdc5d24bfd81fe 0x31ce6398c76974b 0x1b821eac35f07a9 0x101460746e18026) (w 0x303e0808c40880b 0x2ffa5c1c3711705 0x2c4914bff9252 0x2dde0038b769247)) (q (w 0x118a345c3550d15 0x274c629446386be 0x1c0628387009883 0x1b82623c5b7188d) (w 0x127c34146e18372 0x2f160da8bc498a7 0x43a604ca2d1811 0x182c03c410f8256)))) (q (q (q (w 0x20a461040798be6 0x30860e78b728c17 0x31de268812b1849 0x268a567c005159d) (w 0x90a64cc0330a52 0xbbc1a74c9b8aba 0x327e07a8a86993b 0x301e1f48c0707d9)) (q (w 0x322414a800703b1 0x1672651c2a71943 0x3102652c50f0a22 0xedc4ad4ca783a2) (w 0x154a654c3e906f2 0x1e5a2a9c52f16be 0x327c0094b5f9862 0x13144b086649957))) (q (q (w 0x30040e7819a995b 0x3d407d8bd6995f 0x32ce15985dc9963 0x32d62ee82ab0595) (w 0x2f5a65bc32d0cc9 0x307c65cc00f0026 0x32ee13082670372 0x307c00780130d79)) (q (w 0x210c177826704c2 0x4c00b4c1f9146 0x22bc65ec009001e 0x2d9607a8b64997f) (w 0x330600283bd0bdd 0x32bc6588b6502b9 0x1fbc4394b6597b2 0x3142661c89b1106))))) (q (q (q (q (w 0x5c444d4cc58ad2 0x21f42da8880998f 0x332e4ee84b29993 0x1762666c4cf1095) (w 0x80c120444d889a 0x334618f8996999f 0x258634d89610bd1 0x2c52020c3b50081)) (q (w 0x273c6114cd3892a 0x1034204818899ab 0xf7e1ef806c99af 0xb2a519c2791465) (w 0x106c2d54cd981e6 0x13962728a6099b7 0x22ca66ec4d91645 0x337e45788ab0b6a))) (q (q (w 0x5c4b285b51839 0x337c004800f0026 0x3c00981a099bf 0x154a670c50d0012) (w 0x4c0cd4ce383a2 0x339e0dc800f19cb 0x33a646085b51179 0x33ae3bf84d91119)) (q (w 0x201a676c5b5102d 0xcc1f54c6b98d6 0x1f603e815099df 0x412678c3f909e9) (w 0x73c1224cf388ce 0x26541d38a5699eb 0x1fba52bc46f08e6 0xde451e4cf78906)))) (q (q (q (w 0xebc1d685e0947b 0x33e60e38244875f 0xb2267dc0f90595 0x25143324cfd83a2) (w 0x10242d1494589e6 0x34064e18c7099ff 0x99c5c24d038a9a 0x34162bd879e970b)) (q (w 0x341e2ee87f30bc1 0x1772684c3090a92 0xa1c15e4d0b8612 0x342c1818ce09a1b) (w 0x25543324d0b8bba 0x3f45f24d0f868a 0x4c3a14be588ae 0x1d5c0048757001e))) (q (q (w 0x4c004819c9a23 0x345614982c89a27 0x2dc268bc1210ee9 0x1bbc3144d198a82) (w 0x345e09a8d169a37 0x91268ec57f0d79 0x3343a74d1f83b6 0x15fc3ac4d2181ba)) (q (w 0x34962bf88889a47 0x1f22693c57f116d 0x34a600780130012 0x31ba695c1351739) (w 0x1d8a637c0050016 0x1daa696c12b026a 0x33c4104d2f8246 0x201a698c7490f1a))))))) (q (q (q (q (q (q (w 0x34ce6908747019e 0x1af2694c8951a51 0x228c00780130012 0x30760098c1c9a6b) (w 0x34de39280730f19 0x1cdc69cc0730f45 0x1ce403987a49a77 0x34fe20685a29a7b)) (q (w 0x2e726a0c0dd057d 0x9441a24d438242 0x3516074815c84a3 0x8026a3c2d90685) (w 0x352618b831900a6 0x2fba6a5c57f112d 0x12ec2f44bef8836 0x1bb438683190b5e))) (q (q (w 0x193c37b44bb8cbe 0x170e14d828f0b86 0x144e289850f0bb5 0x193e19984d912c1) (w 0x13124b0c1b314d1 0x2d408a47898f12 0x3536121805494d3 0x353e39580730f29)) (q (w 0x13d236dc6db0add 0x69c4a6867f07e6 0x27b42f482e30e26 0x19fa6a8c48b090a) (w 0xcbc3dc4d5389b6 0x137426d86808f73 0x354e26e8d5289b7 0x7126aac0ef0599)))) (q (q (q (w 0xedc57c4d57804a 0x356e26788709ab3 0x13d26aec55707d1 0x278c18b4d5f899e) (w 0x1c5c04f49e38b5a 0x121424584cf09ba 0xd0c55589ed0cd2 0xe6410a8b46813f)) (q (w 0x13cc2f584310782 0x253438584c309ea 0x1e24331865d0d56 0x133c09a8b570636) (w 0x102451c4789864e 0x358609885ec9473 0x17726b1c57b10f1 0x15c42d04d658a82))) (q (q (w 0x35a625785de9acf 0x31826b5c57b10f5 0x18c436c4c618392 0x21c409a8aa28c63) (w 0x92412146d9876e 0x11d42648a3a9adb 0x33245558d6f93da 0x19a41a14d7190fa)) (q (w 0x4d44384d738cba 0xa1c1938d730632 0x20e43ca880710fa 0x17bc01983ec9ae7) (w 0x16cc64c85dc9aeb 0x21ec2c485e707da 0x156c2b28d7518aa 0xd1412482450486))))) (q (q (q (q (w 0xc6432e86690e16 0x1e541938871026a 0x2614168887d050e 0x201c41c88211ae6) (w 0x35d608f815c9ae7 0x343418c8d77818a 0x35e6143896d0cba 0x13d26bdc15f14f5)) (q (w 0x1aac4a68aa315da 0x133c6bd83190cc6 0x35e43344d7b90e2 0x21f46bcc3270686) (w 0x21cc1938d7a9afb 0x35f416c874f02d6 0x201c43e82871072 0x34ca6b9c8211ae6))) (q (q (w 0x2ce26bdc8db02ea 0xf045044b398c06 0x13d406980d900a2 0x1aac4a688db1546) (w 0x4d418c86630c56 0xe643454d7d899e 0x13d402b83c10832 0xc7455184c309e6)) (q (w 0x189432f899f0d66 0xcb43b98d7b0c4e 0x1efc43a84cf1afa 0x35ee09a8807050e) (w 0x18ac46d81831a65 0x35ec18c88730cc6 0x20844038287026a 0x7f40dd8a029afb)))) (q (q (q (w 0x21c2501c243048a 0x35f643e87951afa 0x21c46bd817d10e5 0x1e546be832d0ee6) (w 0x35ee6b9882110fa 0x1b7c6bec1630ee5 0x357a6bfc2870c06 0x5c44394d5f87f2)) (q (w 0x21c46bf86bf1abe 0x1cac137887b1af6 0x201c43e8d7304da 0x4245f94d7f9042) (w 0x47c3108655029e 0xc5c0ae86630cc2 0x280c0fe81bb018a 0x137c1968243048a))) (q (q (w 0x5a443987730e9e 0x21f4143817102c6 0x35ec6b98821100e 0x3642f641099afe) (w 0x7c1cc89f49407 0xf340238441011a 0x56c27984f50bd2 0x25343858151029e)) (q (w 0x198c32e86210c56 0xcb409084df0632 0x4d42678952808f 0xa9c1528996879b) (w 0xfe44a883469ae7 0xed41d885a29af7 0x35fe59c86be8763 0x171a6c0c4d115cd)))))) (q (q (q (q (q (w 0x1b2c0cc45c7886a 0x103e2a5840e9b07 0x3616334865d1461 0x2fca55bcab70b41) (w 0x28160dd8537140a 0x1f02084c1091101 0x356c3ed4d878606 0x15f42bf887b10f2)) (q (w 0x26ac4ea8c549b13 0x21e4427887710f6 0x66426e86769b17 0x27c4f6848b090a) (w 0x213443e8cc91556 0x1fac2bf888110ea 0x2084440832710e6 0x42441c887f130a))) (q (q (w 0x19dc6c487ea8cef 0x2204084882110e6 0x26146b846779072 0x2616440883910fe) (w 0x36362c88b8109f9 0x21e420489851356 0x21dc2be857f10f6 0xc9c33b87eb109e)) (q (w 0x208444081091072 0x2616039872a8cef 0x17da6c7c77302f2 0xb0403a807701a6) (w 0x66433086c90caa 0x332414389e3062e 0x201c3df884d10fa 0x4243f5857f1042)))) (q (q (q (w 0x4243f5823d10fe 0x4243f5823b0f2a 0x278c1968d8e93c7 0x1fac33b87951102) (w 0x34fa4f1c8210212 0x26ac4c28d9184fa 0x15f42bf887b13c6 0x1e5433b81090fd6)) (q (w 0xb740de82ba9357 0x35860968d6093c7 0x2af2501c0d31405 0x1dcc63f8d93865a) (w 0x3324439816302d2 0x26ac410888110fe 0x58c53d4d958cee 0x35941398d869b2f))) (q (q (w 0x16cc43d88790a8a 0x17a42be857f0ad2 0x151632e870b0bd6 0x31526c3c57d10f5) (w 0x133c2a285eb0ad2 0x1c2c43d887910e2 0x28c432e857d0afe 0x151643e88731b2e)) (q (w 0x36542a2832d1af9 0x4243f588071042 0x42633b89ab1102 0x17d42a2c6750331) (w 0x26ac0b88108900f 0x24ec1a041098cee 0x16b42e385b08683 0x17ec33a86f70332))))) (q (q (q (q (w 0x34cc3ca45c78bea 0x1bde23a84fc8cef 0x26da185c30b1ad1 0x7f45ab493b83fa) (w 0x145c0cc49ab8492 0x23846a985d50d92 0x2aac04f866d0916 0x27b204fc34313da)) (q (w 0x27c43e4d53864e 0x21d44108873064e 0x21fc4408cc9109a 0x26dc4d58244813f) (w 0x2ce24d5c13503a2 0x199468787150492 0x21c419384cf026a 0x21cc43e887f1042))) (q (q (w 0x1e241188d0e9afb 0x21c42be8327099e 0x21d44268d7d0fd6 0x21f443f882110e6) (w 0x2af412a8d509afb 0x356c0b38d0f0e56 0x21d4426815f0ee6 0x208419388730f7e)) (q (w 0x21f46648d7d0f2a 0x27c17482e70e9e 0x1f0204fc88110fe 0x32ba687c2f305fa) (w 0x15a455b4c8f991e 0x1c344a68ab78bd6 0xa626a8c66b0ce2 0xa6618d83170136)))) (q (q (q (w 0x15c03880971411 0x2be42f583190796 0x4d4594878911b6 0x25643868871099e) (w 0x19a433586250cba 0x92413883450e56 0x21cc3df8875109a 0x160c4108881064e)) (q (w 0x21cc6ad8d509afb 0x33142f54d51864e 0x7f435687150db2 0x133c09a87891672) (w 0x21cc43a884d10e2 0xb446c58515064e 0xc9c6be8d510686 0x1fac04f88211102))) (q (q (w 0xef460346d98b06 0x32bc0028a7503a2 0x9941358d0f1956 0x42404f884f10ee) (w 0x71c6558c8e8f13 0x1e246458d0f048a 0x42404f884f10ee 0x1b663f586d90f2a)) (q (w 0x98c3958d5f10e1 0x7446b1478990e6 0x25343c482411673 0x343c1a182030ce2) (w 0x2084440832705a2 0x21ec08487eb013e 0x31446d47898db2 0x21e45e98871191f)))))))) (q (q (q (q (q (q (q (w 0x189408488210af6 0xc9c1a28669198b 0x17aa687c8211102 0x331438585891ab6) (w 0xc9c43987891a1e 0x21ec3f588211102 0x5843b947898db2 0x25346af8b3b0e56)) (q (w 0x19c432e89590e1a 0xb441a186690cd6 0x21cc43e8821064e 0xef45b24cc59102) (w 0x208459483ef07d2 0x2204439810910e2 0x92459c82449a1f 0x1e544388cc51a1e))) (q (q (w 0x21ec3f581090f12 0x21cc4108d890db2 0x27e41c809f1102 0x1b6662082ab15e9) (w 0x1e2609a893b0635 0x236c49dc9210631 0xd1433486250cba 0x3944a44b39826a)) (q (w 0x7e60fc8ae49293 0x35c417481770e9d 0x2084193809f15cb 0xab41644c419072) (w 0x13646564cc5854e 0x2ae41db887114f6 0x27c620877310fa 0x220441c8821064e)))) (q (q (q (w 0x29ee43f88791ad6 0x1e541678a7517f9 0x208425d8789050a 0x1974335810903a2) (w 0x9244cd44bb8cd2 0x12ec4384bfd971a 0x21fc440887d1992 0x22041938a7b17fa)) (q (w 0x1fac08488391042 0x2cec57287728977 0x19ac32e89590e1a 0x29ee43e83270cd2) (w 0x1cac17481810e9d 0xc9c53d8bfb0686 0x27c2be887b10e2 0x21fc41c88211102))) (q (q (w 0x2e1c3b944bb8976 0x21c45338b3b1706 0x2564386840915de 0x2e34334866b0cba) (w 0x21f4440884f10ee 0x16842ac8ab88e9f 0x12ec3a782490812 0x12ee4108839013e)) (q (w 0x1e243b981650f29 0x256438688711676 0x2ff4334866b0cba 0x12ec43d857b10f2) (w 0x2204193809f10fa 0x27e08488391042 0x27c3f584bb1b0d 0x12ee10189b6813f))))) (q (q (q (q (w 0x16723a7c1c71911 0x864033478993aa 0x31c06583d10092 0x23d40a8831b0bd6) (w 0x18b431186030e1a 0x48419686bf0d6a 0x15041378ad880cf 0xb6c1a147eb85f2)) (q (w 0x21de16d8768909f 0xa424eac41b1401 0x133c44747098e12 0x178c2eb4a7b918e) (w 0x287a572c6fb0686 0x1cc3d34a1f849e 0x16be20d85ae97fb 0x17aa620c5e309e5))) (q (q (w 0xb4c5cb867f0796 0xd4c1ab8460972f 0x32b6122805486a7 0x8ce12481bb0466) (w 0x65e0cb809b0e11 0xd1a384c54d0b45 0x343e16b8cc984b2 0x4726a8c57f00a9)) (q (w 0x260c56e4d5b83f6 0x374328498381ba 0x133c2f446518cd2 0x35c62bf88ba9ad7) (w 0x1546bec2630485 0x89c1108c549b13 0x89e03987348443 0x1526c5c0730e75)))) (q (q (q (w 0x11ec2794d95932e 0xed61da803e9b2f 0x30926ccc57d00a9 0x1cb439b847b0246) (w 0x14ca612c7390e36 0x1cc39c4d9b8a92 0x367e23e874a9b3b 0x177422483b30965)) (q (w 0x133c34f4da18bbe 0x36962be875a9b47 0x259e50589670e8d 0x29165058a450e95) (w 0x237a226c4cf0899 0x237e27986bf046e 0x115c69980d10e7d 0x36a64db80549b4f))) (q (q (w 0x912134c26919f1 0x3c6894dab95be 0x1cc39b4d138372 0x36be18285de9b5b) (w 0x36c607085f10c25 0x29f2342c68506f9 0x22ac60e4db386f2 0x1ce416d8722983b)) (q (w 0x36de0cd82c89b6b 0x36e639d84cf0e59 0x222a62fcc5f0f4d 0x1cb26ddc77d0246) (w 0x8e418e4dbd80e6 0x1cc3924dbf8582 0x11ec16d8b5a9b83 0x1e9c62f87da9b87)))))) (q (q (q (q (q (w 0x25643868b3a9b8b 0x32226e4c65d1b8f 0x8ec5ab41cd839a 0x174a6e5c135046e) (w 0x17826e6c50b0a0e 0x3744044dcf8a82 0xf2c5a44dd190e2 0x14b25a4c5e50bd2)) (q (w 0x5126e9c36106b6 0x8aa6eac005000e 0x4d43ff422b863e 0x36de0cf8db69baf) (w 0xd84005835b03ad 0x376630980e083af 0x17626edc57f0f3d 0x36ba6eec2db08f6))) (q (q (w 0x21dc3c04ddf8b92 0x12dc16d8cbe90ef 0x32fe2b88b0e896f 0x3c00480130d85) (w 0xa1c20d85b09bc3 0x379620685a09bc7 0x17da6f3c9710de5 0x1f9209bc1370272)) (q (w 0x210a6f4c8430afe 0x13443b64deb8afe 0x36ce23a8db29bdb 0x12a42588687197d) (w 0x12a617f85410bc2 0xa0265fc21b1a25 0x1b0a6f7c1af0366 0x1cea6f8c6bd0af6)))) (q (q (q (w 0x19546df4bfd97fa 0x36fe31386290cbe 0x22626f9c57d0d85 0x89c3d04df58afa) (w 0x24162bf89049bef 0x1c626fcc57d114d 0x243e24dfb80e6 0x37826fec013001e)) (q (w 0x4d44184de1914e 0x221c6fe4dff911e 0x380624788309bfb 0x380e3b0848f118d) (w 0x1e02700ce010e91 0x2a0c38c4e0589be 0x37066e0813500e6 0x381e3b0847d1101))) (q (q (w 0x1682702ce05118d 0x11f43ac4e0999ae 0x38366628c889c17 0x383e2678a8111b5) (w 0xb2416581d50209 0x17242594e1195b2 0x2fc65f886e09c27 0x385619b83351bf9)) (q (w 0x17243438a470965 0x35942a08d0118e2 0x5e46dc4e1785f2 0x386627689d900e6) (w 0xaac70880151c2d 0x274c6b285411a02 0x38643734e1785f2 0x22f444588610fa2))))) (q (q (q (q (w 0x10346e0872c9c37 0x117c039837907d6 0x1afc359862d12fe 0x370470c84f29b83) (w 0x370623e80cf020e 0x15f42bf847d1c35 0x25ec46d4dc19b82 0x22da70dc7ef1c33)) (q (w 0x22ec3e6885d1766 0x368c45e4bb39112 0x2eca70ec8c11116 0xcdc3b94e1f8afe) (w 0x20841398047069e 0x22043df884d10ea 0x9dc0c44e218f82 0x6b40d7833b069e))) (q (q (w 0x177424f854e84ef 0x552711c2f9162a 0x389619b834f0446 0x380470183cd1875) (w 0x38a629484729c4f 0x224213bc17904ed 0x1dca715c833026a 0x13cc395806702f2)) (q (w 0x208463f84cf00e6 0x21c444087bf109a 0x1c92033c10709da 0x56c039872d026a) (w 0x3e408081a08e57 0x324c29483e49c5b 0x2a2435983b709e6 0x236c26783ef0c4a)))) (q (q (q (w 0x22044108871079a 0xcd464e43e589da 0x6cc14081891c5f 0x31c41b08b7a8503) (w 0x1ea62a087a907ae 0xd741e683ef12d1 0x1ecc0cd89650f8a 0xf9467d8e31944e)) (q (w 0x2b646338dc1020e 0x319c01782f9045a 0x11c6c743e5818a 0x1efc42688751042) (w 0x5e41f04d8f9102 0x15541408069010e 0x35940d58b7b0abe 0xbe44e989c50a6a))) (q (q (w 0x16641f54069962a 0x119c0348e2307c3 0x13b41168d8f0202 0x2db458a82f90bba) (w 0xb1414a82a70556 0x41c1f28285014a 0x383c43840699b82 0x13b4440882118fe)) (q (w 0xb247188ad887cb 0xf9408080f9045a 0x41c6e080c500d2 0x388e2af8a509c1f) (w 0x133c6fe4e3197ce 0x2a4c2a885770fbe 0xfbc26483eb06fe 0x44427b84f30162))))))) (q (q (q (q (q (q (w 0x18a431286170d66 0x15cc52f4577818a 0x1a0c4578cbd07de 0x41c23a848f1c4e) (w 0x3142bb872a997b 0x15442ac868e8aef 0x9f46c88ca51396 0x3147188cbd0aee)) (q (w 0x38c446645778b96 0xb4417782c30aee 0x41c11683e51c1e 0x15de03480c51b82) (w 0xdfc5498ba714bd 0x13241f783eb06b6 0x2352549c4f309ee 0x18943598a930afe))) (q (q (w 0x13b413e872b1c62 0x67a549c0c5020e 0x21c1f4835d077a 0xf940808a930502) (w 0x370408384ed045a 0xaac0db8069018a 0xb146628c9d0552 0x1a62bb80a5052a)) (q (w 0xa9c65185411a01 0x166467743e585f2 0xa4c65a8d6517d6 0x2db413986e10556) (w 0xb344e9822d07ca 0x17321f2c2f90596 0x38942398da1089e 0x14a405480a1015a)))) (q (q (q (w 0x6246808bf1052a 0x274c36c85cf0502 0x62617c82cd0596 0x363c24a842b08e5) (w 0xa4c65a8b150a52 0xb2c14282cd0556 0x11c3b9428185f2 0x1efc42688751042)) (q (w 0x5e405684731102 0xa0468082950a52 0x8b41f286d90312 0xa1416689d309da) (w 0x34020c4c2f90596 0x284a140c2f9196a 0x363c1f2caa1070a 0x15de16582850526))) (q (q (w 0xa5471080ad1541 0x15de16582850aee 0x363c0db8be30d0d 0x2c019829507d6) (w 0x8b42bb81d9000e 0xb3416582851b82 0x2a844e5457780d2 0xdd437082730ae6)) (q (w 0x11cc23783a70972 0x13b45b982cf015a 0x6242bb82ef00ce 0xdd66e0810700d2) (w 0xfac23884430d0d 0x1454550838517ea 0x2f8c21544b9932a 0x12e40ec800714aa))))) (q (q (q (q (w 0x6240338375045a 0x19e0838dc100d2 0x23321bac5290b45 0x23ac4b44577845a) (w 0x11c452c84430abe 0x361c550838517ea 0x1a40c484ed0a2a 0x1a603381071b82)) (q (w 0x23320c4cd6310f5 0x19e033822d00d2 0x2fd452c83831215 0x2faa034c515070a) (w 0x7323dfcb7319de 0x16d42f341cd835e 0x1c342bf88bb116e 0x15a427b8d9d0d6a))) (q (q (w 0x34042d18a9507de 0x7340d78c8903e6 0xc7c276810704ee 0x19c17a8279069e) (w 0xbd411681cd119a 0x31c46ce48eb80ce 0xbd40d78c8903e6 0x123c17a827708ea)) (q (w 0x41c276806711d6 0x7ce5138e2c80cf 0x340a13bc2f50399 0x11c2475c2f5035e) (w 0x2453b4a13870a 0x246724a558dc2 0x243a007c00f0372 0x334c2154a5986ba)))) (q (q (q (w 0x208a549c0ad18f6 0x9e470b4a95987a 0xbe42a087a90f12 0x41c276822d1bb6) (w 0x318c03387930f3a 0xd8c28047a980ce 0xbac2fd86310daa 0x174c2eb832b0652)) (q (w 0x1c3447085e90bca 0x317c27986b50d6e 0x123c3d3879b0f0a 0x1e943c687a313fa) (w 0x318c2c180670f52 0x45c6fd406780ce 0xa041598b6d04fa 0x15046b28c711a02))) (q (q (w 0xd8e0338da485d7 0x1cc438f80470e35 0x1cc39d87250e52 0x1cac06282cb050a) (w 0x276427986bf0c5a 0xfb238fc4ed02ea 0x5fc38f472994b2 0x19c175871f86c6)) (q (w 0x1cf43018dc685d7 0x5e435f86b30d6a 0x133c039871909e6 0x1d243b0875d0ea2) (w 0x353c0398c248e63 0x18b439580c50972 0x5d44ec84f30d7e 0x19c39882eb09da)))))) (q (q (q (q (q (w 0x1c7c033873102fe 0x31c408b828085d7 0x394543471f8a82 0x1ea62a08c708e63) (w 0x30e437484171615 0x16d4039871902f2 0x1d743af875118fe 0x11d427687490ec2)) (q (w 0x261407984b894b3 0x29640bf8d9d08f6 0xbac23a87a900ce 0x2db21b1c363130b) (w 0xfaa52ccdef0566 0x32242e6852913ba 0x177c638822d14b2 0xbac4c284ed08ea))) (q (q (w 0xa52543c36302fe 0x2b4215803f0186 0x33645bf846f0706 0x367423d8d8701e6) (w 0x22fa061c1cd08ea 0x30c1b143838afa 0x5fc54382eb130a 0x2bd464440c386c6)) (q (w 0x15fc46742eb93a6 0x762467c0c306c7 0x328456c49858066 0x233c0bf8d22950f) (w 0x1cfa061c0c300ce 0x233e061806702ea 0x1a2a38fc71f18c5 0x122c1f9831b00ae)))) (q (q (q (w 0x34b455186e90832 0x1c743cb8abd09ea 0x180c4ac894d02fe 0x199438a870b0e26) (w 0xcb438f87a513fa 0x1e8c467876309be 0x1e9c3cd80670e7e 0x30c6ed80c30f1a)) (q (w 0x1cfc0bc8dfa8187 0x1c7e03380c305ee 0x1d741f789470cc9 0x369413985730b42) (w 0x1c7c39e84df065a 0x34443a487610ebe 0xbbc17b82f905ea 0x1cfa033c0670186))) (q (q (w 0x1dd2061c71900e6 0x2ffa38cc8f511b6 0x283a38fc0050286 0x1554363479b835a) (w 0x12cc1d783a70a86 0x3594140844b01fe 0x36da259c7a90a82 0x21c22a1c35d077a)) (q (w 0x21f43b988811676 0x150c48b46c79042 0x1b9a438c0c501ea 0x1f1436081910cce) (w 0x64400886888323 0x27340db82a908aa 0x6462168543052a 0x30743e588590dcd))))) (q (q (q (q (w 0xaa664f8cab1bfa 0x9cc2b986870b41 0x172c1548455036a 0x5464f80a1015a) (w 0x1b1c43882cb0322 0x180c4bf89590e1a 0x13cc35f86b30d6a 0x2ddc28a8c7f096a)) (q (w 0x12cc27389d904ee 0x10aa050c4ed00ce 0x2a842388443015a 0x64607f82cb070a) (w 0x28603381630142 0x1b1a13bc0ff0f7d 0x256435f86031c3e 0x13cc35a870d0d66))) (q (q (w 0x9dc154c4ed13b2 0x2c542ee84750b32 0x58c15389cd069e 0x23ac5438ad9193e) (w 0x9de0508067045a 0xaa62768c7f0551 0x2a1c0ec8c9f0e3d 0xaa407f82cd08ae)) (q (w 0x8b413b81631422 0x21ea050c0a100ce 0x20820ecc75b08fa 0x1dca13bc74908fa) (w 0x19a154c73d08fa 0x2a4c714445582c6 0x3fc16582cd0502 0x22f4373888a8503)))) (q (q (q (w 0x12ce2be88610fa2 0x180c4ac870d0d8e 0x13cc35f86b30d6a 0x13d225ac4ed13b2) (w 0x17a4389894d1226 0x14a41548277065a 0x177c2d98a591912 0x12d423a8e071926)) (q (w 0x28428a80670502 0x115427689d9045a 0x12ce2598d868503 0x12ca0c8c19100cd) (w 0x2764140819118fe 0x115405084ed0a2a 0x286050822d119a 0x20b43be8ce91b25))) (q (q (w 0x6461c1857d1182 0x5a4033816d0141 0x2cec44740a180ce 0x231c3c088c30503) (w 0x2cac66f44559062 0x11542ec85d70a6e 0x180c4ac870d11c2 0x1afc35986b50d6e)) (q (w 0x13b463f89d909e6 0x58c1a682f505de 0xb4417b82f900ce 0x3fc48644558142) (w 0x2841a68ca508aa 0x31fc0c844b380ce 0x11d450944b589da 0x12d407f819109cf)))))))))) (q (q (q (w 0xbe403381630966 0x29520c8c0a105ee 0x3fc65289cb0ae6 0xbd4177822d08aa) (w 0xbe40c88067069a 0x8b40c888cd0142 0x1060fd804080cf 0x2f92050c22907bd)) (q (w 0xadc6d3419181da 0xf7e1798cb48453 0x1faa22ac1af1a11 0x32944e544b38a9a) (w 0x150e1b88b8e896b 0x18c22e5c509168d 0xdbc20746318a12 0x1a2617c8d00881f))) (q (q (w 0x1e22363c9d30db1 0xeb42a146d9994a 0x103e1b3840e875b 0x150e07d80f50339) (w 0x1c6e39684d10e35 0xc5a38fc12b175d 0x5c46a54789841e 0x30c444147cb80ce)) (q (w 0x21cc0b18777104a 0x5c444f889b0b6a 0x19c0b8889d00ce 0x1ddc0bc8a288fd7) (w 0x2094441841b0dd2 0x227c44d85b510e6 0x1fac3cc889d00ce 0x85980ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073959),(9,1026919682631073939),(11,1116972981198831736),(19,103375185313602399407587400),(22,569517707961641409315949715604),(32,128103306305670),(35,2535548817783202240660741470543901),(42,1425454),(49,16616688715103144019930474951534026758),(51,106115153797167),(52,1117024664487215319),(53,4462635249165255837419295248351370),(60,19948973277228446670471174),(62,85837127663791151585116177),(79,14362869846),(80,130302598029450),(94,66498779238543056822231180),(97,711652313672310808),(132,14362787926),(135,7159938205905548295122350609023005),(141,968389381022015641),(155,122407096840672632358789126),(159,10604478619),(160,1026944424327389378),(169,8302007727251003113627),(196,131956832125014),(200,968361341193633816),(203,282270278373146871828672757766),(204,23757373539),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(211,14905419600110310195234),(212,873791246241448070),(213,873797843311214726),(220,107214464712872),(226,10847144907794660253702),(230,127005942538409),(235,127006680727726),(236,8855401009271242760281),(237,1035927981128999046),(244,37783396492999085485949016),(245,125732122414916735919767560),(248,109962371203209),(249,1040456322922242199),(252,1040455771153162409),(256,1342097980676988938),(259,12618009843415447429145),(265,25942769225122153660684405521167855167062856146970),(270,8412566576908987654312),(272,1121528813870096557),(275,1080943082922696735),(276,711652309847171095),(277,8707655931444491026493),(281,401447),(296,1441214007528095791),(297,14564114486),(299,123616834470152191827386402),(303,2271877479334687806636249575604240),(308,100617059377297),(315,963853889651286074),(320,7708172398804647232075067671666717),(326,11289668611578937106450),(327,11289920813158069854226),(328,11289920815357093109778),(330,12081062034),(332,52174511276858908223245567086349860904),(337,517249969341432039186687935647780430217282),(340,7895909108658951888924),(346,8458230325794783856397525666996250),(373,9187559539074112348340),(374,614054529363309102598229131288),(389,1121530462734917785),(390,1121523315305160857),(394,113650833504979999760326712),(416,19647258443769736931442730),(425,188022327369750),(433,126453501255711),(434,14794739153262386675778),(438,14832705692),(442,8892371089404491858087),(445,111832427540413526741770338),(446,1468229558448218118),(449,136355548954671),(454,1035945575462789254),(465,128452205653182433972502536),(466,132506990485703),(470,16711819465),(471,136903225057464),(472,132504641470601),(474,1049431081818857606),(476,181424519471114),(486,37782510941179011878084630),(489,1121520016703463627),(490,1026942225236975816),(491,1121528813870309581),(493,8744783628215627874498),(494,596757225045801650684908077250),(495,1121523862846480534),(496,132506789134513),(497,1558296054712647751),(498,127008022642834),(512,1026937277300359313),(513,132506252296390),(514,136905372827849),(519,9187564041576979701936),(520,3579064711049407315990),(528,209463475404888),(529,12470512453668838203410),(531,14363033811),(532,117661972979858),(533,14228807826),(534,14363025554),(540,1679505),(541,4612122915974116999197),(550,37783396443450693089165368),(554,136904701386921),(561,125358889951443),(592,8412692696941886718105),(595,34760011924706101771681818),(596,75264524642111065398108313),(598,8412728726838417309849),(600,9187505488733100589209),(601,75264524651099022461124785),(602,9150670557827942449320),(603,74960116241692341310070841),(604,132506655056022),(605,127005875364013),(608,29319845736436971480891418),(621,123315045737123898500644930),(626,68917073748281861346967709),(627,127008022642777),(628,1585329197751664657),(632,342314805648048134),(640,1621353595046060072),(641,1884387),(649,16711983320),(668,13872496542763753201752),(671,13282160193960348811304),(673,7158160953350030549130),(674,26106183779),(679,1080992019110232232),(680,1117020816129196200),(681,9150666051479267508390),(695,1639371844329504812),(698,124258572689581),(699,16108011567),(700,131957301805228),(704,213862528630830),(710,124829265238709666251997271),(712,75264524646614667106132162),(713,1585394076856623192),(727,13651113095329869389874),(737,36272091640008663909163026),(738,13724936101522781667380),(739,503638508511097501600358499547805483597858),(741,33853944717761840547381292),(742,16443408564),(758,14351864145614343323654),(759,126458200146054),(760,14499438098204019736582),(761,14647012050793696149510),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,309521584070576447955929595929),(767,13960323270),(768,235851754471504),(769,3547451),(770,37782916774058281973399612),(772,1080926589241925649),(773,98967590600762),(776,3350805),(779,3449113),(780,3514649),(781,3547417),(783,3416349),(784,3514653),(785,3547421),(786,3383583),(789,3514655),(790,3547423),(791,213860112490506),(792,33853944681719847509622818),(793,14794739135668052885538),(794,14499591248083033849922),(795,215511796072494),(796,4612122915974116933661),(798,224307889094702),(801,3350827),(802,1622091),(803,3186995),(804,3252531),(806,132502896558225),(807,37783211917454912755327005),(808,11843201539279130345503),(810,3449143),(812,3547447),(813,9039931532844889342146),(814,3383611),(815,3416379),(818,14020088512500852293692),(819,80273610948675),(825,3547457),(826,3187043),(827,7896026205551489368087),(828,3187015),(829,14647165200672710262850),(830,3219811),(831,14942313105852063088706),(832,15052993570294320398402),(833,14497276105),(834,1765467133854670854),(835,1085492868750647490),(836,1121523863517585588),(837,3689727158897085054986),(838,3285347),(839,132505581207753),(840,2711851),(841,1085495067505270953),(843,14905428604010761609222),(845,12765709898993713274909),(847,34760196396652087829258262),(848,3514711),(850,2842945),(851,2842911),(853,3514715),(856,711649014735487006),(860,940907276197746886020248076348),(861,4612172460519632535612),(862,1035908187906162790),(864,80273610948722),(865,1080944184179867760),(866,136355079839911),(867,9187559539074112315559),(870,3383655),(872,2271889873848535090615370251567138),(873,13318999627365622546498),(875,16174858385),(876,9187564043773922443440),(877,1819515829424324652),(879,11585118278274758623261),(880,1026919683100868776),(881,1035943925054292115),(882,1441187618846343197),(883,2332729673507802052770283804704802),(884,4612208486017445355549),(885,1670904189016703036),(886,3416435),(887,3449203),(891,123709823778905),(892,1085489020191482032),(895,14020088508101262188604),(896,2454431560583041301546289728946210),(899,3039579),(900,1121528812326486185),(902,3416445),(903,4464634531228745654297),(907,3383667),(908,1288115259294605334),(909,702640713217318928),(911,3579078226249758760989),(912,1585333595798167632),(916,125358889926854),(917,1288108661419532310),(920,828762948898070675),(929,684627416971264024),(930,132506252296263),(935,828762948831142057),(963,1950089428668399638),(964,11585046203638290464813),(973,8892199939423237120156),(980,9187564043225643098295),(981,7932924192900087103622),(983,819735405792378934),(985,80273610948666),(987,864771402066083904),(988,123617277192009961460531234),(989,4612172457219889520669),(990,1441218405574606873),(991,8486439123245878919314),(992,963869287847886934),(994,80273610948698),(996,1008886590141939808),(997,1035934029449519151),(999,792356585627828945952193339446),(1001,9187505493132019638466),(1003,127008022642771),(1005,616566985867709923647262564411),(1007,98967590600828),(1008,132505111232683),(1009,9187505493132019630274),(1012,1121523865061171369),(1013,9150548936995349192751),(1015,12618090910408166268950),(1016,12988048112296305287190),(1017,16443449524),(1018,15503802503),(1019,37783174906860530037088278),(1027,30831298194872739230449698),(1063,1441218405574606903),(1068,9150593984537166274607),(1069,14564352151),(1083,9150404801458388541468),(1124,1026942225639678146),(1125,1654985),(1126,16108011694),(1128,2629919),(1129,176473696845846),(1130,9150621011629736509529),(1131,11437373169657520209951),(1132,9150666047626010296409),(1133,1288079525166702614),(1134,127008761110663),(1135,3579082729848245256239),(1136,3449209),(1137,3088705),(1138,1445722008624889912),(1139,4464634540573453647920),(1140,1008859099196284955),(1142,11437445235497895346198),(1143,226512683671640),(1144,4464634536726706651192),(1145,126450682552347),(1146,1288061931101593622),(1147,3088695),(1148,2892091),(1149,1589803657770385434),(1150,8855473062466563088465),(1151,8855148803293056737310),(1152,1085495067303862445),(1153,1040432681274515591),(1154,126454441574447),(1155,1654855),(1156,100617260548153),(1157,74962256293719262832951494),(1158,127008895590550),(1159,1026940026280788162),(1160,13758980294),(1161,1622097),(1162,1080949679992873053),(1164,10551947485560669921311),(1165,8855139778499468304443),(1166,1704007),(1167,127558852468871),(1168,101167351095319),(1169,8412683683694915035271),(1170,15101116561),(1171,282280554095039643588122443794),(1172,118209782210714),(1173,11437526296992653131814),(1174,30831261152755906758393862),(1175,11806479192865622130736),(1176,972895731307430035),(1177,15235342503),(1178,1085492868750647495),(1179,16174669997),(1180,2629947),(1181,94907466065759236446699543),(1182,4611978784842518511658),(1183,132506990739681),(1184,2028478672963555933725056765018140),(1185,1044962122311065775),(1186,37783396492990289057349692),(1188,64684283546847403920375894),(1189,3579082731499056414794),(1190,3514721),(1191,2892097),(1192,176478126571600),(1193,3579082725447916797974),(1194,3121473),(1195,37783396492986988710199325),(1196,3383643),(1197,27506309415048039130251290),(1198,2842939),(1199,2580767),(1200,1116998273120706712),(1201,29319845686888028321480733),(1202,80273610948732),(1203,1116992773347090489),(1204,127008023118026),(1205,3579082729848245289008),(1206,3383607),(1207,4464634531777360658488),(1208,238048629981232),(1209,2629943),(1210,2398324453952576495638),(1211,2810167),(1212,3449175),(1213,2810143),(1214,3247018808625449877526),(1215,3383639),(1216,3088727),(1217,3209985700644520189978),(1218,1035937327380496551),(1219,1040432131183337622),(1220,9150593984536427307062),(1221,2892119),(1222,9150593972441799458873),(1223,14315123807345938333762),(1224,16107143215),(1225,118211795427475),(1226,14430003350),(1227,1085473625686343855),(1228,18136064262251954405949466),(1229,127005875372207),(1230,1085494516742807727),(1231,3416411),(1232,2842967),(1233,1049465169229701254),(1234,1121524408642306150),(1235,15503909072),(1236,12765664863547799822362),(1237,571983612963016482072044199967),(1238,1085494517078286505),(1239,136905573990457),(1240,16108011715),(1241,1843405),(1242,1044962120432017583),(1243,127005875364010),(1244,85766269542459),(1245,1035913683047817277),(1246,85769557909565),(1247,864741162073350208),(1248,105558955417664),(1249,1121523865128206516),(1250,15503745190),(1251,1085491216999882918),(1252,1035927981598785687),(1254,16443138194),(1255,106115154436265),(1256,1035914786183626779),(1257,16711983288),(1258,111830250545370408986271794),(1259,1080987070435475600),(1260,15033663581),(1261,131957301846188),(1262,1080987070167130256),(1263,15503851655),(1264,1441187618644942865),(1265,11437526291494759424041),(1266,3039553),(1267,14430109831),(1268,7084382987553988771984),(1269,209461327659064),(1270,4612208486566060326968),(1271,3039543),(1272,614471),(1273,2398346977999235465242),(1274,2028448957264014187361744988487686),(1275,2028404384168011861222355525255174),(1276,13872496542212319518776),(1277,13872496542762679066649),(1278,1116979576859156510),(1279,13959880839),(1280,13651153631026661179442),(1281,117570471175457090184601610),(1282,576930535424586147048366473271),(1283,96768768417927),(1284,2804242887868810346502),(1285,1116976274834137143),(1286,1445688469694529562),(1288,1085473625417785500),(1289,127008090284182),(1290,118208171557011),(1291,100615985512595),(1292,3121467),(1293,14020088509751603503133),(1294,1622155),(1295,11806461178466844139537),(1296,11744403495),(1297,7084261359569871495198),(1298,13651108582383788974135),(1299,15503909003),(1300,1008885487811026975),(1301,1008893187614048303),(1302,11745444009),(1303,8412728725739308417174),(1304,11585073225236054728730),(1305,1085473625686335657),(1306,96218610188433),(1307,127008090284179),(1308,132506722246705),(1309,132506252443864),(1310,1040455769877454919),(1311,1080959577744744497),(1312,1080943079768596527),(1313,1044962120431968425),(1314,1116998270905163831),(1315,15503851721),(1316,91819892490375),(1317,8412728725738905755798),(1318,123709488177302),(1319,4464580488581832179760),(1320,15503909066),(1321,7084252354570109820987),(1323,8412710711340798935190),(1325,96768768565387),(1326,8855301946026721869968),(1327,74962293209726508034818248),(1328,8412728726839155589314),(1329,118211594076295),(1330,132506990682288),(1331,9187505493132019597506),(1332,46528578015425499835378630977015398408),(1333,136904701657289),(1334,75264487744119319828267208),(1335,13872496542762007986201),(1336,13959913611),(1337,75264635363109006095352008),(1338,11745411211),(1339,8486326530506415587462),(1340,136904768684244),(1341,136347495702621),(1342,12618090910408166268998),(1343,819750799357165599),(1344,157786428899416),(1345,1288077324264357913),(1346,72846488431799447537066040),(1348,3394610777814538117142),(1349,84629271881429188815798289),(1350,1292566082363932698),(1351,1121520016703504534),(1352,1441220604597829661),(1354,123155772055610),(1355,1121528813870252208),(1356,3579064714900986707990),(1357,819690870403457078),(1358,132505110650929),(1359,931027632500442595834974445593),(1360,127008023134358),(1361,12765709902292852490266),(1362,1704011),(1363,3579082731499056414746),(1364,1562812850090295378),(1365,37783396492985339442855992),(1366,2066283061724846440470),(1367,1085494518957400233),(1368,29319698144468880494641177),(1369,37782916774043986845720624),(1370,4612172457769041354808),(1371,940940824221138442079116689468),(1372,16175079626),(1373,1589839395724034140),(1375,173179591688272),(1376,74960116147105199498666038),(1377,1117024664621359281),(1378,16175079622),(1379,118761685926023),(1380,13557612625),(1381,1121530462130856089),(1382,1693455172837998696),(1383,10470252679),(1384,13557227655),(1385,109413756493959),(1386,616567892894588977933727752392),(1387,132504708784326),(1388,8486331036855090659496),(1389,7489814993673575350352),(1390,1288077325875011610),(1391,824256049930616982),(1392,10588976081698453446681),(1393,950360688727310483),(1394,1020159311048953521966351392824),(1395,12765561280206010277917),(1396,1121530463808970968),(1397,1704075),(1398,663627),(1399,1704141),(1400,1026944424327315650),(1401,1080992019110232231),(1403,1121496924475826311),(1404,12765561280205473407007),(1405,614085967264501865862003212471),(1406,1974477),(1407,1085492868750573762),(1408,207262304403512),(1409,4464580488581832212536),(1410,106114683740217),(1411,132506990280809),(1412,116009685147786),(1413,127008090284242),(1414,1418702609883824188),(1415,1121528814205984976),(1416,118208171556999),(1417,4464634531777360658457),(1418,1121530462130938039),(1419,35063091961364546388115530),(1420,4888575730483018485642105547358234),(1421,100615380738099),(1422,828762948696940713),(1423,118761685434503),(1424,118761685434451),(1425,299616249518986732073845473305),(1426,37782510941183410327478320),(1427,1292583676697788442),(1428,37782510941179012280967216),(1430,972895731106177177),(1431,34758794281953104282992662),(1432,1941712),(1433,4021727996733640753158),(1434,14020088505352482938909),(1435,1035945575999668358),(1436,455617246170867498827846647839),(1437,940939013525403965817992208413),(1438,157784281153592),(1439,4464548965583463874585),(1440,136903694680181),(1441,123615100291544634567647238),(1442,114857140314784724117061689),(1444,63140865388219903148654454255768895554),(1445,13651113095330674655303),(1446,1441220608355999797),(1447,4464634531227604844569),(1448,118761685942470),(1449,14020966716625669070901),(1450,117269494144196338226946082),(1451,4611978784841981575194),(1452,4612208489316651565116),(1453,3579082729848245289016),(1454,122407096840658888262115334),(1455,391226835626205710920311881757),(1456,29319808829428677921341469),(1457,1040450275608019079),(1458,828762948495466634),(1459,247603725590029681966163705866),(1460,1040450275608092807),(1461,972895730300870791),(1462,1121502422705299632),(1463,4612172460518827057181),(1464,8560329705972183711912),(1465,100616455241874),(1466,1040432129304051847),(1467,127005875232903),(1468,238056683085872),(1469,9187505488733838868674),(1470,8412728729037172129949),(1471,1040450275608289415),(1472,9187564043226448634072),(1473,136905372664009),(1474,1040437628540108969),(1475,68917073725758914401157277),(1476,1121523865061171353),(1477,1441220604597854264),(1478,1441220604597854256),(1480,16443408573),(1481,1441187618846318617),(1482,1558357077607989274),(1483,2329486767356351424437063343924869841002446768916767563810),(1484,1085497816351367338),(1485,176478126538832),(1486,1288059732078313497),(1487,235851754438736),(1488,1585320400987488281),(1489,127558852821207),(1490,869296444452053046),(1492,13651153631026661310546),(1493,1121515068766748853),(1494,7969961822627082592394),(1496,1414215499172503594),(1497,1035883995898511447),(1498,114852565094406981989965883),(1499,132502896590993),(1500,57491443520133415535762473393254907910),(1501,13624541359),(1502,87421510426771),(1503,1035927981598785670),(1504,1035927981598531718),(1505,130303940485293),(1506,9150670557827942441133),(1507,2398346977998698528794),(1508,8264825944946160115767),(1509,67707778714526292569571424),(1510,873796744135131270),(1511,125358755201159),(1512,8855477610054374056080),(1513,1040432681274695830),(1514,132504104591530),(1515,873794544776331398),(1516,195),(1517,125358755274887),(1518,72846045570359781437407376),(1519,164714113796514690470278985388312387207174),(1520,1441187618846277661),(1521,118211795402887),(1523,127008761372838),(1524,8523413693779313803398),(1525,8486326528305781686406),(1526,1121523862913589427),(1527,111829918476942290041921591),(1528,6789212565475876470904),(1529,11437499272096421175334),(1530,15369691238),(1531,127558852731046),(1532,614085967264501865862002835606),(1533,11806479192865622056977),(1534,86871083286575),(1536,7158165463547197513866),(1537,1008893737973841936),(1538,1121528813870399654),(1539,1085493968396435590),(1540,8597218683922435883142),(1541,616563056637809104818122801336),(1542,1035947225669755014),(1543,968374537145409671),(1544,12617969311018801094687),(1545,1080950782457413659),(1546,1585335794821431325),(1547,131954280759343),(1548,11031450212346624032774),(1549,797233348962942992),(1550,98967590600818),(1551,69520060747404500412448832),(1552,824254949143756935),(1553,8412526042313250930856),(1555,810742502202261534),(1556,864790096045736000),(1557,37783396492986989851140125),(1558,37783396492986990186684445),(1559,4464634536726975152184),(1561,11745468582),(1562,10469777501),(1563,51133398073373),(1564,9150287705671201398812),(1565,1116976276981891161),(1566,1008892084679827514),(1567,7932924197847889428614),(1568,12987070842172886155325),(1569,4612122917624928157722),(1570,68916704768357243050016915),(1571,569488992394374353920775962668),(1572,79172958330896),(1573,127005338452103),(1574,96768768532615),(1575,8892141388779454971934),(1576,129757808771242),(1577,16711868617),(1578,1121528814205984944),(1579,1121528812326559913),(1580,1121523865061089449),(1581,238056146214968),(1582,1117024664621359272),(1583,86867928915998),(1584,1121523315976298665),(1585,131951998918686),(1586,15101149329),(1587,1121502422369714342),(1588,1116976276444995642),(1589,9150548930945954291766),(1590,104576326562183576145059869),(1591,118761685573767),(1592,1121523865061171383),(1593,1008923974476701785),(1594,1117015863091470423),(1595,34760196392146838867107869),(1596,5829855740962542395422),(1598,8597218681173656813736),(1599,1117015867252736089),(1600,1103483076057931942),(1601,6752183951195412414550),(1602,1008889887065841751),(1603,12081062039),(1604,101167352152230),(1605,11812593837),(1606,7121294485151041167390),(1607,1288112512663248927),(1608,15637799081),(1610,1121522216330772632),(1611,896308694488260742),(1612,128106460790951),(1613,130305752432815),(1617,69520208325863988520140968),(1618,16175112368),(1619,75264635363083714307678375),(1620,62871484833978003927744538),(1622,11812519982),(1623,58639691477383589835980938),(1624,7158160955549053804682),(1625,1121523863249158325),(1627,114852565094406981989916701),(1628,68915929865478614002499718),(1629,1026926829993599151),(1631,1026919682966642856),(1632,15436791947),(1633,12618581870388051640342),(1634,103916131229862),(1635,106113543323744),(1636,1441187618644893713),(1637,594278926709731764407953981584),(1638,864744461010952256),(1639,96768768712870),(1640,1085473625417834557),(1642,68915892985504014513070252),(1643,1085482419765870744),(1644,968375087236792473),(1645,13651113095330339184727),(1646,2535600816705940878192147867844633),(1648,124806650757288),(1649,74962256293718160435437736),(1651,8412526040113757872262),(1652,131949516464240),(1653,85770296508509),(1654,9150404784419448447030),(1656,1585329197751697425),(1657,65591568229887283272237190),(1658,100617126535303),(1659,103367622207080622914215958),(1660,100617126535337),(1661,968375087236792467),(1662,1040432681274720431),(1663,132506722246832),(1666,126454441320478),(1667,136904768422068),(1669,9187577554575019221164),(1670,11437499272096421175318),(1671,1441187618577784849),(1672,810742502202212376),(1673,1026919682631098536),(1674,828762948898177171),(1675,85765866643483),(1676,75264524642109965081100456),(1677,3039519),(1678,1035908187906162735),(1679,8486322025807343845510),(1680,963853886832238615),(1681,126454038126616),(1682,15435776047),(1683,15435972655),(1684,1008905284121591904),(1685,10551947470167238500377),(1686,711654509138894875),(1687,702611573541429275),(1688,963857191876902935),(1689,963870386016215063),(1690,1035926881885814886),(1691,86871082745903),(1692,86869069389841),(1693,86871083204655),(1694,1116979578671136815),(1695,132506721845393),(1696,11437373169657520111647),(1697,10551803352778528759833),(1698,87421510426759),(1699,1441187618913443865),(1700,94911671369464737698267180),(1701,126458870366255),(1702,11812552750),(1703,963857191340261423),(1704,1425511),(1705,4612208486566060318776),(1706,828762947891437703),(1707,10847144907794660253719),(1708,12766061180315008196639),(1709,70427898814747242390536340),(1710,15906660560),(1711,12987070839973862924305),(1712,117570471193471488694116358),(1714,1121530463808970936),(1715,132505111470256),(1716,1121530462734844057),(1717,14020088509750865256508),(1718,11745443889),(1719,596755105625115100309247983672),(1720,15436054575),(1721,1085473625216540847),(1722,10671538203),(1723,10670530583),(1724,48059413533649632317866039),(1725,34155733486830477442940945),(1726,96218878656657),(1727,13024194045784655093786),(1728,12765583798204147130397),(1729,27381252195),(1730,11843327642267988451354),(1732,95119165497390),(1733,79173159084063),(1734,616566985905080865382121210050),(1736,132506721984657),(1738,1085473625686343726),(1739,1585333595798208599),(1740,1425521),(1741,1121523314097201318),(1743,7084234324780115484736),(1745,37783175050993312446734358),(1746,131951596265496),(1748,127005875322926),(1749,824254950418989206),(1750,79172487995423),(1751,1121530462130839705),(1752,1744450650320982378149293051691014),(1753,12618550336945597931607),(1754,9150404794861318774800),(1755,7158165463545855164550),(1756,79171347521552),(1757,1080949679992332315),(1758,79170877382687),(1759,86742604520875811462660118),(1761,36573585126071831024336951),(1762,616566985867858542433153802270),(1764,126045754268443157000052765),(1765,4612095881731566329887),(1766,206716307021912),(1767,1121528813870317752),(1768,963870381855465495),(1769,15571148995),(1770,10604470407),(1771,819705163584626715),(1772,118477903405421912725274630),(1773,126454440779806),(1774,113643491624268673533354039),(1775,1121515068766724249),(1776,1080962878159519856),(1777,111829881506892948957519927),(1778,132506990280849),(1779,203963769520176),(1780,126456723521600),(1781,126456722620463),(1782,7084252339178893434944),(1784,1080990364205138054),(1785,1080944184179867695),(1786,131956428505135),(1787,1080950781652107311),(1788,16108003375),(1790,98967590600794),(1791,136347495161883),(1792,1116976276981882938),(1793,1116976278793887833),(1794,1116978477548707933),(1795,963853891463290969),(1796,8892393589807691038872),(1797,8486186877131357364311),(1798,103916198355110),(1800,4340891272430838562644104739750034),(1801,616568194535689516738900566168),(1802,869298643206905946),(1804,1544784703926820886),(1805,34759975017706603835285526),(1806,8854941611871070511126),(1807,1035881246515453999),(1809,15504007383),(1813,8321753115),(1814,1022435325195247754),(1815,869295345544593565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360651,get4 s2360651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37da438c0731891 0x120c06148cf8afa 0x27f45af878c8187 0x1d62475c7a70ec6) (w 0x222445d877b19ba 0xde4562491793a2 0x1cac314897908be 0x106c3748760928f)) (q (w 0x33c698873d0ea2 0x233c4758871128e 0x23ae2af853490e3 0x353c06188711a75) (w 0x5f40c281831a7a 0x28a2061c7eb10b2 0x12cc62a47eb80ce 0xa142b488971132))) (q (q (w 0x1b7c59a857f0afa 0x16cc301870b0bba 0x2b9c37486ad12b2 0x1ddc44189d90836) (w 0x226c44f82f902c6 0x1e62259c067104a 0x12ce03384b30fd6 0x106c46d86a715cd)) (q (w 0x33c44189d9104a 0x5e43cc87530eee 0x30c259816d02fe 0x12ce033889b10e6) (w 0x1e842a085910f51 0x1fae17c89d30f26 0x164415580151c21 0x35942a087a90d12)))) (q (q (q (w 0x241422a87eb044e 0xbe44e9822d0afa 0x5c40618183030a 0x31a441040c38966) (w 0x12ce59d888a844f 0x1e0a2c8c57d1179 0x13643b546898256 0xd4c42647a99046)) (q (w 0x1dec095888886a7 0x30c4e780548fd7 0x22642bd8896909b 0x21c62bd8bb290b3) (w 0x23043be8cb71059 0x1ad43868871117a 0x38724a3c9d909e6 0x21c43d0875b019e))) (q (q (w 0x62463f894702c6 0x11ec412487190b2 0x251c0c449cb9042 0x251c23d8188928f) (w 0x251e61687768313 0x21cc44d8883104a 0x21c40ba8189113e 0x22fc2bd88b88313)) (q (w 0x26da0c4c18910e3 0x7442a988738ac2 0x30c02a81890aa7 0x1fbc4114189909a) (w 0x16d429c86fb12fe 0x20b44158d310906 0x1d244108833105e 0x245c43c45399062))))) (q (q (q (q (w 0x20862bd88b70f3e 0x197c4cf870d0965 0x1e843be8a830c4e 0x230443d875b1826) (w 0x21c429c8821117a 0x6240b8818302fa 0x6242a980548313 0x38320c4c84d0186)) (q (w 0x266c02a44b383a2 0x32945e18c228a73 0x265c13782ef096a 0x30c0c480551466) (w 0x154c4ce80548aa7 0x17ba2a9c1890186 0x9140e782430aba 0x30c02a834b096a))) (q (q (w 0x6242a983491422 0xcd419b8cd49043 0x12cc1a58ca51042 0x154c1a480c300aa) (w 0xec401f40c38312 0xd262ad82428313 0xec644f847b1101 0x12ce1ad836b15f5)) (q (w 0x1e7c4e8893b11e9 0x154e3bd882b02e2 0x305447e817f11a9 0x1dec2a9889716de) (w 0x30e43bb45539056 0x20b42bd882a9043 0x15a41db8566909b 0xc6c2a984c503fa)))) (q (q (q (w 0x18b43018959129a 0x17a438a870b0e26 0x1fac2da832d09b2 0x15ec45b877b1112) (w 0xee22a9c84d0a06 0x83410083c70d22 0x54418d84c50096 0x1c2c311860312b2)) (q (w 0x136409585e90e2a 0x1df4196857f1116 0x21342a98ce9116a 0x22062bd88ba8aa7) (w 0x154e2a989179182 0x17f41618a2f112d 0x1ba426c8241082e 0x16d419682030aea))) (q (q (w 0x1dec69a87591112 0xb4445b88a31056 0x28bc44c493b8a06 0x90420b85fd0586) (w 0x80c2ba86e909b2 0x26761308c8a8bfb 0xbbc19e8c1f1275 0x17f249dc2f505ee)) (q (w 0x3784445832d04c2 0x33a4416877d0eb6 0x24ec2bd88bd114e 0xbbc16880c3119a) (w 0x140c2a982f505ee 0x6bc3a742ef922e 0xcdc130834e85ef 0xcde26781e884c3)))))) (q (q (q (q (q (w 0x225c46a85539112 0x5d42fec57b116e 0x15ec69a474f82fa 0x1d3e3a782ee9277) (w 0x179400f806f1665 0x256438688db15f2 0x1acc35a841f0c5a 0x4d42798aa70d7e)) (q (w 0x1cd43d0888b099e 0x58c0ba889911b2 0x1f4445e817d02f2 0xbbc3a78ce9105a) (w 0x58c51542ef922e 0x21c23a7c17d02f2 0x388c03442ef85de 0x5c40c28df693a3))) (q (q (w 0x48418c4a0f9132 0xbba52ac32d1467 0x2c82177c0c313a2 0x19c44f49d188ea) (w 0x1f2c02a47fd8ffa 0x352c0c289048f97 0x1f2e02a80670f96 0x1fea482c57f1a69)) (q (w 0x269a52cc8b90afe 0x1f5c3744a878812 0x226c3bb85b51106 0x3fc0b888250ffa) (w 0x15403387cb0186 0x2a843168c8e9527 0x1ba433284170e2a 0x16d4196888313b2)))) (q (q (q (w 0x1ff43cc889b0eee 0x1ff602a8067104a 0x1ff255ec4d9196d 0x1f2c0618a93150e) (w 0x154033874f05de 0x19c543889c8e9f 0x1f2c061874f0ff6 0xbd43cd40c385de)) (q (w 0xd2425a42f5835e 0xbbc061826f05ea 0x15cc7178c2285eb 0x273c25a8ca505ea) (w 0x266c17780c304de 0x30e17780c304de 0x3782177cb1d15b1 0x11ec44c42f59276))) (q (q (w 0x20c21a4c8bf10f6 0x345c3cb44b59396 0xd7c259474f9a5a 0x17c12144b386ce) (w 0x210c2bd88448f37 0xfa411289da8f97 0x8141de824318a2 0x30d44dc8b5a8ff7)) (q (w 0x5743d582d10276 0x22ea3d5c0ff16ca 0x2cfa2fec57b0bfa 0x1d6c4458327099e) (w 0x21343e585fd1182 0xfa22fec0c309da 0x3cc64147fd80be 0x22ec2a988b69397))))) (q (q (q (q (w 0x10846b545538af6 0xc9c4458421899e 0x1f2c2a988c119d2 0x2dca2a9c0c3109a) (w 0x4a549c2cf015a 0xddc66c857505e2 0x228c6418993015a 0x140c2bd87fb06fe)) (q (w 0x71c23884ed0966 0x3cc23a846f1526 0x154c23d809f0bfa 0x1e8257ac8cd0186) (w 0x130c055813502ba 0x1c2c3fd89590d86 0xc9c44584cf1ad6 0x2114460882d19d2))) (q (q (w 0x3cc237841715ea 0x154c23a847b013e 0x154e2fe80c3119a 0x2f5a2fec4d10d3d) (w 0x3cc4a44af597b2 0x11ec237809e9293 0x25243a14afb88ea 0x10d434549498146)) (q (w 0x1d0a21ac4c50986 0x256447749cb9396 0xedc4ad84c706f2 0x238418a48ef8bde) (w 0xc5635f86b70ce6 0x13dc2c7858b149d 0x41c1894315862a 0x272c6db81a90356)))) (q (q (q (w 0x20ea0d4c4570966 0x9246bf458b9bda 0x7c0288bde9397 0x238446d84c50bb2) (w 0xc8c190862d12b2 0x2cfc35f86b30d6e 0x293e174813509e6 0xc7426385a90a4d)) (q (w 0xfac0fe83b706f2 0x8cc1f7824307d2 0x25341a384f70492 0x19cc30189590d9a) (w 0x176438286fb0e06 0x16e430d8a688467 0xfec27b88f10d7e 0x183c2fc806f0076))) (q (q (w 0xd9434086950c0e 0x14f429d867b0c6a 0x4d446d801f0466 0x293c26584cd05d2) (w 0x128434183768077 0x21c2119c993002a 0x15fc3f643fb8aa6 0xf601e80888a4f)) (q (w 0x1e7a293c5271111 0x2fac45d80ff1b96 0x15fc421882b00aa 0x30c02a8cc10aa7) (w 0x4d447745a9801a 0x181e1738cc88b73 0xef41f48b990acd 0x140c2d48695840a))))))) (q (q (q (q (q (q (w 0x15fc41545a987f6 0x1fb61358cf88d9b 0x1082478c47b1c3d 0x22ec534c5b5064e) (w 0x210c41588b7163b 0x2bea595c0550afe 0x15fc35e80f90dc6 0x16a4478809f1656)) (q (w 0x2592371c0c300aa 0x1edc3d986c114d2 0x29f428d85d291e3 0x1acc35b897f11c2) (w 0x20cc2da84cf09e6 0x29a623d882b105e 0x4d438b89fd0b55 0x2cae2798aa70d66))) (q (q (w 0x317a564c3b71591 0x148459585b98b72 0x16e42794b2b8836 0x2cac53e897f0d66) (w 0x29a423d88f1142e 0x30c04f841b0b52 0x16e458e88428b73 0x30c04f8a6908f6)) (q (w 0x17ac1e284f08b73 0x1c3446d80db15f2 0x1ad43d1862d12b2 0x13cc50b86bf0d66) (w 0x1f5446284cf064e 0x22c53485b9108e 0x16a404f847b11e2 0xb441bd44f18186)))) (q (q (q (w 0xdee2e985d70a2e 0x1acc35b871711c2 0x133c2da84f30b73 0x20ac4178833163b) (w 0x7c0288db09657 0x21b457c8a4f11b6 0x16d44fe884b0fba 0x115c15b8a170b72)) (q (w 0x1afc31680f90116 0x23846e686b312b2 0x22ea2dcc4f30d6e 0x1c342dc8843176a) (w 0x3e459584f30d6a 0x8cc3438aee8b73 0x160c01d87611326 0x1f7445988b10116))) (q (q (w 0x311c2ec403b90da 0x1d8418c82e90646 0xeec26382330b4e 0xfa443688b3076e) (w 0x1acc27b837b07de 0x197c4cf86ed11c2 0xec31386290c4a 0x212c50b8c5f026a)) (q (w 0x134426684cf1176 0x2cac27684b30b72 0x359a1bdc0f90186 0x1d744c982330d0e) (w 0xc9c2678249167e 0x211c45588c5164a 0x12cc0618b2b06f6 0x6a41fd80f909da))))) (q (q (q (q (w 0x30c27686e30b52 0x15cc2cf437b89e2 0x24d4178860b04ca 0x354a259c8291c02) (w 0x30a22cfc4cf0b6a 0x1d2c17882330aea 0x240411945759082 0x22cc70182f10fbe)) (q (w 0xb4424785750b3e 0x1ae22bac5030186 0x307433582650e1a 0x133c19382f10686) (w 0x22ac462875d126a 0xfec0618575108e 0x3e423a8471091e 0x71c36284b305a2))) (q (q (w 0x10940568a9319f6 0xdec23a8afb08e2 0x30c27881a901f2 0xfec37185a909da) (w 0x140c34a87c486f7 0xfec69280550967 0x9ac0e3824089e3 0x167e2b98bc48aeb)) (q (w 0x16a614987ed0dc1 0x110c08e8173007d 0x2bc0e3842706de 0x276405b85a9058e) (w 0xba43a880e516b2 0x16d41938aab05a2 0x221c41d84ed1122 0x27c23d888d1046)))) (q (q (q (w 0x349402a84f10b3e 0xfe1bd80c307f6 0xb2a057c4b307f5 0x221c55582d10b52) (w 0x2244193888d01f2 0x297a221c83b1046 0x264c11989350ae2 0x11d461d84710d06)) (q (w 0x2bc07c859f0886 0xfec061803f0a4e 0x1d7201fc37b110e 0x251201ec737007a) (w 0x2b457140af864e 0xdee34383ea8467 0xe9e1d383ab0239 0x1f121d5c24f0e65))) (q (q (w 0x106c621444391e2 0x149c2a980548967 0x1a5466080c3001a 0x212a278c50307f6) (w 0x249a259c8470966 0xc6418d82e70412 0x1afc33986030686 0x13cc4a2850b0b82)) (q (w 0x2c9419384cf0842 0x231420d88ee8a4f 0x47c53484b30a4e 0x25ba259c09f0116) (w 0x208c2da83271212 0x154e41d888d1122 0x28c05482b70966 0xfc06184f10886)))))) (q (q (q (q (q (w 0x211c58e884a8967 0x149c59545a99086 0xc8c6234527856e 0x1ef42eb85d9099a) (w 0x1d844708669149e 0xec17886290c4a 0xb440e381470026 0xb2c167813f0f4e)) (q (w 0x15fc02a859f0f56 0x1f7443688c51066 0x149c45888bb1166 0x5408f83fb0b52) (w 0x28c25980a90116 0xfc06184f10886 0x110c05480a30aa6 0x4e278803f0186))) (q (q (w 0x252457d80ab0351 0x4c23d848f013e 0xfc27680c309e2 0xee19689448027) (w 0xe3201fcc5b0d7d 0x103457540a3874e 0x6a60098a58827f 0x5c1d3c9291981)) (q (w 0x2e52221ca170026 0x12ce43f85ef0836 0x6a42818695002d 0x12ca0d4c01307f6) (w 0xbb2259c1350d56 0x2a9c10a81e308fa 0x2e345a985eb0686 0x1e9409a8327099e)))) (q (q (q (w 0x12cc3388713118e 0xadc43f841b1062 0x30c42484430f4a 0xbb6009888f1186) (w 0x198c1a18b1b0631 0x274427944b38ce2 0x1aac4a684f18986 0x231c19384cf0966)) (q (w 0xbb407c8831026a 0x30c42484430f4a 0x6a6009888f0352 0x572176c1650285) (w 0x28345f0444381f6 0x2f8c2158a628a07 0x3114517442b800e 0x11aa293ca4d002a))) (q (q (w 0x28fa2a9c35f06b6 0xfa22d4c2490486 0x166a1e9c37707a6 0x2f9a2dcc50f0a22) (w 0xe1451b8bad0342 0x7360fc81cc8d2b 0x16aa0fcc9eb0bcd 0xeec53046b993ca)) (q (w 0x15c453046c586ba 0x25a42018a5f06b6 0x126651d84990d8a 0x1a52114c2290ced) (w 0x279c4b48677877a 0x1b8e47b8d0c8dc3 0x1eae19985b513d9 0x176c16885b313d9))))) (q (q (q (q (w 0xe1c5b547bd8bc2 0x6c418789d290ff 0xd6449648ef836e 0x23de522880091e3) (w 0x130a344c6891121 0x236c3538901826a 0x24d635584b2925b 0x234e6a380cd11a5)) (q (w 0x16842a68573184d 0x9d46fe49498b46 0xf6437c427584f6 0xf662a68dfc84f7) (w 0x2df237cc54d18b1 0x97439949d1871e 0x28362898a7293d7 0x211251fc2e30be9))) (q (q (w 0x259c1a3491b9236 0x293e6268b62948b 0x366a52cc0091971 0x74c29a4a638392) (w 0x8147164a698716 0x2af450c86de94e7 0xc6450c86649527 0x303c07c819c9433)) (q (w 0xa144f94abd859e 0x7445e982cf05a2 0x2b8e316815a93e7 0x1fa24e3c9c700a9) (w 0xc0c5d54b1b8a9a 0xc244e18b1a963b 0x1e2a4e1c1af0a9a 0x1db2114cd330452)))) (q (q (q (w 0x9bc02a4b1b82ca 0x25ee4bd84609657 0x2d1e3bd832d1055 0x2b9a5accca315b1) (w 0xc0c6114b5b92ba 0x236c69743098612 0x12343404b5f82b6 0xabc1874487890e)) (q (w 0x2d8e267888c861f 0xd1412882490a71 0xbcc64085de84a3 0x2dae07c89308a73) (w 0x2e3e4178b8d1189 0x196a58fc101163d 0x196e2f085df0a96 0x1cda5cac205136d))) (q (q (w 0x31c2fc4b9984ba 0x2eb60fa82f6974f 0x2ebe1798c811ac9 0x2ece002800d0209) (w 0x276219809d13e9 0x10ce21f808f13e9 0x27d65878225152d 0x31525cdcb9b13c1)) (q (w 0x23c0ad4bb58ae6 0x1b02047c0c70222 0x38c3604bc38276 0x15f43fc40e981d2) (w 0xc1c1808c1c978b 0xc1e63880c28603 0x12fa5efc2f11839 0x1fbc41d4be3899e)))))))) (q (q (q (q (q (q (q (w 0x2ffe08087b697cb 0x29ba609c0131091 0x307e67b85b51302 0x133c41e84d91635) (w 0x1a744cf84be9637 0x14d60e885348d3b 0x1eda612c5b514dd 0x260a618c0fd01ee)) (q (w 0x25dc22f4c45850e 0x312620d84c6988f 0x1fca353c6a7098d 0x24dc52c47f3835e) (w 0x316e326805498b3 0xfa404480590141 0x2862028afe80b3 0x15257fc2871059))) (q (q (w 0x15046e94c69848e 0x1d2c068880098e3 0x85c107831a98f7 0x23de4b388f69903) (w 0xb02641c2871331 0x9542fd4c93850e 0x327e2a585a2993b 0x1c6638c8b5f1045)) (q (w 0x2d7e00380fb16e5 0xc72650c0cd12e9 0x1a441004a219442 0x15c1e183b98772) (w 0xc6448084c70416 0x1bc430186ab063a 0x82e09a85b10de6 0x13ca348c2031af9)))) (q (q (q (w 0x9c46f24ca3899e 0xab61568cb29957 0x178255dcabb1945 0x1312187c5db061e) (w 0x79c36845db89a2 0x16562ca824283cf 0x166c124853711cd 0xb7c61746d18b42)) (q (w 0x1a36346864a91cf 0x32ce23b84790d01 0x2a7e33486fb153d 0x11f427b898b0fdd) (w 0x204c2bd88109317 0x140e1928502996b 0x27da2edc12b0bb5 0x79400d82110542))) (q (q (w 0x44c1a3808f0222 0x95412c8a3e811f 0x263a0f2c3450686 0x130a108c3f307ee) (w 0x23c1a142a19642 0x3e408086c2811f 0x2b8620d8ae0947f 0x1a7653e841b0d39)) (q (w 0x29f422f8dd10f2d 0x20c416d881a9643 0x222c09a882c996f 0xb441a7898c9973) (w 0x33264af8a54997b 0x117c669c9771a19 0x29c402d8c7c99ab 0x6bc1798b65074e))))) (q (q (q (q (w 0x29c62b283e8874f 0x326466ec56507d9 0x337e5388599048a 0x31f4672cc9907d5) (w 0x15041d38cdf048e 0x3444c54c7d835e 0x208c4128749105e 0x153e1d9854e99bf)) (q (w 0x33be17585dd035e 0x117c23084310845 0x10c62b880a08847 0x4d45448ac912a5) (w 0x33e6486887c9593 0xc840d34d01818a 0x31406e8cf89a07 0x5e439b4d099156))) (q (q (w 0x9cc13c8c1c9a4b 0x34be0e8881484f3 0x34ea273c0c509cd 0xbc46fe4d3382e2) (w 0x35a40824d3b85f6 0x25546b541058936 0x2f9441c4955868a 0x10340444be5908e)) (q (w 0xfac27d89d68113 0x34f60ec889889f7 0x1e62082c1050bbd 0x119c1c64d4f98be) (w 0x274c17f8c949ac7 0x359e1378ca4992b 0x35f620d84cf1259 0x117a6bfcc7110c5)))) (q (q (q (w 0x363e23e8d8781a2 0x33026c9cc990b45 0x2f6407f8cb1172a 0x3034225890e972b) (w 0x2f641d383070bba 0xbe45b2800513a6 0x33cc27d4cb18186 0x314c6044cf3822e)) (q (w 0x9b4679830714da 0x366e061802f03a2 0xb341658bd30d8d 0xbaa363c0c305f2) (w 0xd3c7068ca70566 0x367606182f91336 0x243a658c0ff1961 0x30241ae8307181a))) (q (q (w 0x30c17c89d30bde 0xc1c67d8d9a860f 0x8fc17585c91962 0xbc16281d1194e) (w 0xbae06182f913a6 0x33cc3fe81711995 0x13ec0188385033a 0xecc4e28117048e)) (q (w 0x14e415585dd19de 0xbac6338c89014a 0x367413680c305f2 0x24441f642eb8d8e) (w 0x19c6cc8a0e860f 0x332447a46c780aa 0x2c018890e8ffb 0x273458a8105094a)))))) (q (q (q (q (q (w 0x29406182f913a6 0xbae17586c6820b 0xfaa363c41b1259 0x28aa487cb5f1ac6) (w 0x9f42cc890f020a 0x152c6438cc516da 0x27346b28b150bba 0xbe463382cd014a)) (q (w 0x19e17580c300ce 0xf7c6b285990f7d 0xbe416282930556 0x1a1c5988b0e820b) (w 0xbbc6bf8d650b92 0xbe44e98583020a 0xacc6b28ad8820b 0xbe40828b6d054e))) (q (q (w 0xbc1108ce6820b 0x2d62017c2cb15b2 0x2db40178bf10442 0xbe17c89d30b9e) (w 0x274c0178273001d 0x19c061810505f2 0xfaa017c2eb00aa 0x270c0614067930a)) (q (w 0x35aa017c2eb005e 0xbe406141058b4e 0x358c66b83ea854f 0x152c1d38b15022e) (w 0xacc19a81cf0596 0x265c6628d73055a 0x30c13782a71336 0xa9c4cb8ca5043a)))) (q (q (q (w 0xbac01789cf04de 0x30e2948af2805f 0xb1a08bc101179d 0x87607781cb05f6) (w 0x103a153c1cb00cd 0xbc439842ab86e2 0xace2dc8a5e855b 0x1b82162cc710951)) (q (w 0x102424c42eb8aa6 0x6e60dc8a5885df 0x11ba0cac19516cd 0xd7c32d40ad815a) (w 0x79e28381e685f3 0x2c8204ec3570139 0x144c536433588ae 0xe9e285843486e3))) (q (q (w 0x4a207c33f172d 0x29405640138b9e 0x10d62a086d8815b 0x1e2a24cc47b185d) (w 0x147c1be44a99446 0x232c1ed83e886fb 0x147e095877687b7 0x1e92294cd050f41)) (q (w 0x30a2a5c79713aa 0x31c421a40c38752 0x9345a986328753 0x381c2678750849b) (w 0x115c27b84f508fa 0x1d440668808886b 0x1d844fd88188b33 0x20c2319c89f118e))))) (q (q (q (q (w 0x30ba32dc74905d2 0x2ca43c746d9891e 0x1b863cb878d0f4e 0x1e92398c1ed15bd) (w 0x32dc3ff47bf8952 0x211416d88be921f 0xb6c5c549119026 0x1e8412e871c930b)) (q (w 0x1b8637089cf8f1e 0x20ca4eac1c91469 0x283e4dc876b0666 0x288e3b08a9f1181) (w 0x1b3a515c3271565 0x29d45e646cf8cf2 0x28d65e98cfd03a2 0x91a47dc8fb09e9))) (q (q (w 0x25dc2304a598aca 0x10246c649778582 0xa144c34a5f8a82 0x3144112828294db) (w 0x1cc41414a2d945a 0xbc0438a2d0406 0x296c019819c945b 0x50a52dc243048a)) (q (w 0x27742144ab38156 0x2acc214c0ab02ca 0xe1c4d88a5b010e 0x91c53880ab1be2) (w 0x2ace0558df10066 0x33045df80ff1459 0x1402d8aeb077a 0x2ac4d88a5b1566)))) (q (q (q (w 0x13ec23884289363 0x3f4216442982c2 0xef46f881430852 0x2ac4d883eb07da) (w 0xa1c4624429919a 0x13ee18d831d064e 0x2e22516cceb1189 0x23241ee4a5b8962)) (q (w 0xbc08443dd8892 0x9ac384409f813e 0x67e53a819e8893 0x17ac5a982150be9) (w 0x1c261a2834303c6 0xc5c02982090329 0x40ca4ab38632 0xa7c2858299124e))) (q (q (w 0x1cfc17487a48003 0x84e1cc8212853f 0x25021bdc37f06f5 0x12c5044927879e) (w 0x544262841f078e 0x188435586ef0b62 0x198c33085230386 0x34b419686df1332)) (q (w 0x177c168878d050e 0x2e1c22787630f2e 0x1e9c3d18b8306ee 0x2bbc53384fd0992) (w 0x1e143c9879d0f16 0x313c4a441c38f3e 0xfa41dd8c0a9283 0x1e4c3ce894105e6))))))) (q (q (q (q (q (q (w 0x70e3cf8d510386 0x25063c78a910ec5 0xf762a083dd1701 0x1e54128858d0cd1) (w 0x132423a849b1192 0xbc3c783330f2e 0x1e8c3d38b7d0ec6 0x1e743c983dd0f42)) (q (w 0x19a46e4866a8b1b 0x1e3464482d11282 0x15f402a81d10a72 0x1e843d1802f0ec6) (w 0x2df43cb83dd0b1a 0x16363ce87930f4e 0x1e3c39f82e91281 0x15412789569193))) (q (q (w 0x3cc0c08bd30e3a 0xa324a0c02f0f1e 0x16ac04d81990d1a 0x106c2a58c2b0986) (w 0x1e5204dc7a50f2e 0xb44171809b1282 0x256415b85150f2e 0x1e94332870b0e2e)) (q (w 0xd0c017878f0666 0x199438a86731192 0xbc3c7833313fa 0x1e8c3d287a70ec6) (w 0x1e4c5be84c90b1a 0x3394122409b8f3a 0x5044b48426851b 0x2c2a1eac44507aa)))) (q (q (q (w 0x257451844278936 0xcb46968ae70a97 0x109c3ca841b0f1a 0xa1c54944278ec6) (w 0x1e94346c78d0b1b 0x1e5c26483d5084e 0x1e8c3c58b7d0ec6 0x1e743c987a70136)) (q (w 0xf5620d870e8137 0x1e9c3cb868d0f15 0x1e4c3d28b7d0ec6 0x1542213c7a30f3a) (w 0x255c1248cff0fda 0x15fc2bd80550f42 0x1e94213802f0f1e 0x2df43b187a70f2e))) (q (q (w 0x1e7c3d1879d0f26 0xbfc6b444278136 0x1fb604d85288d1b 0x109c04d84090385) (w 0x15ec4f5409b8fda 0x48c696876a8387 0x56a213cd171046 0x232620d87ed964e)) (q (w 0x28c24a0c483153d 0x189c32f8d0d160a 0x20ea4a4c6290caa 0x20224ccc75105b2) (w 0x120c39f49eb9bae 0x11d46514adf8f4a 0xa1c4a1876895e7 0x2c162d58a0109fe))))) (q (q (q (q (w 0x1dec02a83851369 0x1db24dac57b0afa 0xb7c1748769005e 0x1fbc4d08ae6962b) (w 0x2c5439e49a18836 0x10c61b98430962b 0x2c861bb8687193d 0x2c9e40589830f31)) (q (w 0xc6a598c39d0865 0x7ec1da4b0d961a 0xed617f8d5483f7 0x2fba5acca270d29) (w 0x180c18b4b678b6a 0x262c41d4b6d8d7e 0x20f406280ef0e96 0x2dd43e54b81805e))) (q (q (w 0xfbc206840b1702 0xbc42387b707d6 0x1f2c2bf8c5a96eb 0x2dd41c480331086) (w 0x2dd601788390f6e 0x106c5c0c135098d 0x4d4221878e9713 0x32fa5cbc02f023e)) (q (w 0x3bc10e82c705e2 0x2a0c18e874b050a 0xbc420862d0c06 0x73c52c421d83fa) (w 0xa52163c02f0f6e 0xbc41664295835e 0x1d2c0778295197e 0xc74331862b1506)))) (q (q (q (w 0x91440d8841050a 0x1edc0e7824703fa 0x26fc4804295805e 0xa0c55c883d199a) (w 0x33f43e542f1805e 0xa5417881f504d6 0x91c10182451036 0xb1c01787b7039e)) (q (w 0x33342538846852b 0x5943a5883d08fa 0x5741bc814302be 0x20ec3db80fb07da) (w 0x1ab414a42f1805e 0x20ec178878f043a 0x73c12282471036 0x876163802f0f6e))) (q (q (w 0x8740178b971075 0x876017881b0f6e 0xfb214ac02f1bd1 0xa540ea838911d6) (w 0x87601787b7043a 0x87214ac47514f9 0x876017883916ea 0x1e7c43c8a830eb1)) (q (w 0x21f4541875c858f 0x33d402a42f18f46 0x22a466d88748713 0x21d62858505110a) (w 0x21e445c8721112d 0x1e8c208889a91d7 0x30cc64a8008937f 0x73c1228bad039e)))))) (q (q (q (q (q (w 0xbcc5f682c88013 0x153a164c1cf0012 0xf9c2b1853911ba 0x91c0178283010e) (w 0xbcc56981af048a 0x19340c6454f839e 0x73c619802f0a9e 0x2c00482f3195e)) (q (w 0xed41648005000e 0x114c1bb4009839e 0x12c408e83af0bbe 0x2c0338307192a) (w 0x75400482ff01de 0xed401580330396 0x32e4541875a8397 0x150448f42c98f42))) (q (q (w 0x15fc416882b060f 0x2ac43ad43af8afa 0x10aa1dac7a11132 0x114e46e80051c5a) (w 0x1e8469e8cb90769 0x153e4678054876b 0x91c10185390371 0x247c287854903aa)) (q (w 0x2c3e9840b0a9e 0x7545af891f0a1e 0xed404f454f860e 0x240e580550afa) (w 0x7545af83ef0a9e 0x7564ef830708a6 0xbfc6b489cd15ed 0x234446d4307800e)))) (q (q (q (w 0x386a229cb8b076b 0x221c45580cf08ea 0x20a43ab879d0a26 0x12ac2528af08a9f) (w 0x1be429c8c58894b 0x15ec02a88bd039e 0x75400588b70afe 0x31244f884608957)) (q (w 0x2c25284ab0836 0x25e4313899f013e 0xedc55c44a58c52 0x1d742bd8c490eb6) (w 0x267c25280cf0eb2 0x12960ea809f0c4e 0x3544255c0071841 0x1294163815b018a))) (q (q (w 0x2b42163c1d5026a 0x73c12384ab0aca 0x1e9c7158a82894b 0xb1c44445398ec2) (w 0x27c2a781d50f3e 0x129402a857f060e 0x129402a81d50d9a 0xc1e24d8b1e858f)) (q (w 0x1416382ed0885 0x2dca163c307000e 0x1c0ea82fd00ce 0x19e4ff82c70012) (w 0x27fc03382a70599 0x19e163800903aa 0x35c43cf8dcb1111 0x16e408b8066854f))))) (q (q (q (q (w 0x13dc168803e80cf 0x210444a89d3194a 0x2c58f847516f6 0xffc1f782c7005e) (w 0x11f4691403f80ce 0x22ea08bcd4b013e 0xebc2bf873317f6 0x13dc35f8673081a)) (q (w 0x2402a81171a96 0x14003821d0396 0xfbc0ea82c7007e 0x19cc5fd403f80ce) (w 0xd0c124822a80cf 0x2141f54117868e 0x4041c389d7006a 0x73c1228009163e))) (q (q (w 0x2334004c03f058e 0x2c4a01fc1d5007e 0x7443bd408598e6 0x72e2be857b00aa) (w 0x7562f5858709e9 0x2b920d7c1af14b9 0x8ae351897f0ce6 0x1dc42bd8b590ef5)) (q (w 0x116438b8a00858f 0x12aa176c7f70cd2 0x1bac582430781de 0x1d9c2da85370b0a) (w 0xebe2bd877b0afa 0x1dec50980f1058d 0x11ec3b984438af6 0x1ddc3c084751042)))) (q (q (q (w 0x1e043bb89d903d2 0x110e24e84428a9f 0x1b14249814112d1 0xb1c56182408b73) (w 0x72c4da84a50ac2 0x160c034857d0ece 0x175a0e5c57b0ef6 0x196437d8d0d09ce)) (q (w 0xa1c2d686f30e2e 0x13fc0e587690ed6 0x1e042218069162a 0x72e2bd877b0b06) (w 0xb1e58a8c250e79 0x1d8c3b682db11ad 0x1bec163816b0306 0xb1e37987170cb2))) (q (q (w 0xb1c3b98b670ee9 0x942163c773050e 0x9462d786f30ce6 0x33f416888e51715) (w 0x106c1d78251050a 0x1dec2be87670b6a 0x1dd4017876d0af6 0x1da4017876d141e)) (q (w 0x72c3b9876b058e 0x72e3c085b50a9e 0x9462c4858f0d75 0xb1e07e80f7002d) (w 0x30121d7c94f1715 0x2e8a007c00f19c2 0x17821f0c38507c2 0x572221c54d0d26))))))))) (q (q (q (q (q (q (q (q (w 0x382c44b44e7827a 0x1cc41528cbe8a9b 0x8fe11f8caf059e 0x25e40a7810b08c1) (w 0x130c35686a90c46 0x2b3a085c41b094e 0x129e07e815d02c6 0x28da226c48f0899)) (q (w 0x1264617810908ea 0x133c226875d0b6a 0x56c0388d608a9f 0x5ec5cc88468b13) (w 0x342440a45af82fa 0x1aee16f88c28d27 0x1fe2362cc8509ed 0x153a375c1851a66))) (q (q (w 0x23140bf875d05be 0x2a5c29b86c11186 0x4fc6c8840d13be 0x15fc45e88b704fa) (w 0x9f601788150afa 0x2234375889b0ff2 0x153e3fc87a31b5a 0x9cc13c85c91a15)) (q (w 0x34642aa8c550142 0x219c45584550a82 0x1b3c29f40a1805e 0x11340e0839506fa) (w 0xb7c5458d8f057e 0x196430d847b01a2 0x365c359897f0d7e 0x5a43ae4279899e)))) (q (q (q (w 0x1cdc05088c304f2 0x15fc13e88bd116e 0x20543fc88c50afa 0x1bac44d888d005e) (w 0x388c5f440a18a9e 0x15fc45b84a704f3 0x1fe42a780a110fa 0x20408940a1805e)) (q (w 0xdf626788c484fb 0x21f229fc69510f9 0x13b423a8c8505d6 0x15fc45b88df0a9f) (w 0x15f445e837d081a 0x211c3ae87f905b2 0x2d2367c88d0142 0x16fc0898115011a))) (q (q (w 0x183c54881e70742 0x934174844d0bae 0x2a5c46288c316a6 0x22a43ea82490496) (w 0x14542c1888d0ff2 0x1c3435f861b0ce6 0x13cc35b88e10d6a 0x23120f3c0a1108e)) (q (w 0x35942b485b30bca 0xb4417488c3161e 0x19cc38681e7068e 0x211c27986bf0d6a) (w 0x349c446837d0142 0x1fe42c887f9081a 0x177c05689cc83cf 0x349a056cdcf15b2))))) (q (q (q (q (w 0x2b41798c1d13ea 0x2f1445e840d0886 0x3214247887d1186 0x13b43fc81e708ea) (w 0x2b636788150eba 0x35946e787f304fd 0x230c54b89f503cf 0x28442382d105d2)) (q (w 0x9363fc857f116e 0x2a5c4fa89e903cd 0x10f4369850083cf 0x79c46185d70bb2) (w 0x19c4470894d09e6 0x153c12689e10cda 0x21941f783f307ee 0x284423875d1152))) (q (q (w 0x2f1445e80ad0e6e 0xdf63fc857f116e 0x10f6174848f1735 0x2314226cb6309e9) (w 0x35942258dce8d9f 0x1afc33989e105a2 0x230c0f386870d9e 0x15fc45b837d087a)) (q (w 0x1d743fc88671156 0x2b439b80a1108e 0x17121becbc5117a 0x184437a80b50876) (w 0x2342eb86810cfe 0x44c08a88c3087e 0xfdc2a781e709e6 0x22a443283ef07e6)))) (q (q (q (w 0x185c4708039034a 0x2784338894d0cda 0xb9439b857f116e 0x2b45e288bd06fa) (w 0x28442387f90eba 0x2784338894d0d9e 0x2b439b837d05ca 0x1d7405088470ff2)) (q (w 0x2840f38d268073 0xbac45b408d8ff2 0x11d4241887d0afe 0x226c204875d0ff2) (w 0x274428040ad8072 0x1ee419986d50efe 0x22a43ea84c90bd6 0x211c3fc88671156))) (q (q (w 0xde46c341158142 0x35745578531102a 0x22dc08a82ef10fa 0x19a44bf88ab0afe) (w 0x23142b4866b0e1a 0x7b40ee8409150a 0x23842ec853719fe 0x211c3ae89e10cda)) (q (w 0x230c05687f90142 0x33fc13f80391136 0x176454285370ae6 0x238404688c3015a) (w 0x1cdc3fc89e10cda 0x226c20480a1108e 0x1d74204824d0072 0x1fe42c880391136)))))) (q (q (q (q (q (w 0x23146e5882e811b 0x28442387f9111a 0x2b40b787a2815b 0xe601c889b011a) (w 0x60439b816b1a71 0x2232046c0390ff2 0x226c23d81159946 0x3c450941a5811a)) (q (w 0x1e8c0b3803883cf 0xc9c4174039815a 0x2840f6c847015b 0x19c44a6844c849b) (w 0x1cdc127824d068a 0x1fe42be88bd081a 0x284423808d1136 0x14fa199c8c507de))) (q (q (w 0x2bac4ef88c3034a 0x16cc23a88b715d2 0x2554651857f117a 0x226c433888d0afa) (w 0xd14338894d0666 0x284423808d049a 0xe439b824f0ff2 0x231405088470ff2)) (q (w 0x21f40f38b588073 0x236433847508f6 0x286122864d17b9 0xafa0d2c345108d) (w 0x342447a41e785be 0xc6c40a86630c56 0x90c12281fd03a2 0x936090832d0072)))) (q (q (q (w 0x1b44f3803d03b5 0x91403d8439081a 0xe41218203040a 0xcce5e781da807b) (w 0x7bc5088cff0315 0x21f401e83331922 0x22ac15b8d4315ba 0x22dc2bd88bd048a)) (q (w 0x18ac47a80c5049a 0x90c0fe831b0cc6 0x231419681210072 0xf63d1877f105e) (w 0x30741a182931211 0x73c0e388470d82 0x31401e8815005e 0x80c315866911ea))) (q (q (w 0xc6c331865d040a 0xe4121824503fa 0x1dfc3d18121065a 0x356201ec82f118a) (w 0xfa44ac888d145a 0x62c1a284090cd2 0x22f41378271108e 0xcb401c88b70af6)) (q (w 0x23143bf87a30492 0x26dc34988f4838f 0x2d5c33481fd0c4a 0x4841968039068a) (w 0x28b415a41ef8492 0x205468488f50c4e 0xbc65d834d0696 0xf40e381ef108e))))) (q (q (q (q (w 0x48446280391156 0xf6417877f0f46 0x8042b786430db9 0x8340248065038f) (w 0x1c340f7c1510bd6 0x9241a2866b0c3e 0x93611681fd0486 0x15a427a8a651135)) (q (w 0x1c2c0a885eb00fe 0x19741248621129a 0x93418d85030cc6 0x1fe45e8039065a) (w 0x10341f4855d1bc9 0x93601c8bb704e2 0x1fc15ac12b1119 0x1dfc516824d0e6e))) (q (q (w 0x1fe45e88c5105e 0x196462a86bb057d 0x13d45b786bf0ad2 0xdd41f5424d918a) (w 0x3140688cf88667 0x22ac19983ef049a 0x9140dd802f102a 0x2922126c03904de)) (q (w 0x167418d89a3023e 0x2dbc35f85690c06 0xfaa199c32d09ea 0x93419983ef1b26) (w 0x226c3ae81fd145a 0x5c40b48243048a 0x1fc423802f04de 0xe43bf88c5105e)))) (q (q (q (w 0x69203fc8bd007a 0x211a0d2c24904de 0x9361a284f5198e 0x1ab44ac86730d66) (w 0x4ac3dd84c50b0e 0xfa41db888d145a 0x23143bf8249065a 0x12403283b88667)) (q (w 0x54418d84c5041a 0x12630f865f133e 0x19633586b50499 0x8b403280491119) (w 0x1cdc5168039056a 0x92419983ef010e 0x836462877f065a 0x1cdc12e82b516ad))) (q (q (w 0x9360b8816f108e 0x197c38586ff00c9 0xad418d82510cba 0x7f4126889b09be) (w 0xe403f820d0486 0x2314417877f065a 0x120c6c3403d807a 0x180c0008ab280cb)) (q (w 0x13cc4b586bf04aa 0x5cc0bb87371136 0xb9c16d85d10eba 0xe411688a905d2) (w 0x358406c828e80ff 0x191c2c4893d025a 0x1cdc3d18c81041e 0x5cc0af85cb131e))))))) (q (q (q (q (q (q (w 0x1d741cc85870796 0x1f5459f84f309ea 0x197431288a910ca 0x2e2c338894d0cd2) (w 0x936695888c841b 0x20bc199c1351119 0xa3c324863e8697 0x56c0278201012e)) (q (w 0xd2c18d83191902 0x5943ae87a3049a 0x1974106889b02ee 0x1fc5c586690c4a) (w 0xe411685bf0b82 0x1fe01e88c5105e 0x320410080971831 0x1b02106c31b0632))) (q (q (w 0x17b4121808b040a 0x19a41a287090492 0x1bc038820d0cba 0x21943ea80c50956) (w 0xe4417822d1152 0x2045c8c50bd6 0x32041a1834504b2 0x189432f86690632)) (q (w 0x8b4045815b0c4e 0x17ac2f4882f0072 0x20bc1998815118a 0x57409e8bc28003) (w 0x43d18009172a 0x230c01e8039102a 0x23142f485eb00fe 0x262bd88bc8003)))) (q (q (q (w 0x123c620407f916e 0x1d740be889b13f6 0x205418483011186 0x211c3bf802f132e) (w 0xc6c18f8327065a 0x189432f88e10d66 0xe445586270c52 0x9360be803c8117)) (q (w 0x7c03780c713ed 0x1cdc0ad8b9304aa 0x5dc0bd87a30eba 0x21943ea803d02ca) (w 0x19a41a181e31152 0xc6c331865d0c56 0x9344238b57064e 0xdd6684815a8603))) (q (q (w 0xdd61ba81630f45 0xdf627a86bf0c5a 0xee6017881516c6 0x1dfc19684df11f5) (w 0xfe42bd88b70772 0xe41378c1b117a 0xee619e83011136 0x19744a6870b03a9)) (q (w 0x34920eac31b0cc6 0xcb43bf837d07f2 0x2054180889b03aa 0xc0444d8b63005e) (w 0x87c62a831083ab 0xbc0d9826102ea 0x6cc04583748367 0xe412282430392))))) (q (q (q (q (w 0x22f41dc802f102a 0xe20d9c03d03aa 0x2e743ae41c99916 0x22c0b181750f46) (w 0xbc40a803d0392 0x6cc45b80090772 0x22f45b182508117 0x72610a86308367)) (q (w 0x2d4c27a85eb0782 0xd0c0f18aa3099e 0x1c2c0d98583111a 0x1974355894d0cd2) (w 0x2d5c193831b0cc6 0xc0444d808b108e 0x69401c408b8faa 0x6ce2ae83e8834b))) (q (q (w 0x230a045c08b1189 0x2343ae41d585d2 0xbfc165408d891e 0x87e1218038842b) (w 0x1822130c2fb17bd 0xe44238c1b04de 0x20541308bd285f7 0x31406780dd0eba)) (q (w 0xc0441743118072 0x12ec40a430183fa 0xe44df80dd0622 0xa944c3437582ae) (w 0xee619388c486fb 0x20ba21dcba7090d 0x744009443f9716 0xa342d1444d839e)))) (q (q (q (w 0x8942cb89da851b 0xfb41f489330ace 0xbec4de8344844b 0x256433986b309ea) (w 0x22342ed84d10d5a 0xe41238225076e 0x2a8a17dc1470492 0x121e4628b8d0d4a)) (q (w 0x22342438163108d 0xe41238225076e 0x7f417d877f0492 0x2c9446244878116) (w 0x22343bf8163108e 0x20bc2438249056a 0x38c07b887d190a 0x121c08f815d09da))) (q (q (w 0xbec3bf44bb905e 0x574074815f040a 0xe44178487023e 0xfbc362887c81d3) (w 0x253436089ff1622 0xd1c0dd867114ea 0x58c42382d912ea 0x2e5415a88150efe)) (q (w 0x57406280e90eba 0x20bc243811f0976 0x3a627680390492 0x2534089808109ed) (w 0xafc64286570c32 0x3dc4ba82d910fa 0x31345ca86c1102a 0x6ec3ae84ed018a)))))) (q (q (q (q (q (w 0x3a41218205048a 0x47c04540818072 0xe4121882f03fa 0x1cdc040884685f7) (w 0xbec0ae816102c6 0xad4045408181d2 0x7f441780810efe 0x20607480390486)) (q (w 0x206040815f0079 0x20bc44681350115 0x1e8c01c824303fa 0x2e3c42340e98102) (w 0x3a4124803904de 0x204276818a85f7 0x3a401c827104de 0x10dc2e885c28317))) (q (q (w 0x17ac2f382b9012e 0x2b4417820d0632 0x211c11688650faa 0x1974037807104de) (w 0x18940ad866b0e1a 0x9c439b82fb0cd2 0x2043d180e90072 0xee418c40ad918a)) (q (w 0x80431f85f3012e 0x8b443287d50116 0x18940ad865d0072 0x472100c0810f46) (w 0x2efc015818b017e 0x18f41478515056e 0x25c00185f90c96 0x7f419182470632)))) (q (q (q (w 0x1f54417808b0402 0xa5c2c1822d10ca 0x1c4132826b183a 0x11d4138873700de) (w 0x18940ad80c50cba 0x211c05683470cd2 0x3a4124803904de 0x11ba001c0810f46)) (q (w 0x10ec46183bf05f2 0xc3ae82f1091e 0x22ac45488650faa 0x9c439b806f00e2) (w 0x18940ad80c508ea 0x211c05683470cd2 0x3a4124803904de 0x230a001c0810f46))) (q (q (w 0x334247881505e6 0x13d2015c0810f46 0x121410885f909b6 0x230c50180d30916) (w 0x1d741308305102a 0x56c00188c50056 0x19a43388625129a 0x21943ea80ad068e)) (q (w 0x9bc42382491152 0x1c4132826b183a 0xe4138873700de 0xe04087a301d2) (w 0x45435f867305f5 0x3402001c003118a 0x13b445589bf06ea 0x15ec45b80810f46))))) (q (q (q (q (w 0x25f2015c003117a 0x1cdc43e82630622 0x244c1fc8379070a 0x2043d180390056) (w 0x22f42bd88b701d2 0xc44571402b8006 0x1cdc43e871504c6 0xfe427782eb0546)) (q (w 0xfbc2c383f107ea 0x2043d188a910ca 0x234462847501d2 0x15ec45b80390056) (w 0x254a056c003117a 0x231404087a316c6 0xbfc51a40ad815a 0x37410188151896))) (q (q (w 0x284c43e8c850622 0x23446180ad018a 0x15ec45b802b08ea 0xe44338003117a) (w 0xe04087a309da 0xc040834b0f45 0xae1c08ad68007 0x18944bc86b30fe1)) (q (w 0xf8443e40818c52 0x226c2af8402811b 0x21f41c2808d0006 0x2b60fb8a42811b) (w 0x2984074c3fd0bfd 0x2b465f8c4b16b2 0x219c4558385035e 0x21f4001889b0072)))) (q (q (q (w 0x226c0bd817d011a 0x2d62046c03d0006 0x23443e8a4f10ce 0x22ac43e85b90072) (w 0x236001889b10ce 0x19a409a86251505 0x5945c6875d0f46 0x226c01e85af02ee)) (q (w 0x456462882f0006 0x223408a824d108d 0x22f404680031136 0x87c15a8300822b) (w 0x20bc001889b118a 0x7bc045418b8efe 0x23144468a2d0256 0xd14335861f0e1a))) (q (q (w 0x9c44238737137a 0x1dfc0c5824904de 0x4542c18039045a 0xf140e3408b905e) (w 0x28ac262820f00ae 0x4565c6866912b2 0x231444683b51719 0x33c0be8847105e)) (q (w 0x1d7404681650f46 0xc44d808b02ee 0x234c6978240811b 0x1e8c0bb875d0602) (w 0x924462832702ca 0x211c4178039011a 0xc44d808b02fa 0x22c0b287a30666)))))))) (q (q (q (q (q (q (w 0x22e001889b105e 0x29c2046c26f0519 0x22f4001889b0812 0x62e04588b70af6) (w 0x91c1f58033177d 0x102415b80390316 0x15ec45e80031136 0x1fa0c5c08b116e)) (q (w 0x22ac3f1407f8116 0x71e001889b10ce 0x2a7c3ae81770079 0x62c40a802f108e) (w 0xc44d807f08ea 0xf20f7c1c71186 0x117c06787a302ca 0x19b447085d90a36))) (q (q (w 0x12b43ae82e9087e 0x25fc177887d15de 0x1fc0e388c303de 0xc44d88671156) (w 0xbc423808b116e 0x11d4462818b102a 0xc27c889a838f 0x102403f41c7838e)) (q (w 0x1fe001889b038e 0x62c40a802f03d9 0x2c840ea41c7918a 0x22ac0bb84e30eba) (w 0x2314423843f10ce 0xbc0e381a504f6 0x1fc51d818b102a 0xf601e80031136)))) (q (q (q (w 0x168413880010e6d 0x19ac38685eb0ad2 0x28ec26481c7007a 0xc44d80390812) (w 0x62c40a802f108e 0x22dc004807f118a 0x38645f240018116 0x1d2c241878f1076)) (q (w 0x344c17988491072 0x150c072824503ea 0x80c1028abd0f6e 0x7444208837136e) (w 0x261c062802f1036 0x303c10e400399fa 0xe0018005000e 0x3224004cdab0625))) (q (q (w 0x7440178293014a 0x87201cc1070006 0x55c01c8b731766 0xe62e7810703a2) (w 0x2f3460082a50011 0xe43c78b7714ea 0xc0e888370b9e 0x30a2004c107005e)) (q (w 0xa4c64482fd1866 0x24424800303a2 0x29d410e4009805e 0x82a004c1d10012) (w 0x32fc4db40398836 0x2eb400188410526 0x20dc0cf802f0fca 0x1d2c183800303a2))))) (q (q (q (q (w 0x266c01787e50012 0x2dca004c02f0fca 0x81465f829317fe 0xbc4208bad136e) (w 0x244cd800303a2 0x1eda001c02f0fca 0x26017810101f2 0x1f2a01ec2210671)) (q (w 0x1fe2c1857d0006 0x1d5c3a68aef14c1 0x124c3ab874d0282 0x1eec0958b188117) (w 0xdea052c32709b2 0x23dc6a940f986de 0x163439e817d0e96 0x22c51d84c90ea2))) (q (q (w 0x1d8400087470ebe 0x16d400041418e92 0x5063af87610282 0xd1434185511471) (w 0xb4402a867305ee 0x19944f6857f0e2a 0x1d6404580010b6a 0xbc3a583270ebe)) (q (w 0x13243a487610282 0x3e20a0c08b1476 0x1d2207cc74d0eae 0x19744ac870d1676) (w 0x62e54886690cd6 0x76c688857f138d 0x62c3a5802f163a 0x1d6422785df05a2)))) (q (q (q (w 0x10242218a3b13ce 0x1cf400083d30116 0x102407c8b7d0ea2 0x1d343ab81411476) (w 0x3e654387610116 0x1d342bd8b590eb1 0x3e43ad80050283 0x6440ae418b8116)) (q (w 0x3e46d241a58316 0x1d0c5b489b0838f 0x154238846f0156 0x22c0c58191038e) (w 0x82a0c5c0f9034a 0x1d1c27f8751050e 0x2b1c5bf8a69082e 0x15f40a0875900aa))) (q (q (w 0x3e43ad808b0af6 0x1d24000818b0e7e 0xc9c5a28b8a8117 0x50666e824681f3) (w 0x62e23a830f18e9 0x64626584cd131d 0xa1c5f9822f062d 0x1d6c0688812834b)) (q (w 0x7562bf8810838f 0x7b6274871b09e5 0x7be3a980d11985 0x2a3a0fbc0cd0115) (w 0xd742014201882e 0x25240ad420d86b6 0x8be20d8976843f 0x1520fbc1f71a41)))))) (q (q (q (q (w 0x1a4402a424d8892 0x98e0e5877c84c3 0x9ee09a83270631 0x78c14382d31565) (w 0xa8e1328cce851f 0x1c9a152cc790f49 0x8241a242b59b6a 0xbae48d882c8573)) (q (w 0x1eaa178c26f0751 0x30fc3d742f985b6 0xc065ad86de85f7 0x25345478ca31079) (w 0x163423a86631092 0x1db4143846f0dbe 0x57409d80010156 0x30c440d884b1076))) (q (q (w 0x4640418042861f 0xd429983b3015a 0x74c1c58b69048a 0xd6618830f0f6e) (w 0x20ea021c8411219 0x206c425876d0dbe 0x328c23a8b588107 0x20c0b2883d1076)) (q (w 0x197c002884b106e 0xb0432b8653129a 0x206c1438043018a 0x401a8a750376) (w 0x10e0028bc0806b 0x20e4b589cb09e5 0x2b6528879b15e9 0x466334896d1a19)))) (q (q (q (w 0x74e441847b111d 0x13d2187c2d119a1 0x1e04268871f021e 0x22b43ec889d1092) (w 0x36043c043119062 0x60c0fb4313913a 0xce65708a828667 0xd2e0b8816b11ed)) (q (w 0x16d433289270bcd 0x25646ac88ca86eb 0x1e2c3ff87cf0cd2 0x2df440c880902ca) (w 0xdee402880f0992 0xe2e0628a130451 0xe2e1c589eb02b5 0x291440886690c4a))) (q (q (w 0x204c3c5825d0af6 0x5f451d880102ca 0xea6129817b0e46 0xdee1d4817d06f5) (w 0x1ffc12485691455 0x2df41bd82ab080a 0x200440c8a3b0992 0x2014407817d02ee)) (q (w 0xea665a82ab84a6 0x5943c581770715 0xe2e31283a904a6 0x9741a28a9b0ffd) (w 0x5ec391817d1002 0xaac409838b0cd2 0x557 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,127005874454574),(4,968374535333167168),(7,75264524642111064458494120),(9,1035928528602734689),(11,1116972981198831736),(19,103375185313602399407587400),(21,132506654949577),(22,569517707961641409315949715604),(23,1581239),(26,69823399047483876339875895),(28,284755831075917288663247339551),(29,309521584070576447957808668701),(30,9187564043224032452788),(31,16711606407),(32,128103306305670),(33,126456052441227),(35,2535548817783202240660741470543901),(36,8457992613195251348015912824553489),(42,1425454),(44,8744693536428313944200),(49,16616688715103144019930474951534026758),(50,12618117929805699014681),(51,15975443353523980722193),(52,1117024664487215319),(53,4462635249165255837419295248351370),(60,19948973277228446670471174),(62,85837127663791151585116177),(63,105565398114368),(64,1292586425275572246),(65,433308333595606013040101122074),(66,554661820739554943554306932761),(68,1085464276951466120),(69,123709487775768),(70,1085481872359080111),(71,29233222134314316329596799643072931737703702249482),(77,1013431425616298014),(78,2028471242300489109506482273075206),(79,1753174),(80,8892339546062943649944),(81,569517102945257196904988704902),(82,596749967690269139898234003485),(86,8523364132742465994886),(87,309521584070576447957808717883),(94,66498779238543056822231180),(97,131957033328807),(116,15101173958),(124,940931153109909574209830920251),(130,940872213031940002235445379123),(132,14362787926),(133,2332704912893443053711115734433817),(135,7159938205905548295122350609023005),(138,20771459291823392190458139155810836506),(139,96722773211589328304087096),(140,11843327641718031310870),(141,968389381022015641),(155,122407096840672632358789126),(159,16174424203),(160,13288988838),(169,8302007727251003113627),(196,8892123369431062618246),(197,574471885158684338592804446295),(200,117269494288334069109948482),(202,30225064158939170161885194),(203,282270278373146871828672757766),(204,23757373539),(205,873790146729820294),(206,873792345753075846),(207,7158142941151014043782),(208,124804368777350),(210,6369444173129812637842476311650351),(211,14905419600110310195234),(212,9150620989089882620001),(213,873797843311214726),(215,1080969475833340048),(217,15906504875),(220,1026919682832433320),(225,1035907086716248113),(226,10847144907794660253702),(227,8855256894083166822423),(228,33853944681719847845167138),(229,9150287690829002579996),(230,127008761110697),(233,1117015858930720855),(234,126456051449903),(235,127006680727726),(236,8855401009271242760281),(237,1035927981128999046),(242,960738189015586725194300145681),(243,11437526291493953937430),(244,37783396492999085485949016),(245,125732122414916735919767560),(246,12987210468605815431256),(247,846818694612989590738297348151),(248,109962371203209),(249,1040456322922242199),(251,1013393482733314071),(252,4612208495362153349176),(253,128102769434758),(256,1121520016703012947),(259,12618009843415447429145),(261,284755831075894770665110487071),(262,16175079619),(264,117269494288329120636485649),(265,3166841946426044148030950735741819418986127386),(266,1121496924475826326),(270,963870935370252352),(271,477898052143236709364611104790),(272,1121528813870096557),(274,111062554067111),(275,1117010365533331514),(276,963870386419859479),(277,103670001262959567227592760),(279,284753715308082447079826571286),(281,116010826260627),(287,37886933120472766604918503694664876170),(294,1121528812326428718),(296,4612194978517769224241),(297,14564114486),(299,123616834470152191827386402),(303,2271877479334687806636249575604240),(304,11611021358),(305,9150666010240803037212),(308,100617059377297),(314,1085466478122246234),(315,963853889651286074),(316,1040449723637809286),(317,94905288935630121780789279),(318,693273021356469244245145993233),(320,7708172398804647232075067671666717),(326,1085481871620833455),(327,52174531559270023069093006316749070382),(328,11289920815357093109778),(330,12618550290764498919494),(332,52174511276858908223245567086349860904),(335,9150296712868308394014),(336,104580053358461655569883162),(337,132502896615590),(338,9150296712870456139806),(339,8486213898726973857839),(340,7895909108658951888924),(341,123707273224246),(342,100617461899411),(345,9150670557827942711496),(346,9150449851753615007760),(348,1441187618913361963),(354,9187564043226448322713),(355,9150553421901131235448),(356,10552618560944052502615),(373,1080969474155085885),(374,436943330768375441550184389349291197915186),(375,9150670553429560754391),(376,9187564043224099520687),(378,1080990366487117992),(379,101167352111273),(380,37783396492987538466070557),(381,7932816104309470052406),(384,37782326473739374294351901),(387,100617059246215),(388,75264044855604722401665196),(389,1121530462734917785),(390,1121523315305160857),(391,1085473624812920889),(392,614085966415699387406892023888),(393,856729468851143229779579912251),(394,4464621025927824416824),(409,1013416022721683479),(410,103369872903525593663594566),(411,37783396492999085485940824),(412,36574249204354882658844697),(416,19647258443769736931442730),(420,9150666047630171045977),(421,1117016414861123641),(425,188030850195478),(433,126453501255711),(434,14794739153262386675778),(438,14832705692),(440,9187559539076260069576),(442,4237311749011185027091816076414821594164592668),(445,9150598470542191427638),(446,8523229028602338467990),(449,136355548954671),(452,100617126207534),(454,1035945575462789254),(465,128452205653182433972502536),(466,132506990485703),(467,856689871660317657048476237834),(469,8486150848332190588975),(470,16711819465),(471,1589839392301080632),(472,1008923972597653593),(486,37782510941179011878084630),(490,36574286205931623916429337),(491,1121528813870309581),(492,9187564044322738634842),(493,1067478470241108162),(494,75264524642111067210186946),(495,1121523862846480534),(497,1558296054712647751),(498,127008022642834),(509,9150666050926625734753),(512,1026937277300359313),(514,136905372827849),(519,284361177655804617240852458975203837999482091549876258),(520,3579064711049407315990),(528,4612208489316584456252),(529,846853145309220564801958363154),(531,86871887831067),(532,1080990368567386267),(533,14429634695),(534,14363025554),(536,1121528813668901058),(537,16617236399593237087901235419493253126),(538,1585350638228398160),(540,1679505),(542,36573585072016539659739153),(545,1121528812863619241),(548,1121528812326477993),(550,824254950284402785),(553,37782289463144991978414102),(554,136904701386921),(561,125358889951443),(588,4464634536726975143992),(592,8412692696941886718105),(594,12282355847),(595,118210453299335),(596,7084369466306188484638),(597,100617059221639),(598,8412728726838417309849),(600,9187505488733100589209),(601,129361814882671981649944602),(602,1117015867252219962),(603,74960116241692341310070841),(604,132506655056022),(608,29319845736436971480891418),(621,123315045737123898500644930),(626,68917073748281861346967709),(627,87421711728779),(628,1585329197751664657),(632,871614367673079923924297015322),(637,11584848044704661848090),(649,16711983320),(655,8264843959346414444571),(659,8412728725738905321619),(660,131956831666206),(666,1040455772025577647),(668,1288116365048119383),(674,26106183779),(677,12802558334100885135386),(678,8486511163792654278743),(680,1117020816129196200),(681,14497276099),(698,1085468127255675049),(699,16108011567),(700,131957301805228),(704,213862528630830),(708,963203791195364248658964037649),(709,864776896872423488),(710,37783396492986988307603485),(713,1585394076856623192),(714,1085497817961980074),(716,819738701105192983),(719,1117025214175502509),(724,1080957378721488945),(739,503638508511097501600358499547805483597858),(741,33853944717761840547381292),(742,16443408564),(749,12765583798203610259485),(758,14351864145614343323654),(759,126458200146054),(760,14499438098204019736582),(762,14315123789751604543522),(763,14942159955973048975366),(765,15089887040847405711394),(766,34760196392146838866862102),(767,13960323270),(768,235851754471504),(769,3547451),(770,37782916774058281973399612),(771,1441218405574451217),(773,98967590600762),(780,3514649),(781,3547417),(783,3416349),(784,3514653),(785,3547421),(786,3383583),(789,3514655),(790,3547423),(791,213860112490506),(792,33853944681719847509622818),(793,113648177637742084650664052),(794,14499591248083033849922),(795,215511796072494),(796,4612122915974116933661),(802,1622091),(803,3186995),(806,132502896558225),(807,37783211917454912755327005),(808,11843201539279130345503),(810,3449143),(812,3547447),(813,1116976274834145337),(814,3383611),(815,3416379),(818,14020088512500852293692),(819,80273610948675),(825,3547457),(826,3187043),(827,8523368657784449548422),(828,3187015),(829,14647165200672710262850),(830,3219811),(831,14942313105852063088706),(832,15052993570294320398402),(834,1765467133854670854),(835,1085492868750647490),(836,85770228949019),(837,3689727158897085054986),(838,1121530462734835865),(839,132505581207753),(840,11745468561),(842,8523368657783845109894),(843,14905428604010761609222),(845,12765709898993713274909),(846,34760011924706101771714630),(847,34760196396652087829258262),(848,3514711),(851,1292583126337929242),(853,3514715),(856,711649014735487006),(860,1445719259778662482),(862,1035908187906162790),(865,1080944184179867760),(867,34760011924705550136500246),(870,15435513903),(872,72846488431799449416114232),(875,16174858385),(876,4464634536726974890009),(877,1819515829424324652),(879,11585118278274758623261),(880,72542633438249967422144542),(881,13909362977973501091862),(882,1441187618846343197),(883,2332729673507802052770283804704802),(884,4612208486017445355549),(886,3416435),(887,3449203),(891,123709823778905),(896,2454431560583041301546289728946210),(899,3039579),(900,7870515857365382719099762832277538),(902,3416445),(903,4464634531228745654297),(907,3383667),(908,157240632008726),(911,3579078226249758760989),(912,1585333595798167632),(916,125358889926854),(917,1288108661419532310),(930,132506252296263),(935,86871888060443),(963,1950089428668399638),(964,11585046203638290464813),(980,85770296336442),(985,80273610948666),(988,123617277192009961460531234),(989,4612172457219889520669),(990,75264192533107112520720444),(991,9150449851754554531870),(992,963869287847886934),(994,80273610948698),(996,1008886590141939808),(997,131956831944768),(1003,127008022642771),(1005,616566985867709923647262564411),(1007,98967590600828),(1008,132505111232683),(1012,1121523865061171369),(1013,1035913683047768091),(1014,3394610782210705539094),(1015,12618090910408166268950),(1018,15503802503),(1019,37783174906860530037088278),(1021,131956831805579),(1022,4611951758295274070038),(1027,30831298194872739230449698),(1062,16108011578),(1063,1441218405574606903),(1068,131956832206944),(1069,14564352151),(1080,136355549855864),(1081,127008828219567),(1082,24832032869),(1083,9150404801458388541468),(1087,118761685508231),(1088,15436054641),(1124,34760011924705548257411094),(1126,16108011694),(1128,2629919),(1130,9150621011629736509529),(1131,11437373169657520209951),(1132,9150666047626010296409),(1133,1288079525166702614),(1136,3449209),(1137,3088705),(1139,36574286124867380446683161),(1140,1008859099196284955),(1141,106394622747099001271402576),(1142,11437445235497895346198),(1143,1121522214183026840),(1144,3763581666092763922438),(1145,126450682552347),(1146,1288061931101593622),(1147,1116998272919207993),(1148,2892091),(1150,8855473062466563088465),(1151,8855148803293056737310),(1152,12765561280206010277919),(1153,1040432681274515591),(1154,1035926881885814831),(1155,1654855),(1157,74962256293719262832951494),(1158,127008895590550),(1159,1116998272918437945),(1160,9150666030035837517881),(1161,1622097),(1162,1080949679992873053),(1163,16108011644),(1164,10551947485560669921311),(1165,8855301932278463569979),(1166,1704007),(1168,101167351095319),(1169,8412683683694915035271),(1170,15101116561),(1172,118209782210714),(1173,11437526296992653131814),(1174,3394610782212584628246),(1175,11806479192865622130736),(1176,972895731307430035),(1178,104881067035475740862144538),(1179,16174669997),(1180,2629947),(1181,1035926881885814897),(1183,132506990739681),(1184,124528251687765581784162329),(1185,1044962122311065775),(1186,37783396492990289057349692),(1187,4543646026293627706599692049244219),(1189,3579082731499056414794),(1190,3514721),(1192,176478126571600),(1193,3579082725447916797974),(1194,37783211944481458322112560),(1195,37783396492986988710199325),(1196,3383643),(1197,27506309415048039130251290),(1198,2842939),(1199,2580767),(1200,1116998273120706712),(1201,29319845686888028321480733),(1202,80273610948732),(1203,1116992773347090489),(1205,3579082729848245289008),(1206,3383607),(1207,4464634531777360658488),(1208,238048629981232),(1209,2629943),(1211,26297162157928486757777430),(1212,3449175),(1213,1292580927314640918),(1215,3383639),(1216,3088727),(1217,3209985700644520189978),(1218,11806479223652350386231),(1220,9150593984536427307062),(1221,34760196392146288641253398),(1222,9150593972441799458873),(1223,14315123807345938333762),(1224,16107143215),(1225,118211795427475),(1226,14430003350),(1227,1085473625686343855),(1228,864774697379110967),(1230,12953444525),(1231,3416411),(1232,284754017687192385712879280150),(1233,1049465169229701254),(1234,1121524408642306150),(1235,15503909072),(1236,12765664863547799822362),(1237,571983612963016482072044199967),(1238,1085494517078286505),(1239,136905573990457),(1241,1843405),(1243,127005875364010),(1244,85766269542459),(1245,1035913683047817277),(1248,105558955417664),(1249,136905372475561),(1250,15503745190),(1252,1035927981598785687),(1255,8855301933380122583070),(1257,16711983288),(1258,127005338443921),(1260,15033663581),(1262,1080987070167130256),(1265,11437526291494759424041),(1266,3039553),(1267,14430109831),(1269,100059182260251),(1270,4612208486566060326968),(1271,3039543),(1273,571983612963129057768741756954),(1274,1121528813870252205),(1276,13872496542212319518776),(1277,13872496542762679066649),(1278,1116979576859156510),(1279,13959880839),(1280,13651153631026661179442),(1281,117570471175457090184601610),(1282,576930535424586147048366473271),(1283,96768768417927),(1284,2804242887868810346502),(1285,1116976274834137143),(1286,9187577558973267247304),(1287,10469515325),(1288,1085473625417785500),(1289,127008090284182),(1290,118208171557011),(1291,100615985512595),(1292,309521584070553912365539541018),(1293,14020088509751603503133),(1294,1622155),(1295,11806461178466844139537),(1296,11585343440663337033754),(1297,1020125462122142018523431108673),(1298,13651108582383788974135),(1299,15503909003),(1300,1008885487811026975),(1301,4612172457769041354800),(1303,8412728725739308417174),(1304,11585073225236054728730),(1305,11584825526706189361181),(1306,8523269561548874834054),(1309,132506252443864),(1310,1040455769877454919),(1311,8855405529915917942896),(1312,1080943079768596527),(1315,15503851721),(1316,91819892490375),(1317,8412728725738905755798),(1318,123709488177302),(1320,15503909066),(1321,7084252354570109820987),(1322,11585118260681968443421),(1323,8412710711340798935190),(1325,75264192587193745604616345),(1327,9187564043226448666818),(1328,8412728726839155589314),(1329,1121523314097250473),(1331,9187505493132019597506),(1333,136904701657289),(1334,1040432130981806131),(1335,13872496542762007986201),(1337,8375790184001080483991),(1338,11745411211),(1339,8486326530506415587462),(1340,136904768684244),(1341,136347495702621),(1342,12618090910408166268998),(1343,819750799357165599),(1344,157786428899416),(1345,1288077324264357913),(1346,72846488431799447537066040),(1347,132506655138007),(1348,3394610777814538117142),(1350,1292566082363932698),(1351,1121520016703504534),(1353,37783396492986988307562525),(1354,123155772055610),(1355,1121528813870252208),(1356,3579064714900986707990),(1358,132505110650929),(1360,127008023134358),(1361,12765709902292852490266),(1362,1704011),(1363,3579082731499056414746),(1364,1562812850090295378),(1365,37783396492985339442855992),(1366,2066283061724846440470),(1369,6368924221690545833409223779008552),(1370,4612172457769041354808),(1371,940940824221138442079116689468),(1372,16175079626),(1373,37783211994024354570264664),(1375,173179591688272),(1376,74960116147105199498666038),(1378,16175079622),(1380,59845407153655641257795606),(1381,1121530462130856089),(1382,1693455172837998696),(1383,10470252679),(1386,616567892894588977933727752392),(1389,7489814993673575350352),(1390,1288077325875011610),(1391,9150296712869919252510),(1395,12765561280206010277917),(1396,1121530463808970968),(1397,1704075),(1398,663627),(1401,1585386374235431003),(1402,96217066455174),(1404,12765561280205473407007),(1405,7748497284557959864409),(1406,1974477),(1407,1080927140004159539),(1408,207262304403512),(1409,4464580488581832212536),(1411,132506990280809),(1412,116009685147786),(1413,127008090284242),(1414,37783211921946417352228890),(1415,1121528814205984976),(1416,118208171556999),(1419,35063091961364546388115530),(1421,7084265865370938335296),(1423,118761685704839),(1425,299616249518986732073845473305),(1426,37782510941183410327478320),(1427,554652149554246349471216975898),(1428,37782510941179012280967216),(1429,132504104607790),(1430,972895731106177177),(1431,34758794281953104282992662),(1432,136128400686889749762659555718424179056646),(1433,4021727996733640753158),(1434,14020088505352482938909),(1435,1035945575999668358),(1436,455617246170867498827846647839),(1437,940939013525403965817992208413),(1438,157784281153592),(1440,136903694680181),(1441,123615100291544634567647238),(1443,1035913684591624253),(1444,63140865388219903148654454255768895554),(1445,13651113095330674655303),(1446,1441220608355999797),(1447,4464634531227604844569),(1448,118761685942470),(1449,14020966716625669070901),(1450,117269494144196338226946082),(1454,122407096840658888262115334),(1456,29319808829428677921341469),(1458,828762948495466634),(1459,916113412467674390415538610231),(1461,972895731307700371),(1462,1589803657770450986),(1464,8560329705972183711912),(1467,127005875232903),(1468,238056683085872),(1469,9187505488733838868674),(1470,8412728729037172129949),(1472,12765556771658043711519),(1473,136905372664009),(1474,1040437628540108969),(1475,68917073725758914401157277),(1476,104576326557677776622018591),(1477,1441220604597854264),(1478,1441220604597854256),(1480,16443408573),(1482,100617059295383),(1487,235851754438736),(1488,1585320400987488281),(1489,127558852821207),(1490,869296444452053046),(1492,13651153631026661310546),(1493,1121515068766748853),(1495,9187564043223428407462),(1496,1414215499172503594),(1498,1121528813869990061),(1499,132502896590993),(1500,57491443520133415535762473393254907910),(1501,13624541359),(1502,87421510426771),(1503,1035927981598785670),(1507,2398346977998698528794),(1508,8264825944946160115767),(1509,67707778714526292569571424),(1512,8855477610054374056080),(1513,1040432681274695830),(1514,132504104591530),(1515,873794544776331398),(1516,195),(1517,125358755274887),(1520,1441187618846277661),(1521,12765709902292852555850),(1523,127008761372838),(1525,8486326528305781686406),(1527,111829918476942290041921591),(1529,11437499272096421175334),(1530,15369691238),(1531,127558852731046),(1532,614085967264501865862002835606),(1533,11806479192865622056977),(1534,86871083286575),(1537,1008893737973841936),(1539,1085493968396435590),(1540,8597218683922435883142),(1542,1035947225669755014),(1544,12617969311018801094687),(1545,74961887183172657987985472),(1546,1585335794821431325),(1547,131954280759343),(1551,309521584070549423609117614102),(1553,8412526042313250930856),(1554,113643639274792352479641625),(1555,810742502202261534),(1556,864790096045736000),(1557,37783396492986989851140125),(1558,37783396492986990186684445),(1559,4464634536726975152184),(1561,11745468582),(1562,10469777501),(1563,51133398073373),(1564,9150287705671201398812),(1565,1116976276981891161),(1566,1008892084679827514),(1569,4612122917624928157722),(1570,34759827313132582266462234),(1571,1400667868462891030),(1572,12765664862997775466522),(1577,16711868617),(1578,1121528814205984944),(1579,1121528812326559913),(1580,8892357570907753275560),(1581,132502292406318),(1582,1117024664621359272),(1583,86867928915998),(1584,1121523315976298665),(1585,131951998918686),(1586,15101149329),(1588,11409866798),(1589,9150548930945954291766),(1590,104576326562183576145059869),(1591,118761685573767),(1592,136905372786883),(1593,1008923974476701785),(1594,1117015863091470423),(1595,34760196392146838867107869),(1597,7084369463005371957271),(1598,9187564044322805768351),(1599,1117015867252736089),(1600,1414190210337841178),(1601,34758831188952601950732314),(1604,101167352152230),(1605,11812593837),(1606,7121294485151041167390),(1607,1288112512663248927),(1608,15637799081),(1609,11437499272096353927190),(1611,896308694488260742),(1612,128106460790951),(1613,130305752432815),(1614,1012665177679242374300435759121),(1616,2398324453952576544793),(1617,1585335794821455960),(1618,16175112368),(1620,62871484833978003927744538),(1621,132506990272657),(1622,11812519982),(1625,123314123386405015691821122),(1626,131956831862838),(1628,131948911779867),(1630,74961665804228828026634297),(1631,1026919682966642856),(1632,15436791947),(1641,12654984380961251581974),(1642,284752808613717738307371589654),(1644,968375087236792473),(1647,8264825939999364431927),(1649,74962256293718160435437736),(1652,131949516464240),(1654,9150404784419448447030),(1656,1585329197751697425),(1658,100617126535303),(1659,103367622207080622914215958),(1661,968375087236792467),(1662,1040432681274720431),(1663,132506722246832),(1665,1000285777286429109445917474850),(1667,136904768422068),(1670,11437499272096421175318),(1671,1441187618577784849),(1673,1026919682631098536),(1674,828762948898177171),(1676,75264524642109965081100456),(1677,3039519),(1678,1035908187906162735),(1679,8486322025807343845510),(1684,1008905284121591904),(1685,10551947470167238500377),(1688,963857191876902935),(1690,1035926881885814886),(1691,86871082745903),(1693,833266547921461338),(1694,8855446079355061403737),(1695,132506721845393),(1696,11437373169657520111647),(1698,87421510426759),(1699,1441187618913443865),(1700,94911671369464737698267180),(1701,126458870366255),(1702,11812552750),(1703,123155906273310),(1704,1425511),(1707,10847144907794660253719),(1709,70427898814747242390536340),(1711,12987070839973862924305),(1712,117570471193471488694116358),(1714,1121530463808970936),(1715,132506520658095),(1716,1121530462734844057),(1717,14020088509750865256508),(1718,11745443889),(1719,596755105625115100309247983672),(1720,15436054575),(1722,10671538203),(1723,10670530583),(1724,48059413533649632317866039),(1725,34155733486830477442940945),(1726,309519770017737215012013072406),(1727,136904701403248),(1728,12765583798204147130397),(1729,27381252195),(1730,11843327642267988451354),(1732,95119165497390),(1733,79173159084063),(1735,12618009843414642122777),(1736,132506721984657),(1738,1085473625686343726),(1739,1585333595798208599),(1740,1425521),(1743,7084234324780115484736),(1745,37783175050993312446734358),(1748,127005875322926),(1751,1121530462130839705),(1753,12618550336945597931607),(1755,7158165463545855164550),(1756,79171347521552),(1757,1080949679992332315),(1758,79170877382687),(1759,86742604520875811462660118),(1761,36573585126071831024336951),(1762,616566985867858542433153802270),(1765,4612095881731566329887),(1767,1121528813870317752),(1768,963870381855465495),(1770,10604470407),(1772,118477903405421912725274630),(1773,126454440779806),(1774,113643491624268673533354039),(1775,1121515068766724249),(1777,111829881506892948957519927),(1779,203963769520176),(1781,126456722620463),(1784,1080990364205138054),(1785,1080944184179867695),(1786,131956428505135),(1788,16108003375),(1790,98967590600794),(1791,136347495161883),(1792,1116976276981882938),(1793,1116976278793887833),(1794,1116978477548707933),(1795,963853891463290969),(1796,8892393589807691038872),(1801,616568194535689516738900566168),(1802,869298643206905946),(1805,34759975017706603835285526),(1813,8321753115),(1814,1022435325195247754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34621bdc17706f5 0x6b60d68c5504ca 0x1b921c5c26500a9 0x147c44143a99b0a) (w 0xed6095888e8767 0xee616d8b010ba9 0x18321dac3b50f01 0x106416c80b30c5e)) (q (w 0xf1c025829d0126 0x53c57384c50dca 0x1884355866902a2 0xc9418c86630cba) (w 0xaea025c2870256 0x3352049c2bd1aae 0x3c43e4429d923a 0xf4e07b8bca878f))) (q (q (w 0x1c3a1f0cc910371 0x34468643f58b6a 0x100e182860a87fb 0x10ee5f989ef1bc5) (w 0x1df221fc6010de1 0x3602243c82d0e3e 0xabc00744bb8a96 0x9ac1328dcf15d2)) (q (w 0x253427981ee855f 0x106c10341ef8d42 0x13e653d889c89c7 0x140609e813b15e9) (w 0x140e5078a531095 0x3e228dc4d91351 0x33b4339851f8e16 0x146c37486ad12b2)))) (q (q (q (w 0xc9c459453189b2 0x15ec49f88a68a67 0x34d429fc5110a1e 0x150e0da81b70362) (w 0x166c652841304fd 0x144428781b50362 0x150c4a180551bf2 0x12da13fc50f0a1a)) (q (w 0x6c40db82d113a6 0x12bc28944b7836a 0x14bc45144af91de 0x144e287850d0a7e) (w 0x213a2a1c49d1659 0x20a42998bf312e6 0x30a425b880f0002 0x12bc45781b5036e))) (q (q (w 0x6c413f85130376 0x12be4b68bf284ff 0xfbc1248b29110d 0x1444287859b194a) (w 0x1f7c13f88951852 0x20a40db81b50362 0xb6c23d8314896f 0x14ce08084aa8a23)) (q (w 0x229a080c1010855 0x6dc0d884b71276 0x3664453454b836a 0x14040ae44b7896e) (w 0x31406e87790f3a 0x1f0420d89770602 0xa1c44384cf17ea 0xde425b8943101e))))) (q (q (q (q (w 0x14bc29681bb0066 0x9fc44a850f0a1a 0x6d40d887df1052 0x42a58515036e) (w 0x1545b8890484ff 0x6d40d8850d036e 0x12de13f802f0a1e 0x1e72280cd6704fd)) (q (w 0x25dc3bc80dd02c6 0x6ec1bc841b0602 0x2e8c297852d0f82 0x15ec44388a3099e) (w 0x143425b8501114e 0x6dc0da87df0a1e 0x203c00082870362 0x12de414827f005e))) (q (q (w 0x1f041bc80dd045d 0x228c5fa81bb0a5a 0x4143853f0a26 0x143c28688871052) (w 0x225413f802f101e 0x6d40d88c27096e 0x225413f8171036e 0x29c21641b1896e)) (q (w 0x11744c085d8836b 0x2c7c1de86b0836f 0xfb40da80a708ca 0x1a9a117c1b508d2) (w 0x19dc1b1427f826a 0x119458f83ed06be 0x9fc46d422f845e 0x1541de8bd684ff)))) (q (q (q (w 0x2c7c1f6835f045e 0x28fa117c0a708ca 0x2f5c20680550afa 0x119458f835f07d6) (w 0x37d21b1c22f014e 0x1542238a0d0352 0x10042068407144e 0xd7c1f582470816)) (q (w 0x8bc1618465163e 0x6c41f6836300ba 0x17e1f6836300be 0x2c7c02f8a1d1b6d) (w 0x17e053835f08ca 0x6d2117cd1d00a9 0x9fc412405f80be 0x73467142c39106))) (q (q (w 0xd8e23481b4839b 0xec4463405f80be 0x140c507881a8763 0x222c2bd88888803) (w 0xfb41f78ada880f 0x133c018c03113fe 0x11761378bba885b 0x317c01844b7831a)) (q (w 0x28a2018c7990f2e 0xc46de8d8b085a 0xfb44ee84b700aa 0x17c20b810313ce) (w 0x11942348b51014e 0x133c5644465836a 0x28743e489650f66 0x12dc50e87c4896f)))))) (q (q (q (q (q (w 0x12dc50e86b0896f 0x29c062846501e2 0x1eca232c1b508d2 0x1f144b284cf125a) (w 0x31407886b10f92 0x12de0da80a7082e 0x21342bd827f1115 0x10b444b4501818a)) (q (w 0x103428088891176 0xfb41db846513ce 0x12dc081803108d2 0x105c0da80a700be) (w 0x9fc21688328a03 0x10b606282c3018a 0x10b4445857d18d1 0xc42808be70ac6))) (q (q (w 0x279c2068b09082e 0x40c1f683b708ca 0x11a4053805f096e 0x6d42348a1d036a) (w 0x224413f88328063 0x202413f87fe80bf 0x23342af8be6885b 0xfac1f684090282)) (q (w 0xc40da84691612 0xc42348a1c8063 0x2e5402a4031836a 0x1a5457a822e8283) (w 0xef442d81b501fa 0xc601880a706be 0xc6018836307d9 0x6c423384970e51)))) (q (q (q (w 0x140ba8102814f 0x6c41bb41b5805e 0xd7e0d884a0845f 0x292a1b1c1b1145d) (w 0x6c449143778362 0x119e0d88a6088cb 0x1ca2234c1b11215 0x6c456a44a18362)) (q (w 0x14060d88a66896f 0x2dea256c1b10959 0x6c425845038362 0x14360d88b868963) (w 0x2432287c1b117b5 0x6c423145138362 0x14be0d8868688c7 0x295a29fc1b11845))) (q (q (w 0x6c4689454b8362 0xb160d882c48a9f 0xbba293c1b10a4d 0x6c427242ef8362) (w 0x15760d88b7c89cb 0x6e22b7c1b118b1 0x6c418441b98362 0x16460d88cbe8613)) (q (w 0x296a1edc1b107b5 0x6c452f45978362 0x10c60d884308b5f 0x3a1eec1b107b9) (w 0x6c411f400f8362 0xf860d883e0847f 0x79a0d8c1b1055d 0x2cc408941e781a2))))) (q (q (q (q (w 0xd12157c3c90222 0x262a2dcc78f139e 0x16fe39f87950452 0x17061ab83591751) (w 0x170e58580311425 0x2b628980f70159 0xf5c2e2c5030b85 0x175e5c5881c87af)) (q (w 0x9bc1788bb50611 0xd5c1ac8a2485e3 0xd5c1aa8b808be7 0x1bc435588510bf3) (w 0x180640e80010be6 0x1dbc267816510a9 0x21b442886df097e 0x1bcc37886030d56))) (q (q (w 0xd5c1aa82870be6 0x207430087910002 0xd5c1aa8be28be7 0x18262bf885c8c03) (w 0x119a308c49b0b85 0x5943b740e981d2 0x131c3c8812b08cf 0x185e1ab83550bf2)) (q (w 0x3e2317c1010025 0x3fc28940f995e6 0x18fe1928a328c7b 0x19cc43489af0bad) (w 0x1ab423a85b30b6a 0x133c300894b162e 0xd5c1ac835510da 0x215401788350002)))) (q (q (q (w 0xd5642885f31006 0x38b42ec82d117a5 0x2fdc23a8a1d0a6e 0x7445f383850b86) (w 0x170c24984a08baf 0x17044364493870a 0x42fc86a90dde 0x21b461584668bf3)) (q (w 0xd5c42885f90f22 0xd442d788690002 0x15f44308355103a 0x119e3f386090fce) (w 0x1aac2fcc61706a9 0x214400085c10de2 0x1706434881d10da 0xd4c2d880c514d9))) (q (q (w 0x17e435489790dde 0xd5c1ac8535070a 0x119c00085f31006 0x119c2f9880310e6) (w 0x30221a9c81d10a2 0xbcc333859b19f6 0x15bc1de85590aca 0x2184204844907d2)) (q (w 0x1bbc2d8857b050a 0xd4401f85f90d52 0x119c1aa835706b2 0x20742f988030b82) (w 0x2144000835310ba 0xe041dd822e86a3 0xbf4683435386b6 0x2cf40ad43558a92))))))) (q (q (q (q (q (q (w 0xd662e4822e86af 0x3f607e80f712c9 0x3852224c40d13cd 0x322c184834f08aa) (w 0x4d43a7857b1112 0x56a233c21f1972 0x23fc3704549951a 0x17ce09a85488b83)) (q (w 0x20b22fcc4cf1575 0x211440988bf130a 0x310c41d46019182 0x3142894609907a) (w 0x99613285a08c2f 0x1dea2a6c54d10f1 0x22843e6879f008e 0x190e1a888971176))) (q (q (w 0x322201dc4df0075 0x17dc36d46499a2a 0x7c1e280510432 0x13140a885eb0132) (w 0x187c386815b0d36 0x19a4335862512b2 0x29da04cc35109b2 0x78c14c461f845a)) (q (w 0x19cc30183450686 0xb6406687f683c7 0x192e0fe8bbe8533 0x12ca08cc1190dc9) (w 0x245457d84f3129a 0xbc1758845105a 0x5ac44c4667917e 0x38c10a86670cef)))) (q (q (q (w 0x4ec05580a9023e 0x245433b4215977a 0xc02333cbbd0276 0x12c00046778836) (w 0x204c3be882d1116 0x4ec3338169108a 0x16a2025c215177a 0x9f41a3421583fa)) (q (w 0x1a8c16c86730c36 0x58c3f7898b108a 0x57450b80c51026 0x4ec025875b1116) (w 0x443d81d90e6a 0x22620ecc1610096 0x121a0ecc1d902ca 0x5bc13ec8991a7a))) (q (q (w 0x443d841b0096 0x9f22d4c1d91116 0x12c445887b0836 0x199e16c811884fb) (w 0x204c33381711089 0x285c0e3882d0ccf 0x1df443d804b0eb6 0x71e00081d904fa)) (q (w 0x199e15b80d10ccd 0x180c1a282150635 0x146c46042158ce6 0x211417582150d5a) (w 0x20b43338813005e 0x16a413e81c7023e 0x222c43d81d90efa 0x71e000804b0eb6))))) (q (q (q (q (w 0x3dc0ecc9b30a4d 0x63c21c8502842b 0x2ac09d83fb08de 0x85444c815d0a26) (w 0x3dc0258015000e 0xea210ac1c7005e 0x1df417582d90256 0x20b40b88165108a)) (q (w 0x133c4a88b8a84fb 0x1df409d815c8753 0xb640e380f70dca 0x12c3ad82151026) (w 0x4ec1758a308b53 0x19a432e815d023e 0x71c07b88450b52 0x16a610a88130002))) (q (q (w 0x198c4a68af308dd 0x230418086df082e 0x16a40b1877d122a 0x222c143827d1132) (w 0x3dc000804b0eb6 0x20b410a8813038e 0x71e19388c08097 0x7660068a3f03b1)) (q (w 0x12cc31581770591 0xc9c02587a11972 0x21ec0178845105a 0xae40ca421583b2) (w 0x15c17282e10cd2 0xd5c13f875b0c4a 0x314072815b0be6 0x76443d841b042a)))) (q (q (q (w 0xc9c6e58001114a 0x20b402587a11972 0x2304445802f108a 0x9f63768bee842b) (w 0xae64168cb9165d 0x19cc316861b011d 0xd443f786a300de 0x211416c82b8811f)) (q (w 0x5dc3ad81f702fa 0x1e8400082151026 0x2cec41642158096 0x197c3be888b1182) (w 0x56c313870d133e 0x12c3d082151b76 0xc0410088be8593 0x20b426c82870b1a))) (q (q (w 0x21ec062888b1182 0xb2410a877d01ba 0x204a100c04b0f42 0x22fa0ecc20103b2) (w 0x16cc674875b0d1a 0x106c3f6864f019e 0x230426c81d910f6 0x1e846dd877d1116)) (q (w 0x804409802f108a 0x79a0ecc04b042a 0x17da032c0650a4a 0xd4433d420186a2) (w 0xb261a88364842b 0x263a1b2c3510cfd 0xd4434044b386a2 0x16a61a886348a4b)))))) (q (q (q (q (q (w 0x17c22f6c3510bd9 0xd445ae45f186a2 0x17de1a886e68be7 0x18a31ac3511685) (w 0xd44380406386a2 0x172e1a885ca8ccf 0x11a26dc35109b5 0xd44501404786a2)) (q (w 0x19fe1a88d608cf7 0x2d22207c351081d 0xd440cb468186a2 0x4de1a88136832f) (w 0x32ca219c3510865 0xd44108468386a2 0x1e61a880788423 0x1622109c3510425))) (q (q (w 0xd440c8458986a2 0xdd61a883748323 0x1282157c351055d 0xd462e18385092a) (w 0x109a03fc02f00fd 0x340da442782ae 0x6d622b81ee801b 0x21620f7c07f1089)) (q (w 0x25ec56e43fb87f6 0x137c4f6449581ba 0x202c67887228943 0x17b425946879026) (w 0x1a3615e89f90512 0x2322349c1d1175d 0x1e0c44889d90246 0xc0c1a3884a8247)))) (q (q (q (w 0x315c35187df0ce6 0x22446b28a7d05a2 0x27d423a80010896 0x8bc1bc8a970492) (w 0x1f7a181c86f0702 0xc0c57484430b92 0x27d44378381045e 0x14b42ab83e68607)) (q (w 0x23044d28b0f0606 0x9ec3a843038a2a 0x7d40dc43e78ec2 0x1d6a166c245059a) (w 0x17b43d080c902be 0xbac19085f50cf6 0xcf43e888a5105a 0xc5c02983188193))) (q (q (w 0x110e6c2834480a7 0x14b616c80cd0571 0x3142abc513013d 0xa1c15c89830d2b) (w 0x65215cccb9105a 0x71c416469b809e 0x11421286c2838f 0x1e421c846f045e)) (q (w 0x34c2518c530856 0x56c00f809f018a 0x28c4331862b15ba 0x20b43e88863038e) (w 0x8b4296875b1972 0xcf415b891100f6 0x19a41a182550e6a 0x28c411b80550cba))))) (q (q (q (q (w 0x11665c882d0886 0x97c03dc06f0cf5 0xb5c16980450bea 0x19a40ad8343046e) (w 0x110c331865d0c56 0x20b43e888a51462 0x5cc39a40459972 0x1f440ad867b00de)) (q (w 0x22942bf869a838f 0x197c376831d0b8e 0xb6c2fa81c70c4e 0xa1c3e888a505ae) (w 0xc84296875b1972 0xc9c19e82eb0646 0x17aa0e3c82d008a 0x10ca175c32b1902))) (q (q (w 0x13dc1ce801b099a 0x2534089811109e6 0x2ab402686570c32 0xaba19ec0cd057a) (w 0x13cc27b801b0266 0x18ac4a6811302b6 0x2a9a00dc0cd0c32 0xa4409984cd0b4e)) (q (w 0x183c32385ed0592 0x24422080b50c1a 0x44c08883a1003a 0x1a340cb401d8536) (w 0x4cc01084cd0736 0x1afc0ad84f309ee 0x7430a861b0c4a 0x27ec2ec82bf0536)))) (q (q (q (w 0xcf400d87030cae 0x17d200dc48f019a 0x2f640ce401d8bda 0xc6c4ae89a88123) (w 0x44e1ae8a50816b 0x204a0cbc0c50581 0x54048419d95fe 0xa6e5e980548523)) (q (w 0x16b2157c93700a9 0x33455642c98a32 0x2f4a1cdc2df067b 0x2884495437d86fa) (w 0xe86143839a873b 0x10965188939109d 0x90416881bb0575 0xc7418f81fd069e))) (q (q (w 0xa1c32b86631462 0x380447387488483 0xbf46fe42bb9062 0x4d440d434f85e6) (w 0x17c46ec44339076 0xf1e07383c68883 0x4d414384cf1431 0x146618f87490ec2)) (q (w 0x1e0a0e5c58d0395 0x201c2d6426384c6 0x29c2e1452d93c6 0x1c1c50040a78a26) (w 0x7d42c844c38986 0x170a0fac245048e 0x272402a460f88ea 0xdfc018846a8c2b)))))))) (q (q (q (q (q (q (q (w 0x33644c64031949a 0x9c402a446b85a2 0x11c4231847284e3 0xfbc277829c88c7) (w 0xe44011809c853b 0x37466a8c1109ee 0x25343508983009a 0x13614388d70cae)) (q (w 0x1a0c22f839109ed 0xb02238c4dd09b6 0x11ce06e896d0042 0x31bc4d187e903b5) (w 0x52c51844db805e 0x186432f81110292 0x44668686570ca6 0x20ec44886391105))) (q (q (w 0x346c5b341498eea 0x298c02a414b9232 0x1254290820a89df 0x186e1b286c88c33) (w 0x6a31cc3271555 0x4d4283842d0f62 0x17f419c81b7097a 0x13200dc41b0d3e)) (q (w 0x25340da8ba10792 0x20244118d0d0cae 0x6e00d87c3110a 0x2242026c3af1945) (w 0x1a8c38287ef184a 0x14e460f8822836f 0x17dc5a58a7c875f 0x25fc267841b0b6a)))) (q (q (q (w 0xf2665186b30e2e 0x10b633883ef173d 0x12f64118da31065 0x373a283c9371099) (w 0x20922fecd651c26 0xdf40fa4647897a 0x18ea0fac1d117a6 0x220a0e2c1c50402)) (q (w 0xcfc147468d91d2 0x18d219fcd0d051f 0x2e34221866908e6 0x95e193828704ae) (w 0x4d445681910fd9 0x11ec23c80dd0836 0x1a9604f898903a6 0x2e32353c5111115))) (q (q (w 0x19cc32c8603067e 0x1ac606e8c92867f 0xf2421083270f69 0x35f235dc47b0b6a) (w 0x11ec1d887a501ba 0xc543d046c19312 0x1b163c787a50f7e 0x1a12367c0dd1c35)) (q (w 0xaac3b446858be2 0x1b4e1938c2b084a 0x1a1a36acc3d0fd9 0x1b52343c17f0d66) (w 0xb4451a46d5884e 0xe44014809c8db7 0x117c60882bf09ee 0x1374098896d129a))))) (q (q (q (q (w 0xd5c33486710456 0xb6c19389851b86 0xc94212409d88f6 0x231c1938a308457) (w 0x27ca1c8c849102e 0x117e2138719018a 0xbe226ec3270849 0x5dc3b642f98f52)) (q (w 0x30ec1748aaa8dbb 0x67a370c88f0ea2 0x34ec1838cfd0c92 0x117a0cfc1d110a6) (w 0x18943868375028e 0x19a433584910912 0x1b841748b8b12de 0x16d4193819f0ea2))) (q (q (w 0x22140e882a31122 0x27a0cfc88f1046 0xb6c59343078c1e 0x1b9e4c4847b050e) (w 0x340a375cca907d5 0x8040f286070646 0x1afc03786730bda 0xfbc20687210e46)) (q (w 0x1eb406a80db0dd6 0x1b3c70d880b101a 0x106c09a81570dce 0x1bd623d86ce8c0f) (w 0xb9c1af83bf0c61 0x85c617832f0cb6 0x20942fc84cf0842 0x160c2e18a8708ea)))) (q (q (q (w 0x85e41887b1103e 0x12d41dfc4cf0bed 0x18c604f87b1104a 0x1d2432d8d31183d) (w 0x193c3b5863102ee 0x55c10b809f0836 0x20cc41885b50a2a 0x26ac02a42179036)) (q (w 0x212446386319b96 0x1bfe2068d8a8df3 0x1c0602a8dcb07d6 0xa8c716837d0fbd) (w 0x14d44d68a1d1356 0xe14380838503a2 0x4fc0048aa086fb 0x1cc3048727082e))) (q (q (w 0x4d41be80031096 0x2654385c308ea 0x1bac0fa86ff00a9 0x11ec35d8e1b018a) (w 0x7921bec41b026a 0x1542c0845f11a2 0x5dc39d840117fa 0x1f7445887610302)) (q (w 0x14540ab8631113e 0x30ac36e41e58b06 0x79441e884b0e96 0x27c20d833906fa) (w 0x85c37c81350012 0x236c48c86948013 0x205c1c886630c56 0x14bc2ff41e5826a)))))) (q (q (q (q (q (w 0x1d841afc49706be 0xd7c3a5437d90de 0xe841be84dd106e 0xd7e2e1838504a6) (w 0x206414382db1305 0x106c09a86070da6 0x20040a5884a88bf 0xd7c0a5c09f08be)) (q (w 0x2410b813503ca 0x66e0cd8be68013 0x2067c0cf0e95 0x10041ab40098012) (w 0x29c3704217884e 0x174a1afca871106 0x92429b8b8d11c6 0x117e2da85a10b36))) (q (q (w 0x23845c68a9d0ba5 0x179c38a87110ce6 0x16d4193845f0ad2 0xd7c04f81d308bf) (w 0x14d64118327111e 0x1c8439680670d7d 0x220c29a83ef081a 0xd7c04f8055111e)) (q (w 0x36f2033c823064e 0x117c24187510302 0xd7c04f80670812 0x1544118327111e) (w 0x20ec0008891033e 0x11d450240678012 0x67e2e18be71746 0x1fdc555860f1ba1)))) (q (q (q (w 0xb6c4118891064e 0x20ec44780671012 0x164c441435f8012 0x170c1c28475158a) (w 0x1a641bc84228a6b 0x844418635158a 0x2b746a0809d025a 0x253429a809f1ba2)) (q (w 0x19c4312896d12fe 0xd7c44889850cd2 0x223c033880905b6 0x1f0c44288231076) (w 0x29cc4db40098012 0x170c25a406783ea 0x240c51a409d88ea 0x27418a82d10cb6))) (q (q (w 0x207c412857d00aa 0x26da1afc831105a 0x108e63281cd0ac6 0x27a29ac81f0db5) (w 0x23842d585d70836 0xd1c334866d0e2e 0x20cc12e85b50a6a 0x73421184ff0e4a)) (q (w 0xd7c2be8055094a 0x244118831105a 0x7ce0f9851286bf 0x19a43128c8f03e9) (w 0x20446d4535868e 0x19c062809f0692 0x19e44c81cd03ea 0x7aa0f9c1f300d1))))) (q (q (q (q (w 0xe5c1ca899f05ce 0xc84624895b034e 0x8042f684b30646 0x133406a8bc71412) (w 0x8f403a80770996 0x17dc70d82370476 0x7cc04f83490836 0x1f44452806700aa)) (q (w 0x19e09a85151132 0x11d423d85c3013d 0x73203bc31500eb 0x7ae2be805510e6) (w 0xd7c00486f900ce 0x7ce217835280cf 0x2403381eb1115 0x7ae31888c080cf))) (q (q (w 0x1cec12e86db0a69 0x74421189c5094a 0x7ac318857d00aa 0x7ae004806706be) (w 0xa142c28acd19f9 0x1c3447085ad0bce 0x19a4335866d0e2e 0x97419385b5171a)) (q (w 0x108c27f872d1122 0x222c2be8055039a 0xd7c03381eb111e 0x244415c40678012) (w 0x7ae03380091026 0x20c448783151049 0x1ec46d4237813a 0x17d42e386f30c5a)))) (q (q (q (w 0x1a54556407b850e 0xc8403d82d71306 0x145412e84430646 0x1a9203dc287026a) (w 0x106c367820b0a8a 0x205c143889d013e 0x7ac0f282368477 0x25645dc42b980ce)) (q (w 0x1c403780d5099a 0x1c8470d85f70d66 0xfe42e1809f1312 0x263415a87ad04a6) (w 0x8dc09a851505b6 0xc1e183831486a7 0xd7e391872f0a22 0x1b9c06e84e91015))) (q (q (w 0x236c0628513013e 0x19a43388625129a 0xd4c1af825d068e 0xd4e11b813502ae) (w 0x106c38f81730ed1 0x2634053809f1312 0x2cba0b9c2db12ce 0x170c2898253018a)) (q (w 0x1b3c18a880a86bf 0x5cc1af809f0dce 0x8dc09a82b906a6 0x5ce033815703d6) (w 0x202428882db060d 0x5cc447888b1106 0x2ab20b9c0670012 0x79441842b983ee))))))) (q (q (q (q (q (q (w 0x170c1c280e883cb 0xa423f868481d3 0x3044099812f08c2 0x106c56e80dd1a82) (w 0x25b44bf80e9013e 0x9741a386690c4a 0xa63d8881f0a2a 0x106c24a817b084d)) (q (w 0xfac2498379013e 0x243c01487250816 0x5cc0f581e50ffe 0x354504402980ce) (w 0x12446d8c4909ae 0x19a4335862512b2 0xc945f0807100de 0x9740748769013e))) (q (q (w 0xad440287ad0556 0x15f409a81e505b6 0x127414382b8856b 0x282215cc5c304a6) (w 0x25640248c4909ae 0x1bc334866b01aa 0xc941a3835700e2 0xaac391876904ba)) (q (w 0x27c62281350f5a 0x4d42be82b50572 0x12543698818856b 0x249404f83790836) (w 0xa409a82b50926 0x5cc03381eb03ca 0x37443fb88908053 0x223c40482db0926)))) (q (q (q (w 0x19c0b980291046 0x1bd4053809e8053 0x1fc40083a10e96 0x206c219883b107a) (w 0x189c2e8827c80cf 0x27c36789191306 0x1fc400828701d2 0x10cc41d883700ce)) (q (w 0xa442488451036 0x7d402a40098012 0x2600480008053 0x155a033c2371059) (w 0x15203fc0c501ba 0xb6c0cf4173839a 0x36da0cfc5c304a6 0x1ac20e6c1d10c92))) (q (q (w 0x25b423982010d2e 0xd1422186690262 0x6fc34d41e5850e 0x25b432e892b063a) (w 0x556060815483d7 0x17d20fac5330025 0x8de09a867f110a 0x9f64b6865d0739)) (q (w 0x179a15ac25d1af5 0x2acc2d281c98392 0x2d467d809e8573 0x7f402d81450152) (w 0x92467a82430352 0xc9c5c58b8d05a2 0x9ec082890080b7 0x19ac32e89590e1a))))) (q (q (q (q (w 0xe9a05ac3270cd2 0x35ac02883990782 0x1c2c57c8ca309ea 0x198c32e86ab129a) (w 0x4d405a805b0722 0x240ab888f14f6 0x15441888c7064e 0x14600488b90afe)) (q (w 0x1ec404f84b50791 0x238458385d480b7 0x1a042b484f50d6e 0x122c24285830bca) (w 0x97a082c4cf185e 0x175429e866707e6 0x1c444a688e109ea 0x160c12481050e26))) (q (q (w 0x133c61784850afe 0x253434084f4820b 0xd1c33586710e1a 0xcc4242848b020a) (w 0x243c4f68c2f065e 0x160c267805b03ea 0x1542da87b1104e 0x416411882b0afe)) (q (w 0x51602880091066 0x13241ff831f00d5 0x1d843c18bc7017e 0x7f40dc8aa70dd6) (w 0x9ac20d833916c2 0x91c32682a30492 0x375467a809f0762 0x4c0fa844d000a)))) (q (q (q (w 0x1ae715889102ae 0x24ac27d81df0d35 0xc8414386590c06 0x13c205fc4250646) (w 0x6a605f86ad0d7e 0xb6c1a381eb0cd1 0x1cec2248d1e83bf 0xd940d381dd04b2)) (q (w 0x132c33385d90916 0x2fc0d48705099a 0xc8c06281df0492 0xb6c2128aad0642) (w 0x1ac0a58819050e 0x22c43ee857f00aa 0x2444888bb1c56 0x152035c14500a2))) (q (q (w 0x1b842bf80ef0956 0x40404f86bb1112 0x65205fc3270026 0x13c1048b4d05ce) (w 0x2c3405a89ed101a 0x4d4267895509ba 0x12ba0a5c3270b6a 0x26141dc86690a3a)) (q (w 0x16d4444880905b6 0x372c0a541a9864e 0x1ac05f81a90297 0x1460a280510012) (w 0x2c340fe8d6d0229 0x1ae02a83270b6a 0x9ec32e870b0391 0x1f1c23582851672)))))) (q (q (q (q (q (w 0xb9c17182d1064e 0x2fe44e82e90ea6 0x16aa08ac3271671 0x180c377870b0572) (w 0x51635686a912b2 0x28c0a286451711 0x33d43e480e5016e 0x330420d81150492)) (q (w 0xb9c3a980bf013e 0x1f1c16882e305d2 0x135419385b51126 0x1374405806b13b2) (w 0x15fc441868d00aa 0x227444f8009112e 0x28e2c18051104a 0x1754640853b0b95))) (q (q (w 0x197438688e10bce 0x2e2c334866b0cda 0x1ac26a84d30146 0x16d42c188830d1a) (w 0x209444f8327113a 0x2402888970afe 0x28e210840680a3 0x101a05bc0090c5d)) (q (w 0x11ec04f80b70296 0x21c42da83270146 0x2442689170012 0x24028885900a2) (w 0x31c037820080a3 0x17d412f85890196 0x7dc68640a3834e 0x2ae41dd8376816f)))) (q (q (q (w 0x236c05fc09f018a 0x55c31288910a72 0x1a3a063c1771066 0x92428685a11936) (w 0x288c1a3809f08ea 0xba406386691282 0x21bc2c181770ec2 0x12b408e40c78812)) (q (w 0x325c06281ab0172 0x23d43ef83bb077a 0x18942ba8ab907d6 0xd145e3866903fa) (w 0x60425281210812 0x3142a440b990de 0x2c4030811d032a 0x2c6090814f02a2))) (q (q (w 0x197418d806f0329 0x28ec26480b10c3a 0x16840fd8571095a 0x2e4124825519fe) (w 0xb9c3b081810e76 0x22c416882e305d2 0x1e0c090840910de 0x2c602a84a51066)) (q (w 0x184c5c4810701c1 0x2edc1db8891030e 0x7f40278ab90be2 0x18fc18d801f0516) (w 0xd5c334865d12b2 0x109440c80b10686 0x31c20087830242 0x1f742bf80550b3e))))) (q (q (q (q (w 0x240ab88331176 0x2448b8051118e 0x23d44908a548163 0x16205cc6250cba) (w 0x33fc2d081870082 0x2e43348b8d0492 0x129420481570f02 0x169c02b84c68083)) (q (w 0x2acc18d85e7032a 0x16632f899f0e1a 0x95402c86270145 0x16840bd85690e72) (w 0x223c09a81150492 0xb4417082e50082 0xc9c3ec88ad0b06 0x1d7c14c88170812))) (q (q (w 0x1974140404180aa 0x19ac386866912b2 0x114c54180be80b3 0x19a4312888f026a) (w 0x2c43af80411716 0x22e42bf80511062 0x188c03e40418012 0x28ec26485eb0e2a)) (q (w 0x16842b48571095a 0x48402c8be10492 0x5dc0c087810e72 0x20c419384090082) (w 0x10602880b110d6 0x29bc26482ef013d 0x19b438688e10bca 0x34c41d740598cd6)))) (q (q (q (w 0x179426482ef013e 0x1c1437e862d0e1a 0x92467f85370baa 0x1b442b48059068e) (w 0x10242da865b0e92 0x15c4079836280b3 0x105c20d85a1013e 0x208c4ab864f0492)) (q (w 0x1dac20485b5121e 0x15a40fc407d82ee 0x100403e86d10147 0x55c204805902ee) (w 0x2c402085b500a2 0x4d4264806a80b3 0x117c23a87511476 0xba43ac857f0812))) (q (q (w 0x4d41ba406b8b06 0x61c2e581471902 0x13f42ea8413073e 0xf3c32e870d11c2) (w 0x19b426484370a12 0x7e423a86690cd6 0x1ac31c8b8b13da 0x16d42c184ed02ae)) (q (w 0x1bdc22f406b864e 0x17a4264840900fb 0x16d45c6866b0e1a 0x356c2a840b9864e) (w 0x13ac1b680c508a2 0x179c38a862d0e32 0x168c23a85690ae2 0x16d422f85a100fa))))))))) (q (q (q (q (q (q (q (q (w 0x102412482d1064e 0x2c402c806b0172 0x2e6020800900a2 0x5dc05c8d6f0c71) (w 0x16d402c832700d6 0x2c402880090082 0x16624e809e8083 0x1d6408a81810385)) (q (w 0x37c40ec857b080e 0xba465a84a50ff6 0x233443882d105b6 0x4d409084e080d7) (w 0x172c10a8c810d5e 0x23842ea8585073e 0x19b428483cf0cba 0x27b40fc84370cd2))) (q (q (w 0xc9c03586391716 0x10443885b5109a 0x2402884ed0162 0x10ca028c84b0083) (w 0x13c599406b8082 0xc7455185e501b2 0x180c355870b02b6 0x1bcc37887170c5a)) (q (w 0xb740ca404f899e 0x2a8c2ea80b180ae 0x197c4cf88e1063a 0xc7205cc6270c52) (w 0x11b430183870c96 0x17e42f284750e2a 0xe6434040bf899e 0x2a8a063c4f509e6)))) (q (q (q (w 0x25645f9831d0162 0x1afc35986590c06 0xa1c50c832b0652 0xe642e540b1899e) (w 0x13d427983cb0197 0x56c06280bf0162 0x16b429185170172 0x105c20f8419009e)) (q (w 0x286426183290656 0x27c0fa8801050e 0x20fc3da84cf0d76 0x1542bd85b51036) (w 0x1ac41d88430afe 0x24020884900a2 0x15742728030809f 0x1db420d809f05de))) (q (q (w 0x1bb43868b3b0b56 0x206c41b865f133e 0xbba018c8490b6a 0x105c20d809f0a96) (w 0x1ac55484c680d7 0x31455c83b70776 0x16d4018862702b6 0x20f4219884900a2)) (q (w 0x10400487cb009e 0xbac1e285ca8063 0xe3c24485e515f2 0x28ec286874b0992) (w 0x174c3b6847502ee 0x267c38688e11676 0x20dc31386290cbe 0x174a058c4090b6a))))) (q (q (q (q (w 0x23843a585d5021a 0x131c3b686a902ee 0xedc1dd806b1856 0x2c40ad80c51572) (w 0x16d440d80310a2e 0x210c2bd884900a2 0x1f2c027883d0866 0x10441d80410012)) (q (w 0x142c28485e68063 0x1dac04c83428083 0x13e41987b10802 0x26ea018c0310001) (w 0x292028c91b0af6 0x2bb4544406b954a 0x1d8204cc4cf079a 0x96c1a340b182ee))) (q (q (w 0x9a40dc40b985ae 0x2e0c11740bf8d22 0x3ce24f8b8281c3 0x3152083c2fd05ed) (w 0xc9c16885b30146 0x20646e78ae90362 0x128c08140a384a6 0x2c00a89950aa6)) (q (w 0x7840c981c4802b 0x45619582368207 0x343409681030581 0x6840cd4103850e) (w 0x195c4a684e88243 0x4b4098810300f2 0x8c62382c080f3 0xf2440c40238042)))) (q (q (q (w 0x205c4c4812d9012 0x516276802f0f5a 0x51e44586f5117d 0x1f0c040807915b9) (w 0xa1c06e86cf0046 0x74c23d823a8047 0x5140a3857d0046 0x8e276802f013e)) (q (w 0x22fc1d080a70eb5 0x3c409040799972 0x16d4447408181ce 0x236c053c5ad1122) (w 0x195c329862b0dda 0x31745fb81bb0582 0x3145288563170a 0x1e42be80550a26))) (q (q (w 0x1a412984ff050e 0x145401780230b86 0x20b419b88328047 0x8c4188823013a) (w 0x2764540402389da 0x203cc4ed0e32 0x133c40c40238046 0x20244f5841b154e)) (q (w 0x27c276802f1312 0x1d4416f801a81cf 0x109c09a847b02ea 0xbc137821f1bfe) (w 0xcd200dc0dd09da 0x103435083eb06f2 0x1cc160872d0cae 0x3740ab86cf047a)))))) (q (q (q (q (q (w 0x1b040e940f1850e 0xbc00d805501e2 0x8c07384ed02ae 0x27425e401b813e) (w 0x27c07380dd0036 0x1b8c4fd401b89da 0x1d4444885b505be 0xb7c1be40e7911e)) (q (w 0x2a245568a7b099e 0x2041db80e7026a 0x31403c800d14a2 0xe140ab8bd90a26) (w 0x170c129828708ea 0x8e00d8023005e 0x1e415d800d0101 0x20cc06285b5099e))) (q (q (w 0x94c23a81570a26 0x207c017801b0b86 0x401188231062 0x8e0ba84268037) (w 0x22fc1d081830eb5 0x22644098cb9105a 0x1542be801b005e 0x60c591874680f3)) (q (w 0x170c51d809f0992 0x205c405880913d6 0x1dd2040c02f04a6 0x220c078c7fd02fa) (w 0x227a090c2871122 0x28ec5188bef0bc6 0x189c264865f0dda 0x1b3c48c892d08ea)))) (q (q (q (w 0x37409081350836 0x48600d80790102 0x1d4c3bb800d078d 0x227444f83a10b1a) (w 0x144c07488830d1a 0x55c5ec8121013e 0x3600d80790102 0xfd43a481811a6d)) (q (w 0x27c411841b1066 0x34418882501d2 0x55c03c8bd90102 0x3600080550036) (w 0x1da420d8c2b1031 0x20242e1837b013e 0x94c3ff88171016 0x19640db4079805e))) (q (q (w 0x1d4424182df1a1a 0x22443fe877502ee 0x220c040c0dd050e 0x10dc30d4121911e) (w 0xe4c28281990786 0x1254105827f125a 0x51609a841b0d9e 0x48614380dd0242)) (q (w 0x105c3a983c71541 0x1a3444e820b0742 0xd8427f80e91106 0x27c1c28069143a) (w 0x8b428a82870242 0x1a600d8079001a 0x1d24090c3f51065 0x3a404f841b0306))))) (q (q (q (q (w 0x207c4188823104a 0x1a600d807900d2 0x37fc34681350101 0x220a040c0dd043e) (w 0x31425c4147950e 0x27c0a38135043e 0x9bc00d80790102 0x27a006c00d00d2)) (q (w 0x1d242138339134e 0x2094204818302fa 0x1a400688311046 0x11a2006c0010036) (w 0x6e1b0836706b6 0x1a606e8d7d1181 0x1a403cc351013d 0x2264409888b105a))) (q (q (w 0x8a2034c0550afa 0x26a46be89590d0e 0x20642e184cf013e 0x94c405880913d6) (w 0x40a040c02f02ae 0x104432c84730262 0x10d423e86bf0d66 0xfe43ba81750ea2)) (q (w 0x222c448872d008e 0x37414387c3110a 0x381c0ba81228207 0x37408186cf1afa) (w 0xe4c30d81988207 0x82c1e184370247 0x1b3c161892d092a 0x220c34688930836)))) (q (q (q (w 0x374233826d0206 0xa1c1168157013e 0x1a428a808106a2 0x1b52034c00d005e) (w 0x191c20d827702ea 0x1ffc411809f01ba 0x1a41a88825005e 0x1ff44604069801a)) (q (w 0x5f404f877d01ba 0x204c416819d01d2 0xbc02a857d1afe 0x8a2040c069001a) (w 0x1ba449685b30616 0x206420d876909b2 0x55c01788090556 0x51407888908207))) (q (q (w 0x1454081828701ba 0x184404f8081045a 0x1fb2040c00d00d2 0x374213876b186e) (w 0x208c3ff817d0836 0x1a4308809f0102 0x2062034c00d005e 0x20640588091afa)) (q (w 0x16f418e8115062d 0x8e40e081bd1122 0x1ac46f185ad0326 0x1bb432a8081050e) (w 0x1cac31386290cbe 0x27c21885970452 0x3c66c88157005e 0x12f2081cc7107ad))))))) (q (q (q (q (q (q (w 0x165c41282770452 0x40c04f843101e2 0x16bc02a8b7109fe 0x15040ab802f05e2) (w 0x3403489c318e2 0x1364180400d8002 0x2304078c41b00d3 0x109a08ac88b0efa)) (q (w 0x33404c413182fa 0x22ec32181750eb2 0x1d6a0a2c1570af6 0xbc65a80cd02ea) (w 0x2304023877d0132 0x21640a287d1114a 0x101c0178cb5050e 0x1662023c001001a))) (q (q (w 0x103414640238046 0x8e0178022828b 0x270c1848e15132d 0x109c0ba80e704de) (w 0x11c09a8023133a 0x14642cc40238002 0xbc4ec8a7b02ea 0x13d423a84db019a)) (q (w 0x265c14683ef09ee 0x198432a8bf305a2 0x9140fe81bb063a 0x3744a6809f0486) (w 0xbc143821f0482 0x8c006804704de 0xbc4f540238002 0x111c5c840e78046)))) (q (q (q (w 0xc242ef846f132e 0x51e017825304de 0x1bc04b848f0881 0x105c2618aa7003e) (w 0x133c062845708de 0x25141878c2e803f 0x1eb400f8818812f 0x3140a3881704a6)) (q (w 0x169c18e401f805e 0x197c38680570d02 0xfcc31384190d16 0x56c4968a8907ee) (w 0x206400f84cf079a 0x160c40481450e46 0x20344ce804704de 0x7e01780e70046))) (q (q (w 0xac408e8a070311 0x5d41378a110676 0x8a45d2817f132e 0x2040ab802f018a) (w 0x11c129801f013e 0x40178023133a 0x1542bf88f2803f 0x1d640ba86428047)) (q (w 0x33414381570afe 0x39e006801f00aa 0x8c0738dbf02b5 0x3400f8055050e) (w 0x7c02a81d50002 0x1a3400fc00d005e 0xc7c059814c8047 0xb7465e82d500c6))))) (q (q (q (q (w 0x136c5f9860d113a 0x10bc24b86550cf6 0x1cbc297866100de 0x6ec0a2828d063a) (w 0x90c122877703fa 0x33404f875302ea 0x188406e80d301b2 0x341378241043e)) (q (w 0xa1c3e3889310ae 0x11c00f802f1016 0x7c44b8d510046 0x213200fc001001a) (w 0x11e00f8023801a 0xf1441985b51435 0x256438684c51412 0x2a5427a86b30d6a))) (q (q (w 0x125c26d88311046 0xa3412283ef0a5e 0x5d43b5815900de 0x334069809f0e92) (w 0x1ec440f80dd01b2 0x1c9400088250ffe 0x15fc02a826f028a 0xbc023800d1056)) (q (w 0xc244184063803e 0x179418f85b5132e 0xfbc2d085690bd6 0x208c41984cf09ea) (w 0x189c312870d0d66 0x11c1378001104a 0x20ac2bf80550a0e 0x136a059c00d003e)))) (q (q (q (w 0xafc16f88310a06 0x27c27a86bf0cb2 0x20cc3a48cdf099e 0x6ec411871902ea) (w 0xa3412283ef07fe 0x15413780630166 0x34415881f0afe 0x7c412802f0ffe)) (q (w 0x32d4199801f808e 0x7a023c00d005e 0xe6c43840638306 0x34e098801e8167) (w 0x126c17a85c906e1 0x2cc1338c53096e 0x7c04580d3043e 0x26740238063050e))) (q (q (w 0x1a2a031c023001a 0xf0c02b84370726 0x24b424a831d10ea 0x106c32f86ed04fe) (w 0x56c20386270d9e 0xa1c031809f0262 0x11c0068023003e 0x8e006802f196a)) (q (w 0x11e017818514fd 0x8e00680231199 0x15e2bd80650eb5 0x90a011c0230001) (w 0x3544204826f0fc2 0x34011801f1056 0xbc0468046801b 0x8c0c181f70812)))))) (q (q (q (q (q (w 0x8e46ca4047803e 0xc74160831f05a2 0x18e1438a31016e 0x5f43b48b3b1031) (w 0x19540318809005e 0x18a432f899f0e1a 0x60c023815b0c4e 0x34069802f003e)) (q (w 0x162006c0010046 0x378a00fc1f701ba 0x20b2011c0df11e2 0x208c39288331abe) (w 0x1e846af87a6808f 0x32a02cc7970e3a 0x13d459a83d10432 0x2534385815109e6))) (q (q (w 0x198c32e84190c42 0x2d1c3f586df0602 0x2224267882b0ef6 0x74c01d877480c7) (w 0x2a62032c823111e 0x11ec01d408b818a 0x2ce08f82a0811b 0x29e1438de3014d)) (q (w 0x72c0f481750549 0x2f442e140b78f4a 0x5e447f85bf01a7 0x1e7c3cc802f02ea) (w 0x171206cc7a10af6 0x253404f80590872 0x1b7c18086630836 0x317c05b80d90ec6)))) (q (q (q (w 0x1e5c2bd879f0f4e 0x1e343cc87a1050e 0x137c0f44059801a 0x2de41688331062) (w 0x223c3a882df07f9 0x2de70080b681b3 0x39e23a85c311a9 0x180c2038b3b1175)) (q (w 0x1c3435989590d7e 0x7b406981318d6a 0x51e2bd826301ce 0x1acc06c895918d9) (w 0x31fc0da81ed0cae 0x2dc61a8147013e 0x1634445414784c6 0x2dc0a388bf1182))) (q (q (w 0x337c03c40b784c6 0x51e426872507f2 0x23f43bd813109e9 0x19dc3a84131986a) (w 0x30d4154847d1c0e 0x1dd43b285f68297 0x16f40f08194829b 0x17a42b58d0d0582)) (q (w 0x2cd4068831700a6 0xa1c4488751065a 0x256443a814d18da 0x195c33186f10e26) (w 0x52c0f681b50d66 0xa1c0988351013e 0x30d42be857b028e 0x184246868a8263))))) (q (q (q (q (w 0x176c60a8b3507a2 0x1aac4a6870b02a2 0x1064331865d0c42 0xcb4180812b0dbe) (w 0x1cd43be88c11116 0x20b4452819d0eb6 0xbc61a80b70262 0x1640b1816d02d2)) (q (w 0x106c03c885880c3 0x27642c68301113a 0x1ddc1438883113e 0x1640b18061104a) (w 0x25a02cc00117b2 0x1e944fe82a51a9e 0x270c64640618f4e 0x5d40308309132e))) (q (q (w 0x1544ce805904de 0x186006879f0afe 0x1e9c3b1858d0f2d 0x25343858ab680f3) (w 0x7f418b86630cba 0x1d8c26f832d0486 0x1e9c3c6828700c2 0x15fc02c805504de)) (q (w 0x186000800d0f3e 0xa9416f8d4f185d 0x1cfc3d187a513fa 0x2de23e85f6812f) (w 0x40c3cb8c5f013e 0x1640ba873f012e 0x1843d185150f0a 0x1e43d24097801a)))) (q (q (q (w 0x343c680970f46 0x1e5c33b809e80f3 0x1d8c26f80790206 0x1843d18287012e) (w 0x164006878d0f4e 0xc5c1f78abe80c3 0x9bc12181fd051a 0x15fc26f832d00aa)) (q (w 0x23547018c39050e 0x5a402c802f1c02 0x16d415d407982c6 0x20cc3b5883109be) (w 0x176428e8bf2812f 0x1d8445d88c705be 0x1adc47086bf0cb2 0x24408f8a148263))) (q (q (w 0x9bc02182430482 0x4c4031857f00aa 0xa1c2c1802f129a 0x13ca048c4a7012e) (w 0x29f2048c091186a 0x19403180a70a42 0x1acc09886f112fe 0x27c61a84f3036a)) (q (w 0x1642c180790122 0x5a40b18097050e 0x1d42032c00100c2 0x172a03cc73d1676) (w 0x28402a4091841e 0x20ac26d857f028f 0x11d40b1816904ee 0x15fc03188ba829f)))))))) (q (q (q (q (q (q (w 0x160c26d80a100aa 0x27a0a8c16302d2 0x53c14381510296 0x58c0b4805908ea) (w 0x18a0a5c06500c2 0x15fc45d882b050e 0x129c0ed80a100aa 0x1642c1802f1386)) (q (w 0x194030816302d2 0x1d2406884bc80cb 0x1d842718890829f 0x3444768d8e82a3) (w 0x25640a8806300f2 0x195c331871312fe 0x30d427981b50d66 0x19404f814f050e))) (q (q (w 0x5a402c85830296 0x18e000806102c6 0x129c13c826f0159 0x31dc06c4065805e) (w 0x31fc0a681b50cae 0x5a404b8065013e 0x18c61a80010a2a 0x19602c806102c6)) (q (w 0xd3413985fd001d 0x157c2aa802b18aa 0xbc422a810316e2 0x5a401780650a82) (w 0xae030805900c6 0x31fa030cbd500a9 0x1634441406381ce 0x227c3bb882500cb)))) (q (q (q (w 0x292203cc89d0002 0xc2450881db159e 0x154137899d0142 0x5a401780790afe) (w 0x343cc8163112e 0x2fcc16485d480f3 0x227204bc2870b6a 0x196000882500ca)) (q (w 0xc0420d8103013d 0x227c032888313b2 0x1ddc03c8001050e 0xac3cc882502c6) (w 0x231a015c00d00b2 0x1e8a02cc8310502 0x1e5c0be87630b1a 0x1e943d3878d0056))) (q (q (w 0x1960158171001a 0x9bc70481b30485 0x1e7c204857f00aa 0x5c4006817d0306) (w 0x286102805480f3 0x152056c20300a9 0x74402a40d9839e 0x52e53a805481cf)) (q (w 0x2faa0a6cbbf00a9 0x2f5c02a414f845a 0x566619805482af 0x1520b6c53f00a9) (w 0x302402a417596ca 0x5fe3fd805482f3 0x1520c0cbbb00a9 0x15bc02a418398c2))))) (q (q (q (q (w 0x61e63e8054830b 0x1520c4ca3500a9 0x165402a4195847e 0x67614680548337) (w 0x1520d0c3e100a9 0x20c02a41a988ba 0x6ae4ea80548107 0x15201ac03500a9)) (q (w 0x2bd402a40438086 0x6ce34980548363 0x1520dbc2cd00a9 0x129402a41b984ca) (w 0x71611681d6837b 0x1520a2c14500a9 0x41c02a40bf817e 0x7260e68054820f))) (q (q (w 0x1520e5c42300a9 0x32ac02a40a38146 0x15613e8054839b 0x2e00580110521) (w 0x2008c9fd17dd 0x16720e7c4ff1bc6 0x6a41f6855b1932 0x15fc0a380611656)) (q (w 0x58c0178811196a 0x2dc084406182d2 0x18428a80010b86 0x5a43a387ad04a6) (w 0x1da4405880909a2 0xbc006878b02c6 0x170c084402b8056 0x1e9a030c47508fa)))) (q (q (q (w 0x42420d876300d2 0x1e7c074879702fa 0x1e84000857b050e 0xac006802f0f1a) (w 0x1e205bc02b02e2 0xac05b80650b5e 0x1940b8879280cb 0x1e2a032c02b001a)) (q (w 0x194015800d02e2 0xc4294400d805e 0x4dc0d3402b801a 0xc9c6a789ec805f) (w 0x1e34032c9fd0f4e 0xc415b87bf0f1e 0x2de0008079801a 0x42209bc00d0f95))) (q (q (w 0x35144b6897f00ae 0xd0c08f86691622 0x15e16d82b7084a 0x57c48988d909ed) (w 0xd1c1248cad0066 0x322019c6690d66 0x24ac6868139037e 0xc8c019896d00aa)) (q (w 0x37c400c805700a2 0xb6c006857b0096 0x662bb8859050e 0x57c08f80510849) (w 0x42446a80ed02ba 0x6445a8511062a 0x15dc42c84070086 0x2dc15b800d109a)))))) (w 0x346f5401985b6 0x400c81368067 0x1990e2 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,127005874454574),(4,136354945564703),(5,1597611),(6,193),(7,9187564043223227007144),(8,7505105619367416641267037345603614),(9,1035928528602734689),(10,1121514517802959006),(11,1116972981198831736),(12,1117024664420089911),(13,136355549864131),(14,247603725516224686323537100806),(15,1013429216861216791),(17,503637012764459445047401273813714778341386),(19,103375185313602399407587400),(20,127005875159086),(21,136355549855902),(22,569517707961641409315949715604),(23,2028466283285891480484579008274438),(24,16644571167),(25,15435563055),(26,69823399047475073871437870),(28,284755831075917288663247339551),(29,37783396492990288788676637),(30,9187564043224032452788),(31,16711606407),(32,208915598712892),(33,126456052146222),(34,72539792432453600099622943),(35,1585399019894218810),(36,8457992613195251348015912824553489),(37,131952066846832),(38,37782510941183410327478328),(39,3894608915046658309440538178478106),(40,72544035543928551600791611),(41,1414163272303001611),(42,1022575044854109921799393624090),(44,114860719424555409096990749),(45,5030592243525357695901944702001210),(47,558491438736990230),(48,1040431575991001113),(49,1117015863091576921),(50,614085965161136112571202863134),(51,614090803558130168036122435642),(52,4612095891077415190557),(53,72845455040316056512454685),(58,127001713975385),(59,8522940759737641738296),(60,1117015863494336567),(61,21101812698521865846850246340923616754468221345809),(62,4888617853996325480650741540986939),(63,126997284249623),(64,554652147967785811342252040214),(65,240188176162134633739417141274),(66,554661820739554943554306932761),(68,1085464276951466120),(69,5571353607808490274886),(70,37783396492990288721567773),(71,1282428976984032725543442498211747406125645841),(72,4132561611054912176171),(73,767611684168065468537604784168),(75,62481221061005004897964556338986418231),(76,4612122917622981582870),(77,1013431425616298014),(78,1117019716214005818),(79,1753174),(80,11476754478),(81,616566985867966611231621955630),(82,596749967690269139898234003485),(83,111834788417381597654245431),(86,11611234350),(87,309521584070576447957808717883),(88,123705595232280),(89,104580053358464408241274971),(90,6510963002542203947807878729392159),(91,136354475524151),(92,1441214007528054825),(94,66498779238543056822231180),(95,100617394724910),(97,131957033328807),(99,7708187196958503680853887154880596),(101,33853944740284237334806572),(103,7084234319280879165463),(105,1080990919196074128),(108,100616522227758),(112,9187564034979037544642),(115,127005875298350),(116,127008694264002),(120,37783175023969513712795677),(121,136905372655817),(124,63145470000320874737957369572219166779),(126,968361341193633916),(128,14429905031),(129,136905372786903),(130,337600155644452840356874458150438728900666),(131,136901479964718),(132,14362787926),(133,2332704912893443053711115734433817),(135,7159938205905548295122350609023005),(136,2332707387865794179039422354497558),(137,15503909059),(138,72541305079004283500191794),(139,96722773211589328304087096),(140,34759015656393339046174742),(141,968389381022015641),(144,36574249186337737182470169),(145,30831298194893082880213063),(150,450646748549109797097218424866),(152,7160304677867368204818896537477175),(155,16108011584),(159,16174424203),(160,100615985487918),(162,1085467577566765102),(164,8265006121918281744432),(165,11141210158),(166,1035927981262946350),(167,8486326515111373619247),(168,103368765945758784363880503),(169,8302007727251003113627),(170,66498779238543056822280332),(171,873778601320824878),(172,11611193390),(182,810744701494034478),(185,9150666051479267631150),(186,828762947421552686),(188,8597218683922100043822),(191,131956831510574),(192,13624541230),(193,1121523315976249390),(194,1085474174905155630),(195,9187564044322805637166),(196,8523269561548874498094),(197,574471885158684338592804446295),(200,14315123814493904920648),(202,3935240602664079532001743399370798),(203,1396198901304148006),(204,23757373539),(205,1085497817961938990),(206,1085481871620833326),(207,571996610391573586907226447931),(208,128105185640494),(210,6369444173129812637842476311650351),(211,14905419600110310195234),(213,127004935594030),(214,75264524664630714949877933),(215,1080969475833340048),(216,80273610948654),(217,9187564043223428407342),(218,129665558979611727667847223),(219,6752319073479763869742),(220,1085497266528428078),(222,12282028078),(225,1035907086716248113),(226,127006680727599),(227,72539792432453599898296351),(228,69822624248208380157542446),(229,74962256293717610679377966),(230,132506990026798),(231,13651612981694099316791),(234,126456051449903),(236,1080987615492989040),(237,1035927981128999046),(241,8782565638935674197615565276020778),(242,10505680474750054669412210551738910717909752078354),(243,11437526309087280939033),(247,131954281734208),(248,109962371203209),(249,127007217737813),(252,4612208495362153349176),(253,128102769434758),(256,1823976541990764550),(259,12618009843415447429145),(261,284755831075894770665110487071),(262,16175079619),(264,14315123814493300858897),(265,386577386038335467288713041540026365878298),(267,7084252321584223870998),(270,963870935370252352),(272,1121528813870096557),(274,111062554067111),(275,1117010365533331514),(276,963870386419859479),(277,36574249087245900795060250),(279,116561924391106),(281,116010826260627),(294,1121528812326428718),(296,4612194978517769224241),(297,14564114486),(299,4560672553392917500983468777805583707694972959),(304,11611021358),(312,132503030603822),(314,1085466478122246234),(315,963853889651286074),(317,94905288935630121780789279),(327,6368961371981203983421693099384878),(330,12618550290764498919494),(332,37783174906860529969782809),(333,1040432681274490926),(334,2332717292898298866860227270467606),(335,9150296712868308394014),(339,8486213898726973857839),(341,123707273224246),(342,100617461899411),(343,16174653486),(345,9150670557827942711496),(346,4169401060404111015953),(349,74959009148776305798889527),(354,1121528813870047385),(355,9150553421901131235448),(373,114859537981668596111482906),(374,436943330768375441550184389349291197915186),(380,386275075653531618463116091421),(381,7932816104309470052406),(385,75264155603633600939819095),(390,1121523315305160857),(392,614085966415699387406892023888),(393,856729468851143229779579912251),(414,2066283061724846440473),(415,8782592878151301594139630334492694),(416,19647258443769736931442730),(420,9150666047630171045977),(421,1117016414861123641),(423,1121498024323154010),(424,16711999703),(426,1121523313090658473),(428,9187582042779671871669),(433,1013428127752880278),(434,1824012830304206920),(438,14832705692),(440,9187559539076260069576),(443,1013428127350218902),(446,8892308042857931833368),(449,136355548954671),(452,100617126207534),(453,132503030833198),(454,1035945575462789254),(456,777501305156404365060546715674),(465,128452205653182433972502536),(466,132506990485703),(468,37782510941179012280967224),(469,8486150848332190588975),(470,16711819465),(472,1117015867252506713),(473,1008892084880891931),(474,1116978477548396571),(479,309519770202231679547842682914),(484,309521584070576447408053084194),(489,8265109706363072757856),(490,36574286205931623916429337),(492,9187564044322738634842),(493,130306356625602),(494,9187564043225978699970),(495,1121523862846480534),(497,1558296054712647751),(498,127008022642834),(499,94906284942713212645924888),(506,37783396492984790827851801),(509,9150666050929377599622),(512,12886179901),(513,9187311809207695777850),(514,136905372827849),(515,16108011610),(519,34712057819312087065533747433459632737751801389090),(528,4612208489316584456252),(530,36574249087246450819522586),(531,10469236763),(532,1080990368567386267),(533,14429634695),(534,176485642805336),(536,136905372573890),(537,105557411487771),(540,1679505),(541,284755831075917288663650066470),(542,36573585072016539659739153),(543,203965917266000),(545,34759015660898587941142554),(559,596749967690404270428587040827),(561,14430027926),(562,968386083359498375),(568,8276094731445308154166524626264086),(579,72541305065485238549545042),(586,3210102802481504575514),(588,4464634536726975143992),(592,37783211944467164335374365),(596,7084369466306188484638),(600,1121515617918664857),(603,75264635363109005894017224),(605,2332717292293651395036583345496090),(606,4243188034501402378262),(608,29319845736436971480891418),(622,37783396492972694656442394),(627,87421711728779),(631,1121523314097201198),(636,136354475212893),(640,1121520016837673154),(641,1121515618656944322),(646,8302007725051442905245),(647,14429708423),(648,4464621025927757307959),(649,15503909014),(653,104576695600647841765367834),(655,1020159315624173911803374870587),(658,1837523629186318408),(659,1013428127349784723),(660,131956831666206),(662,33800682143498843958449921802457903283449052364834),(663,132505379938498),(664,2408728227775945879062373678455595340235251738),(673,1013428127752511641),(678,8486511197880870289497),(679,98967590625448),(699,16108011567),(700,131957301805228),(709,864776896872423488),(710,37783396492986988307603485),(712,98967926169768),(724,1769969634775760968),(727,1121528813870391490),(732,96722920871103714099167262),(736,8855301933380122976286),(737,15503917271),(738,1121523315238338754),(741,4132561611054912176172),(742,16443408564),(758,1751918947952836614),(759,126458200146054),(761,14942272545964605792262),(763,284757040223120367769810034722),(765,15089887040847405711394),(766,5050916748231932676825507436077208),(768,11807033231835982643312),(769,3547451),(770,37782916774058281973399612),(773,98967590600762),(776,136904701649111),(778,1035927981263085614),(779,15503908887),(780,156547004439992124269309886307612993249306),(783,8486326530504804843567),(784,3514653),(786,3383583),(789,3514655),(791,1035946124077113441),(792,69822218154075798098108447),(793,113648177637742084650664052),(795,215511796072494),(796,37783396492985339442847800),(798,127008022913183),(803,8264659307363377299478),(807,37783211917454912755327005),(808,11843201539279130345503),(812,3547447),(813,1116976274834145337),(814,3383611),(815,3416379),(818,14020088512500852293692),(819,299613227610234533879222730786),(825,3547457),(826,3187043),(828,3187015),(830,3219811),(833,15052993577442018517068),(834,30830265051093924579459078),(836,85770228949019),(837,3689727158897085054986),(846,34760011924706101771714630),(847,34760196396652087829258262),(848,3514711),(851,72540013725842235911053367),(860,1445719259778662482),(861,475406758482079015850253934651),(862,1035908187906162790),(865,1080944184179867760),(866,614090802119094960405026111518),(867,34760011924705550136500246),(870,15435513903),(871,34759975017706603835482143),(874,67705601692442881123672086),(875,16174858385),(876,4464634536726974890009),(880,614064203278897957975494238268),(882,1441187618846343197),(895,1085482417483276319),(900,7870515857365382719099762832277538),(902,3416445),(907,3383667),(908,157240632008726),(911,3579078226249758760989),(930,132506252296263),(935,86871888060443),(963,1950089428668399638),(964,11585046203638290464813),(980,85770296336442),(985,80273610948666),(988,123617277192009961460531234),(989,4612172457219889520669),(990,75264192533107112520720444),(991,9150449851754554531870),(994,80273610948698),(996,1008886590141939808),(997,131956831944768),(1003,127008022642771),(1005,616566985867709923647262564411),(1013,1035913683047768091),(1014,3394610782210705539094),(1018,15503802503),(1019,37783174906860530037088278),(1022,4611951758295274070038),(1062,16108011578),(1063,1441218405574606903),(1068,131956832206944),(1080,136355549855864),(1083,9150404801458388541468),(1087,118761685508231),(1088,15436054641),(1136,3449209),(1141,106394622747099001271402576),(1145,126450682552347),(1147,1116998272919207993),(1148,2892091),(1152,12765561280206010277919),(1155,1654855),(1159,1116998272918437945),(1163,16108011644),(1164,10551947485560669921311),(1172,118209782210714),(1173,11437526296992653131814),(1175,11806479192865622130736),(1176,972895731307430035),(1178,104881067035475740862144538),(1184,124528251687765581784162329),(1186,37783396492990289057349692),(1187,4543646026293627706599692049244219),(1190,3514721),(1193,3579082725447916797974),(1194,37783211944481458322112560),(1196,3383643),(1199,2580767),(1200,1116998273120706712),(1201,29319845686888028321480733),(1202,80273610948732),(1205,3579082729848245289008),(1206,3383607),(1208,238048629981232),(1215,3383639),(1218,11806479223652350386231),(1221,34760196392146288641253398),(1224,16107143215),(1225,118211795427475),(1228,864774697379110967),(1232,284754017687192385712879280150),(1236,12765664863547799822362),(1241,1843405),(1244,85766269542459),(1245,1035913683047817277),(1248,105558955417664),(1250,15503745190),(1260,15033663581),(1266,3039553),(1267,14430109831),(1269,100059182260251),(1270,4612208486566060326968),(1274,1121528813870252205),(1278,1116979576859156510),(1279,13959880839),(1280,13651153631026661179442),(1284,2804242887868810346502),(1285,1116976274834137143),(1287,10469515325),(1291,100615985512595),(1294,1622155),(1295,11806461178466844139537),(1301,4612172457769041354800),(1304,11585073225236054728730),(1309,132506252443864),(1310,1040455769877454919),(1312,1080943079768596527),(1315,15503851721),(1320,15503909066),(1333,136904701657289),(1340,136904768684244),(1341,136347495702621),(1342,12618090910408166268998),(1346,72846488431799447537066040),(1347,132506655138007),(1351,1121520016703504534),(1353,37783396492986988307562525),(1360,127008023134358),(1365,37783396492985339442855992),(1366,2066283061724846440470),(1370,4612172457769041354808),(1372,16175079626),(1376,74960116147105199498666038),(1381,1121530462130856089),(1383,10470252679),(1391,9150296712869919252510),(1397,1704075),(1406,1974477),(1409,4464580488581832212536),(1421,7084265865370938335296),(1426,37782510941183410327478320),(1428,37782510941179012280967216),(1433,4021727996733640753158),(1435,1035945575999668358),(1437,940939013525403965817992208413),(1440,136903694680181),(1447,4464634531227604844569),(1449,14020966716625669070901),(1450,117269494144196338226946082),(1461,972895731307700371),(1462,1589803657770450986),(1467,127005875232903),(1468,238056683085872),(1473,136905372664009),(1476,104576326557677776622018591),(1477,1441220604597854264),(1478,1441220604597854256),(1488,1585320400987488281),(1493,1121515068766748853),(1496,1414215499172503594),(1498,1121528813869990061),(1508,8264825944946160115767),(1516,195),(1529,11437499272096421175334),(1532,614085967264501865862002835606),(1533,11806479192865622056977),(1537,1008893737973841936),(1539,1085493968396435590),(1542,1035947225669755014),(1545,74961887183172657987985472),(1547,131954280759343),(1557,37783396492986989851140125),(1558,37783396492986990186684445),(1559,4464634536726975152184),(1572,12765664862997775466522),(1577,16711868617),(1581,132502292406318),(1583,86867928915998),(1585,131951998918686),(1586,15101149329),(1588,11409866798),(1589,9150548930945954291766),(1592,136905372786883),(1593,1008923974476701785),(1594,1117015863091470423),(1597,7084369463005371957271),(1601,34758831188952601950732314),(1612,128106460790951),(1614,1012665177679242374300435759121),(1616,2398324453952576544793),(1617,1585335794821455960),(1622,11812519982),(1626,131956831862838),(1632,15436791947),(1641,12654984380961251581974),(1652,131949516464240),(1659,103367622207080622914215958),(1667,136904768422068),(1670,11437499272096421175318),(1671,1441187618577784849),(1684,1008905284121591904),(1685,10551947470167238500377),(1688,963857191876902935),(1694,8855446079355061403737),(1695,132506721845393),(1698,87421510426759),(1699,1441187618913443865),(1700,94911671369464737698267180),(1701,126458870366255),(1702,11812552750),(1703,123155906273310),(1716,1121530462734844057),(1717,14020088509750865256508),(1720,15436054575),(1722,10671538203),(1723,10670530583),(1724,48059413533649632317866039),(1726,309519770017737215012013072406),(1729,27381252195),(1732,95119165497390),(1739,1585333595798208599),(1743,7084234324780115484736),(1748,127005875322926),(1751,1121530462130839705),(1753,12618550336945597931607),(1756,79171347521552),(1762,616566985867858542433153802270),(1765,4612095881731566329887),(1767,1121528813870317752),(1768,963870381855465495),(1773,126454440779806),(1774,113643491624268673533354039),(1775,1121515068766724249),(1777,111829881506892948957519927),(1779,203963769520176),(1781,126456722620463),(1784,1080990364205138054),(1785,1080944184179867695),(1786,131956428505135),(1790,98967590600794),(1793,1116976278793887833),(1794,1116978477548707933),(1795,963853891463290969),(1813,8321753115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c3a588f70db1 0xadc2da858d0eda 0x2dc41d8001099e 0x3440d884b107a) (w 0x17641f9866680af 0x380c39d85b709ee 0x1bec0af81610c66 0x100419183210d66)) (q (w 0x57408f842500aa 0xb6c15b800d01fa 0x15641982870fba 0x26e408c8d770849) (w 0x365a064c2db0f06 0x4c40688ba1053a 0xec4064815f0ec2 0xb6c15b80550212))) (q (q (w 0x15c00088bb1066 0x15615b80b70086 0x64000800d0209 0x2222076c05500ae) (w 0x42da80971ad6 0x25b438b870d11c2 0xc9c334866b0cda 0x1540768105930a)) (q (w 0x1b3202ac05705b6 0xb6c02a8d71020a 0x7f45d8405580ae 0x143c1e9814d02ba) (w 0xecc0248c0281db 0x20940af877713b2 0x147458141059106 0x4143a98c7303ce)))) (q (q (q (w 0x15fc02180ed0212 0x19a4335896d0cba 0x225c44f8985064e 0x15c16d8055104a) (w 0xe4202ac0b7056e 0x19740ae8001023e 0x231c19383430cd2 0x15e02182c71092)) (q (w 0x18844a6821309e9 0x38141c884430cc6 0x5740af811f0f02 0xc9c45687d90002) (w 0x282c02182c7118e 0x20c444e810900ae 0x15442482b7016e 0x381404140ed801a))) (q (q (w 0x3b40ae815f023e 0x42416380571416 0x10c4638831064e 0x2dc02a8849113a) (w 0xbaa02bc00d056e 0xf2c0af85cb076a 0x17ac1cc847718ea 0x223c27c83a91946)) (q (w 0x19c432e870d129a 0x22741a186690cd6 0x1a0a076c8c7064e 0x19ac1f98b8d193a) (w 0xed4087804909ea 0x38140b38739111e 0x1f6444e815f0f02 0x4164638327115a))))) (q (q (q (q (w 0x57c70283b50105 0x282c16b82d3020a 0x160c05b805701da 0x20c4193889d0032) (w 0x3402a8849118e 0x6602a88b90afe 0x238402ac0970001 0x19a4336896d0e2e)) (q (w 0x1e7c3c687a7130a 0x3401887bf0f1e 0x13640244057856e 0x22ec399877b0fd6) (w 0x15ec02a88c08093 0x2384203816f0092 0x19ac336896d0e2e 0x594507884f0cd2))) (q (q (w 0x15dc42687cb05b6 0xe941594049801a 0xedc3b687bb0ad2 0x2ae41f581651076) (w 0x3440d884b0812 0x1ea4332800080ab 0x19ac3868165141e 0x10240ce8249068e)) (q (w 0x2de16d82b71066 0x1faa076c0c90001 0xb6c00084dd012e 0x2384334871712da) (w 0x283c076884f0cda 0x12402a80b702ca 0x1372024c01900ae 0x15fc421882b0fd6)))) (q (q (q (w 0x22ec0b28001001a 0x15c00c80490afe 0x1e0202ac8710093 0x5941db888f014a) (w 0x231c424840907d2 0xc43d288310032 0x6602a8049001a 0x101a024c7eb0885)) (q (w 0x2e2c334865d04f6 0x343e582871176 0xc9c02240558a52 0x213402a857b1182) (w 0x116294800d0f96 0x23cc26782510885 0x1f2c193857b080e 0x1140e38881001a))) (q (q (w 0x3442c87cb0a52 0x161c5944045909a 0x133c1288a2b00ab 0x15e2bd88bb064e) (w 0x1d6c0af81431a89 0x12c6f88d7905b2 0x1f2c20380571182 0x2134022804310b2)) (q (w 0x1162bb82b7001a 0x197c2bd827b1175 0x56c5568627038e 0x15e2038135050e) (w 0x2a3c25b844706e1 0x37400f810918a6 0xadc2948057018a 0x213409b8019008a)))))) (q (q (q (q (q (w 0x3dc1b98526803f 0x21fc62981b106e2 0x70c02440578936 0x1a43be40498af6) (w 0x106c0b780491182 0x4240b284070802 0x64022800d00ae 0x7c15b8043026e)) (q (w 0x7e2bb884d050e 0x1162be8dcb1115 0x119200fc01f0001 0x264c3d98049870e) (w 0xcc4038801c80af 0x1c346a38d0f16a6 0x1ad4099812f0ce6 0x133c27a89530d7e))) (q (q (w 0xfbc2068725019a 0x3440d88270f62 0x76c62d818c803b 0x1d2400e824d13ce) (w 0x207c15b822f00ae 0x1e34419800d104a 0xadc07980431046 0x7c415857f15fa)) (q (w 0xf8c230401d8032 0x15e359897f12b2 0x8bc060802d07d5 0x6e2016c3ef103e) (w 0x934182860b0ae6 0x2e0c27a83ef005a 0x11d413b86d500ae 0x208c32384cf0836)))) (q (q (q (w 0x2bf400e810901ba 0x20ac419878d0afe 0x6400f82b7104a 0x264c0248964803b) (w 0x1d8416c833c805b 0x212c3d3802d1c56 0x19a428f402d801a 0xf9c3a8865d099e)) (q (w 0x1e2202bc2990ea6 0x55a04bc5cb0cba 0x31a024c9930092 0x1c3435982d11682) (w 0x3343138625155a 0x10cc3a584cf1a56 0x3441f883d1076 0x25a02bc28700ae))) (q (q (w 0x2ad4334848d0796 0xb641a183a9009a 0x317c3cb873f064e 0x12402b878f0f32) (w 0x140c117842f005a 0x160c006801501e6 0x7c57e801d050e 0x5615b80430032)) (q (w 0x2244715841b0c31 0xb614387a71176 0x13641e8d7d1075 0x15e48c895f04f5) (w 0x2de3c780dd0099 0x177c2f085c907b1 0x3841b587510962 0x1d4442980c18962))))) (q (q (q (q (w 0xa643fb82d100ae 0x3e2063c28701ba 0x19744a686690e16 0xfcc04840cd8cc6) (w 0x1c745948a2b07ee 0x66c6a681cd0492 0x1a7a048c1fd0b06 0x42423a84b10452)) (q (w 0x8bc217809081c3 0xc5c0708b830f7a 0x1e646a78797019a 0xc9c15780c70f26) (w 0x54084802d016e 0x7c15b800d15fa 0x5600e82870032 0xb62bf82a71085))) (q (q (w 0x56006801d002a 0xfac1db83ef0981 0x47c567838d180e 0x351407181b0803b) (w 0x760af801d02ba 0x1d2413b80d10c8d 0x24641282b70212 0x1a8c16c80d10f0d)) (q (w 0x12ea070c1510ec2 0x57c20087830d12 0x227c448841b01c2 0x3b6143800d1096) (w 0x31ec07cc47d0d3d 0x4163b6815f0e96 0x1ddc6bc815f1791 0x3dc4984131907a)))) (q (q (q (w 0x3cc28181b1045e 0x20ca099cbd90a1e 0x2e0c00e40ed81da 0x244267841b0962) (w 0x3b45ec88251046 0x7615b81330212 0xb4416c80c11331 0x3065ec883b1af2)) (q (w 0x47c0fe861502b9 0x3341938a31062e 0x1a415b84cf020a 0x1a409882870836) (w 0x7414380c10836 0xabc099810901da 0xadc006804315fa 0x5600a8019003e))) (q (q (w 0x28ac1e585bb0195 0x7fc594895512d6 0x133c06683170462 0x22ec4448287064e) (w 0x15fc4158843112e 0x7c2c1800d002a 0x51200ac0010032 0x374363401d84e2)) (q (w 0x1c62065c78f1076 0x26c33180dd0c56 0x3363a7836d1462 0x3440d804f1045) (w 0x314547404f884e 0xa1c0668aad0212 0x11142ef82d1009e 0x8bc2008427089e))))))) (q (q (q (q (q (q (w 0xadc5c1809b0a1a 0x2bf42808a3b0b06 0x7c00a8409041a 0x572027c00d0032) (w 0xe32066c9ff159e 0xfac1b680cd0266 0xadc021804f02ca 0x2bf42808a3b0812)) (q (w 0x7c00a8019041a 0xb436640198002 0xb600c801f801a 0x110c16c82351905) (w 0x15fc42187eb0eb2 0x59420086cd02d6 0x5400c800d005a 0x3443fb40158002))) (q (q (w 0x19441a1401985b2 0x13e06e87fc805b 0x19e00680671035 0x1e943cc847b0d89) (w 0x4ce36287988263 0x143c28980f702ad 0xe1423a8a1d0266 0xa744c540f78b86)) (q (w 0x57c47b874b18f6 0x20ec23d85f70b16 0xadc3da8849107a 0x220c353888e8267) (w 0xc942c78442826f 0xd243c083b50622 0x4dc20d800d00ea 0x1e0209cc2b70212)))) (q (q (q (w 0x4e4243871f0a22 0xadc08481370836 0x1ddc1d9822a826f 0x3b209bc137113a) (w 0x4dc0af88f71af2 0x145408481310266 0xadc00a800900ce 0x6c07b4067801a)) (q (w 0x5400482b700ce 0x6c0744067801a 0x261207bc067002a 0x1e5c3d3801113ca) (w 0x1e3c3d282b70212 0x3400a80090f1a 0x106c090401181ee 0x4860af88230e92))) (q (q (w 0x4c63b582f91065 0x4407b81090242 0x3415b881b1062 0x20ec08889a08243) (w 0x1d2c63d876d0906 0x21240b581650696 0x33da088c2b70212 0x35e4064413399a6)) (q (w 0x3260b28d79118e 0x57c43b8069118d 0x282c16d888f0836 0x48414381110192) (w 0x424033800d0022 0xd02008c2b701ee 0x31a465681fd0492 0x1e94254806480cf))))) (q (q (q (q (w 0x8946a64065856e 0x17602e80a10296 0x25a032c0650f1d 0x19a421b8491079e) (w 0xc9c31c81f913da 0x1cfc3d389fd130a 0xa1c3d2858302ee 0x24c0d18d48812f)) (q (w 0x24e100863b0c82 0x25b432e892b004a 0x10943348127024a 0x1d8c19286e50232) (w 0x1e143d28515012e 0x1e343c78065050e 0x2415b87a50952 0x196008800d002a))) (q (q (w 0xaec04bc4cf1045 0x1daa064c82502be 0x16d406484010942 0x20c440d890f1066) (w 0x32600682b7104a 0x16d424c84cf1075 0xadc01a884b0212 0x3dc0af88f681ef)) (q (w 0x42207bc849056e 0x1db401a884b011a 0xadc424883d01ee 0x194064800d002a) (w 0xe1450e80fc806b 0x23616d8d790a26 0x11ec31c815f01c1 0x18e207bc2db050e)))) (q (q (q (w 0x227c4c2811185da 0xadc046810901ee 0x24a046c2db050e 0x14c0c98025012a) (w 0x25b432e8bf31a1a 0x9642784250cd2 0x145416d808d0802 0x324143800d002a)) (q (w 0x19a046c03500ca 0x19a44b68bf30376 0x231c19382871716 0x19c0af8a0a80cf) (w 0x13d447c828e80cf 0x7cc2d4409392c6 0xfdc31b83e907d6 0x1ce404983ef07e6))) (q (q (w 0x38146bc8a0b02ce 0x22740338781118e 0x32401a808d115a 0x442c180150a2a) (w 0x594032401180ca 0x20c440d81310022 0x3440994035801a 0x20ea033c0b11122)) (q (w 0x2363b6884b0b1a 0x100404682db0049 0x59414380150a2a 0x340328011006a) (w 0x25643868058804b 0xd0c334866b0cba 0x21240b28781064a 0x1940088035004a)))))) (q (q (q (q (q (w 0x150c0844059801a 0x223c03484170836 0x1e0446380591416 0xa1c0b280251092) (w 0x19400682b7006a 0x15f441640118022 0x4201ac011004b 0x46202cc00d182e)) (q (w 0x34c0b0877d0c2e 0x3400a800918c6 0x16401a857d05b6 0x6ec51e40658022) (w 0x24ac22d81cf1bba 0x25b44bf871711c2 0x10ea046c6690cda 0x2d5433a8199046a))) (q (q (w 0x23442783470642 0xb6c14385150836 0xd2431c88c0811b 0x4416d857d00ca) (w 0x441c18059006a 0x2304088860080cb 0xb6c2be80e90212 0x3400a8011056e)) (q (w 0x1640328035050e 0x24ba01ac0110706 0x19cc32c8603034a 0x1c5c2964059864e) (w 0xcac35f86b30cb2 0x16d42108ca30652 0x1ed428a884b1076 0x20f403a8287107e)))) (q (q (q (w 0x54424881b0022 0x5dc3a54065801a 0x20ec54983d50eda 0x3a4084884b0b6a) (w 0x206c424828700ca 0x1960068015056e 0x20cc2da8097185d 0x20c44878825013a)) (q (w 0x3f43eb4093801a 0xfbc38b8aeb0b62 0x25650f843d0cd2 0xdf404a86d70e75) (w 0x11d427f8639113e 0xadc2e18385033e 0x224204ac2db050e 0x1f7445883b1011a))) (q (q (w 0x23615b8109113e 0x16422c86f31401 0x42404686390fee 0x5415b82db012a) (w 0x1e60088079050e 0x2c94651823116d9 0xc9c2e18475111e 0x19740298022811b)) (q (w 0x16433480d70de6 0xc9c1438b8b0fee 0x2d542b68a2a8047 0x1b2c33a83650bf6) (w 0x103c27a40538d92 0x25343858b8d00b3 0x1bcc37887170ce6 0xb4c0298199014e))))) (q (q (q (q (w 0x11dc23c802305ae 0x42444784f90bee 0x22b444e88c7011a 0x24c14380790fb2) (w 0xd400a8515056e 0x1d22029c01100ca 0x20cc1fa807982d6 0x3a408488230836)) (q (w 0x5400482b70f1a 0x1092004c053001a 0x3403384010d12 0x13244f6406785b6) (w 0x19c2da832700fa 0x2407484090212 0xd400a82b705b6 0x1e02004c05300ca))) (q (q (w 0x64034875f02ee 0x42444788c70836 0x24418828701d2 0x5415b806500a6) (w 0x37c0e082c08013 0x440e28008806b 0x260008015056e 0x1acc38580590689)) (q (w 0x7fc01740118cd2 0x197401a83170632 0x36cc186402f92da 0x73c41d403589de) (w 0xd62029c00d1036 0x1ee41a240598a8e 0x11dc1f8858f0a4a 0x2e42fb84f508f2)))) (q (q (q (w 0x2dc4254065899e 0x1e9c01c889080cf 0x107412881e48073 0x1bcc12b85b108e2) (w 0xb4c16b86a30d7e 0x1f0c6e8802d067e 0x42444588850f2e 0x2361938287056e)) (q (w 0x73c3d082511bcd 0x14540468057099e 0x13fc14382b70212 0x15c4414093864e) (w 0x19c01c80930f32 0x13fc14382b70212 0x178402c85de8127 0x12c401a860b060a))) (q (q (w 0x42420d82070e92 0x207c41288230b8a 0xd600a8009056e 0x159a02cc1130b89) (w 0xef450e814b0a56 0x2c2b340958142 0x192005c36106ba 0x1a8c4bf86730d66)) (q (w 0x20944198823006a 0x1ec4413881b105a 0x1640848515001a 0xd615b80150012) (w 0x224406e841b00bd 0x12c46ef405f8f4e 0x152032c7511bfa 0x1e846a7860504a2)))))))) (q (q (q (q (q (q (q (w 0x19420d80570f32 0x19c02f83270032 0x15e40058009001a 0x1a740a44055850e) (w 0x27641bc80c30316 0x21c0b0816707d6 0x31a46a682490506 0x60c535822f00aa)) (q (w 0x2c1db855f0aca 0xadc00480590212 0xd400680150af2 0x224400c806480ab) (w 0x25e2588dae80cb 0x1cfa04ec0e1113d 0x25c04e801900ae 0x8bc2a785c900ca))) (q (q (w 0x19c0c18a6b0ace 0x4242bc800b0126 0x2e14382b700b2 0xc5c0c581b50cc5) (w 0x353465681fd0186 0x584043840113b2 0xe0420a81670356 0x42400583ed07d2)) (q (w 0x3415b800900b2 0x5402a8035050e 0x254c03885f28017 0x57c0d3878d00fe) (w 0x1d241a284010662 0xb4c16c82d70ce6 0xfe415a825d0d7e 0x208c39284cf008e)))) (q (q (q (w 0x206c41688251066 0x5400687b1104e 0x342e08798806b 0x241a88014808f) (w 0x23412b8d8280ab 0x221444888830f86 0x16615b81091116 0x22c4460807b0e75)) (q (w 0xa5c02c80570fba 0x19c0c1828302da 0x11c02a81090126 0x5428a82b7001a) (w 0xd414380090b9e 0x35d2023c00b0872 0x9744cc844301c6 0x20ec3968d79064e))) (q (q (w 0x20f458d810480cb 0x29e4350829480e3 0x32b418b8c990cc6 0x60c2b3828303fa) (w 0x14ac634407f86f2 0x1c4193807f0ac2 0x12c032841b00d2 0x42404a80ed0362)) (q (w 0x11c1f6835107b6 0xadc0068035050e 0x10e41b483730012 0x5400583bb0fea) (w 0x222c6e587a08017 0x11e2be88451182 0xb4c16b802f0021 0x17dc23b802308f2))))) (q (q (q (q (w 0x462678327050e 0x222c00883510211 0x1f4445288451182 0x346fa80250afa) (w 0x2400a8515056e 0x100a005c00b0047 0x2442588dcf061a 0x2c63881030862)) (q (w 0x1f6a017c0150012 0xe406387991a9e 0x19c31b867d0332 0x10c42c18515001a) (w 0x24081810918e2 0xa1c15b80150016 0x1041474065805e 0x1c46bc8327171a))) (q (q (w 0x1c5c33986030e16 0x19f40cc8de30de6 0x30420d80690c6e 0xbc143806501da) (w 0x10c42c18515001a 0x24081810918e2 0x10615b80150016 0x3a032c4cf0fb5)) (q (w 0x12c46e7830d060a 0x274425407198e2 0x31ec26780f880ff 0x21e41e883b0e96) (w 0x1d4c3aa87410021 0x1fc04380190ea2 0xbc084828700e2 0xadc00681030862)))) (q (q (q (w 0x240058c710a2a 0x412005c041002a 0x424033841b00d2 0x20ec14384cf00aa) (w 0x3440d883d1096 0x362401a4011856e 0x642017c00b015a 0x37433a87ed08f2)) (q (w 0x106c0cc81350d9e 0x22c444880390f4e 0xb4c02c4035850e 0x4241438057005a) (w 0x1702016c327056e 0x145401a802d04c2 0x4415b81090016 0x3400a8055005e))) (q (q (w 0x227c0168798806b 0x4400a8515006a 0x572016c055005e 0x19a408f896d032e) (w 0x9240dd8b8d0886 0x3b46a68c69064e 0xa1c02a8109005a 0xadc0568011005e)) (q (w 0x45a008c0230016 0x373c35f82d10ce6 0x24426784b109ea 0x206c41288331046) (w 0x40c2188573001a 0x88c4fa83ef18e2 0x240088bb50436 0x10fa011c00b002a)))))) (q (q (q (q (q (w 0x212c41d8053099e 0x373a016c00d107a 0x73c25886f316f2 0xa1c6388891013a) (w 0x1d440aa89d8805f 0x220a01ac7db00ca 0x47c38b80351bc6 0x645c684430cd2)) (q (w 0x8c016802f064e 0x88c08483dd09fe 0xeb429781ad0492 0x884081843107de) (w 0x31c44fa8573176a 0x5400482b70022 0x193c3b5400b8016 0x1d246b481770b66))) (q (q (w 0x206c00482d105b2 0x4bc3424011801a 0x18944bf815b08c2 0xd1c010806f0cd2) (w 0x9740478ca10902 0x5ec0bb87250e92 0x145406e8011042e 0x3440d88270f62)) (q (w 0x424411841b1066 0x54004800b0c22 0x4a45994011856e 0x12fc2f580d701be) (w 0x256438682bd1352 0xd0c334866b12da 0xb6403c40218836 0x1d22011c00d1036)))) (q (q (q (w 0xde401b83a30902 0x2824345872502d6 0x16142c3816f07da 0x17ac09483b7078a) (w 0x256438689a9097e 0x19ac33785bb0512 0xd0c4f680210cd2 0x10043d4876b0046)) (q (w 0x106c008878d02ca 0x206c41688331046 0x42400687b1104e 0x54004800b0c22) (w 0x48c24a4011856e 0x10cc10584d309aa 0x1e3c065841b0d9e 0x3441f884b1076))) (q (q (w 0x2c30881090a2a 0xa1c15b80150012 0x8e632873a8043 0x1e9c02f807b076e) (w 0x1f7445888c11122 0x2c30881090b9e 0x8415b80150012 0x5dc3ba402d8022)) (q (w 0xbe02b804f0ea2 0x106c0bb80690ec5 0x6401787970e7e 0x18440848021005a) (w 0xadc00a80090016 0x1db2010c011050e 0x212c41d89c100d2 0x9740c08022805b))))) (q (q (q (q (w 0x230434484430492 0x1d44078873c8047 0xb4011801902d6 0xa1c01081650802) (w 0x1844084800d0022 0xadc00a80090016 0x6400680468033 0x15f408a40218022)) (q (w 0x44143802102ca 0x2c30881090032 0x4615b80150012 0x4400ccc710b5d) (w 0x40058009002a 0x3401889fc8013 0x1e9c19385b88017 0x28ac2c389628023))) (q (q (w 0x5619384df04a2 0x3441e8acf1825 0x8e56783fa8043 0x6da016c0091969) (w 0x3641c48159035e 0x340b0813b0362 0x574011802f82ba 0x14a40bf802d0282)) (q (w 0x31a2011c00d0062 0x1c06c8389032a 0x139c0174035800a 0xa6c0778188805f) (w 0x1dc01bc2d1053e 0x1e943c9878f0f32 0xc4004878b0f42 0x202201cc023001a)))) (q (q (q (w 0x170c08488190d76 0x1ffc405881704a6 0xa2020c009001a 0xe402080298282) (w 0x153a011c0010046 0x353416580ad0526 0x26412482d1018a 0x133c05a8b8d1716)) (q (w 0x1f2c48b84071be2 0xfc0068529109a 0xb4011817f020e 0x2fc0c7403990b2) (w 0x5fc0ba82ff05e6 0xe40168141005e 0xbe0008023001a 0x133c12880b51719))) (q (q (w 0x1e2c4048819064e 0x20043ff88131016 0x72201cc009001a 0x32b4050859105e6) (w 0x39c4e281071b52 0xe4027c03f008f 0x1d1a01cc023005e 0x17dc3b4806102be)) (q (w 0x202440c84cf002a 0x204c40587ad0a2a 0x2400688010ffe 0x8c01c8351013e) (w 0x8c017804f005e 0x2dac1b840158002 0x2e22011c49b18a6 0x14a4203866912b2))))))) (q (q (q (q (q (q (w 0x178416887cb068e 0x1594280824902f2 0x17bc1db83bb0302 0x55c4268023013e) (w 0x5fc0de800d17b2 0x4016802b002a 0xae4d983628047 0x31240e189710d59)) (q (w 0x17bc0d883b703b2 0x10a4015809f1982 0x21343e5840700a2 0x5bc0b281bd001a) (w 0x5040ae811f002a 0x8e0008023005a 0x206420d812b0a61 0x27c00082531012))) (q (q (w 0x34400802301d2 0xaac3b488050ffe 0x1ae2015c009002a 0x13fc3cb80110836) (w 0x5cc005878d0396 0xc00680310002 0x271400a80e9013e 0x11c011802b01ce)) (q (w 0xa4011802b037a 0x2e2a008c02b0046 0x2d40418747021a 0x8bc04c84cf0092) (w 0xc9c079880913d6 0x443c580311032 0x3440087ff100a 0x1c2200ac0091016)))) (q (q (q (w 0x2d42f689590e16 0x35406d806f1202 0x2024040841b099e 0x20343d68015013e) (w 0x2064193801d0e46 0x1ffc008878b15fa 0x24405800d1002 0x202200ac0010086)) (q (w 0x20643ff880100d6 0x4400684090ed2 0x5600480150556 0x2b044ac80b302b9) (w 0x19944a281090e16 0xc9c12988170d76 0x2400688010ffe 0x61c0d0401d899e))) (q (q (w 0x44267801d0f7a 0x20043ff832704a6 0x53200ec009001a 0xaac55c80cd0aca) (w 0xabc00e880b0812 0x5400088191012 0x4200ac0110012 0x1ffc00688010146)) (q (w 0x117a00ec0150012 0x170c204816b18d6 0x440c82530082 0x7401888170f16) (w 0x344008011002a 0x1e5a00ac0090ffe 0x27c23d87a70792 0x1e143d280150c5e))))) (q (q (q (q (w 0xdb200ec00d0062 0x26c4f6829f02ee 0x2c193807d0992 0x743cc84090f4e) (w 0xc43d2878f0f1a 0x8ba00ec011001a 0x8e07985031756 0x17742f0844b045d)) (q (w 0x15942ac8179080a 0x61417980230bde 0x8e57e803f17b2 0x17340fd80bb0239) (w 0x2b2c15680e51a0e 0x8a015c2ff0962 0x4400e8023820e 0x9c4044401d802a))) (q (q (w 0x7c44b0818f00da 0x2a44c9813b059e 0x8bc0ae81750362 0x2f640a0846306fe) (w 0x5040ae805d0202 0x208c02d8832805b 0x1e02017c831104a 0x22b43ec888f021e)) (q (w 0xe6009808309ea 0x227444f89471105 0x1e041f780a48083 0x4c01c88c7111e) (w 0x10044ec80210082 0x6c42f7813b076e 0x17408f8011001a 0xbc04f814102ba)))) (q (q (q (w 0x2f6401a8015003a 0x8600a801d0282 0x2ac1b9811b17f1 0xbec016817506fe) (w 0x34010810108c6 0x57402e80110012 0x8600a801d0282 0x30341c6836f02a5)) (q (w 0x2ae41f583bb06ee 0x5740108409037a 0x7400a80110282 0x400a80110046) (w 0x132451d8d4e803b 0xc9c31c89ed08ea 0x1e3400580370f4e 0x39c4e280030f4a))) (q (q (w 0x74008800d0062 0x7400a8029002a 0x3c1c58bb48007 0x4400181b3020e) (w 0xe0008015003a 0x2a40a7400b8aee 0x3e07f89290c3e 0xc4008cddb0005)) (q (w 0x240ea4015801a 0xcc001401d8006 0x27b417487588043 0x16d403e84c902d6) (w 0x102400088bb064e 0x20ac45c8013112e 0x7400580030afe 0x10aa009c021002a)))))) (q (q (q (q (q (w 0x1b34001402181f6 0xa60b28ace8047 0xd143ac815f1375 0x1afc127843d0ce6) (w 0xfbc20688eb0e66 0x1c0028021043a 0xc2bf88971172 0x7407d815d0052)) (q (w 0xb600580150026 0x22ec0b083ab1649 0x11ec01680cd1112 0x8c2bf88b9112e) (w 0x8410e809f0006 0x5740148007000a 0x54009801d01f6 0x1e9c62f80ae800b))) (q (q (w 0x1e3c3cc80750f46 0xc400287a50f1a 0x5dc3b14007801a 0x1e9c22f8c2b15be) (w 0x2a1c04f87970836 0x1e8c2be87a10812 0x143d2878d0f1e 0x1c00680310006)) (q (w 0x4e2be8002800f 0xa00ac0091026 0x340f74021804a 0x170c096809e8047) (w 0x1403a87ad04a6 0x1afa014c009102e 0x328c125823103c6 0x202440c8327164a)))) (q (q (q (w 0x3440080030052 0x1403a880d0ffe 0x244058009102e 0xb4411983e48053) (w 0x27c61780ff1542 0x16d441d83c9099e 0x1c00687b51096 0x12016c00500ea)) (q (w 0x9a018c0070c7a 0x844334867912fe 0xba421e834707ee 0x57c6dc8761049e) (w 0x106c26589d902c2 0x1f7445888910bee 0x27c00385150006 0xb400280750062))) (q (q (w 0x57c3ba40278052 0xc9c01d86bb0dc2 0xbc04f800d004e 0x1403a80070062) (w 0x1d4a013c029005a 0xc9c2da815f010a 0x9c41e8041113e 0xc4017809f001a)) (q (w 0x24d2013c029000e 0x3ac0af8313076a 0x106c19385f700c6 0x1f6444e88c714f6) (w 0xbc013888f1092 0x14540068031013e 0x40028029000e 0x20646358638804f))))) (q (q (q (q (w 0x2004003816b0696 0x9c07487ff001a 0x20540048805000a 0x5ac3ad40298012) (w 0xb41938b4e805b 0x8c2be88c119d2 0x6c074809f004a 0x1c00280270006)) (q (w 0x5ac113401b8052 0x196c5554025800e 0x3440d8833004a 0x30ac3b64025804e) (w 0xa641d884b1382 0x1d843a88c2d0e79 0x22443a28a7c805f 0x2a1422f897f0ab2))) (q (q (w 0xbc17484831282 0x59420080250052 0x1024543809f02d6 0x9c003800d0036) (w 0x146a00dc001000a 0x5943c083b5126a 0x223c575801701ea 0x22fc000840916ee)) (q (w 0x231c04f857d064e 0x20c4013800301d2 0x14435800d1092 0x1c004801b102e) (w 0x20646e58808800b 0x1ffc00688010006 0x1e004878b0012 0x1144c840178046)))) (q (q (q (w 0xc00b802118c6 0x6e00f8002802f 0x209469882770979 0x33c026401f813e) (w 0x1bfc18140259096 0x40c04f85830006 0x291c2fe4027800a 0x34fc4fa8275069e)) (q (w 0x18c4039872d081a 0x10c400f8025004e 0x40c04f8541058a 0x5c0018bd90036) (w 0x40068005000e 0x1e646e28011000f 0x34003878d0f1e 0x6a003c017000a))) (q (q (w 0x1c0028bd90b5e 0x59c69e4007802e 0x133c59485f71482 0x15f43e8888b1182) (w 0x2bac52883ef013e 0x8c0108df3077a 0xc6fa803f0a2a 0x2c0028007002a)) (q (w 0x44009804a8023 0x2022008c001000e 0xc0ea881900ca 0x1ffc0068801000a) (w 0x44004880b0012 0x340818dea8013 0x4e00280110006 0x210c2fb82c51b3d))))))))) (q (q (q (q (w 0x133c009809f0afe 0x343da884b1076 0x4400480010006 0x40c0074013800a) (w 0x14003803f0006 0x187c0548a16801f 0x5e01f896501ea 0x17dc2a681670055)) (q (w 0x1af44448431099e 0x5c2bf885f0f9a 0x27c01f80031982 0x240038001001e) (w 0xefa00bc0050022 0x1ec4419882304ee 0xb44683401b813e 0x93c33983df068e))) (q (q (w 0x262c39d86bf018a 0xc0c1f7840d09ee 0x160c44887611c0e 0xde4045401f8a82) (w 0x4f41f683ef02ba 0x8e3e283bd15d6 0x37f45fd842d13e9 0x5841ef872d06aa)) (q (w 0x1d4423e802301ea 0x7c3ed806513b2 0x31c416284310036 0x4c00b85150a82) (w 0x3c04f803f0006 0x4400480070002 0x139c3bb4013800a 0x1c342308b3b018a)))) (q (q (q (w 0x19ac32e897f12b2 0x1cbc1bc8bfb0cd2 0x1f241de813f07da 0x4ec05e40178836) (w 0x25643868b3b0eee 0x19a433583dd0cba 0x2e2c1d6852f0446 0x34a416889f5176a)) (q (w 0xf7c01e83551a0e 0x352c2a0801701ea 0x215c41e889f1106 0x3c04f8013104a) (w 0x44001800d0002 0x14004803f000e 0x14045c18b368013 0xfc204800f0862))) (q (q (w 0x2c002801d041a 0x241c085400b8012 0x1b0c09584d9077a 0xb4460888b0efa) (w 0x34200857d0096 0x54010803f0006 0x240058611013e 0x240b28005000e)) (w 0x2c00c8001000e 0x50012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h95 h103 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s2360651 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4035,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1046 u53 53),(R u103 Z2041 103),Z3337⟩,⟨⟨Z372,(R Z4123 u126 126),Z372,Z372⟩,Z1231,Z2232,Z3641⟩,⟨Z558,Z1432,(R Z2511 u53 53),Z3861⟩,⟨(R u80 Z821 80),(R u103 Z1778 103),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4054 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1113 82),Z2086,Z3456⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1305 18),Z2258,Z3722⟩,⟨Z621,Z1501,(R u55 Z2606 55),Z3900⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128),Z3977⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3524⟩,⟨⟨Z498,(R Z4164 u126 126),Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),(R Z2298 u47 47),Z3765⟩,⟨(R (R Z668 u93 93) u109 109),(R (R Z1628 u31 31) u64 64),Z2678,Z3920⟩,⟨Z934,(R u34 Z1906 34),Z2978,Z3996⟩⟩,⟨⟨⟨Z249,Z4095,Z249,Z249⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3593⟩,⟨Z536,Z1406,Z2351,Z3820⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1695 65) 98),(R u125 (R u117 Z2744 117) 125),(R Z3939 u126 126)⟩,⟨(R u18 Z972 18),Z1955,(R (R Z3122 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4040 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R u103 Z2045 103),Z3375⟩,⟨⟨(R Z402 u71 71),(R Z4127 u109 109),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1251,Z2239,Z3656⟩,⟨Z568,Z1438,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u80 Z825 80),(R u103 Z1791 103),(R u55 Z2863 55),Z3963⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4058 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R Z2112 u109 109),Z3463⟩,⟨⟨(R u65 Z449 65),(R Z4147 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),Z2265,Z3737⟩,⟨Z627,Z1507,Z2630,Z3904⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2932,Z3981⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4077,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1182,(R u98 Z2154 98),Z3557⟩,⟨Z515,(R (R Z1389 u95 95) u123 123),Z2329,Z3773⟩,⟨Z678,(R u80 Z1644 80),Z2682,(R Z3924 u93 93)⟩,⟨Z950,(R u34 Z1916 34),Z3007,Z4000⟩⟩,⟨⟨⟨Z277,Z4099,Z277,Z277⟩,Z1214,Z2211,Z3614⟩,⟨Z543,Z1413,(R (R Z2379 u109 109) u126 126),Z3830⟩,⟨(R u80 Z809 80),(R u98 Z1731 98),Z2753,Z3944⟩,⟨(R u18 Z985 18),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z2054,Z3420⟩,⟨⟨(R u1 Z414 1),(R (R Z4132 u109 109) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,Z2243,Z3670⟩,⟨(R Z588 u16 16),Z1444,(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨Z830,(R u34 Z1800 34),(R Z2885 u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4063 u93 93),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3489⟩,⟨⟨Z459,(R Z4151 u126 126),Z459,Z459⟩,(R u82 Z1331 82),Z2269,Z3756⟩,⟨Z632,Z1515,(R Z2643 u119 119),Z3910⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4083 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1191,(R u98 Z2161 98),Z3572⟩,⟨Z522,Z1394,Z2333,Z3794⟩,⟨(R Z695 u16 16),Z1659,Z2697,(R Z3930 u109 109)⟩,⟨Z961,(R u34 Z1924 34),Z3087,Z4009⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4114 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1218,(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨Z547,Z1423,(R (R Z2456 u47 47) u64 64),Z3840⟩,⟨(R u80 Z813 80),(R u98 Z1737 98),(R u117 Z2782 117),Z3948⟩,⟨(R u82 Z999 82),Z2025,Z3319,Z4026⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4049 u126 126),Z88,Z88⟩,(R u18 Z1095 18),Z2070,Z3437⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2254,Z3706⟩,⟨(R u80 Z609 80),(R (R Z1470 u31 31) u61 61),Z2598,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2904,Z3972⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R u55 Z1142 55),(R u34 Z2131 34),Z3496⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,Z1344,Z2275,Z3761⟩,⟨Z638,(R (R Z1548 u93 93) u126 126),Z2652,Z3916⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1875 u39 39) u53 53),Z2969,Z3990⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4088,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,Z2174,Z3579⟩,⟨Z529,Z1400,Z2339,Z3813⟩,⟨(R u7 Z735 7),(R u34 (R u1 Z1669 1) 34),(R u125 (R u117 Z2734 117) 125),Z3934⟩,⟨Z966,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4118,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1226,Z2228,Z3633⟩,⟨Z554,Z1427,(R u80 Z2474 80),Z3854⟩,⟨(R u80 Z817 80),Z1746,(R Z2805 u126 126),Z3954⟩,⟨(R u82 Z1011 82),Z2031,Z3327,(R Z4031 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1053 117),(R u103 Z2042 103),Z3339⟩,⟨⟨(R u80 Z396 80),(R Z4124 u109 109),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1234,Z2233,Z3642⟩,⟨Z559,Z1433,(R Z2538 u121 121),Z3863⟩,⟨(R u80 Z822 80),Z1780,Z2859,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4055 u93 93) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1114 82),Z2089,Z3458⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2259,Z3724⟩,⟨Z622,Z1502,(R u55 Z2607 55),Z3901⟩,⟨(R u18 Z890 18),Z1824,(R (R Z2910 u119 119) u128 128),(R Z3978 u121 121)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4073,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3525⟩,⟨⟨Z501,(R Z4165 u121 121),Z501,Z501⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3767⟩,⟨(R (R Z669 u93 93) u109 109),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2679,Z3921⟩,⟨Z937,(R u34 Z1910 34),Z2989,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z261,Z4096,Z261,Z261⟩,Z1211,Z2198,Z3595⟩,⟨Z539,Z1407,Z2368,Z3823⟩,⟨(R u80 Z806 80),(R u34 Z1719 34),(R u117 Z2745 117),Z3940⟩,⟨(R u18 Z981 18),(R u103 Z1985 103),Z3196,(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1081 18),(R u103 Z2046 103),Z3385⟩,⟨⟨Z406,(R Z4129 u109 109),Z406,Z406⟩,Z1254,Z2240,Z3661⟩,⟨Z569,Z1439,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u80 Z827 80),Z1792,(R u55 Z2865 55),Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4059 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1126,(R (R Z2115 u109 109) u121 121),Z3465⟩,⟨⟨(R u65 Z450 65),(R Z4148 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2266,Z3739⟩,⟨Z628,Z1509,Z2636,Z3907⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4078 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1184,(R u98 Z2157 98),Z3559⟩,⟨Z517,(R (R Z1390 u95 95) u123 123),Z2330,Z3774⟩,⟨Z690,(R u80 Z1646 80),Z2690,Z3925⟩,⟨Z951,(R u34 Z1917 34),(R (R Z3013 u121 121) u126 126),Z4002⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4100,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z544,Z1414,(R (R Z2380 u109 109) u126 126),Z3833⟩,⟨(R u80 Z810 80),(R u98 Z1732 98),Z2768,(R Z3945 u93 93)⟩,⟨Z995,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),Z2057,Z3424⟩,⟨⟨(R u1 Z415 1),Z4133,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1264,Z2250,Z3690⟩,⟨(R Z590 u16 16),Z1446,(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2897,Z3968⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4064 u93 93) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u7 Z1135 7),(R u34 Z2122 34),Z3491⟩,⟨⟨(R Z483 u2 2),(R Z4152 u126 126),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),Z2271,Z3758⟩,⟨Z633,Z1516,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2965,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4084 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u98 Z2163 98),Z3574⟩,⟨Z524,Z1395,Z2335,Z3799⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1663 1) 34),Z2699,Z3931⟩,⟨Z962,(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4115,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1223,(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨Z548,Z1424,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3841⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),(R u117 Z2783 117),Z3950⟩,⟨(R u82 Z1000 82),Z2026,Z3321,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4050 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1103 82),Z2076,Z3439⟩,⟨⟨(R u1 Z423 1),(R Z4138 u121 121),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),Z2255,Z3716⟩,⟨(R u80 Z610 80),(R (R Z1471 u31 31) u61 61),(R u55 Z2600 55),Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4069 u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u55 (R u7 Z1145 7) 55),(R u34 Z2132 34),Z3505⟩,⟨⟨Z489,(R Z4157 u126 126),Z489,Z489⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3762⟩,⟨Z645,(R (R Z1551 u93 93) u126 126),Z2655,(R Z3917 u126 126)⟩,⟨Z917,(R u117 (R u103 Z1881 103) 117),Z2971,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4090,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,(R (R Z2191 u47 47) u59 59),Z3582⟩,⟨Z530,Z1401,Z2341,Z3816⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),(R u125 (R u117 Z2735 117) 125),Z3936⟩,⟨Z967,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z353,Z4120,Z353,Z353⟩,Z1227,Z2229,Z3635⟩,⟨Z555,Z1428,(R u80 Z2479 80),Z3858⟩,⟨(R u80 Z818 80),Z1754,(R u63 (R u55 Z2811 55) 63),Z3955⟩,⟨(R u82 Z1012 82),(R Z2034 u39 39),Z3328,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1065 117),(R u103 Z2043 103),Z3341⟩,⟨⟨Z398,(R Z4125 u109 109),Z398,Z398⟩,Z1235,Z2235,Z3644⟩,⟨Z560,Z1436,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u80 Z823 80),(R u103 Z1789 103),(R u55 Z2860 55),Z3961⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4056 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2094,Z3460⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),Z2261,Z3733⟩,⟨Z624,Z1503,(R u55 Z2613 55),(R Z3902 u93 93)⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),Z2921,Z3979⟩⟩,⟨⟨⟨Z194,Z4075,Z194,Z194⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3546⟩,⟨⟨Z512,(R (R Z4166 u121 121) u126 126),Z512,Z512⟩,Z1381,(R (R Z2300 u47 47) u61 61),Z3769⟩,⟨(R (R Z670 u93 93) u109 109),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2680,Z3922⟩,⟨Z940,(R u34 Z1911 34),Z2990,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z262,(R Z4097 u121 121),Z262,Z262⟩,Z1212,Z2200,Z3596⟩,⟨Z541,Z1411,Z2370,Z3825⟩,⟨(R u80 Z807 80),(R u34 (R Z1729 u2 2) 34),(R u125 (R u117 Z2746 117) 125),Z3941⟩,⟨(R u18 Z982 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3198 u61 61) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),(R u103 Z2047 103),Z3412⟩,⟨⟨(R u1 Z408 1),(R (R Z4130 u109 109) u121 121),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1256,Z2241,Z3663⟩,⟨Z575,Z1440,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u80 Z828 80),Z1796,(R u55 Z2866 55),(R Z3965 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4061 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R (R Z2116 u109 109) u121 121),Z3467⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),Z2267,Z3741⟩,⟨Z630,Z1510,(R (R Z2641 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4081,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1187,(R u98 Z2158 98),Z3560⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),Z2331,Z3784⟩,⟨(R Z692 u16 16),(R u80 Z1649 80),Z2691,Z3927⟩,⟨Z952,(R u34 Z1918 34),(R (R Z3016 u121 121) u126 126),Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4101 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1216,(R Z2218 u111 111),Z3616⟩,⟨Z545,Z1418,Z2435,Z3835⟩,⟨(R u80 Z811 80),(R u98 Z1735 98),Z2773,Z3946⟩,⟨(R u82 Z997 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3317,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4047 u121 121),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z2063,Z3432⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1286 u93 93) u121 121),Z2252,Z3691⟩,⟨(R Z591 u16 16),Z1453,Z2594,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2898,Z3970⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4065,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3493⟩,⟨⟨(R Z484 u2 2),Z4154,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,Z2272,Z3759⟩,⟨Z634,Z1538,(R (R Z2646 u119 119) u123 123),Z3914⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2966,Z3987⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4085,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,Z2166,Z3575⟩,⟨Z525,Z1398,Z2337,Z3800⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R u125 (R u117 Z2731 117) 125),Z3932⟩,⟨Z963,(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4116,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1224,Z2223,Z3620⟩,⟨Z550,Z1425,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3848⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),(R u117 Z2789 117),(R Z3951 u109 109)⟩,⟨(R u82 Z1007 82),Z2028,Z3323,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4051 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1107 82),Z2080,Z3451⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1302 18),Z2256,Z3718⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R u55 Z2601 55),Z3897⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),(R (R Z2907 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,(R u55 (R u7 Z1148 7) 55),(R u34 Z2134 34),Z3509⟩,⟨⟨Z492,(R Z4162 u121 121),Z492,Z492⟩,(R (R Z1364 u31 31) u59 59),Z2285,Z3763⟩,⟨Z646,Z1606,Z2656,Z3918⟩,⟨Z922,(R u117 (R u103 Z1894 103) 117),Z2972,Z3992⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3589⟩,⟨Z531,Z1403,Z2343,Z3817⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R u117 Z2736 117),(R Z3937 u121 121)⟩,⟨Z970,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u7 Z356 7),(R Z4121 u121 121),(R u7 Z356 7),(R u7 Z356 7)⟩,Z1228,Z2230,Z3637⟩,⟨Z556,Z1429,(R (R Z2482 u111 111) u128 128),Z3859⟩,⟨(R u80 Z819 80),(R Z1769 u39 39),(R u63 (R u55 Z2815 55) 63),Z3957⟩,⟨Z1023,(R u103 Z2039 103),Z3333,(R Z4033 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u103 Z2044 103),Z3352⟩,⟨⟨(R u80 Z399 80),(R Z4126 u109 109),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1248,Z2236,Z3651⟩,⟨Z565,Z1437,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u80 Z824 80),(R u103 Z1790 103),(R u55 Z2862 55),Z3962⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4057 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R (R Z2111 u109 109) u121 121),Z3462⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),Z2262,Z3735⟩,⟨Z626,Z1504,(R Z2618 u59 59),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2922,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4076 u121 121),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3553⟩,⟨⟨Z513,(R Z4167 u126 126),Z513,Z513⟩,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3771⟩,⟨Z671,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2681,Z3923⟩,⟨Z948,(R u34 Z1912 34),Z2991,Z3999⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4098 u121 121),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1213,Z2205,Z3613⟩,⟨Z542,Z1412,(R (R Z2378 u109 109) u126 126),Z3829⟩,⟨(R u80 Z808 80),(R u98 Z1730 98),(R (R u117 Z2749 117) u119 119),Z3943⟩,⟨(R u18 Z983 18),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R Z3199 u61 61) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2051,Z3417⟩,⟨⟨(R u1 Z411 1),(R Z4131 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1259,Z2242,Z3665⟩,⟨Z581,Z1441,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u80 Z829 80),Z1799,(R u55 Z2869 55),Z3966⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4062 u93 93) u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2117,Z3488⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R u82 Z1329 82),Z2268,Z3745⟩,⟨Z631,Z1513,(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1190,(R u98 Z2160 98),Z3561⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),Z2332,Z3793⟩,⟨(R Z694 u16 16),(R (R Z1654 u95 95) u128 128),Z2696,Z3929⟩,⟨Z960,(R u34 Z1922 34),Z3071,Z4006⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4102 u126 126),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1217,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨Z546,Z1421,Z2446,Z3837⟩,⟨(R u80 Z812 80),(R u98 Z1736 98),(R Z2776 u53 53),Z3947⟩,⟨(R u82 Z998 82),Z2011,Z3318,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4048,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),Z2064,Z3434⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,Z2253,Z3697⟩,⟨(R u80 Z598 80),(R (R Z1469 u31 31) u61 61),(R u55 Z2595 55),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1803 34),Z2901,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z148,Z4066,Z148,Z148⟩,(R u55 (R u7 Z1139 7) 55),(R u34 Z2128 34),Z3495⟩,⟨⟨Z486,(R Z4155 u121 121),Z486,Z486⟩,Z1341,Z2274,Z3760⟩,⟨Z637,Z1540,Z2647,(R Z3915 u121 121)⟩,⟨(R u82 Z914 82),Z1852,Z2968,Z3988⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4086,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2170,Z3578⟩,⟨Z528,Z1399,Z2338,Z3810⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R u117 Z2732 117),Z3933⟩,⟨Z964,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4117,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1225,Z2224,Z3632⟩,⟨Z551,Z1426,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3849⟩,⟨(R u80 Z816 80),(R u98 (R Z1745 u66 66) 98),Z2795,Z3952⟩,⟨(R u82 Z1009 82),Z2029,Z3325,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4052 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1109 82),Z2083,Z3452⟩,⟨⟨(R u1 Z426 1),(R Z4140 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),Z2257,Z3719⟩,⟨Z618,Z1500,Z2604,Z3898⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R Z2908 u119 119),Z3975⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4071,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,(R u34 Z2135 34),Z3521⟩,⟨⟨Z497,Z4163,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3764⟩,⟨(R (R Z667 u93 93) u109 109),Z1617,Z2670,Z3919⟩,⟨Z926,Z1905,Z2977,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,(R (R Z2195 u47 47) u59 59),Z3591⟩,⟨Z532,Z1404,Z2345,Z3818⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1694 65) 98),(R u125 (R u117 Z2743 117) 125),Z3938⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z369,Z4122,Z369,Z369⟩,Z1229,Z2231,Z3639⟩,⟨Z557,Z1430,Z2488,Z3860⟩,⟨(R u80 Z820 80),(R u103 Z1777 103),(R u63 (R u55 Z2824 55) 63),(R Z3958 u121 121)⟩,⟨Z1025,(R u103 Z2040 103),Z3335,(R Z4034 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
