import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349911810076) (lf 90119) (lf 90119)) (lf 368681) (lf 12953559225) (lf 132507057660081)) (node (node (lf 9961448981879765155846) (lf 133053121708086) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 11879686315) (lf 62127843434569) (lf 8389500989)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 8929043885775664726162) (lf 53332287348809) (lf 3277117)) (node (lf 103914386137229) (lf 4094124075) (lf 1612345848116297798) (lf 3309941))) (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 56630687899719) (lf 133605898215603)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 1008921229187940496) (lf 3293443)) (node (lf 101715094462613) (lf 16443187381) (lf 123709622509721) (lf 3244363)) (node (lf 18144022470681) (lf 35738222026805) (lf 66528037642281) (lf 83572547584016))) (node (node (node (lf 110512261243017) (lf 15435874339) (lf 110512261243017) (lf 110512261243017)) (lf 7046832169) (lf 14564270279) (lf 139104664576181)) (node (node (lf 7748434236364146507923) (lf 14362001486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 1089988771796639890) (lf 3391773)) (node (lf 17044376608779) (lf 12282388631) (lf 1720522) (lf 3490135)) (node (lf 35736342700049) (lf 103916399599773) (lf 15906660555) (lf 138548129792016))) (node (node (node (lf 112710479126669) (lf 123156980039726) (lf 112710479126669) (lf 112710479126669)) (lf 10994520700901422022666) (lf 7315497035) (lf 136905641238713)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 32439284441139) (lf 1761367) (lf 3359023)) (node (lf 12550627475) (lf 136901614297269) (lf 1585320401054597152) (lf 3424615)) (node (lf 123705863938193) (lf 1581215) (lf 16980484301) (lf 133051108442136)))) (node (node (node (node (lf 1335431) (lf 95668115193886) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 581699) (lf 132506722107568)) (node (node (lf 97316510998665) (lf 12482797626) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 62128917192781) (lf 139104664527037)) (node (lf 118208171532423) (lf 3825639475) (lf 66526426882073) (lf 3440961)) (node (lf 846764701413228684) (lf 11584825526706189451290) (lf 128108608643271) (lf 3424633))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 127008023060679) (lf 1099011914909499570)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 47834460741651) (lf 3482023)) (node (lf 119309428007061) (lf 9002857885867424759956) (lf 136904298930389) (lf 3440975)) (node (lf 18144022437905) (lf 68723570860061) (lf 132506789404873) (lf 95667175669776))) (node (node (node (lf 352267) (lf 16241279011) (lf 352267) (lf 352267)) (lf 11342766217) (lf 15638077641) (lf 139104664330421)) (node (node (lf 99516339658901) (lf 16107044942) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 7852433491) (lf 3490079)) (node (lf 10404224881745549475850) (lf 66524279136309) (lf 14094516378) (lf 3375457)) (node (lf 88521357631641) (lf 139101174472885) (lf 15839543498) (lf 10939990040))) (node (node (node (lf 918828892453707914) (lf 133052584837166) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234443) (lf 14027432139) (lf 136905574121656)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 63225610002451) (lf 1540279456911376406) (lf 3522863)) (node (lf 33537051025429) (lf 136901614297241) (lf 15101198496) (lf 3211625)) (node (lf 123708011454617) (lf 1499311) (lf 139104396091565) (lf 10940022812)))) (node (node (node (node (lf 89070240874630) (lf 10603749406) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 696397) (lf 7852679251)) (node (node (lf 792721505079361672) (lf 12483076154) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906349229) (lf 132506252353741) (lf 16980476092)) (node (lf 7896026202252887867526) (lf 7852204085) (lf 66526963769417) (lf 3547567)) (node (lf 2214846487) (lf 103916399648923) (lf 1044962122311188646) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 6715398561535624495238) (lf 126458200129735) (lf 66528306159701)) (node (node (lf 12013707411) (lf 639043) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 133605092925651) (lf 3211535)) (node (lf 6789122479188201341064) (lf 1396146674501730326) (lf 123709622395033) (lf 3244369)) (node (lf 53328528793617) (lf 68723839311917) (lf 136905372803273) (lf 9664225296))) (node (node (node (lf 13624254603) (lf 16912449571) (lf 13624254603) (lf 13624254603)) (lf 15637815465) (lf 15638012041) (lf 1135043461982617780)) (node (node (lf 954862087519248530) (lf 123159664394326) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030800529) (lf 7852433429) (lf 3227941)) (node (lf 102814874558611) (lf 66524279136297) (lf 53332555702301) (lf 3490145)) (node (lf 123705863954585) (lf 139100905971869) (lf 15168258218) (lf 105563317338136))) (node (node (node (lf 5301985297) (lf 105565330604086) (lf 5301985297) (lf 5301985297)) (lf 6862972516324592599178) (lf 14027432077) (lf 1024115)) (node (node (lf 84023517438318590189256710) (lf 16912449637) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 102816485367955) (lf 118211661586583) (lf 3326259)) (node (lf 88521223397525) (lf 106115288604825) (lf 16309346531) (lf 3342701)) (node (lf 319523) (lf 1581121) (lf 1974385) (lf 105563585773596)))) (node (node (node (node (lf 319495) (lf 10604027934) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 1745101) (lf 7718199347)) (node (node (lf 936845490254913672) (lf 136351925076026) (lf 936845490254913672) (lf 936845490254913672)) (lf 3288719399) (lf 123709085524113) (lf 3187075)) (node (lf 31338296188951) (lf 12148170901) (lf 136903762043093) (lf 3293509)) (node (lf 10805829787) (lf 12550758555) (lf 66528037642343) (lf 3342715))) (node (node (node (lf 110512261111943) (lf 14362001443) (lf 110512261111943) (lf 110512261111943)) (lf 8486322024707295297670) (lf 1646665) (lf 139104933028083)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 16309215443) (lf 3424537)) (node (lf 7969822190145161576584) (lf 101717107957911) (lf 8265118743802991411352) (lf 3342675)) (node (lf 53328528777241) (lf 106115557187741) (lf 1117024664621465800) (lf 126453501706256))) (node (node (node (lf 86321394720907) (lf 105564793733166) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 1679563) (lf 1693419988130267192)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 16443449557) (lf 3309863)) (node (lf 12550643867) (lf 66524816023593) (lf 53332555800609) (lf 3228003)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 13429788191944442740780) (lf 123155503644696))) (node (node (node (lf 3154370567) (lf 123157516910646) (lf 3154370567) (lf 3154370567)) (lf 7315234859) (lf 1712209) (lf 2072701)) (node (node (lf 87421443301511) (lf 138553901154406) (lf 87421443301511) (lf 87421443301511)) (lf 133602945163411) (lf 118211594469526) (lf 3506487)) (node (lf 103914386186389) (lf 7084382990303170461848) (lf 893029) (lf 3457393)) (node (lf 1368227) (lf 1441187618913452080) (lf 1657386792527724592) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434221) (lf 12953559217) (lf 132506990739664)) (node (node (lf 9961593097067841011718) (lf 136351656640566) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 12684992683) (lf 62128917192783) (lf 8389369917)) (node (node (lf 118209782161559) (lf 138554706460786) (lf 118209782161559) (lf 118209782161559)) (lf 8929061900174174208146) (lf 66526963769431) (lf 3350935)) (node (lf 6936696433977169445004) (lf 4094124059) (lf 1612345848116297766) (lf 3342709))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 56630687948871) (lf 134156727894226)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 1080978823225868432) (lf 3326211)) (node (lf 101715094462601) (lf 12685058197) (lf 136903762043081) (lf 3293515)) (node (lf 18144022470673) (lf 35738222026797) (lf 108807751456828358694338600) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 15436374118) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 15638012103) (lf 134706483601589)) (node (node (lf 10182981059645284720658) (lf 15033172046) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030849705) (lf 1744981) (lf 3359007)) (node (lf 32437673631771) (lf 828762948696850582) (lf 1720474) (lf 3539287)) (node (lf 53328528744465) (lf 139100906021037) (lf 15906660523) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 11677769774) (lf 112711552868493) (lf 112711552868493)) (lf 11745468587) (lf 6241787981) (lf 136905641107641)) (node (node (lf 30238650327059) (lf 131956428636256) (lf 30238650327059) (lf 30238650327059)) (lf 63225610018867) (lf 48934106488855) (lf 3440943)) (node (lf 12550627467) (lf 106115288719513) (lf 15101264080) (lf 3457383)) (node (lf 123708011454621) (lf 1532087) (lf 16980484269) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 614467) (lf 1085497268139327664)) (node (node (lf 97317584773261) (lf 12482887738) (lf 97317584773261) (lf 97317584773261)) (lf 11879686285) (lf 62128917192777) (lf 16980541676)) (node (lf 118209782145159) (lf 4094074931) (lf 66526963769429) (lf 3473729)) (node (lf 846763051944411276) (lf 12685107379) (lf 128108608643239) (lf 3449251))) (node (node (node (lf 891803995751907463) (lf 12215148598) (lf 891803995751907463) (lf 891803995751907463)) (lf 127005875364007) (lf 118210990497927) (lf 133605831098546)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 62125695688749) (lf 63227757748243) (lf 3514795)) (node (lf 101715631349897) (lf 1499191) (lf 123709622493337) (lf 3457359)) (node (lf 35736342749209) (lf 35738221977629) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 614411) (lf 16241680498) (lf 614411) (lf 614411)) (lf 15637749927) (lf 14027399305) (lf 1135043461982863572)) (node (node (lf 117108525703317) (lf 16241279054) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 6241853525) (lf 3522847)) (node (lf 87421711769747) (lf 35737953558569) (lf 68725987057749) (lf 3408225)) (node (lf 88521357631633) (lf 106115557073053) (lf 15839543466) (lf 95667712540696))) (node (node (node (lf 5301739531) (lf 136351119769646) (lf 5301739531) (lf 5301739531)) (lf 12550791339) (lf 15906480331) (lf 136905573990584)) (node (node (lf 47830836371463) (lf 16107044965) (lf 47830836371463) (lf 47830836371463)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 3162419)) (node (lf 51131384569883) (lf 106115288703129) (lf 123709555343520) (lf 3309929)) (node (lf 123708011454609) (lf 1499295) (lf 132507057627309) (lf 95667980976156)))) (node (node (node (node (lf 1105927) (lf 10603839518) (lf 1105927) (lf 1105927)) (lf 98967590600866) (lf 11953940565911115726914) (lf 7852679219)) (node (node (lf 936836693155217544) (lf 126456320278586) (lf 936836693155217544) (lf 936836693155217544)) (lf 15906218125) (lf 123709085556881) (lf 139104597409980)) (node (lf 7896026205551489900678) (lf 4094074901) (lf 53332287234073) (lf 3178821)) (node (lf 2080595991) (lf 103916399583387) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (lf 8486322024707362447522) (lf 117661167575174) (lf 68727597867093)) (node (node (lf 14161191059) (lf 14362001475) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 118211795902611) (lf 3293455)) (node (lf 7969714099905612644488) (lf 1396146124410372118) (lf 136904298930329) (lf 3162451)) (node (lf 53330676293663) (lf 68723839311901) (lf 136905372803241) (lf 9664315408))) (node (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (lf 15637881001) (lf 8560262142083443769480) (lf 2039929)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 14564368595) (lf 3260709)) (node (lf 10537361555) (lf 66524279136281) (lf 68725987057693) (lf 3514795)) (node (lf 106113677910161) (lf 139100905906333) (lf 1941613) (lf 10201096216))) (node (node (node (lf 3154370571) (lf 12214362166) (lf 3154370571) (lf 3154370571)) (lf 1417261) (lf 15906480269) (lf 1024059)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 133603213615283) (lf 118761685926086) (lf 3359031)) (node (lf 88521223397517) (lf 136902151184553) (lf 133056343859362) (lf 3285391)) (node (lf 352291) (lf 35738222010417) (lf 62129454063665) (lf 10469531676)))) (node (node (node (node (lf 581639) (lf 126454441230366) (lf 581639) (lf 581639)) (lf 56628540137479) (lf 14228750536) (lf 134706483716307)) (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 132505178546321) (lf 3195139)) (node (lf 84628054252200188107210772) (lf 16443154611) (lf 119311441764505) (lf 3342661)) (node (lf 10671579287) (lf 102816351084699) (lf 62129454243913) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 7047028807) (lf 136905641320661)) (node (node (lf 12013756563) (lf 16241279043) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 14430134419) (lf 3522841)) (node (lf 7969822190145161560200) (lf 12416639143) (lf 9150562459341049888920) (lf 3359063)) (node (lf 35736342732817) (lf 139101174472891) (lf 1080992019110232232) (lf 131951059927056))) (node (node (node (lf 95117487743115) (lf 11677491246) (lf 95117487743115) (lf 95117487743115)) (lf 32438747504683) (lf 1663115) (lf 1693419988130136120)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497287824) (lf 14564368533) (lf 3326247)) (node (lf 10671579283) (lf 66524816023577) (lf 1585320401323098192) (lf 3309923)) (node (lf 106113677893785) (lf 1581243) (lf 16980517101) (lf 10201374744))) (node (node (node (lf 5301854215) (lf 12214640694) (lf 5301854215) (lf 5301854215)) (lf 4094042157) (lf 53331750412365) (lf 8389566557)) (node (node (lf 100615985504407) (lf 133057014022256) (lf 100615985504407) (lf 100615985504407)) (lf 133603213598867) (lf 1777753) (lf 3522871)) (node (lf 103914386186381) (lf 9150449853405433594024) (lf 958565) (lf 3482023)) (node (lf 1400995) (lf 1441187618913452064) (lf 1657386792259289136) (lf 126454307012636))))) (node (node (node (node (node (lf 1138823) (lf 10603487262) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 12953460897) (lf 132506990739632)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 11611234445) (lf 53331750412305) (lf 68727329366077)) (node (node (lf 118208171532435) (lf 138555109113976) (lf 118208171532435) (lf 118208171532435)) (lf 8929061901273685835922) (lf 53332287348761) (lf 3375425)) (node (lf 720662262378037388) (lf 3959840811) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 47834057990151) (lf 134156727894194)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 1728595) (lf 3350935)) (node (lf 119307817394325) (lf 16443220149) (lf 119311441666201) (lf 3342667)) (node (lf 35736342749213) (lf 35738222026781) (lf 108807751488355205353373736) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 13490512009) (lf 139104933028053)) (node (node (lf 86321931657363) (lf 827470) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 5973385299) (lf 3440927)) (node (lf 32437673615379) (lf 1515577) (lf 1654938) (lf 3244381)) (node (lf 53330676293657) (lf 139100906021021) (lf 15906463915) (lf 86871619387416))) (node (node (node (lf 112711552966797) (lf 126455514972206) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431499) (lf 7315529805) (lf 136904835801273)) (node (node (lf 47830836371475) (lf 133055940280416) (lf 47830836371475) (lf 47830836371475)) (lf 32439284424723) (lf 1540279456911474758) (lf 3457327)) (node (lf 6862900449933387776138) (lf 101717107875993) (lf 123709555343520) (lf 3506535)) (node (lf 106113677861009) (lf 1532079) (lf 15906480301) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 102265185058846) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 680003) (lf 1990771)) (node (node (lf 114910844559501) (lf 117660227125306) (lf 114910844559501) (lf 114910844559501)) (lf 15906250925) (lf 62128917192721) (lf 139104597409980)) (node (lf 6715326495144419672198) (lf 7852171315) (lf 53332287332377) (lf 3506497)) (node (lf 846764701413179532) (lf 12685107371) (lf 127558852821190) (lf 3473785))) (node (node (node (lf 9740205152083120300038) (lf 12482723875) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127005338427527) (lf 127007083520135) (lf 2007157)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 12470512450370236071954) (lf 3547567)) (node (lf 119307817394313) (lf 1396146674501828646) (lf 136903762026649) (lf 3490127)) (node (lf 53328528793625) (lf 68723839311925) (lf 136904835915977) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 16643981347) (lf 10403029131) (lf 10403029131)) (lf 12416589993) (lf 15638143177) (lf 1135043461982863540)) (node (node (lf 117110136348821) (lf 16643981390) (lf 117110136348821) (lf 117110136348821)) (lf 106114751733905) (lf 7852499029) (lf 3178789)) (node (lf 87421711769739) (lf 35737953558553) (lf 53332555767837) (lf 3440993)) (node (lf 123705863954589) (lf 139101174472877) (lf 15839346858) (lf 100065759117336))) (node (node (node (lf 3154370577) (lf 138550143057966) (lf 3154370577) (lf 3154370577)) (lf 11745452171) (lf 13758980237) (lf 1121530463204868280)) (node (node (lf 47832447049751) (lf 16241279077) (lf 47832447049751) (lf 47832447049751)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3277107)) (node (lf 85835946946058649289785356) (lf 136902151184565) (lf 1859683) (lf 3342697)) (node (lf 7084274890716363292816) (lf 1433759) (lf 139104127393965) (lf 100066027552796)))) (node (node (node (node (lf 73735) (lf 117658348077086) (lf 73735) (lf 73735)) (lf 1368103) (lf 1679561) (lf 64329148424243)) (node (node (lf 936845489248239752) (lf 131953878499386) (lf 936845489248239752) (lf 936845489248239752)) (lf 8707709976289488486540) (lf 132505178579089) (lf 139104597409980)) (node (lf 7896026205551422750854) (lf 12416622771) (lf 66526963769369) (lf 3227973)) (node (lf 1288047087694594070) (lf 12550824107) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 639011) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 126457260597382) (lf 68727597867061)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 16309199059) (lf 3178773)) (node (lf 7969822190145161576596) (lf 12416639155) (lf 136903761928345) (lf 3277139)) (node (lf 18143888220177) (lf 95509714816837451367415836) (lf 132506789159081) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 100067235512366) (lf 13624369291) (lf 13624369291)) (lf 15637749897) (lf 1663051) (lf 66527500640313)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 16443416787) (lf 3309861)) (node (lf 102814874558603) (lf 35737953542169) (lf 12839492372788570325020) (lf 3539297)) (node (lf 123705863954577) (lf 7084401006900703232156) (lf 68727060930637) (lf 10201186328))) (node (node (node (lf 5301854219) (lf 12214452278) (lf 5301854219) (lf 5301854219)) (lf 4094009387) (lf 1062963875027697804) (lf 942139)) (node (node (lf 100615582834835) (lf 133056342933606) (lf 100615582834835) (lf 100615582834835)) (lf 133602810945683) (lf 118761685926038) (lf 3424567)) (node (lf 103914654638235) (lf 136902151184537) (lf 827491) (lf 3375473)) (node (lf 417827) (lf 35737953509409) (lf 1657386792527921232) (lf 10469621788)))) (node (node (node (node (lf 4765048839) (lf 131951999451166) (lf 4765048839) (lf 4765048839)) (lf 88858040197222780681601030) (lf 1630279) (lf 134706483716275)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 1360113478899417126) (lf 132506252353681) (lf 3227907)) (node (lf 84628054252200188107210760) (lf 12685090997) (lf 123709622509769) (lf 3162439)) (node (lf 87971601793174) (lf 846779546229620890) (lf 62129454243881) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 15033172003) (lf 110511187435657) (lf 110511187435657)) (lf 7046766631) (lf 7047159881) (lf 136905641320629)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 133605092909203) (lf 3244315)) (node (lf 1269787) (lf 12416639127) (lf 9150593986187708924056) (lf 3424599)) (node (lf 53328528777233) (lf 103916399665309) (lf 1117020816129196200) (lf 133050571571216))) (node (node (node (lf 112711552835723) (lf 11677581358) (lf 112711552835723) (lf 112711552835723)) (lf 32438747488267) (lf 1679437) (lf 1693419987324829752)) (node (node (lf 30238247673863) (lf 138552827412566) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827363070096) (lf 16443416725) (lf 3162411)) (node (lf 10671579275) (lf 94298575369917379513745432) (lf 1585320401323098144) (lf 3342691)) (node (lf 123705863938201) (lf 1581239) (lf 16175177933) (lf 126454038577176))) (node (node (node (lf 5301985287) (lf 126456051843126) (lf 5301985287) (lf 5301985287)) (lf 7315267629) (lf 62127843434573) (lf 8389566525)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3211577)) (node (lf 103914654638229) (lf 1531963) (lf 1892455) (lf 3506545)) (node (lf 1466531) (lf 1441187618913386528) (lf 132507057856721) (lf 131951865233436))))) (node (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 869298094524989600) (lf 132506990543024)) (node (node (lf 3288604689) (lf 105565599039546) (lf 3288604689) (lf 3288604689)) (lf 15906218155) (lf 62127843434513) (lf 14020088509751603462204)) (node (lf 118209782145171) (lf 1482805) (lf 66526426882121) (lf 3408193)) (node (lf 846764701413228692) (lf 3959840795) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 98531217821732469624815622) (lf 134156727763122)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 63227757764691) (lf 3449251)) (node (lf 101715094446217) (lf 16443154581) (lf 136903762043033) (lf 3359055)) (node (lf 53328528793629) (lf 68723839311931) (lf 136905372803303) (lf 10939924496))) (node (node (node (lf 221195) (lf 16107462768) (lf 221195) (lf 221195)) (lf 12416524455) (lf 14564335817) (lf 139104933028021)) (node (node (lf 117108257235091) (lf 15435874382) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 6241820755) (lf 3473695)) (node (lf 32437673615371) (lf 35737953558581) (lf 14094516378) (lf 3318163)) (node (lf 53330676293649) (lf 106115557138589) (lf 15235375275) (lf 10200834072))) (node (node (node (lf 918828891648401546) (lf 131953073193006) (lf 918828891648401546) (lf 918828891648401546)) (lf 12550774955) (lf 7315628109) (lf 136905574121688)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 63225878470707) (lf 1540279456911474710) (lf 3506479)) (node (lf 1286173) (lf 136901614297257) (lf 15101264032) (lf 3539303)) (node (lf 123705863905425) (lf 1532063) (lf 139104396091597) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 105563719991326) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 811075) (lf 7852679267)) (node (node (lf 114910844690577) (lf 123157785346106) (lf 114910844690577) (lf 114910844690577)) (lf 12684992653) (lf 101553310987325458780586000) (lf 16980541628)) (node (lf 7896026205551489900690) (lf 4094107701) (lf 66526426865689) (lf 3522881)) (node (lf 1302559) (lf 12685107355) (lf 127558852821158) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 12483584058) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 127008023044231) (lf 68727597867123)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 14430150867) (lf 3326217)) (node (lf 119309428007049) (lf 1396146674501828630) (lf 136904298930377) (lf 3539279)) (node (lf 35736342749201) (lf 35738221912093) (lf 136904835915945) (lf 105562780467216))) (node (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (lf 11879653513) (lf 14564270217) (lf 1117027414004367540)) (node (node (lf 954862087250813074) (lf 16912449614) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607913) (lf 6241820693) (lf 3195173)) (node (lf 10671595675) (lf 66524816023607) (lf 68725987057741) (lf 3473761)) (node (lf 88521357598865) (lf 139101174472861) (lf 129757540335786) (lf 102264782405656))) (node (node (node (lf 5301854225) (lf 102266795671606) (lf 5301854225) (lf 5301854225)) (lf 12550758539) (lf 15906513101) (lf 136904768684216)) (node (node (lf 47832446984199) (lf 16643981413) (lf 47832446984199) (lf 47832446984199)) (lf 133602945179827) (lf 119311441748119) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 136901614280857) (lf 13060808269526108487714) (lf 3244397)) (node (lf 8265006124671624773784) (lf 864793395251757214) (lf 1135039063399170220) (lf 102265050841116)))) (node (node (node (node (lf 188423) (lf 123155906297886) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 1745097) (lf 7718330419)) (node (node (lf 936845490254913676) (lf 133053390143546) (lf 936845490254913676) (lf 936845490254913676)) (lf 1433647) (lf 132506252353737) (lf 3162371)) (node (lf 1253401) (lf 12685058227) (lf 123709622509781) (lf 3260741)) (node (lf 88521357615255) (lf 12550824091) (lf 1908841) (lf 3244411))) (node (node (node (lf 110511187370119) (lf 1335374) (lf 110511187370119) (lf 110511187370119)) (lf 8486322021408760414342) (lf 126458200121478) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 14295916691) (lf 3162391)) (node (lf 7969822186296669536392) (lf 101717107957927) (lf 9150593986187843240136) (lf 3293523)) (node (lf 35736342732825) (lf 106115557187757) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 102266258800686) (lf 13624500363) (lf 13624500363)) (lf 8560118009301034123400) (lf 1486229663507824650) (lf 1693419988130267224)) (node (node (lf 30238247673875) (lf 131955757547606) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320616) (lf 14295916693) (lf 3326245)) (node (lf 10537361547) (lf 66524816023605) (lf 1843297) (lf 3162467)) (node (lf 123708011454623) (lf 9298023808194401697964) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 5301985291) (lf 117659958689846) (lf 5301985291) (lf 5301985291)) (lf 3020251149) (lf 1504246261309063238) (lf 207816020082746)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 133603213631667) (lf 118761685827734) (lf 3473719)) (node (lf 86322065875085) (lf 136901614182553) (lf 860261) (lf 3441009)) (node (lf 811043) (lf 11806208974138999439392) (lf 1657386792527921200) (lf 117658213859356)))) (node (node (node (node (lf 10134560903) (lf 133051511095326) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 47834058006599) (lf 134706483585203)) (node (node (lf 1812111379) (lf 12885540928) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 1080987069898653896) (lf 3285391)) (node (lf 84122774184073) (lf 12416622741) (lf 136904298930391) (lf 3162443)) (node (lf 1318945) (lf 1548349) (lf 66527500754985) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (lf 3288670217) (lf 14027399367) (lf 139104664576213)) (node (node (lf 14161436819) (lf 16912449603) (lf 14161436819) (lf 14161436819)) (lf 132503030849709) (lf 16309182611) (lf 3326235)) (node (lf 17044376608787) (lf 12282388647) (lf 14161633435) (lf 3473751)) (node (lf 53330676293661) (lf 139100906021045) (lf 1117024664621220008) (lf 136349106503696))) (node (node (node (lf 95118293082253) (lf 117659421818926) (lf 95118293082253) (lf 95118293082253)) (lf 10994466657705893576714) (lf 6241755211) (lf 136905641238745)) (node (node (lf 47830433718279) (lf 15033213024) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 1098997070630109332) (lf 3309867)) (node (lf 12550660251) (lf 101717107974297) (lf 1585320401323032608) (lf 3359079)) (node (lf 106113677893777) (lf 1581231) (lf 16175177901) (lf 131951596797976))) (node (node (node (lf 5301985311) (lf 131953610063926) (lf 5301985311) (lf 5301985311)) (lf 7315365933) (lf 53331750412361) (lf 8389501021)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 8929061901273753084066) (lf 66526426882133) (lf 3359035)) (node (lf 103914654638221) (lf 4094124083) (lf 57731273252903) (lf 3539313)) (node (lf 1859747) (lf 1441187618644951072) (lf 132507057856689) (lf 133051376877596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762483c4b909e5 0xaec42c49098af2 0xacc3d7490b856a 0x11da485c90b0f52) (w 0x111c20d490d8906 0x244648585fa921f 0x1c14489c79f0ebd 0x1b0e3cf86c2922b)) (q (w 0x24660ca89178e0a 0x239a48dc78b0dc5 0x1c1248ec8e10b32 0x1ab4387491f8f3e) (w 0x24863c587888e1f 0x249632c89238e12 0x249e3c4878b0eed 0x1632494c4470a79))) (q (q (w 0x149420d492b8ae2 0x24be3cf86e0925b 0x24c63c4878b0e99 0x24d632d89338ac2) (w 0x195a49bc1b30ac1 0x1b0c3a449398b32 0x24f63cf87869277 0x1e2635387890cb5)) (q (w 0x1e1a49fc79f0e91 0x1e7c37f49419226 0x207424687a48dff 0x1c643a386d49287) (w 0x1d8a4a2c413040a 0x247c37049478d52 0x252649e86f28dc3 0x243a4a5c24b0b7d)))) (q (q (q (w 0x1e7c3ba490f88d2 0x253e35686ca929b 0x1b443b7c7850edd 0x1c52368c2050bb2) (w 0x176620985d90ede 0x17223b7c2190539 0xacc1ff49518c36 0x2024135880c92a7)) (q (w 0x255e08084f692ab 0x1eda488c5991221 0x17ea4acc1b3035e 0x1dd41ff85610caa) (w 0x4232ac7050e92 0x1baa4adc1fd05f6 0xd3c19646eb8f26 0x1b841d383f892bb))) (q (q (w 0x17da4afc2b3053a 0x13da2d0c2af0b42 0x1d7a4b0c43f088e 0xbf23afc5f5129a) (w 0xa1c3464963862a 0x1bfc38249658506 0x25a62ed860292cf 0x159c2b484d3121d)) (q (w 0x25b62a2854312d7 0x19ba4b7c7850e29 0x18e431349718a4e 0x22bc1dc889a92e7) (w 0xf3c1e2888692eb 0xf7c404497592ea 0x20ec008497787c2 0x25ee1b2813092f3))))) (q (q (q (q (w 0x1c344bec7530ea1 0x1caa4c0c55f12ff 0x125c2b549838ef6 0x1cb63a9872c930b) (w 0x157a4c3c6a70de9 0x55c00849899276 0x262e0ac882f02a6 0x424c6c8530021)) (q (w 0x20fc00848339066 0x20be4178010907f 0xff2496c51b1259 0x1aa4372498f92fe) (w 0x26463cf86f28dcb 0x1c124c9c9230cb5 0x265e19889959322 0xcc4355c6ab0df1))) (q (q (w 0x243c2a046c98d92 0x1e2c39e49998ad2 0x13a44cec6c51337 0x26863cf873a933f) (w 0x261c36249a38f0e 0x20ae4158010934b 0x1ca2356c6ad0dd1 0xd3c46d46e99336)) (q (w 0x220a4d3c8a110ee 0x26a643c88770a06 0x1e6a4d5c9a10e91 0x247c39d479b8f3a) (w 0x228c1a788e6923f 0x1a7c37649ad90f2 0x84a34fc6d305da 0x1c4c20946ed9076)))) (q (q (q (w 0x214e42982129077 0x1a9610286a50dad 0x13d236bc6390cd5 0x18e431249af8976) (w 0x26ce02980109363 0x424dac5710b95 0x1e7c39349b782b6 0x16124ddc7491373)) (q (w 0x18e433349bd8ec2 0x1a9e35389bc937f 0x1cfa4dec5e70c0d 0x246c37a49c1928e) (w 0x246e11585928deb 0x19cc40f82f71019 0x200a4e1c8230ce2 0x1fea4e2c3a7074a))) (q (q (w 0x225a4e3c893074a 0x21b24e4c7ff074a 0x16124e5c7eb0766 0x209c00849cd8b32) (w 0x20de41b8010939f 0x274628d84b309e9 0x182211ac1f90469 0x16f24e9c2450496)) (q (w 0x275630386050892 0x275e223844d0c11 0x17324ecc6a90ef1 0x140c43549db80aa) (w 0x16a422949dd90be 0xa0c14885cc93bf 0x278e23785ee93c3 0x2424f2c2b107fd)))))) (q (q (q (q (q (w 0x8441bd49e7809e 0x12bc20d49e9841a 0x27b6129845293d7 0x27be08481050021) (w 0x1b344f8c7930d2d 0x19624f9c2050006 0x18c432d49f58b2e 0x27de28a865a8c63)) (q (w 0xa26dc4db01a1 0x20fa34bc6990d2e 0x252432e469982b6 0xd3c3f149498662) (w 0x7e411949f9869a 0x21541a788588467 0x27f60af854293f7 0x17224ffc3530cb5))) (q (q (w 0xd4c4fb4a018ada 0x280e10c858693ef 0x1bda2b9c1ff0ae5 0x1542e84a058d52) (w 0x11242504a0780a6 0x1972504c6050c0e 0x176c2e54a0b8b32 0x25364a68726941b)) (q (w 0x1a2a354c6a90e15 0x1aa43bc4a0f8c5a 0x1de62fc83ff0d53 0x2846316839f0d1d) (w 0x203a509c5db0d15 0x12ec2a44a15869e 0x26541974a1782c2 0x283a50dc3fb1433)))) (q (q (q (w 0x18b43474a0f8ba6 0x287e0b08542943b 0x288634883250d15 0x13023b1ca050ec5) (w 0xb340484a0589aa 0x164611285909447 0x1a42512c2c10129 0x8641964a278ba6)) (q (w 0x28ae15386089453 0x1c7a399c7930e65 0xac43dd471f8f26 0x28b614b82b310ce) (w 0x1dd2517c5970ccd 0xd4c4564a319342 0x28d625c85489467 0x1fc23b0c78b0ec1))) (q (q (w 0xa427c43a98752 0x2d427a4a37804a 0x24f649e87269473 0x16f251dc071113d) (w 0x16f6301860704a2 0x106a51ec4d90835 0xf5251fc5170a3a 0x10fc20d4a418512)) (q (w 0x290e2b184f708d2 0x106a37ac6f50539 0x110420d4a458a5e 0x292618b83d4948f) (w 0x196a525c3eb10e1 0x83416c4a4d8a12 0x6642b342d985b6 0x293e4c8877485b7))))) (q (q (q (q (w 0x29462c287630661 0x199c33582530b75 0x1f263e4801094a7 0x1c4a52ac987065d) (w 0x27c6209800313e2 0x295e17082e513e5 0x106a103c2070021 0x15b43124a59892e)) (q (w 0x106429d856694b7 0x165c3344a5d882a 0x15a4223856694bf 0x298e26c868a94c3) (w 0x10ca01fc03f0835 0x263c2ae4a658882 0x29a6246856094cf 0x13d2535c7530ef9))) (q (q (w 0x11642a24a6d8972 0x255e496895694df 0x1572538c4b50a85 0x148c3334a738a0a) (w 0x94c3354a758b6e 0x110427a4a778cce 0x26541ff4a7989f2 0x215403687aa94f7)) (q (w 0x1a7e34f820494fb 0x23ea53fc30d0c26 0x139a540c6750972 0x188a541c195133a) (w 0x1502542c68b0b82 0xe440b24a878972 0x36c0ca4a898176 0x7ac24985689517)))) (q (q (q (w 0x112421f8592951b 0x2a462b88622951f 0xfea549c3b307f5 0x78425149939326) (w 0x105c2b18a958ace 0x18b432b4a978832 0x2a662c686230b2e 0x10a54dc2cf0c09)) (q (w 0x1822021c023088a 0x26ac2b04a9d8b4e 0x1cc2550c4e9153f 0x123e247841312de) (w 0x161c2c0859d0439 0x14c4295841a8b3b 0x25be2948a448e63 0x1582522c49114b1))) (q (q (w 0x50c0ca493b9276 0x1454499865c94b3 0x14144cf49338b32 0x1f0a551ca8b01b6) (w 0x1722552c7a10346 0x29ac3a84aa78bc2 0x166c24585f494d7 0x19c425c88688b37)) (q (w 0x15844dd84769553 0x1aae35587409377 0xcba555c06f0f51 0x24ec0ca4aad934a) (w 0x2abe24185f49277 0x3b44cfc99f0329 0x2ace2d5858e9563 0x8d255ac47f0ac1))))))) (q (q (q (q (q (q (w 0x6b43e54ab7848a 0x2aee1e287ea9573 0x1f2a38dc71b0825 0xbc0984abd826a) (w 0x17bc1148ab2957f 0xa42c74ab38426 0x2b0e1ad88589583 0x16642c089410cb9)) (q (w 0x1bca562c86510ce 0x25dc42c46f3927e 0x1d7e3af8580927f 0x2a82563c5fd0ccd) (w 0x1d02564c0e1038a 0x9bc4ad4acb8ea6 0x2b3e0f3856a959b 0x1ea4568c06f1011))) (q (q (w 0x159c0f381d115a7 0x19cc42b4ad590ba 0x2b661f3880895af 0x166449c89270be9) (w 0x2a4a56dc86510ce 0x1bea56ec7550e1e 0x2b543e546fb8e22 0x13cc01384f495bf)) (q (w 0x2b8e1cb8ad695c3 0x120c56d4ae590da 0x18fc5724adb90ce 0x1704311862b14e2) (w 0x29ac2ad4ae58a82 0xe6c1384ae78bea 0x13ec2848ade95d3 0x2b8421a84f295bf)))) (q (q (q (w 0xa9c04b87a895d7 0x21e2fc8087033e 0x17e2576c3670cdd 0x14c5744aef8906) (w 0x2bc6235854095d3 0x2022572cae50836 0x13545294af383a2 0x17d451884e495eb)) (q (w 0x2af2518c4830846 0x21c2b041198232 0x1cec3cf87490eea 0x652043c48309ca) (w 0x1b2c2ce8abd81da 0x1d543a987110eca 0x154c0d3855f0ea2 0x4440487eb0026))) (q (q (w 0x215c0b1815f02b2 0x1d6c36c856f0ce6 0x13f420987190e8e 0x120c21180870a02) (w 0x209c412885b10ba 0x12942e9860d10c6 0x12e442f8865097e 0x219c239846f08ba)) (q (w 0x11ac2a2813d0bba 0x12d420d85e110da 0x158a043c86115ca 0x12c428f841b08de) (w 0x106c4b78af48b3b 0x4f454588088d97 0x19cc42b854502be 0x139439e878b0d8a))))) (q (q (q (q (w 0x14cc3e5885d0846 0x15a42b1819f09f6 0x11ac2f0846f10da 0x167442f84a50d96) (w 0x16764328ae5010e 0x25bc26a8ac70ac5 0x2b942ce85dd0836 0x79c3e5459d810e)) (q (w 0x1d5c3c987128d97 0x18cc2b787138826 0x17d449c85810902 0x1d4c3ba87870eca) (w 0x139439d87410f3e 0x1d7a240c4230b32 0x1d1c243875b0ade 0x1f2c0f387190f52))) (q (q (w 0x13fc28485650826 0x108c24084fb0a0e 0x21b4554885f10ba 0x216c22e85e108de) (w 0x174c3068863104a 0x16640438ae5094a 0x21942ce886b10ce 0x120625a841a810f)) (q (w 0x1f2a043cae5010e 0x12022cec06f15e6 0x2b9404386338bba 0x1cee2cc8580810f) (w 0x16bc2c782470cdd 0x106c2f282128e7b 0x163a3a0c4d50c7a 0x18923a8c5af044e)))) (q (q (q (w 0x15123a9c63d05de 0x174411484bf1366 0x106c2d7846b0b1e 0x2b9441384d50e82) (w 0x15123a0c0870ae2 0x11ac2f285d115d2 0x1d5e2b884b50836 0x21c2b887410c4a)) (q (w 0x104a3a0c82715ca 0xa421947158e2a 0x2aa62c689b38b1e 0x252e2c6894b0b29) (w 0x83c00885bf1581 0x17442a2865100a6 0x1d5c23585e10c4a 0x252c25a84bf0836))) (q (q (w 0x15c457288270e82 0x169c3334087810e 0x2b9431980868e83 0xd4c0f487ca810f) (w 0xfea319c85513f6 0x18e434547579396 0x2ae655c88089583 0x209c00889ef01ee)) (q (w 0x27be22a85cc904f 0x1502563c39915ad 0x2ba620d8ae588b2 0x189a579c3e710ad) (w 0x1f2a57ac63d05de 0x156a57bc4e901b6 0x104a57cc4e91356 0xc6c32847198e32)))))) (q (q (q (q (q (w 0xfea57dc6230c56 0xff257ec35b036e 0x9f42ec4aff8d52 0x2c0e49886569603) (w 0x24fa582c1a70ab9 0x1692583c1ad038a 0x8f62c08587047a 0x19aa584c3fd10b1)) (q (w 0x2b8c2a14b0b8a5a 0xe6e1cd8ad695c7 0x21c5608ae310d9 0x2b5e574863b0c4e) (w 0xcba586c5970b01 0x24f449c4b0f81da 0x34c08c493d921a 0x1cfc32d84e9068a))) (q (q (w 0x67c3cf877b0f0e 0x11dc4dd87270e56 0x24f443385bd08f2 0x2bac42f89dd0846) (w 0x21c2a0845510ba 0x18b44328ad710d6 0x46657484dd09b2 0x14241ad89cb1325)) (q (w 0x79c0f587cb10b2 0x158c20c8a970946 0x7b2393c567033e 0xf6c1f3815915aa) (w 0x127433988570a86 0x159c575885f0e4e 0x21ac08c88610ac6 0x21b426c862d15ae)))) (q (q (q (w 0x189a08ccae90c7e 0x464345886d15c6 0x32c26f4119810e 0x1c9e56e855c83db) (w 0x1cae432873b10cd 0x2aaa3bdc63f0d15 0x108c486479f893a 0x18ac1cd8a709557)) (q (w 0x26d4311863f10da 0xe6e08c80870ae2 0xe6c56ac4590835 0x21c08c85710b92) (w 0xe6e2d386028233 0x264a56bc9a309c9 0xd341ff4add86b6 0xc0e0fe830295c7))) (q (q (w 0x8e2118c1f90461 0x7f4180423983f2 0x9c60fd82708603 0xc1211bc1f9046d) (w 0x7f417f430583fa 0xbf60fe82fc85ff 0x97a4b1c1fd12c5 0x15ec31b425f83e6)) (q (w 0x109e20484268c6f 0x98222bc40b08ad 0x15dc2d141f383e6 0x168e2bb85a484c3) (w 0xbaa176c1f505d9 0x7c410e42eb83ea 0x12b620684ac843b 0x15ba10fc1f1043d))))) (q (q (q (q (w 0x3dc4e8456f83ee 0x26de42789b68b4b 0x2b224e8c57b14fd 0x245594a7f8a0a) (w 0x1a8635080029567 0xa351c6a30005 0x1a74001469b8d36 0x1a7636682048007)) (q (w 0x812366c6cf0409 0x1b5410246cf8da6 0x104e38b8412840b 0x19da369c7970ced) (w 0x1e7436046778f32 0x1ae63c586b88d83 0x1c7235dc7110d75 0x1e4c35b46d58f26))) (q (q (w 0x1b763c986dc8d6f 0x1b3234dc7950d35 0x1e143ac46cd8f2a 0xe3c280028e23) (w 0x1b3a38ac7850e29 0x1dcc20946cf8ee6 0x1ace3a386b28827 0x1cda38bc7470e45)) (q (w 0x1d1c350471d8e8e 0x1c663a387188d43 0x1afa357c7030d5d 0x1c0c36d46bf8e06) (w 0x1bc638186f08db7 0x42351c7030d45 0x82c00841f983f2 0x7fe0ff80108417)))) (q (q (q (w 0x420fdc1fb0021 0x82400841fd83fa 0x1c0e40380108413 0x42391c8430021) (w 0x211c00847379096 0x1d663f480108e8f 0x423b9c84f0021 0x2410940118f4e)) (q (w 0x3600682128013 0x15ba007c00f0425 0x2742109c575081e 0x14c4ed456f83ea) (w 0x1e160d68aa28aeb 0x4623c5c9c10b01 0x2b5c49c47938902 0x173456385448f2b))) (q (q (w 0x186c345886d08b2 0x46404384590b92 0x8bc17e47978f26 0xce619c89628f33) (w 0x7f23cec3f30cb1 0xfea3d3c00d0012 0xd6c1ff47e9874a 0x210e2f385bc900f)) (q (w 0x17e2423c70f07f9 0xfac42a484b8d52 0x213e06d80e11012 0x1bba4e8c1eb15a5) (w 0x268c27349db8d42 0x1bec1974aa38cb6 0x189426a862a958f 0x2b4e1d886a49593)))))))) (q (q (q (q (q (q (q (w 0x2b5e48589cb07f9 0x15a2574c3a715fd 0x2c462498aff83c2 0xffc589c9230cb9) (w 0x180c1538597162b 0x1a8c39c4b178c0e 0x3c00489ce9633 0x8542c94b1b801a)) (q (w 0x296e16f8a5a963b 0x6ac3f5814f1011 0x12942a14b1f836e 0x139c591c13d1643) (w 0x2c9e1f18856964b 0x1d5a594c0db1505 0x38455147578e1e 0xdb41b98b1a9547))) (q (q (w 0x245e48b83fa9657 0x25362fa894d08ed 0x17ba596c4d50d1d 0x13da597c5d1050e) (w 0x3842734b3181a6 0x2a8e1a98aa29667 0x196a4e8c1d713a1 0x1e1c59ac3fb1422)) (q (w 0x2cde3a189a10e1e 0x151259cc1d715a1 0x2cf64048b3b82be 0x14243e581e70945) (w 0x2b8405a89ce967f 0x150c02a8b4189ea 0x2d162578b438a82 0x18443c44b478836)))) (q (q (q (w 0x1e265458b290d8a 0x139c3a18b370ead 0x1e2409e8543094a 0x21643e580db06b6) (w 0x7540f581e71012 0x21a420d84a3152e 0x217c59f819f0f2e 0x21ac2b38563168e)) (q (w 0xcbc30a865a8eaf 0x1f2c2848adc8c2b 0x7340e889cb167f 0x19e4317806f1012) (w 0x74459f4b47833e 0xe7c316879f1012 0x21b42ed86910d16 0x21a459c8859168e))) (q (q (w 0x159c0cf885d0f2e 0x1e7e2b1849d0f52 0x1d5c3cf8b4510bd 0x215a3abc86b0836) (w 0x1a3c1dd879f8cea 0x1e7a59fc67110da 0x2c7c3c4880902be 0x21623cfc13d06b6)) (q (w 0x13ec2a1879f167e 0x14ac26c885f0f96 0x106c3ab851709a6 0x1d5e3cb886910d6) (w 0x175e2eb85d51289 0x1a3c2f1831d1635 0x29dc335868b0f3f 0x4f42a149458c8a))))) (q (q (q (q (w 0x2514338886c963f 0x21a420d87570a52 0x191434547578f2e 0x2d1e22a8540967f) (w 0x1aa42fd4b49894a 0x201c3e54b4b87fe 0x78c0ee88591216 0xc943484807833e)) (q (w 0x2d3e192864e969b 0x1a42403c1e1100d 0x11bc5a7c68b169e 0x2d4e23c860296a3) (w 0x2c6a5aac1bf14cd 0x26ac2724b578512 0x6e00d842696b3 0x21625adc07b13e1))) (q (q (w 0x3f427a4b5d87f6 0x2d861e7869096bf 0x69c0d987eb10b2 0x2d961658b1a96c7) (w 0xfea5b3ca63169d 0x16a42c64b69838a 0x13da5b6c42916d7 0x15c45b64b6f8852)) (q (w 0x110c21f860296db 0x181c224860496e3 0x1c7638e875a96e7 0x182200dc01b08ed) (w 0x15c457d4b7585a6 0x109400b84e896ef 0x2de62b885c8884b 0x2dee32e83110c6d)))) (q (q (q (w 0x2df631f84b10c45 0x18925bdcb7b0cad 0x2e061778b7f8c82 0x2e0e38d80750d45) (w 0x11da5c2c47f08f6 0x161a5c3c46308be 0x5c3514b89843a 0x12b25c5c4770096)) (q (w 0x2e3627284e9014a 0x24fe0d381bf127d 0x1ce25c7c14f0339 0x13a405284ad1716) (w 0x16a449540a589ca 0x2dc44954b91810e 0x116458d841b0b56 0x2de414183250c7e))) (q (q (w 0x176c348868b136a 0x2e5622d85449727 0x10e42094b9782ae 0x2e3425287350232) (w 0x21a442d886309ca 0x1cd621689ce8827 0x9c25ccc92b097e 0x1d142aa4b9b87ce)) (q (w 0x24b45a045558e2a 0x15042a1845b08b2 0x2e7622c85c88e8b 0x13645a24b9f8bba) (w 0x2e862ed8a13169e 0x115a5d1c10109f1 0x24a5d2c4770096 0x40455c446d88da)))))) (q (q (q (q (q (w 0x2c02413c8270212 0x2ae62fa85fb08ce 0x12e45a14b018b32 0x2e9e49f87ea9687) (w 0x1e4a5d4c6a50ed9 0x16a45bc8bab88b2 0x15725c8c92b1722 0x4625d6c3fb12fe)) (q (w 0x9c25d7cb77082e 0x55c51a4bb18506 0x2ed60818a6c9767 0x2684197861909cd) (w 0x15843aa87490df6 0x3b40d98b1708f2 0x21644fd88551012 0x176c1ed83e307ce))) (q (q (w 0x19d442b867110da 0x39420f8b82976f 0x69c009893b1376 0x20244e7854d0aa2) (w 0x5640af81610fd6 0x150c22a845b027a 0x209442d88630a82 0x2c9e33a8b269773)) (q (w 0x184c2cb8b1d12b9 0x21544fd865b0cba 0xf6c42c8b27163b 0x1d3449087550df6) (w 0x19d442b8bb90ab6 0x2c9e5db88670906 0x2c9c20e8b471219 0x2ee42ad87491372)))) (q (q (q (w 0x219c241867510ae 0x24dc4044b27976e 0x1e3c5a3c97d07ce 0x58e0b18b949777) (w 0xf8c58ecb1d10b1 0x19d442b83db10d6 0x115459e4bbd90d2 0x260c3a6890d126e)) (q (w 0x1074272873f1336 0x2eec5a386f9177a 0x219c2418b27094a 0x21ac42f89dd176e) (w 0x19d442b83db10b2 0x184449c4b2790d2 0x1d344d0892109ca 0x251c39546118e92))) (q (q (w 0x13943ca873f0c1e 0x18442ad8bb9094a 0x108c5db88670906 0x217c4358b2710ca) (w 0x21a433a885713ba 0x2c9e01d82568c23 0x1cd259ecb8b0e49 0x2de42e8808704de)) (q (w 0x1cd43c94bb78ae2 0x215c5db845908b6 0x21b45d78673097e 0xfea39acb911726) (w 0x6cc32d870d0cfa 0x27ec4048bbb168e 0xf8c1ed83e710b2 0x17ba5a3c67310ae))))) (q (q (q (q (w 0x17440438287082a 0x21b25c9c57116f2 0x120c4ee886b168e 0x2d1e308873510ce) (w 0x273c19f842d0b29 0x2ec18d845b05fa 0x18ac2a185410c46 0x18925d7c5710232)) (q (w 0x165c19f86570c5a 0x139420e892b0b2a 0x1d243a689a11242 0xf744048859126e) (w 0x2e3a19fc57107d6 0x6fc3e587eb01f2 0x2164404819f160e 0x165c4954b0792ee))) (q (q (w 0x248420e865d176f 0x158459b874d09ca 0x25dc42c89fb160e 0x10b45db4b07867e) (w 0x1a442e980870bea 0x15840d387eb079e 0x1cfc4cd89d90e9a 0x63c07683ef09ce)) (q (w 0x129419f8855160e 0x14c2e8433f975e 0x2ede22d8545160f 0x2ebc25f833f139e) (w 0x2a6219fc4830ae2 0x139c490841d094a 0x2cdc076874d09d2 0x27ec40481b3126e)))) (q (q (q (w 0xf6c42a83e710b2 0x120c19f857107c6 0x21ac39a8867168e 0xcfe30889dd10be) (w 0x1cd62ca84430b1d 0x2d9254cc38f0d21 0x25a45b986410b6a 0x120c43385db1426)) (q (w 0x1bc4dd87a908f2 0xf7440488590366 0x18b449e4b4787d6 0x46249ec867150a) (w 0xfba542c455168e 0x100c14483d5029e 0x284c3488b730c82 0x115408c893d0bb6))) (q (q (w 0x150454285410a86 0x16d45ab493d90ca 0x25a43488b730c82 0x120c43385db1426) (w 0x24f44364a8588f2 0x219421188570ce6 0xf8c5588854927b 0x57c3f58809034e)) (q (w 0x108c2a1813d02b2 0x184419f893d10ca 0x24f6435885f13ba 0x29427284c91271) (w 0x1d344dc89a11242 0x108c241855b0e92 0x2d561d28b54968f 0x1fac40485531609))))))) (q (q (q (q (q (q (w 0x262582c15902be 0xfec1fc819f054e 0x21644fd865b0cfa 0x26843c387430e1e) (w 0x177c0ef806893f7 0xb4c5b98099012a 0x12143d4803313f6 0x11dc3c9886708f2)) (q (w 0xf8c22a84591556 0x21ac0b189cf0a8a 0x1cfc4c18611097e 0x21b43398857160a) (w 0x1294272899b0e9a 0xcfc4328423127a 0x11da4fdc9dd10be 0x29bc22a8793150a))) (q (q (w 0x284a542c4230a8a 0x2e924a8c5db12a2 0x2e1c5abc75b0e2e 0x1cac2418b470426) (w 0x2a1429f895110ce 0x260c306882510b6 0x1294272873f128e 0x21ac4fd88650846)) (q (w 0xcfc4ee893d0c22 0x34c27c433f90be 0x26ec49d8611883a 0x11543f58809034e) (w 0x150409e815902be 0x248458e472b8a86 0x24dc3aa874d0df6 0x215c1f183e71012)))) (q (q (q (w 0x10bc1ed88590cea 0x158249ec67510ae 0x1a3c4be83c5174e 0x2b6c2fa862d0efa) (w 0x16642418b4f0ba6 0x24f4435886710ca 0x1cac25d84af139e 0x2e84433848310d6)) (q (w 0x21b433a885702c6 0x24f619f88690ce2 0x13da4a8c42f09ed 0x21b42f0841b0856) (w 0x58c4e784fb0ce2 0x2d3c434867510ae 0x12ec25789cf0202 0x24f428a87cb0e8a))) (q (q (w 0x19d4436885702c6 0xcfc43588690ce2 0x42449d88088e8b 0x209c43389cf0906) (w 0x13e44b480d3016a 0x4642208447089a 0x4f427d867310da 0x1b0c3a48b04904f)) (q (w 0x34c4b4819510da 0x113424184f910ce 0x4643958441088e 0x69c09e8b4309f6) (w 0x57c40481590fd6 0x209c42b84b90a86 0x2d0c2a1854100aa 0x57e19f87450972))))) (q (q (q (q (w 0x65219fcb7109e5 0x11344b4472b9312 0xf6c42c4745888e 0x176c3a2833e904f) (w 0x24f649283fa867f 0x262632082f30c49 0x13024eec0c50181 0x2b944fdc545017a)) (q (w 0x2162542c41908b2 0x29142b44adb93a2 0x13ec2988af6963b 0x10b44e9823095ef) (w 0x2d1e2b88b910e6a 0x21625b2c4a509c9 0x272c57e4ad795ae 0x6ec56b4afd8fd6))) (q (q (w 0x2b5e3d487eb10b2 0x216456b8afd0d95 0x2b5e49588648d97 0x1264224843f1222) (w 0x1b2a5c8c79708f2 0x105c58e46cb900e 0x247c27448078f2e 0x1f2c15380e107fe)) (q (w 0x158c56f853113ae 0x67c42a8797092e 0x21a41f1886b0c66 0x201c56d815f10c2) (w 0xf8c5a388650846 0x19cc42b885f092e 0x21b433888690f2e 0x2bf2319c15f10c2)))) (q (q (q (w 0x19743e587910e1e 0x1e5a403c4fb0a62 0x2e645bb4adb94c2 0x26845b24adf882e) (w 0x19740ac87870a86 0x14c43e5835b100e 0x2b6c434480789f6 0x57c430886d0ce2)) (q (w 0x2e44226856295fb 0x2b7e3cb886b15be 0x158c23c84991221 0x21942118599100e) (w 0x21a43cb885f15be 0x1c2c4ec88590ce2 0x18cc4338afd0d96 0x57c430816310d6))) (q (q (w 0x18ce436867310ae 0x1b2e23e85d50be9 0x218457e89d10c65 0x145c2b3463382be) (w 0x12443ab4807963a 0x21a224bc563092e 0x2d0a488c86d0ce2 0x18cc48887970a3a)) (q (w 0x1512319c15f10c2 0x10645a7491188aa 0x29842b4875708de 0x26163a2898495bf) (w 0x57c4308adf0c65 0x2bf62f08b4e95bf 0x2d3a5a3c4190c66 0x2d1c3ab4b658bce)))))) (q (q (q (q (q (w 0x16725a3c15f10c2 0x1dfc38783ff06b6 0x21ac42c890b0bf2 0x1ea40cf815f10c2) (w 0x1ea459ccb390b3b 0x158c43384790932 0x2d3c2e98adf092e 0x105c0af88610c66)) (q (w 0x2c943c44b91968e 0x121c2ce478981b6 0x1e2440481d50f52 0x67c42c835b166e) (w 0x105c3198b4f0ba6 0x21845a385310f96 0x2b7c5c884fb02be 0x219c4e8886910d6))) (q (q (w 0x21843198b4f0bb6 0x2d1c20b8adf02be 0x174c59c459d90be 0x11e420b8adf169e) (w 0x12643d4849710ce 0x18cc2ce851d0ac6 0x16760af8861168e 0x1e260af886115b6)) (q (w 0xae407080df0439 0xffc27485850db6 0x1c3c4d089130eba 0x2b143c887870426) (w 0x16640db835b0cba 0x25a206fc86710ca 0x2b406846db8b52 0x37a4e8c1390276)))) (q (q (q (w 0x28441fd40df8a12 0x18cc3a284969423 0x57c430859d0f2e 0x1f2c06f8858958b) (w 0x7340e881d70fd6 0x24ac432842315a2 0x2b143c4860d10d6 0x12643d4843f0892)) (q (w 0x57c430859d0f2e 0x2b6e1f38ad081bf 0x57c43080df0ac5 0x37c5a1885e81bf) (w 0x283c2fc40df8b3a 0x1c2c49089d90cb6 0x121c1ad83ff0e12 0x75c3d488591216))) (q (q (w 0x2b0a56fc19f03aa 0x1e1c3d4865d03d6 0x108c57b89a100de 0x13ec56f88090b32) (w 0x18cc3c48ac510ce 0x1f2c28e885f10d6 0x16743cb80df0a62 0x113456b815f10c2)) (q (w 0x16743cb80df0882 0x10ac08484f681bf 0x57e22d89eb139e 0x2dcc54d82a71611) (w 0xa0c20d8b1b0b62 0x1914323839f08b2 0x284c34885c90b96 0x1c7c41d459d8bb6))))) (q (q (q (q (w 0x117c3c4cba50c67 0x120c55585010846 0x12ec0af4ac38996 0x57e2a1854514de) (w 0xa0c49f8abb04e1 0x1a442e485cb08b6 0x16c44b4493f8bb6 0x2aee23c848310ce)) (q (w 0x8c2562c2d30c0d 0x2b7e2c7858d0052 0x21a4404867515e5 0x19bc19d8ade95e7) (w 0x19a219dc58f0e7a 0x2c261ff8af7868a 0x12ae25580e509d5 0x2e1259cc5b10835))) (q (q (w 0x12ac2728477094e 0x106a212c423084a 0x9c2253c5230a32 0x17442f2851980a6) (w 0x12ec2794b478b92 0x116c20d89cf0852 0x13f42ad4b8588b2 0x11045544b918a96)) (q (w 0x14b420d4b998b1a 0x2af25d3c5351743 0x2d6a58fc4a5163e 0x12ac21284fd00ea) (w 0x109623d847f0846 0x180a255c3990a31 0x93458d4b5b8bba 0x191c3378289175f)))) (q (q (q (w 0x284c2d386910c0a 0x27ec2a04bb98bb6 0x16b4012859293f7 0x2e1420d8951085e) (w 0x27843484b8588b2 0xddc58d49e18bc6 0x165c333866f0c8e 0x141428087cb1572)) (q (w 0x218c2af85610996 0x106a55cc67910b6 0x2ef63488bbb8bc2 0x2a6c3aa884710b1) (w 0xa2423c8b1b0ac2 0x191c5b1839f054e 0x169c34886050c06 0x211e27d85db1426))) (q (q (w 0x17422cec93f0b39 0x12ae2a289e10956 0xfea49fc3750cdd 0x54c2a143a7874e) (w 0x1cb4212847696c7 0x1b62212c4231596 0x11645534bbf8d42 0x178c1e18690954f)) (q (w 0x191c1df868e9783 0x15140b089ce9787 0x217c5c2842f02c6 0x164c42c841d14fe) (w 0x91c59587cb10aa 0x16bc337837706ce 0x120c5e08bc31636 0x37c4a28bb910ce))))))))) (q (q (q (q (q (q (q (q (w 0x1c3422a8424939f 0x218c2ed859d0b92 0x167606f882510b6 0x260c3be874f1571) (w 0x216c4318aab084a 0x2152212c483104a 0xd9c42c87cb14fe 0x27ea53fcb2b06ee)) (q (w 0x25142128ab988aa 0x1674433885f10d2 0x273c43288690ae6 0x37c4308bc110be) (w 0x10940d98826884b 0x1096436885710c2 0x178434883930b9d 0xc022e7c45914de))) (q (q (w 0x25162a1839d0976 0x17144a2853f1681 0x21a433a885702c6 0x21a4338886d0d12) (w 0x1a441c685ca928b 0x19c443684ab128a 0xd9c434867510ae 0x173c20d85b70cde)) (q (w 0x2c6c2128b4514ee 0x15cc06f8bc11786 0x21b433a8857139e 0x109643088690ce2) (w 0x2bca255ca7f1635 0x26845924425884a 0x24dc07687491276 0xf8c42c88550366)))) (q (q (q (w 0x211c433848307b6 0x173e42f80df09f6 0x211e0d680db1541 0x1f2c29a8aa71741) (w 0x16744338483108e 0x173c43285730846 0x13ec06f886910be 0x29bc2f08a988b3b)) (q (w 0x37c2ce84a70b9f 0x19d44368857084a 0x21a44308af30ce2 0x11dc20b8ab8884b) (w 0x217c54284230eae 0x251635187248b3b 0x57e568819702bd 0x87c174806b177d))) (q (q (w 0xcbc2ce8477003a 0x1c144c889b90662 0x21543e583ff01c2 0xd9c1bb88591216) (w 0x209442d83451656 0x125c4338567033e 0x2f0458d823b08f2 0x217c33a88571786)) (q (w 0x37c2b184990f52 0x1d5c20b89fb08aa 0x21a4338886d150a 0x1d5c224866f084a) (w 0x109406f8563150a 0x25840af87a8803b 0x742e787570932 0x21b442b85670ac6))))) (q (q (q (q (w 0x109443486710cea 0x25bc28f8a84803b 0x7606f8425003a 0x178c035c3d30d21) (w 0x65e2d78aec82bf 0x16cc302824d0cdd 0xec09c421f8bb6 0x2ba42fd442586ee)) (q (w 0x1f2c0708854892f 0x25a22cec36706ee 0x67c0494757948a 0x29fe5228b5a939f) (w 0x11045cc84ed0231 0x13ca54cc92b0ae2 0x2b7a55cc1190886 0x12e455c4ad18e7a))) (q (q (w 0x16b45d58b929573 0x2bce25f862a95d3 0x2b02592c5710675 0xb2c3054b2b810e) (w 0xa44347460b8bd6 0x2d1606c81949683 0x2bc625c8af1094d 0x37c25c85230231)) (q (w 0x28042c04b5b803a 0x108c272873f128e 0x129422c8b7910ca 0x280608c80870f26) (w 0x7427d8597089a 0x20225c2cb5b10be 0x14d43e5884713fa 0x18ca5d0c4fb0232)))) (q (q (q (w 0x117c33f8ba50b36 0x1d34555855b1722 0x1cfc4cd898313b2 0x215c5d084a509ca) (w 0x216c43184830ce6 0x219421184fb10c2 0x7406f8b851532 0x1f2a319cb5b10be)) (q (w 0x129408c8535109e 0x213e27d84e509d2 0x2c22488c91108ed 0x2c6c3e5863d038a) (w 0x2dd4168853510b2 0x1ea404385df054e 0x11e424286030c12 0x19cc42b8b051222))) (q (q (w 0x266c38789830e9a 0x219c42787430e7e 0x2a6443284230c66 0x7427d886101be) (w 0x18ce5c28b5b10be 0x21b2427cb910149 0x148c59546338c66 0x2c1600e863301be)) (q (w 0x1a3c2f1831d0955 0x2a6443284231582 0x2cac2268abb0cd2 0x18e44308b0510be) (w 0x12ae00e863301be 0x2c6a319caf11581 0x108c56b4a9986de 0x12a459e4abb883a)))))) (q (q (q (q (q (w 0x26842098ba509ca 0x2b9c3a485d51372 0x209442d855b15f2 0x6cc0404ad78906) (w 0x157c3598019038e 0x244c4be875b0b0a 0x1d7c3ba877d0426 0x12c3c485d50d96)) (q (w 0x120c42d88631556 0x108c56b84fd0a02 0x1b2c38982128103 0x26e43b087750b02) (w 0x20441346b38e52 0x2b5c28084fd0d66 0x17c457488650846 0x21b4306885b10c6))) (q (q (w 0x20655c885f0b2e 0x1f2c1338a990cd5 0x116428285cd0c36 0x280408c8087173e) (w 0x165c2d985b10f26 0x213a043cab910be 0x26e44d0897d1586 0x108c2fa87750efa)) (q (w 0x120c04088650cfe 0x217c043886715d2 0x216c43185971572 0x19cc42b860d104a) (w 0x251422b408190da 0x12c00b84110952 0x268448680a509ca 0x156c57c87491372)))) (q (q (q (w 0x17c04840878906 0x272c01e81d90233 0xddc42c890b1636 0x1a1c33782a706ea) (w 0x17e4333862d0c7a 0x1d3c3a589d90f36 0x6cc56c468790da 0x1e4c343855e8d67)) (q (w 0x1e2422e85d50d66 0x13f4280848310c6 0x14143e5893f10b2 0x20943068abb010e) (w 0x215c5a1885f10b6 0x2184040886d0ce6 0x175606f801d0956 0x260c3a786b30abd))) (q (q (w 0x1f2c49f88590baa 0x216c24180870a0a 0x217c55d860d104a 0x21b433988571686) (w 0x37c43084ab0102 0x99c4f745d5803a 0x26e458d84770bbe 0x156c57c87490b3a)) (q (w 0x18242ef8bae8b3b 0x2b6c3d446878c06 0x177c30282cb0d67 0x14143e583771636) (w 0x18f434384790b3a 0x175443386670cde 0x215c5a1885f1576 0x12ac040886d0ce6))))) (q (q (q (q (w 0x167606f801d10c2 0x11542cd8b9310c9 0x260c4ec890d0f12 0x120c2f8885b10c6) (w 0xfec1a2866e8b37 0x15643e5893f10b2 0x1c2c39f84130a0a 0x19fc341860d0b36)) (q (w 0x217c55d854f0a96 0x204436859d1686 0x7406f88610956 0x1cfc4c189108b37) (w 0x1c3c5ae44138826 0x1e243e5872f127e 0x104c28085050ab2 0x18f41a2868708f2))) (q (q (w 0x166c43386670cde 0x1fac42f81591576 0x154c2a5854f1686 0x215c040859d0d06) (w 0x216c431886d0ce6 0x218406f801d0c1a 0x17a434640818956 0x106c2f38ac08827)) (q (w 0x1e7c5604559896a 0x20431c8a770cd6 0x20606f801d0956 0x158a255c4490ac5) (w 0x37c04087970a5e 0x1264359459b803a 0x1e5c33988570b36 0x166e00e886d0102)))) (q (q (q (w 0x199a2cec4790ac5 0x14bc2cd86390956 0x37c00e80810f2e 0x20612885ba803b) (w 0x294a06fc28704e1 0x106a255c4170c8a 0x1414599459b89aa 0x1a1e59f841a8bab)) (q (w 0x302359cafd0835 0x24c42ae46cb818e 0xadc15c86a48e27 0x167c10b85828e97) (w 0x1e4e25c86228ebf 0x13d23cbc0bb0a85 0x188a3cdc4bd020e 0x169c592479f8c76))) (q (q (w 0x1f2e25a86228f53 0x176c3a28a630835 0x209631c8a128fd7 0x14de20a84190a6d) (w 0x2a6a413c31705f9 0xe442a1484f8b56 0x18fc25a868f0c52 0x1e0638c87808723)) (q (w 0x17d442bca6b0ac1 0x218e25b854290c3 0x252a432c4bf16c5 0x1582433c58d089a) (w 0x10645b2486d9606 0x24461bb866e9217 0x29ac2fd49318b5e 0x67249fc48d14d2))))))) (q (q (q (q (q (q (w 0x16642fd49458296 0x27be28f89fa9397 0x19aa00ec01d10b9 0x197c3454a018c8e) (w 0x29ae320868e94a7 0xcc254cc6410d19 0x294c3014a9b8df6 0x15c43124a538bce)) (q (w 0x113412885be9573 0x2b0e2b8894a9577 0x2b5e01280b903f1 0x1c9a0a5c14b1055) (w 0x154c53347278aa6 0xd6c4414ad98766 0x2b9e038885495b7 0x52a574c5710ba1))) (q (q (w 0x19cc437414b829a 0x2be603f887495e3 0x2bf628a835b1759 0x1a8a581c07f10a9) (w 0xfea582c145028e 0x1a72584c357075a 0x26f258dc2a9055a 0x1bc3d549bd892a)) (q (w 0x3c006882a9657 0x134c3114b338012 0xfb44054b3f89b2 0x17425a1c85500de) (w 0x15c459f4b5b8ae6 0x2d9623785cc96bb 0x2dd640583e110e1 0x15024d5c9ab126d)))) (q (q (q (w 0x1a3a5c2c545017a 0xf844054b9187a2 0x1e063c08b7a9727 0x2dee1e583c71665) (w 0x2c5615985991629 0x250632e89410b09 0x2e86144828d0d21 0x2cba5d5c9211271)) (q (w 0x106a597cb790ae2 0x2d745cc8bad889a 0x18f43124baf8ae2 0xa243034bb985e6) (w 0x61c1478066977f 0xdc45994bc5830a 0x11842fa4bc786d6 0x1d94396847d08ee))) (q (q (w 0x1f9a23ec9130eea 0xa9c1524bc9837a 0x2b5c27b4bcb842a 0x8544a44bcd89e6) (w 0x2f3e2c685950b2e 0xffa5e8c4690941 0x2dc0fe4997932e 0x2f5618d82fc97a7)) (q (w 0x10d25ebc62b0c46 0x10d627c84f50882 0x18aa5ecc4b90c55 0x2f6e25c86230636) (w 0x18aa5eec27513e5 0x2f6e25c8bdb05fa 0x8c24cbc34d132d 0x2f7e2c685950496))))) (q (q (q (q (w 0x1a625f0c14d0339 0x37c2e4469982ba 0x11342c940df8ba2 0x1f5c08287c897c7) (w 0x1b7636e869c97cb 0xa72571c2b315c5 0x110c27b46e18dc2 0x26441964be7889a)) (q (w 0x53c2a24be98e0a 0x2fb623c85f897d7 0x446002800b0221 0x23825f7c3eb10f1) (w 0x29c420d4bf18432 0x2fd6596854297e7 0x199a5fbc5a70b1d 0x1cc42b54b0d961a))) (q (q (w 0x2fee2d8860297f3 0xe542e585e30f4d 0x19ac53b8963062a 0x18941c5868e97fb) (w 0x2eb43344bff8c72 0x2ff45ff8bad92c6 0x18e43128623017e 0x2ffe2f0868a97fb)) (q (w 0x1e9c2f183c30d19 0x19ac53b8963062a 0x300459f8bfc9803 0x189431180bf17fe) (w 0x18242f74bfd8c72 0x19a41bc820d049a 0x2e9c20d890f089a 0x2ee41ed85cb0ba2)))) (q (q (q (w 0x2fc5fe8bad072a 0x2eb659f86250c46 0x30062e5846b0ba1 0x23243dd806f1039) (w 0x1bc24b88229807 0x1e8224bc4870576 0x125c3d287b51652 0x301e33988ce980b)) (q (w 0x1bc4064c05980a 0x22ba604c88b0f5a 0x30246028c0b8ce6 0x15a409e819f1806) (w 0x10c29c8545012a 0x8b41f68595085e 0x13ec25281fb04e2 0xe5417e8211041e))) (q (q (w 0x13b42194043817e 0x3016002826d17be 0x301c24b86730f81 0x67c6018c091816) (w 0xc644b180430262 0xa7c0118095004e 0xfb40fd822d0b2a 0xe5417e821104e2)) (q (w 0x301413883df017e 0x11ac23985dd0b76 0x844107841508de 0x2fc600839505fa) (w 0x258c3348b9d0b2e 0x2ff45d68c01072a 0x2cfc3128623017e 0x1c403f87a48087)))))) (q (q (q (q (q (w 0x204c03687b2892f 0x2eb604a8b9d892e 0x2182601c4870bf5 0x1fc40b48618906) (w 0x2fc65f88878980b 0x1eba604c0ed09cd 0x3036451880f0362 0x1fd2514ca290039)) (q (w 0x303e44588130286 0x172a608c5530ab9 0x30042404c138bbe 0xc543d3896304ce) (w 0x2fc0218a770cd6 0x72240c6250c46 0x258c1f383e5175a 0x11243128623017e))) (q (q (w 0xa4c146848108a2 0x1e9c4b182670b96 0x199c53b866b062a 0x189431180bf0086) (w 0x120607c802a8087 0x1ca260ac2b3113d 0x1a9e2118aab0d4e 0x305e44f807f101d)) (q (w 0x306600680090e6d 0x3c0068009105d 0x2400687029837 0x3c4194c1d801e) (w 0x196a60fc009001a 0x1cd421947138e26 0x308e2b885949843 0x309645384231141)))) (q (q (q (w 0x160a613c5710b1d 0x2d043454c299226 0x30ae2f185ca9683 0x1a443264c2d84c6) (w 0x121424688c88c9b 0x30c6031809a985f 0x632619c5db0c09 0x10d261ac56908e2)) (q (w 0x18e43464c37897a 0x30ee21188749873 0x24404c847100d1 0x4e426d8130987b) (w 0x43226dc0f9006a 0xfe261fc4f515c2 0x126420d4c4197d2 0x17f424f4c438926))) (q (q (w 0x30722fec46f0892 0xafc60e4c45850e 0x98c6094c478586 0x312e5ce88089893) (w 0x157a626c4190941 0x16642fb4c4f8906 0x274a629c2b318a3 0x16d42c7858d087e)) (q (w 0xb2c1688c1c93a7 0x315e01e813298ab 0x1ba627286e908ed 0x2e7c1798ac90835) (w 0x19c4339881f101a 0x176c5a68a1298b3 0x316662c8823169b 0x2efa62dc5a70c09))))) (q (q (q (q (w 0xafc6254bbf8bd2 0x312e2f48b730936 0xa0c609858b0549 0x19d440f4c5d8c0a) (w 0x2914345863f18bf 0x17a434883c3101a 0x31845e889e098c3 0x1540b24c619896)) (q (w 0x1694631c5410a86 0x145440a87c518cb 0x18142cb886d0a06 0x1a2c26a862d1042) (w 0x205c20d81bf0d0e 0x203c630849d092a 0xf4c14483cd0fce 0x11e462586910786))) (q (q (w 0xefc3464c4b8bd2 0x29142b14c618c8e 0x25f45a9856098cf 0xa9c3024b538e1a) (w 0x1f9c0df8b5307fa 0x176c348839f078a 0x203a5a9c5b309f6 0x294a5a9cb5307b6)) (q (w 0x2d4c40b896f0922 0x294e5e18c1d043e 0x294c406863918bd 0xc743474a5394ee) (w 0x176c3464b538c8e 0x2d4e5a9866a98d3 0x294c60e8c6b8c8e 0x294c32f8a1294a7)))) (q (q (q (w 0x31be62a8b9c98db 0x205c0e3898f0ac1 0x1a44531839f148a 0x1e94407847909f6) (w 0xa9c62a82cf0c02 0x2bdc1fd460192d2 0x7142b087550e1e 0x203c1b98668931f)) (q (w 0x1914347839f131e 0x25bc20d87c5102e 0x180430285e7174e 0x25a4223847909f6) (w 0x18066368a53183a 0x191c347831d0cd1 0x106a300cc6d0c02 0x5642a1498f8936))) (q (q (w 0x2bde339882294a7 0x24aa636c6731019 0x37a638c44d0882 0x89c11282fd0016) (w 0x18f45668c1d18e7 0x31d62b886230c56 0x163a63bc73d1839 0x31cc2c74c798b5e)) (q (w 0xa1c5668c1d0b56 0x15c45bc85d1165e 0x31ee05f879698e7 0x190c31f89c305f9) (w 0x116420d84b50c46 0x15c463d8703085a 0x1c0a1cac39500ae 0x1c0a4e1c42f097a)))))))) (q (q (q (q (q (q (q (w 0x2b2456a842d097e 0x15c402b83950c56 0x12fc22d8702872b 0x31f604a849698f7) (w 0x1e5c3814c7f80a2 0x914112880918fe 0x2bec18d85e3183a 0x1cd463d86230c56)) (q (w 0x105c21f842d088a 0x15c41ca85cb1026 0x83460985be98ff 0x1c0c2178ab31552) (w 0x188c321863f0f2e 0x2b242e5845b096a 0xe546008c7f0836 0x190c63943958ae2))) (q (q (w 0x2b242588b7d0c46 0x2bea3cbc5710832 0x10bc4e187971776 0x1e5e1ca8b790ae2) (w 0x188c321863f1565 0x1c525bec419096a 0x139439084ff0a0e 0x1dd44dc89a1174a)) (q (w 0x2543d284870bea 0x16fc57d8251094a 0x11cc23785e1103a 0x2df420d845d173e) (w 0x2aa421985970046 0x107440c8811102a 0xa1c2e988211026 0x15c41ca85d116f2)))) (q (q (q (w 0x28d402987968e2b 0x15c41ca85d10e2a 0x18943208af68e2b 0x91460e8adf05de) (w 0x13c404880d18fa 0xa1c409826d04de 0x10fc1ca85d116f2 0x1c5439a84450886)) (q (w 0x2ec2a347978ae2 0x2a8a2a3c4bf0c56 0x151c3814aa38a12 0xe5438a842d0f2e) (w 0xa1c63b43958ae2 0x10b463d8b790ba2 0xe5431e85710882 0x2de42d78c448a8f))) (q (q (w 0x106c56a8aa91802 0x18ec2b889c30a8e 0x31d22a3c3950c7a 0x30742d7858f0052) (w 0xe542b88b79050e 0x18ec20d8c0108b2 0xa62b883950c7a 0xa4216895b18d9)) (q (w 0x208c2b885470c56 0x189417780428053 0x2b5238ac5710a8f 0xfa433580df16ba) (w 0x189405f82fd066a 0x10a3cbc5710c46 0x10b438a879705ee 0x188c31280bf0e06))))) (q (q (q (q (w 0xa61ca85710052 0x30742f189651369 0x2ff431282ef0ea2 0x174217bc5710c72) (w 0xa4134871588b6 0x30742b8839505ee 0x15c41ca82ef0ea2 0x16b41f28ad08ea3)) (q (w 0x2b34600841b0882 0x15c431d863d05fa 0xbdc014800b000a 0x1d440218751072a) (w 0x31f23a8c3950ae2 0x278c40482450492 0xa1c136804f183a 0x31ec2e847979026))) (q (q (w 0xe5417b8029000a 0x256e2b887510c56 0x163c02b879716f1 0x256c1348c1d0b5e) (w 0x189431e82f70052 0x1e5e2b883950ea2 0x177420d89d70e79 0x16bc2c782450f2e)) (q (w 0x15c1348b79183a 0x1894564863d12b6 0xe5417b80290ea2 0x16a420d40298ae2) (w 0x105459743958bba 0x1d4632083950b7e 0xbbc3128ac90c7a 0x9a45bc8bdf183a)))) (q (q (q (w 0x92c002805704da 0xa449585710b2a 0x2fc116870284d3 0x2ee4311862504e2) (w 0x8b413847978c7a 0x189405f82f30e06 0x190c3a8495b8c46 0x171460e879712b6)) (q (w 0x15c42ca824b050e 0x1d4613480291256 0x259611583e304e1 0xbb43758b1b0539) (w 0x1bec198832d0146 0xd3c32c87910d5a 0x206440283db101e 0x1834404827106fa))) (q (q (w 0x96410a892b0b2e 0x202c410862d060e 0x8443cb895b12ca 0x15c4014859504d2) (w 0xa5c33989548dd7 0x256c32088230dd6 0xa42b885950422 0x1e6438146eb84d2)) (q (w 0x2b523ccc0bf0f2f 0x2b2432889558b5a 0x2de413487990c4a 0x307433c82670ea2) (w 0x15c42ca824b0dd6 0x2f7a3ccc0291256 0x16543cb800705f2 0x256e62586068f2f)))))) (q (q (q (q (q (w 0x24bc3ba8c031025 0x2543d282b5053a 0x20742df844908a2 0x1e64411863912b6) (w 0x20243cb86250c56 0xa04142826304ce 0x9a43a886eb183a 0x92c10a859704b2)) (q (w 0xa449585710b2a 0x143c3c1863684d3 0x197432c82ab0d4a 0x27643c385f70b42) (w 0xd4c19686f71322 0x2f7c01281370f8a 0x85440c8805052e 0x31ea287c80b0b2a))) (q (q (w 0xc642878809045a 0x189416f82ef062a 0x114418386410c46 0x20742df8867183a) (w 0xbdc2ed85e31042 0x92c2cb860d0cf2 0x1744014892b0b2a 0x15c413485cb0ba6)) (q (w 0x8ac1f282fc85df 0x2eb4404422b8422 0x114432886250456 0x92c2df84170892) (w 0x844014892b0b2a 0x30042f78293051a 0x15c413485cb05de 0x106c31d87ca8457)))) (q (q (q (w 0xa4495822b0b5a 0x8ae2b882691802 0x16a46098c591839 0x24ac2ca824b0456) (w 0x8ae2b882690052 0xe5460e82f51591 0x24ac2ca824b1826 0x15c413485cb0052)) (q (w 0x18ec56142ef8456 0x16b420d42f7882e 0x30742f182f715f6 0x92c05f82f50c46) (w 0x172c014892b0b2a 0x8ac2b882691802 0x178c328422b85de 0x19042f742f5983a))) (q (q (w 0x106c2d682f50422 0xbbc11586251592 0x92c13485cb1802 0x15c4014892b0b2a) (w 0x8ae57b880c8053 0x9a644c85090f9d 0xbbe44185090f99 0x1f6217ac4490b7d)) (q (w 0x239a17bc5030a12 0xc1e17b87e30a0a 0xc5646885150fad 0xc0a287c5150f89) (w 0xc0e18d861f017e 0x168620b84190945 0x1bae183831511b5 0x1d463ea85051181))))) (q (q (q (q (w 0x1e5e279844315d5 0x1343ccc47300cd 0x20260c3818d0d22 0x219e16782c91839) (w 0x188c05b834117a9 0x2b2459f84b109ea 0x256e014881e8683 0x161a4b2c1a11689)) (q (w 0xfac40649c39382 0x71c40b49e387c6 0x1a424acc9590f4a 0x120c43a4acd8bc2) (w 0x1440344ad190fe 0xb1c1668b3280a3 0x2d962348b64968b 0xf7c1f08a7d1015))) (q (q (w 0x15aa5becb4514fb 0x32409d4bad947e 0x2eee3248b909773 0x19045eac6751101) (w 0x100c33988850d1e 0x2df65be83db10de 0x1a44347846f1479 0xdbc5dc4a3d888e)) (q (w 0x66c0c14c03974e 0x3245dc8133063a 0x3cc07c882a988b 0x31661ea86909897) (w 0x15a2636c47300c2 0x106429c4c7383aa 0xf745be4c75882a 0xd8e1b18bc696fb)))) (q (q (q (w 0xc524acc9591819 0x3ec62542f785ee 0xc5624a860a81f7 0x211a305c00f0f4d) (w 0x6fc56c47a78a0a 0x136e10784da908f 0x175a0e4c1c91889 0x14a44f745d78af2)) (q (w 0x2b660318c6c93df 0x43e08780070225 0x2bf2089c00709b5 0x69c40144db838a) (w 0x19443124afd91d2 0x1c0b246519592 0x15c44d94bc7800a 0x12143e049b39256))) (q (q (w 0x108c2c24c0d919e 0x312e3ae8212988b 0x31b6467842311f1 0x16fa63bc1b90fe1) (w 0x1e9263dc58f0e6a 0x121c63ec81703d6 0x17c04b4c7f8906 0x172402b82709903)) (q (w 0x2ea41304c838b96 0x321619286689753 0x321e3db84871185 0x17ba644c5991041) (w 0x2402645c5cb1802 0x1a3a646c8f50b32 0x3c3b94c8f87aa 0x1652648c009001a))))))) (q (q (q (q (q (q (w 0x2d40864c219842 0x325623980689927 0x325e2f4864d0825 0x24006800f03fd) (w 0x326e00781f89933 0x32763de84871195 0x21da367c6cf0e01 0x166432c42ef85de)) (q (w 0x327e25c8ae08e03 0x32860a0813f0d45 0x1a32651c1590a89 0x111c337464d8c9a) (w 0x89c6104ca58892 0x32a62cc8582994f 0x292655c4231025 0x19c44ad40a58846))) (q (q (w 0x14240708948995b 0xd9c64c4caf86a6 0x15c51a4cb186c2 0x4245f2405780a6) (w 0x240fd4a3589c2 0x2441b4be5801e 0x32d6007800d1967 0x32de463821910e9)) (q (w 0x32e633486890c09 0x32ee3378a3d0c11 0x1a4265ec2cf0b66 0x1a3c322841b0bce) (w 0x19a22f3ccbb0b62 0x17fe2f3868d0bfe 0x283265dc5a715bd 0x340048cbf83f6)))) (q (q (q (w 0x17fc3238c99001e 0x179e2f382c9197a 0x30641dd86751835 0x3c64c860b1362) (w 0x17fe2f383c9079a 0x32e265ec6390cd1 0x179c2ff82cf0b66 0xdcc64c8cbe8bcf)) (q (w 0xdb400485e706da 0xdcc00685e706e6 0xdb400785e706da 0x104a2ffc5e706e6) (w 0xb242f386050cc2 0x104e2ed85ff079a 0x179e3de80711195 0x17fe07680d90fad))) (q (q (w 0x20fa330c21914a1 0x2946006800f0012 0x17fc3e680db10ed 0x4600680109973) (w 0x23da60cc00f1831 0x150a65fc8830432 0x111c4834cc18972 0x3b41984cc3887e)) (q (w 0xa740248bdc998b 0x331e37083f897bb 0x183e32c860f0b05 0x25742c1862d14b5) (w 0x24844c387610cb2 0x33261338c2a94b7 0x160a665c07f1185 0x301446147638ec6))))) (q (q (q (q (w 0x333615983fc980b 0x333e1a681ab07f5 0x1e0a668c2e50665 0x1a3c46e46f18de2) (w 0x334e12682d68f07 0x33563ee81ab1035 0x335e1b783771969 0x33661a68a1915c5)) (q (w 0x2b1266dc4d90a75 0x1c3c5b44ac58bb6 0x337e2a5871899bb 0x2b4a670c35b16d1) (w 0x248c1fc4ad3875a 0x3396580855e99c7 0x339e14e804903e5 0x33a62a7854b0e35))) (q (q (w 0x337a55ac5111569 0xd243524cdf8a9e 0x1640c1434986a2 0x196434285f686a3) (w 0x33ae39a841a8d0b 0x1762676c4831181 0x76404c45d988ce 0x33c60a3869699df)) (q (w 0x15c463cc22518f1 0x1ed403788c099e7 0x33de24e860699eb 0x177467cc4590b99) (w 0x33f6398856699f7 0x1ed43fb8cff9622 0x340e339888c9a03 0x6bc0d28d0111a1)))) (q (q (q (w 0x6ac3eb819f0366 0x341610a83329a03 0x32e41a68a19199d 0x1a5a50cc8770fae) (w 0x9641524d0781d2 0xf4c3764d09842a 0x16cc46b4d0b87a2 0xd144d382bb197a)) (q (w 0x343645083fb07fa 0x1552687c5ab1865 0x17e4265851108ce 0x123446d855f14d2) (w 0x235c65e89d912fa 0x944126870b0e1a 0xe7c68583fd0586 0x59c46e88d31166))) (q (q (w 0x29ac3764a69854e 0x344e15f82c31a23 0x1c2c4ec8a270bf1 0x345631c868e944f) (w 0x123451383ff134e 0xa9c5348d1311ae 0x12364508d0311ba 0x269c4fac62d13e9)) (q (w 0x2b04345860511b6 0x34662ed86909a2f 0x3142c980270229 0x13ec46a81390276) (w 0x346e32c89930b32 0x1a2a68ec4871181 0x18b468e85f90ba6 0x1c2c49089d91a36)))))) (q (q (q (q (w 0x236c4d38d0d0e12 0x93c46b8cbd0f6a 0x94412682c1048a 0x22841cf8d0b0586) (w 0x344c46e424f854e 0x34742fc4d0d9a06 0xb0438587b513b2 0xa344d386ed07fe)) (q (w 0x1a4431c86410ba6 0x235c45082a70d1e 0x23741278d0d1a27 0x2ae446a4d0d9a06) (w 0x276467685f50b32 0x236c4d383fb0e16 0x178467e4ab99142 0x346e062811499fb))) (q (q (w 0x235411285710e69 0x276467685f49a3b 0x34742cc86590f1a 0x23442e985e10836) (w 0x33b467288d48f1b 0x1c344ec897d136a 0xa0c288850b0e16 0x269c1ea899307f6)) (q (w 0x18e4320868911b6 0x237446988b30c5a 0x22343fb83a51a06 0x1bb2672c8d11142) (w 0x236c4d3878d0bc6 0x18b431c863f0c82 0x1ed268ec68f0d22 0x237468582c114d2)))) (q (q (w 0xdfc5634a6991a2 0x18e446d89f70f22 0x23443eb88770c5a 0x1b0c1c38194958f) (w 0x1b141bf8a549a3f 0xe0c690c19514ab 0x234424687b49a47 0x123668681dd03b2)) (q (w 0x4c2686c13d0a89 0x5d40bc8041048e 0x151425a841b054a 0x65406985e10b86) (w 0x1c1436185c11a1a 0x3436685839f07f6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,54408008319304680359378960),(13,827042477460455760500823244872),(14,1425454),(20,133606166216734),(31,954875282531164297),(33,1121530463943147702),(40,918845935957803149),(43,133605092581515),(53,139104060022941),(64,1080992019110232241),(67,18943791092408439989870880025708347426),(82,465561775529117575319551556915063255744546),(111,1017924578943811722),(125,716156463526002742),(135,963870386419859607),(136,963870386017198219),(137,55616823422433217888854151),(140,6494033124652764766344),(165,6715331001493094449206),(175,16979959965),(177,1532043),(203,1121523315305275561),(228,65288672696703320975310984),(246,9002984002601855721625),(249,1342104577746755594),(252,91819019944070),(253,94018043199622),(254,98416089710726),(255,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,23757471843),(270,10846928735012546469894),(271,1139547611097399465),(277,138550948642846),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(283,1035927981128999046),(284,1035927981531652230),(286,7302553858654636807934968194465862),(295,189339275035853908007777931088567459326510371141500960),(303,1342097980676988938),(304,13282196222757367775272),(308,9150422813659485626426),(312,837765199746654346),(364,1080969475564880016),(365,123709554942107),(373,11289920813158069854226),(374,11289920815357093109778),(375,9150548930945954291766),(378,1117024664621293736),(379,1008923974476701785),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,134704335896755),(386,1089973376620322962),(387,1117015863091470423),(394,1085495067303846033),(412,837771247530205330),(413,9187523510829668040878),(415,1139543211306008777),(416,1094498968695120058),(420,123617129618052973334986786),(424,56825417187140972093513867),(433,869296444452053046),(456,1139544311555858619),(458,1085497817962438868),(461,1121528814205984976),(467,11806479192865622130720),(468,7084252354570109820987),(521,139104932995265),(530,75263602025646816876478609),(531,12027736550504451858438),(538,1035946125889290374),(555,181424519471114),(566,7674768884197953249416),(574,13245271208861257801798),(576,7305658338148569120903),(582,2709831855232799912709250303649409417693806624),(583,2028478670243140771177216585777168),(587,86871082917935),(595,136903762043084),(597,9335174029561080512725),(598,1522279351851835410),(621,4464548965583463874585),(647,5829855740962542395422),(652,837765199746654363),(667,1117015867454570701),(675,1121530463943147701),(682,307039356319737415769300418588),(684,9335174031211086110920),(695,4316799350066922192914),(697,16242229475),(698,15838961803),(712,8560329705973257461929),(717,134704336044232),(718,15101263953),(720,131955691233424),(721,13282196226605859799080),(722,118211795427475),(734,9150670557827942711496),(743,16980222139),(746,12618009843415447429145),(747,2535581007851665260734022372622370),(748,307042076661126502511570075692),(755,133050571571247),(766,130307766091985),(767,963853886832238615),(768,9335174030106943537182),(773,98968060395688),(775,931039112868091513011654033446),(776,118211593429015),(778,7626953570371634206016490371997718),(792,13872496542212319518776),(793,1139547611231625431),(795,13724936101522781667380),(806,9335169527061367193780),(808,9298276039463032750258),(810,1020099166546597742856454406176),(816,31435871654542306642878486),(827,224308694499386),(834,7627097172625338603273428251639856),(835,1139547610761756872),(843,14351864145614343323654),(844,1008893738108371040),(845,14499438098204019736582),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,279805884750272098667825020966),(852,3023169),(853,2810167),(854,3547439),(855,3350793),(857,1139547061408661704),(859,3186967),(860,3449113),(861,3547417),(863,3350811),(864,3416349),(865,3383583),(868,1292563883072208918),(869,64383048328715367900954771),(870,14499591230488700059682),(871,11695686131284848214050),(872,307042076661049923723839471650),(873,217711624732730),(874,3187015),(875,1139547611231617208),(877,1139543212379734217),(878,11031603344631304355874),(880,1445681871819456550),(882,3481903),(884,26599578134329822517215302),(885,1117015867252736089),(886,963869287847886934),(888,3055923),(889,2892087),(890,1400645875545751590),(893,3547447),(895,3383611),(896,13872496542763753201720),(897,711649014735487006),(903,3547457),(904,3252579),(905,36574286124867380446691360),(906,15167996043),(907,3318091),(908,14942313105852063088706),(909,15052993570294320398402),(910,2908499),(911,3187019),(913,1035908187906162790),(915,37782510927659966457446429),(917,29319845686869884500394006),(918,3514703),(920,123709622419609),(921,3187027),(922,127008761258150),(923,1089951383434608754),(925,13208413754460270772294),(926,1121523315976634537),(928,1121530463808970968),(930,139104395927753),(931,1080944184179867760),(933,123616834470152191827386402),(936,963853889651286094),(937,1121529913046130869),(939,1139543212446982356),(940,702641815480746012),(943,13208413748962376736809),(944,3449191),(945,1400676665629884454),(951,11142297321521979711530),(953,1116972981198831736),(956,34156139261156903524630560),(957,139104530301141),(960,511805285337479959051515661745160391819330),(961,1098995969440055382),(962,3579060201952221806617),(964,6774572421017909044438524787998786),(965,1544791853705740358),(966,23112704503461430430699698669671411064779920031800),(969,134156727894231),(970,299616552525258930575983132742),(971,1049465171511795922),(972,1067447679351627914),(973,1094493471136735379),(974,113643491678315715876069425),(975,1121529913046376658),(979,3579060207452397232153),(980,9187573055923462799534),(996,684627416971264024),(997,134156727894229),(1012,11806208973589243494429),(1013,139104395927756),(1027,132506252402848),(1028,76471494841104117466824848),(1042,139104933011697),(1043,851282596369686674),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1051,80273610948686),(1053,14315123807345938333762),(1055,1008886590141939808),(1057,76473708761179823231574216),(1059,4612122915974116933661),(1061,1445717610041311280),(1063,1085497268072095913),(1065,1135006073687965820),(1067,1661881594719895584),(1072,34156139369260888915304480),(1073,14295449747),(1074,16308740243),(1075,8892199937224012447774),(1078,36574286156395326617550880),(1155,133605160050886),(1156,1639378441399271468),(1157,1139547061408899277),(1158,12322934001327489499206),(1159,119311240405195),(1160,1121523865060974745),(1161,3383655),(1162,2941249),(1163,1292568831210225696),(1164,1445673074652561430),(1165,1044962120432017583),(1166,9150621011627119288416),(1167,2810177),(1168,3449209),(1169,3088705),(1170,1445722008624889912),(1171,3088753),(1172,9150593986187708997784),(1173,133606233923782),(1174,119311441690777),(1175,3383599),(1176,1121523315305160857),(1177,299615645461932312132019552281),(1178,36574286124865180886564896),(1179,12986944725439260139551),(1180,13872496542763753201752),(1181,29319698112917294823981078),(1182,36574286156377732552261664),(1183,34155991763778151360233489),(1184,36573843430029008950460454),(1185,8855148803293056737310),(1186,720663362091008147),(1187,3481959),(1188,36573843362457421347078166),(1189,9150666051479267770566),(1190,34156139369251542462447686),(1191,3547423),(1192,1040450275608019079),(1193,11806425149669892284448),(1194,1121524415823773899),(1195,968386083359498375),(1196,1008911880251637793),(1197,127004197142558),(1198,11437526296992653131814),(1199,309519164374091654748703113254),(1200,118211527385238),(1201,837771247731761298),(1202,10551785325185745502233),(1203,2629947),(1204,139104396050640),(1205,123709219758240),(1206,15100805274),(1207,136904298930380),(1208,1121523864993988761),(1209,1139547611231568050),(1210,851266649557827642),(1211,12952387614),(1212,963850593868234838),(1213,55314591967526261657600136),(1214,3514721),(1215,2892097),(1216,1445708812874547232),(1217,3481935),(1218,1139543211977023648),(1219,3449143),(1220,1139544311555645621),(1221,86322065752122),(1222,1134987379708313724),(1223,1085484072456257681),(1224,3383607),(1225,36574286084320138514333728),(1226,2629943),(1227,19647073926779507122053142),(1228,1013429227398774944),(1229,3449175),(1230,2810143),(1231,26599578080260235488083990),(1232,3383639),(1233,3088727),(1234,2547999),(1235,9150548936445525671993),(1236,9150593984536427307062),(1237,12654903332112488210463),(1238,9150593972441799458873),(1239,118761685434515),(1240,1139547611231699122),(1241,1094502268303753416),(1242,133606502359210),(1243,9150301218122102784120),(1244,3383631),(1245,29319698112943136233275424),(1246,1139543210634641553),(1247,1139547611231748312),(1248,2941271),(1249,1544791303614152742),(1250,1134992872366907451),(1251,8486340029205837258813),(1252,8929061886975671803965),(1253,13577348635934461657136),(1254,13208413754460270542886),(1255,936828446482432033),(1256,534854176828936409132123234440),(1257,1085494518957547689),(1258,9150670557827942449320),(1259,132505715417264),(1260,3481969),(1261,11326598117525976858630),(1262,63475173277808086433841299),(1263,72846304000435343800713352),(1264,16980197549),(1265,12281397278),(1266,11806208971939372072977),(1267,6494024117452704669832),(1268,1116998273120780461),(1269,118211661627592),(1270,65289669010057027776749704),(1271,1121529363223486666),(1272,2028448957264014187361744988487686),(1273,2028404384168011861222355525255174),(1274,1693488165703065656),(1275,13872496542762679066649),(1276,1116976274834137143),(1277,133055269994698),(1278,14094393503),(1279,13872496542762075086873),(1280,1139547609419415733),(1281,13208332681418425950255),(1282,1103514963975757970),(1283,15167873163),(1284,8892393616199057277072),(1285,13872496541113814548536),(1286,139104396001450),(1287,16979501165),(1288,11807055682205630529568),(1289,16980541681),(1290,7084261359569871495198),(1291,118211057508499),(1292,529893348547132766998086696991),(1293,19647258430258388293386262),(1294,16980082805),(1295,14094393491),(1296,16980476085),(1297,7121204408759574691976),(1298,7674633757516427788424),(1299,11843949209388933840944),(1300,11437765008663691845682),(1301,132506722107441),(1302,1080943079768596527),(1303,136905573990505),(1304,2292179711696996176202508521848911),(1305,9150449786876590481433),(1306,7932816107608877383704),(1307,118211594215559),(1308,972895731106144403),(1309,105557411618833),(1310,139102785249468),(1311,123709622509772),(1312,7084401006900703273116),(1313,8302007728900538982550),(1314,132506252378321),(1315,119311240364231),(1316,7084401006900636123292),(1317,105563787100214),(1318,13872496542762007986201),(1319,3023159),(1320,1008905284121591904),(1321,14094393501),(1322,10588705850325903794198),(1323,16616688732438838669006218255830958086),(1324,10551803340134145040406),(1325,8539496118570289373311757392994342),(1326,9150598488137598763160),(1327,136905573728361),(1328,15101141152),(1329,139104060383445),(1330,119311374540934),(1331,29319845722916825407553568),(1332,330791683371937814148573354996446509146144),(1333,139104529907893),(1334,133605160050838),(1335,1679514),(1336,16309199002),(1337,12986944727638752886809),(1338,1121530462063894697),(1339,136905573990569),(1340,118211594494102),(1341,1400655221998616608),(1342,106115087073334),(1343,1085495068646342861),(1344,1080982122229792827),(1345,26599578134303431016529942),(1346,16242098381),(1347,16309215434),(1348,6973675491067398676618),(1349,10551929440923711389721),(1350,123708817023121),(1351,127007620407462),(1352,134156727935186),(1353,11806479192865420607517),(1354,72543851184603351949574301),(1355,1080987620124303517),(1356,1139544312226742453),(1357,1950089428668301334),(1358,1121528813870252208),(1359,1544788004408262688),(1360,29319698144468883111936022),(1361,4464634531228745654297),(1362,5756068777307792465944),(1363,16980394189),(1364,1044962122311319752),(1365,100949475365906288218857546),(1366,1292563883072307222),(1367,13577312604388730871887),(1368,26599578080272879938953242),(1369,623993417178057513059625566343),(1370,12987052816778052313120),(1371,1035925232752582790),(1372,22655996400333237358893123127520968438995887816736),(1373,1117024664621359281),(1374,10551929453568162258970),(1375,55616491349509745386070151),(1376,139104933011692),(1377,9150679567226287751366),(1378,1139543210836107409),(1379,2821377784713550508709848629366169302653665302),(1380,133605831123122),(1381,3514711),(1382,16980222140),(1383,1013428677374058641),(1384,1080963972637270070),(1385,123617277192009961460531234),(1386,14228742344),(1387,116009685147786),(1388,76472122120488911333630093),(1389,9150404751430072582169),(1390,36574286084320138514137113),(1391,8560329705972183711912),(1392,118761685926023),(1393,96718234826095207838384153),(1394,1720525),(1395,819750794995089425),(1396,133606166577322),(1397,1035946675981140168),(1398,1121523865061089449),(1399,13577312604388260962352),(1400,102266796220470),(1401,133605830836371),(1402,1121529911972389045),(1403,138549068783646),(1404,100059182391327),(1405,9298276039463033012434),(1406,9298167905236373741599),(1407,123709018054801),(1408,500916249596007452038377671161135122415682),(1409,819750794995089439),(1410,123615100291544634567647238),(1411,124258371199115),(1412,11806479223652350337056),(1413,1121530461929537689),(1414,108208048433055081740124230),(1415,11437373169657520209951),(1416,123708816728209),(1417,1445722007819452472),(1418,299615645461891771489036132384),(1419,596758433233301074223644999712),(1420,12507189738243388162054),(1421,117269494144196338226946082),(1422,132506252378272),(1423,10551929468962868559903),(1424,1261651),(1425,679963),(1426,9187573050975660474542),(1427,70124486732194071539032209),(1428,26599578134303431016529945),(1429,819734302320672799),(1430,139102516830396),(1431,9298253519815964197066),(1432,118761685827607),(1433,819754099772031030),(1434,931027632942772622292937015328),(1435,103674723629439686550159392),(1436,1121528814004502732),(1437,13557522591),(1438,6775144348107096136484854834585618),(1439,133605831155925),(1440,16980541613),(1441,819698566514982929),(1442,7121262966551994310710),(1443,8338851670303486361755),(1444,680011),(1445,34155991687204313848217632),(1446,16980517045),(1447,1139547061408858324),(1448,9335169527059756753101),(1449,1139547611298726069),(1450,29319845722916825340444701),(1451,13098692538595090726982),(1452,1589819052812550214),(1453,133056343654570),(1454,133606166700245),(1455,972895731106177177),(1456,139104060186781),(1457,14094147731),(1458,14027432106),(1459,1139547061408858329),(1460,11806353092076122865689),(1461,1085494518957547718),(1462,1094507216106086601),(1463,1040450275608436886),(1464,132506990485703),(1465,132506990485680),(1466,100059853537310),(1467,9298276039463368556754),(1468,133606502359242),(1469,7121294492848293650486),(1470,12953460790),(1471,1139544311555596466),(1472,1139544311555612853),(1473,16617053865335653605904364094353457158),(1474,1654931),(1475,1504253408134668358),(1476,7261830577983853547571568783458310),(1477,8296332496021207130562548075782162),(1478,103375628089503363965288518),(1479,87971601817750),(1480,139104596959389),(1481,106115086336030),(1482,1261707),(1483,1286283),(1484,1044962122311344342),(1485,783720904639373450),(1486,10604380207),(1487,16175087821),(1488,16979992749),(1489,968389381894381703),(1490,12323911273100780077126),(1491,136903761952921),(1492,2434149150677748454006948261855266),(1493,15532703509397612847192),(1494,1013428127618662560),(1495,1094501717608415436),(1496,851282595832750218),(1497,1094492920508293259),(1498,1094493471136735385),(1499,1851531),(1500,65288783476248604570755208),(1501,139102516584605),(1502,139102449631420),(1503,1139543210836074669),(1504,16980074669),(1505,139104932552885),(1506,61661120465599488792330378),(1507,837756402579759239),(1508,5829873742162616893457),(1509,96218676338727),(1510,972895730300936330),(1511,571996609764109550677930729494),(1512,1008921229120831632),(1513,98416425255046),(1514,133053121257526),(1515,8966135548799832473746),(1516,133605831139506),(1517,8966135551548611543186),(1518,3367548648892260790728930442054176270729756678),(1519,8523413684433464967302),(1520,720663362091008139),(1521,1040450824424702118),(1522,810742502403670154),(1523,128107534688406),(1524,1445686270402904102),(1525,13557293213),(1526,1657439569421631536),(1527,123155973406774),(1528,8486511180284925698087),(1529,133604354621594),(1530,139102516641946),(1531,1121528813870399654),(1532,1013424279059169433),(1533,1121528814205796553),(1534,1139547611231699126),(1535,16980541645),(1536,15168282794),(1537,75263159357832243644145800),(1538,123155906297903),(1539,16912072763),(1540,12617969311018801094687),(1541,138551350526011),(1542,1134986279256858705),(1543,837756402579128347),(1544,12987070831177165439005),(1545,132506319167658),(1546,864753256096997423),(1547,105563719991343),(1548,1089970077414260850),(1549,837768498281513018),(1550,810742502202261534),(1551,864790096045736000),(1552,1040455773099180166),(1553,133606166544550),(1554,8486466149785069477952),(1555,133606233923750),(1556,1860043827621675046),(1557,139103388934314),(1558,139103388950701),(1559,131947905556497),(1560,62871706577759590912499848),(1561,139104396050608),(1562,8301958174457740894356),(1563,8966153565944704819334),(1564,1139547611231781052),(1565,819711762869313590),(1566,53199082463666751790989448),(1567,65289927304997658451706002),(1568,19647258430258388293517350),(1569,123709286916241),(1570,13208337187767973437478),(1571,8892141388779454971934),(1572,132506319184045),(1573,27381350499),(1574,1008923428546740368),(1575,12987016787981905813536),(1576,13577348635934797389872),(1577,111225640025577860217970735),(1578,8892141388778314014750),(1579,65289410570967669760229521),(1580,76473265818621481326051484),(1581,1121528814205984944),(1582,72846488535419628268413101),(1583,133051510644766),(1584,1139547610761617589),(1585,945858186933665938),(1586,64987622063119905343111321),(1587,132506252411092),(1588,139104597450940),(1589,139104932790453),(1590,1135033558256771143),(1591,8892141388778313211934),(1592,133606166700233),(1593,123709018071185),(1594,1008925627905581208),(1595,7084252339176946802713),(1596,1121523315976298665),(1597,9150666051479267508390),(1598,7121168378859754864656),(1599,58336611359628461123166238),(1600,7674638263316085186705),(1601,1062973769357050028),(1602,1121523863249158325),(1603,1008885488952279121),(1604,9150296691430516383774),(1605,1135039062660710570),(1606,9150675058121249792105),(1607,76473560966526660678877340),(1608,1116991675178483832),(1609,6715326496793754263686),(1610,1067447680156934282),(1611,76473708765689468830515373),(1612,124806650757288),(1613,6641602578041531351174),(1614,1089950282312196177),(1615,133605160050823),(1616,123615100178952994481725446),(1617,13557522589),(1618,136903225057464),(1619,8523413693229625057414),(1620,13208413754460270772262),(1621,711625371812421662),(1622,127004197232670),(1623,4464580488031405129753),(1624,1121521114201645228),(1625,6641602578040122064974),(1626,98967590600782),(1627,1035927975088218151),(1628,963870386016215063),(1629,75264524642109965081100456),(1630,1139547611231748280),(1631,9150620988537844391975),(1632,16309215386),(1633,133605092892873),(1634,11437373169657520111647),(1635,19647258430254539801444390),(1636,139103389049005),(1637,123151745146911),(1638,11806425149670160719904),(1639,11806208974138932191257),(1640,11437247068317056942099),(1641,8855301948225745174700),(1642,8486213926217247629345),(1643,1121498023584800846),(1644,279794095952431733781381193750),(1645,9150688561780017922200),(1646,15975317252734481530905),(1647,122408351372412926619615298),(1648,11806461196059701379097),(1649,1697892797673570352),(1650,2732172078503373280083541480866523474203164704),(1651,91284893901607603404111910),(1652,123315045737123898500644930),(1653,1040455772965273766),(1654,963832449174519889),(1655,7674638254519522304136),(1656,963137300016918435382201303046),(1657,1121529913381609641),(1658,117657408552991),(1659,1085497267669303441),(1660,15839371434),(1661,16174915754),(1662,1139541012953432217),(1663,1013397887625928849),(1664,963817603619627039),(1665,117660227444822),(1666,1396207697397170198),(1667,963137299869344482792256454666),(1668,96768767647783),(1669,9335016375532414804054),(1670,12706343675453555631201643964582140089241321919598694976716831),(1671,1139543212379472041),(1672,76473524172118804036649046),(1673,344406135492669893093165737391768461819936),(1674,139104933011644),(1675,62478847853232475480249864172999147606),(1676,16980517052),(1677,529893348768813499840763961478),(1678,42041764546893474052092164380799410262),(1679,15237276345301798739990),(1680,151046518514938761147261861910),(1681,18438295717155610491609110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2a692c46f0e61 0x343631386251a1a 0x166446a8225184d 0x345c32c88d70b2e) (w 0x236c1fd87091242 0x343431686390d12 0x342c1cf88151142 0x2b042f08ba69a1b)) (q (w 0x269c31c866b1a4f 0x235a686cd0d068a 0x1bb268ecd1d1a32 0x176c0af88d70f1a) (w 0x1e340ee8cfc8f1b 0x18fc32088db134e 0x1a3c348862d0c72 0x340c46e848d1a1a))) (q (q (w 0x1e366858d10891b 0x1a2a685cd1f065d 0x2862686c6250b82 0x348c66787051a3e) (w 0x21dc3eb834d1972 0x2284246888d102a 0x235c67685f8891b 0x1c2c2e989d9169a)) (q (w 0x34741ea83fd1442 0xe9468188dd11a2 0x286644687f71142 0x2d3416e81e719f9) (w 0x2e841ea820f1442 0x158c4ec8bec85bb 0xb0c27d870b11ae 0x269c376899307ee)))) (q (q (q (w 0x18b431c864111b6 0xb74348868f0ba6 0x23741538ba11432 0x12343fb83a51a06) (w 0x230216ec8a1111a 0x19ac2cb84fb10c2 0x284c46b8ab9197a 0x174c14883d5063a)) (q (w 0xe9468e88d10d16 0x340c46e87f71142 0x248c68b43f7911a 0x1a244d388d707f6) (w 0x34741fb863919ca 0x23743fb88a1074a 0x8da1fbc88d1a06 0x170c2a282a5178e))) (q (q (w 0x83c3128d0d0ae2 0x1234345829107aa 0xb7468188dd0d1e 0x159c0f38cf48ddb) (w 0x236c4d3899309f6 0xfdc376862d0c72 0xe9468188dd05ba 0x205424687f71142)) (q (w 0x28f42b442dd911a 0x1b0c4b243f78ace 0x1c1466746ed8286 0x1fdc3eb83a50dda) (w 0x123416e88a1102a 0x236216ec877111a 0x286644686ed8cea 0x286255cc2150659))))) (q (q (q (q (w 0x29a468e4ce585ba 0x344a534c8a111ba 0x29a40ee824f1a32 0x30a127c8dd0dda) (w 0x9dc0b7816d099e 0x1ad436f825f0406 0x3a402486970d42 0x50c1c48a5901c6)) (q (w 0x1bfc360824f0fee 0xff438287070d86 0xa5c43b88391166 0xa9c08b88151142) (w 0xc5c18d868e8187 0x30e16f80c281d3 0x1e34107886505f9 0x286468188dd02be))) (q (q (w 0x34241c4416d99ca 0x1c144c886ff12ba 0x21dc46d89a707f6 0x29220b7c1431142) (w 0x18e4560868f0522 0x5b43fb86ed02de 0x30c16f881511ba 0x30e4468d0319ca)) (q (w 0x62c34a81d90f31 0x2c4108831b030e 0xc1417f800b0176 0x5be149879882db) (w 0x2c40c3818b03b2 0xc0c5eb800b0176 0x5b434786910c3a 0x30c1cf83a50fee)))) (q (q (q (w 0x340c46e888d19ca 0xb7446c40c39142 0x21dc44682df05ce 0x205465c8a1a82db) (w 0x80e43b87d7069a 0x62c56381e102dd 0x2c05d80b1030e 0x1a4430e830317ae)) (q (w 0x32e446e848d0d1e 0x21dc3eb834d102a 0x80c1d287f7073e 0x340c0b680c31142) (w 0x8b415240b1911a 0x223405886ec8187 0x2c645088151a02 0x1a3a0b6c62d1425))) (q (q (w 0x14ac621416f89b2 0x2c2101c5670ad2 0x2302058c3df07da 0x2c41f7424f80fe) (w 0x1adc00b80f084ef 0xb8417280f19636 0xb7610c832d0662 0x160c2c3843b0b45)) (q (w 0x223433988dc85cf 0x84c120858285ff 0x1a8c34b875d0d3a 0x86414e807300f2) (w 0x10ee0a28cf08483 0xb9a246c0e31a0d 0x312c3af42e78426 0x168e1728a570d46)))))) (q (q (q (q (q (w 0xe1412082a90539 0x244c4ae82e105ca 0x19d4382892f1322 0x90610c81b307f6) (w 0xb7446b816d13ed 0x2644490829d0566 0x8643828709125e 0x20e446888b30482)) (q (w 0x29bc5f942dd91a6 0x1fdc2ed814f16e6 0xa9c15981bf11ae 0x257235ac3f907f6) (w 0x1c1416e8991070a 0x205433a88d90d6a 0x22cc46d89a70482 0x2284468883911a6))) (q (q (w 0x30ca120c8770432 0xacc46b85590b62 0xd1465e42dd854e 0x1c142c186b50b2e) (w 0xa74371892f0ec2 0xe14313827705ba 0x21dc10c88d105be 0x23645fe856d0c72)) (q (w 0xbfc45082410cea 0xb7644680b110be 0x1566159882511ad 0xd3436b8d270fad) (w 0xb742ac8c41068a 0x864120867511b2 0x2c442f8877111a 0x3c2120c8a105fe)))) (q (q (q (w 0x248414e833113ee 0x1c14384892f1322 0x9dc316818f0d6a 0xb8417283850c4a) (w 0x21dc41c88d305be 0x234417f80b110be 0x19d446c88d50ae2 0x228412088db134e)) (q (w 0x6cc40a40f1911a 0x257216ec3fb0d6a 0x1c144c8887701e2 0x236c33a88d905ba) (w 0xbfc46888a1134e 0x3c644680b110be 0x1cd420d863f0f95 0x15c455380f1042a))) (q (q (w 0xbfc446867511b2 0x2ff2078c24111aa 0x19d446c82dd8ae2 0x223412088d501e2) (w 0x27d42c740f185fe 0x2572120c5710c4a 0x156610c8c53149e 0x85435ac6f512b9)) (q (w 0x156446a85710e6a 0x178446b841b0566 0x1a4431f85d30bb6 0xdfc1c088d90d1e) (w 0x217c43b88db0cea 0x3c41cf82ff0162 0x23622acc8a1111a 0x156433a87830c72))))) (q (q (q (q (w 0x19e444680f1073e 0x93c42f40f185fe 0x3c42acc3e1102a 0x1cc35040f18162) (w 0x96c14e46b780f2 0x1bd631f868e8d83 0x181a2acc0b10ab1 0x1ed424e87078bb6)) (q (w 0xa9c15982b111ae 0x168c00b83308ebf 0x97412d89911226 0x1d7c1fc8cc70e0a) (w 0x86441c88d31166 0x168e24e856884bb 0x9063af8ce30481 0x20523c1c49d15fd))) (q (q (w 0x123434e478d9972 0x159c6928b668f33 0x85412047b58ad2 0xe1412e8cc711aa) (w 0x1d7c33a88d905be 0x2ebc16d8bf28483 0x23542b88735154e 0x217c43b82150432)) (q (w 0xbfc33a88d90162 0x310212ec0f1111a 0x1ad2120c75f0482 0x974120837f0702) (w 0x21dc46d89a704ee 0x3c444688a10ebe 0x906058885f05fe 0x15142b3819907dd)))) (q (q (q (w 0x2b042f085c112de 0x2364058824117fa 0x3c444682ff0cea 0x17844b740b18ab2) (w 0x9061f580b081e3 0x173212ec5711841 0x2ce213bc281051a 0xbfe30386090bd6)) (q (w 0xbfc24ac495131d 0x15660178cee85ff 0x25e22f5cb9f0d0d 0x113404046b581ea) (w 0x2e02040c6d7197a 0xa0c348475f8ae2 0x1fde10a85848f97 0x19ba412c5e31581))) (q (q (w 0x20e61b485ad0a6a 0x2bca2dac5b50835 0x93c40a487785f2 0x2c41f4885f07d6) (w 0x16643ce8c50849f 0x217e4b785668f3b 0x2ee2101c1e70405 0x17c0c6435f86be)) (q (w 0x234e1a787ec91a3 0x52246dc9db05d9 0x233a35ec0030d7a 0x1afc39c497980fe) (w 0x2a605484ad0292 0x526204840d09d5 0x29e0fa80a711b5 0x1afe0768aad1579))))))) (q (q (q (q (q (q (w 0x17321dac6cf0769 0xecc3fa46cf8bca 0x263e2118a0291b7 0x269e03a807b0d79) (w 0x268460449db813a 0x187c31080429493 0x29a62db866e949f 0x2b1e148828918b5)) (q (w 0x107c280847f1541 0x1ecc24187ba883f 0x1bc3de4af3985e 0x164a610c8cb1703) (w 0x1bcc1974c2f8b5e 0x310603f88ca8de7 0x312e1a680e11435 0x202a663c2d10c11))) (q (q (w 0x2b6c3e64ce395f2 0x28cc3e84adb93f2 0x3843e249f993f2 0x304a519c4e11972) (w 0x28ec3d74c1384ce 0x339603f87d49477 0x2f92676c07f1045 0xdbc3354be5801a)) (q (w 0xacc47d4cef8c8e 0x33d61bb813699e3 0x812614cc290e91 0xff41ac8357075e) (w 0x182a67ec2b312a6 0x1eaa681c2cb05a2 0x2072683c7bf069e 0xacc5774d0980fe)))) (q (q (q (w 0x343622d85cc95df 0x3446381807f106d 0x254a689c2d11a1d 0x1c6a68bcc4f12fe) (w 0x2e7268ec5510a9a 0x1fc4064d23831e 0x15ba693c88b1a4b 0x1fc44540ab8156)) (q (w 0x15ec2bb86568adf 0x34a60e78a3a8af7 0x3312695c5a70cdd 0xb2c6404995932a) (w 0x34b603080929903 0x34be0d9899507fd 0x34c6341867b1325 0x42699c05f0311))) (q (q (w 0x182a008c009001e 0x19cc44a431b8636 0x19d44654d3591fe 0x34ce1e98d329a6f) (w 0x61a69cc0cb0309 0x231a69dc0c907a2 0xf4c61c4d3d9256 0x32409a4d3f8bc6)) (q (w 0x350e27d84de9a83 0x17c13385df0529 0x351e01d81309a8b 0x35260df81c70f45) (w 0x352e1b7863d0cd5 0x35364dc89a10149 0x1972622c2191889 0x161a6a7c34f0a06))))) (q (q (q (q (w 0xa642c24d518846 0x161603887c08533 0x2332469c8d31001 0x4ea6a9c875069e) (w 0x3c3ac4d558196 0x306a6abc00d0012 0x30726acc3d307a2 0x1fd26adc36f06ee)) (q (w 0x131c2724d5d837e 0x17ec3ba89a11a9a 0x140c2418599010e 0xdec09c40878846) (w 0x1d7403b86a29abf 0x18f43344d618426 0x35960d387f09ac7 0x2f926b3c675110d))) (q (q (w 0x69c3f74d698502 0x35b61e68c969ad7 0x1fd26b7c07f1035 0x1c43dc4d71834e) (w 0x225438088989ae7 0xf2464c4d759126 0x6c43d14d77879a 0x34244644d79834e)) (q (w 0x2bf657e88229af7 0x2f266bc8bc90f49 0x214a6bcc1a714b1 0x240a6becc1b0ce6) (w 0x225a6bfc6750ce6 0x36066bf889b0ce2 0x205440d80871041 0x204c4028811103a)))) (q (q (q (w 0x6cc0d687d09b07 0x6cc0e287c49b0b 0x6b40d387c29b0f 0x1f140dc87e69b13) (w 0x176c4274d899b12 0x165c2cc8d3c909f 0x232c539854d0f02 0x19d420e89210e92)) (q (w 0x1b14361848b0912 0x303c6bc893b0f0a 0x231445887f5119a 0x34f606d807f1116) (w 0x23226bcc42311e5 0x14544664d3d9a7a 0x166414c4d8b8faa 0xa440d8d830846))) (q (q (w 0x1d2433a8913103e 0x204c40e84830ac2 0xa640a8821101a 0x280214cc5151131) (w 0x16644534d8386c2 0x2ba41438b789b1b 0x1f9428a890496f3 0xa6614c87ce9b1f)) (q (w 0x33b667686731a49 0x34963ea8c0f1515 0x36463fa8553119d 0x101a6c9c07f113d) (w 0x30626cac1df058e 0x182c4d84d97878e 0x2cfc2db85389363 0x15ba59fccbd0dae)))))) (q (q (q (q (q (w 0x8446b64d998cea 0x366e2ed8c829adb 0x36526cec07f181d 0x19cc4824d958796) (w 0x36426d0c8991b3f 0x36462ae85610906 0x368e1dc81df080d 0x326e00680091935)) (q (w 0x13d427c84410a79 0x77e0ef81869b4b 0x288a6d3c4830fa9 0x21c47c4da98076) (w 0x22fc47f8905119e 0x1efa043c67310a2 0x24fa6d5c8cd00de 0x9442c742b5856a))) (q (q (w 0x76c203493f844e 0x5746604dad8772 0xa4e1498c949b5f 0x28ca51ac0fd1469) (w 0xf146ac4a338656 0x35662098d6c992b 0x2ea26a2c2cb1a89 0x84464b4ba98aee)) (q (w 0x17662bc85d8992f 0x295a67fc1d919fd 0x15ec3c041f583ea 0x1e061e08d448af7) (w 0x1c9a17fc2cb05fd 0x105c6264727837e 0x31361438be494af 0x206a6a2c4d50d15)))) (q (q (q (w 0x14243d04cab9956 0x224c211888a9adb 0x1ef433a87ac9b63 0x36d633a87ce9b67) (w 0x9a44464db78fc2 0x36ee0d487a29b73 0x1ff2552caa50f89 0x101a6dec81d0342)) (q (w 0x6846dd4dbf878e 0x14ac58e4dbb954a 0x2d9c2b34b1d8ace 0x370e2c688929b83) (w 0x24e26e2c1491165 0x223a493cc51124e 0x2eaa446c88d0a06 0x140c46e4bab8a06))) (q (q (w 0xfa400e48dd91d2 0x36f66de87de9b8f 0x1ee26e4c1a10ff1 0x28fc5754dcb80de) (w 0x231a6e6c4b915ca 0x6843ff4dcf9ade 0x28fc2b34dd18fc2 0x1fc43544938926)) (q (w 0x6d43d2486b919a 0x2a966dd8aa50fce 0x306262fcc5f1019 0x224a6ddcc1b0cea) (w 0x375647a8dd38cea 0x375e447867511c9 0x23ec6ecc6751129 0x235c28188e29bb7))))) (q (q (q (q (w 0x19d444c4ddd91fa 0x22326f0c9011bbf 0x375c6f085030dda 0x378e44688988ddb) (w 0x222c6f2c06f0f59 0x15ee490857a9bcf 0x15026f4c2cd080d 0x37b625c8deb88b6)) (q (w 0x3692645c1fb1915 0xbe4083862709b2 0x26ba3cdc4bd0f36 0xd6c58a4107820e) (w 0x20cc3a387c9135f 0x361c4074da58e46 0x92411a4def9b0a 0x70e0e187ae9be3))) (q (q (w 0x5fe04c817f0129 0x24844a98d8d0cb9 0x15843aa874d0e1e 0x37ce1f18d809b1b) (w 0x37d644381c50f9d 0x1fc69e86731115 0x5740ab802919ca 0xf8c00e824f172a)) (q (w 0x150a672c5570dd6 0x253c6924d3d897e 0x3644014875519da 0x369469e815b02a6) (w 0x93c00e8d3519ca 0x1bac6f983e307ba 0x37ba672c3e90aae 0x33961ee8ce507d6)))) (q (q (q (w 0x1e6c6f78ded1b49 0x155c1ee801d07d6 0xfa41f18ce51b02 0xa643398d8e8f37) (w 0x299a3cdc3e30f36 0x207233dc67d0cf6 0x19cc4434ce587d6 0xfac4114ced915e)) (q (w 0x1a0433f8a669a4b 0x19cc33d8893124e 0x21e043824e8cf7 0x21a533c89b0206) (w 0x12e421a40878c1a 0x19ec44d8a67010e 0x7467682b30c1a 0xf8c3cd8df307ba))) (q (q (w 0x278c3398d24810f 0xf8c67680870366 0xf8c69a83e907ba 0x140c5da824e810f) (w 0xf8c6f9808709f6 0x7641a840878f36 0x19ee2e9869286a3 0x33f42ae84cd0e31)) (q (w 0x248438287491272 0x1b1436184890916 0x1ad23cdc1951276 0x1b841fe46b58206) (w 0x215e42b85fa8dc3 0x1f4249ccd371115 0xfac60b41c38386 0x4c2533c3dd003a)))))))) (q (q (q (q (q (q (q (w 0x34960628cfd83b2 0xd0a07ac0f5106d 0x26269bc1fd03f2 0x92c55b8453024a) (w 0x10dc060803d046a 0xbe425f8bf30686 0x19d44658a6f1982 0x3d469b888b0f66)) (q (w 0xd6c23c84830faa 0x2c5415a8857068a 0x30600e85990566 0x8241058cc11b75) (w 0x140c1278107040e 0x23d2060c0c109f6 0x224c39186751a7a 0x299c5ca83e30182))) (q (q (w 0x3d61f587028183 0x1f9c1f5886518bd 0x6fc0d980f507d6 0xf8c5ca8a670182) (w 0x3d6241889e8183 0x1adc37e80d506b9 0xabc15582050d9a 0x363442b893b0622)) (q (w 0x229444e80f510da 0x41e45385991062 0x14541278bb50fa1 0x203c08384fb0a06) (w 0xcac33a88ab02ba 0x41e443813d003a 0x13ec28184f5049d 0x18b407a886c824b)))) (q (q (q (w 0x49433a88ab0c4e 0x20cc05d80b5017a 0x229c2cc8887020e 0x69c0ab87f0820f) (w 0x8d608383eb101e 0x54c17ccd65101d 0x41c11a883302b6 0x1f143cd87c2820f)) (q (w 0xd6c3ed87c70fa6 0x12942a04235962a 0x40c12780291506 0x252014c0d3046a) (w 0xd0a11acab71be2 0x232c2e885410c42 0x1ecc11a888b0cea 0xd1423c84830052))) (q (q (w 0x166458a82b510ae 0x13402a82b3027a 0x41c0ab815d00a6 0x3041ee801d07c6) (w 0x30400e815d1b9e 0x40c6f68db68053 0x13d425c8b5a809b 0x140c28a824f009a)) (q (w 0x154029802909f6 0x20da014c3e30182 0x15ec384404d816a 0xe945aa83fd0a9a) (w 0x222c45887f50cea 0x54c69b41038b32 0x1224245804d0206 0x2c5442b83450906))))) (q (q (q (q (w 0x13615986790b32 0x134391815b1b9d 0x1ad43e4404d803a 0x19d439b4103816a) (w 0x49405e84b9105e 0x140c28a824f0206 0x3040838029009a 0xa61ee808707c6)) (q (w 0x1361f581570fcd 0xfac38181530fcd 0xa40df81b3009a 0xf8c1ee80c1020e) (w 0x23241f58d088053 0x21e2e08690809b 0xa6014804d0039 0x189a026c26d0e29))) (q (q (w 0x7640c140c18962 0x41e33a888a8207 0x1f9a014c3e90051 0xbe4092c1bf0366) (w 0x227c0d98812846b 0x229c0d9881a856b 0x20cc0d9870285f3 0xf8c69e8de08623)) (q (w 0xd760148b950ee6 0x208421bc3e910d5 0x1222245c15d0913 0xa41ae848b136e) (w 0xd7601d80948053 0x325a244c8430835 0x122e6cd8a0d0506 0x82c0fe8a0d0ca1)))) (q (q (q (w 0xd0a2a6c1ff03f6 0x30cc4ea824b04a6 0xd0c55b857b8bb6 0x28341418d9a8d6b) (w 0x1ef41ae87e08dfb 0x1c56612889e86bb 0x15cc01483e30915 0x36c23cdc3e91be6)) (q (w 0x15323e3cc6d0ce6 0xa42a184bf172a 0x154c3f847c98f36 0xfb400e47db915e) (w 0x2ec05e862a9087 0x349c03f8c0690d7 0x17342ed89b78456 0x153402a805302ba))) (q (q (w 0xa43e483e3003a 0x26dc00e4a678f36 0x9345d08c98956f 0x2adc32086b50af6) (w 0x5840ad886b0c4e 0x299c05d80b5017a 0xfa43cd87c90052 0x71c0e287a08af7)) (q (w 0x1e6e0df87588d6b 0x1f2644386751155 0x35243f881bd0f5d 0x299e5a08c8e837b) (w 0x2ade40e89af0f89 0x3025aac1ab0fa9 0x1a141fc40c18c7e 0x244c38787750f0e)))))) (q (q (q (q (q (w 0x135c09946858ece 0x218e0ad886296b7 0x2ed620c846b13f5 0x7250fc4bb143d) (w 0x14743594c2587be 0x1e36519878c991f 0x2b92519c1bb0f41 0x145c3598a3f0972)) (q (w 0x34de28487d49a13 0x34f60db81c10f45 0x1f0a6a4c46b16cd 0x8246454a339466) (w 0x5745ca4c8b83fe 0xa2e1458068972b 0x2e626b2c0930132 0x7442b34d8d8b4e))) (q (q (w 0x364605980ce9b1f 0x4cc09c831f01a1 0x28ce69e8a329b4b 0x34f63e781b70fdd) (w 0x1e8a6d8c9f910e1 0x6943d14ded80de 0x7846f24df1835e 0xad615a88c29be7)) (q (w 0x230c44f81c70f65 0x1f440d0880e9bef 0x6ac3e14df98fe2 0x2f3e1a98bce9bf7) (w 0x333e66780d91231 0x1d026fec06f0f5d 0x7043db4dff8c7a 0x307235ac6b50fb2)))) (q (q (q (w 0x182430385b30bbe 0x380e03f8c249c03 0x16cc5764e059186 0x382603f8dc69c0f) (w 0x7205bc0b70671 0x6946fd433980fe 0x2b3e24c8ace9bf7 0x227c40981af0f65)) (q (w 0x383621589569c17 0x228c3fc81a5102d 0x1b240ca4e0f846a 0x31407b81328d93) (w 0x384e2ed8b729c23 0x385640984831039 0x228a70bc2b307f1 0x2ee20e1c6b50386))) (q (q (w 0x227a70cc2fd12c6 0x2b6c1ff4d5d9aba 0x1f140db87e69c37 0x233a6fccdf91bf6) (w 0x121c5a548db91b6 0x200c0d288ae890f 0xb2c1688c1a9bf7 0x30be1128c2e9c3b)) (q (w 0x387e217822d0b29 0x36b2710c97d189d 0xd3c52d4dad86e2 0x23cc10c887e94b7) (w 0x38961628de49c47 0x202c03f83e510a9 0x1e92713c87507ce 0x230a714c7e70376))))) (q (q (q (q (w 0x6fc4714d5d9aba 0x6cc4104e2b8ffa 0x6cc4054e2d91ce 0x15b46144e2f90f2) (w 0x20612680809853 0x180a4d8cc991361 0xd6c48b4e318b66 0x37c66f88e28922f)) (q (w 0x1bec1ff8bcb0661 0x179c4344bcb8e1e 0x38ce03f88689c53 0x1e3665c878d1015) (w 0x258a3c5c78b09c9 0x26742754335866a 0x2a6e54d874292c7 0x240a65cc3dd0161))) (q (q (w 0x2421d3c70f074e 0xf9400e4e35824e 0x1434289871a9c6f 0xde619083788a1b) (w 0x22aa289c07b1631 0x179c4214b1987c2 0x22ac57188689c73 0x158271dc3e107da)) (q (w 0x33346e34e3d92fe 0x39060368dc69c7f 0x19ba721c3eb1101 0x16c42cd4e4588a2) (w 0xc0a2cdc66f0cd6 0xc0e335834307c6 0x2e021a1c469093d 0x289c1ff4b81858a)))) (q (q (q (w 0x133c04f89f0944f 0x16ac1b28b26899f 0x19143a04365844e 0xe6c1468a9c93e3) (w 0x2c9e24a85e6851b 0x3062121c2431751 0x27c0ca4ba982be 0x1ffa04fc0d50236)) (q (w 0x6cc40f81bf171e 0x116c5f540d5833e 0x3cc07c87371c8f 0x207c3f087ff01aa) (w 0x3560d981c5037e 0xf1c0bd8a231831 0x35458c4a238796 0x36541668c189633))) (q (q (w 0x47c09080c90122 0x392e1b58c189c93 0x23d2726ce490319 0x2d9c2e98593124e) (w 0xca431684d90c96 0x13ec55d8159060a 0xdac601813b1202 0xb4c16688fb1832)) (q (w 0x18402f8a23054e 0x392a182c7ff02ee 0xc14203832986e2 0x9c5118e4d00be) (w 0x1cdc07f8025003e 0x1f8445580b502ae 0x3602182c7ff0f7a 0x368c325c407079e))))))) (q (q (q (q (q (q (w 0x77a511c05f0652 0xb3460c80c9078e 0x77e3ff805f1446 0xf2c1e38da91831) (w 0x1ffc0ef8e490306 0x69c3f087bd060a 0x2c6440f81ad0362 0x77e06a88ab033e)) (q (w 0xc1602f83cb0311 0x30641668dad0c95 0x192e18283290192 0x4c40c1803b1b2d) (w 0x192e18283290c96 0x3240c08de91831 0x36fc60c4a238652 0x288c098803b0112))) (q (q (w 0x1ffc18283290c96 0x207c0d881a70f7a 0x354455819f07c2 0x224098430583be) (w 0x192e0bd8177080e 0xf2c6ca8e350319 0x3062511c2c700be 0xca41e381791a8e)) (q (w 0x3064064818c9577 0x192c55d8407059a 0x1ef43ff8a230652 0x22ac0cf81b1034e) (w 0x77e18281df01aa 0x77c182c3e1103d 0xc120efc0d51156 0x22ac0ef87e1035a)))) (q (q (q (w 0x2340c640d581aa 0xca65298d8083bf 0x134c19483cf1479 0x23940cf85671886) (w 0x23940cf856901aa 0x6a41824a2381aa 0x288e3f08a230f7a 0xc165118dd10609)) (q (w 0x354472819f0ad1 0x291429585669447 0x354472819f1446 0xf6c6c04a23860a) (w 0x14cc5a887309577 0x80c2b485670b42 0x23940cf8abb1446 0x3602182c30501aa))) (q (q (w 0xd3c7214a2387ce 0x2c661f28e329577 0x2d4606a820311c9 0x1ef40d78e39103d) (w 0x2d4618288ab16a2 0x61233dc39f0cf5 0x150a601c059029a 0x15a462184d3029e)) (q (w 0x207c3de87ff0ace 0x1f840d581c1036e 0x239418288ab16a2 0x22aa182c19f01aa) (w 0xe7c1e78a8b122e 0x1a3c3f0890111b2 0x136429585290a2e 0x2a2c27c88d8922f))))) (q (q (q (q (w 0x23d25a8c0d3060a 0x23640158aab045a 0x2d443f0892d005e 0x34c20e894f1372) (w 0x24ec4dd87550e92 0x1fc241801d0ac2 0x1bc3de891711ca 0x207c50988fb1196)) (q (w 0x115409e814f0e6e 0xc142a0854302a6 0xca426c841909f6 0x3234430432989a6) (w 0x61c0e58066922f 0x163448b4b518316 0x130451f84a711ca 0x174c2e08b510166))) (q (q (w 0x13ec182815f0d22 0x23ec20d844d0882 0x120c71e4d478fd6 0x23944808ce11b2f) (w 0x24b451f84a70fc2 0x72c7144da389f6 0x130405c819d07da 0xe7c1e788ab1b46)) (q (w 0x232c3f588fb1a8e 0x2fac0a784590a86 0xca418283e71b02 0x220458f8c089a8f) (w 0x253c4d088f51236 0x26ec3aa87490846 0x1fc241801d0ac2 0x1fac220844d11f6)))) (q (q (q (w 0xc1422c88cb0836 0x207c194845509f6 0x246e47288d91a8e 0x246c6c08b191195) (w 0x293248dcd47103e 0x1b0c49087051422 0x3082508c35b0d8a 0x207c48d856903c2)) (q (w 0x246e194890f1a8e 0x293651f851f1a91 0x1cdc47d8e1f122d 0x12ec3f585c1003a) (w 0x4f4465807f0a86 0x239427d8305032a 0x245e23585d3149a 0x1b0c49087051669))) (q (q (w 0x33c44344b1f8d8a 0xffc15383e913ae 0x13342aa49d7860a 0x196c2b0855d08c6) (w 0x1c24386892112fa 0x245c06c888113ae 0x22ec476835b163e 0x207c27d8167060a)) (q (w 0x293447286791a8e 0xca420d84391202 0x2d9c235892d0fc2 0x11c26749179236) (w 0x65408d811d002a 0x1e44231894f0d76 0x36432d89350e26 0x1a3c440862d06a6)))))) (q (q (q (q (q (w 0x245c45583cf07ba 0x106c49684390fc2 0x23b44808b6708d6 0x13ec18288491176) (w 0x23946a3881f0652 0x129a235c91b149a 0x246c23584cf88b2 0x232c58c881e88d7)) (q (w 0x11ae6a3846b1b02 0x232a48bcca31b01 0x1c344be85610906 0x1f8447d835b12a6) (w 0x246e27d892d0fd6 0x21a24ebc46b1945 0x207c1ef8a4d9882 0x246c4804b199a8e))) (q (q (w 0x246e51f84a711ca 0x9c448d85e10b99 0x287449a491b90d2 0x232c6d18483073e) (w 0x1f84472890106b6 0x24b451f84a711f6 0x1aca50ec4fb0fd6 0x2b341e88c19185e)) (q (w 0x287420a8aa70ae6 0x2c64455815f1236 0x275c2a089fb09da 0xc14194846b122e) (w 0x2aec4a94329972e 0x120c2b087550e1e 0x21a448083051196 0xd3c5c38d16922f)))) (q (q (q (w 0x13dc440841d0f12 0x120c32a89b907d6 0xacc18288bb11da 0x23643f088cb01fa) (w 0x140c28a850b0a22 0x21a4480891709f6 0x120c2b188e4922f 0x147c647491b88f2)) (q (w 0x17344f08b9a93af 0x145c4eb4a1d8bb6 0xff433d8aee93af 0x1d543a7870f13b2) (w 0x35424182b30ac2 0x11e46398c9c81ab 0x276403f85f9103e 0xbb233dc3f90e16))) (q (q (w 0x232a31bc6370de2 0x35627d84d901aa 0xe7c1ad867b1195 0x1a3c48087e10ba6) (w 0x2394294852b16ce 0x35626c82b301aa 0x136406a8a1311f5 0x19ee1d98ccc81ab)) (q (w 0x1f42378c91f16d1 0x16ac244474f8352 0x105420c849114fe 0x16d62da87568913) (w 0x2b2c23b8b4909d5 0x247e37b86f91306 0x2aee1bb836f17c9 0x2e62566cadb1b61))))) (q (q (q (q (w 0x2b6e20d8a3f089a 0x75458ccc430ad1 0x2d260f08566966b 0x159a5b4c1e11bf9) (w 0xfac43f4b8783aa 0x30860e685669737 0x17aa617c7970ccd 0x17a403545eb8bb6)) (q (w 0x4e40128d1a80d7 0xec4b882570276 0x16cc70382d106ee 0x17a45638690991f) (w 0x1d04323821f196a 0x2b1e431841a843f 0xc8c10584b709bd 0x32d42f4868a8647))) (q (q (w 0x222a25bce071b06 0x18e4465867507c6 0x1f2c50644b7896e 0xe7c3484cf18bd2) (w 0x9ac42e8cb70dc2 0xa9c24a888b1bee 0x384c5fd86750eae 0x232c12c84170b62)) (q (w 0x227c5fe8a0d0bd6 0x2b042b947578bb6 0x87c25b85db0eae 0x94c5a08cb4843f) (w 0x26fc31c8bfd06c2 0xf9c40943618dae 0x1b8c4c3833101b2 0x217465b82b3053a)))) (q (q (q (w 0x19d4445825904d6 0x335c2e587d510ea 0x2bb433788cb068a 0x232444f8cb50b6e) (w 0x2a9c3438c61043e 0xd8446586751116 0x9ac13385ca84d7 0xd8446586751116)) (q (w 0x3640d5899684d7 0x335c5348cb4896f 0xacc25b87d519de 0x21d442e841b196e) (w 0x204c1f183e50956 0x222c55388c907ce 0x178c1b088cb0cea 0x9ae135889f043e))) (q (q (w 0x178c64c831d1a29 0x1b5c4df82531582 0xd82135c26b0ae6 0xf9444543618ae2) (w 0x12ae1b088cb0cea 0x232c33a8bc11115 0x27ea371c26b06c2 0x13aa3abc6910b82)) (q (w 0x6dc4d08cd90c32 0xf141fc87f50e0a 0x23040708757073e 0x222c44f88c90566) (w 0x1f5443a88cb0cea 0x10a42e7841a8eaf 0x91c2c9841d0eae 0x29dc3378645068a))))))))) (q (q (q (q (q (q (q (q (w 0x16bc0cb873d1262 0x222c5e186e3196a 0x21741b088cb0cea 0x65e10f826b0956) (w 0x2d2a135c1ab199d 0x10fc2c643618566 0x354c44f44ab9552 0x1d5e0d58a8a8dc7)) (q (w 0x37b242ec1a50fe9 0xf9c40a49bf83d6 0x32e25a0cd01049e 0x2d065a088a107b6) (w 0x9024e7c02f139d 0x3fc4bd424187ce 0xc841bd497b806a 0x17cc2b046638cc6))) (q (q (w 0x1c143a4865d07fe 0x17ce36286c31242 0x23045fdc07f1c6d 0x2c612088150162) (w 0x3212120c3451a2d 0x84416b4c61863a 0xdb46b14c85841e 0x199c1bc866e86db)) (q (w 0x32e615984b686f3 0xc02667c4d50a85 0x14c456740bf817e 0x33be2418560959f) (w 0x1e7631685d30f39 0x1a42680c1dd1639 0x150a68bc3c30bd2 0x328a30fc61f072e)))) (q (q (q (w 0x1cec4534d1b88b2 0x220c505887c9a8f 0x12a459e8ba49a93 0x26846a684e50822) (w 0x108c2b087491372 0x2cf6044818c8953 0x5413d831313e5 0xffc04f811b047e)) (q (w 0x1474684423f823a 0x8fe11f83fa8627 0x221a48cc91907f5 0x254a4f9c899069e) (w 0x22044558901069e 0x354e6c288a29a13 0x275610685e913a9 0x87a6b1c2b30539))) (q (q (w 0x24cc3f0421f8fd6 0x13ac26284ac9b07 0x176c6c04d8589d2 0x2ed42e08ada9b47) (w 0x23944eb8b6713f6 0x35458a88f5122e 0x19cc481834f09f6 0xf9c44088ab112e)) (q (w 0x194c1f583ed003a 0x2d3a4ebc3e1060a 0x11e42fc85d30b42 0x240c1598b870ac6) (w 0x22ac1f388970ce6 0x23ec684870b13b2 0xc141f583ed003a 0x245c4724adb87c2))))) (q (q (q (q (w 0xfb447d89d715b6 0x245e32983e11156 0x145446c8b5f0fc1 0xe7c26a89930a06) (w 0x284c3488b4f0c5a 0x22041a78653060a 0x176c1f088ab07d6 0x275e1f38d81122e)) (q (w 0x360456dcccf1425 0xf9c63385670332 0x275e4eb88e5122e 0x18b43aa8a13074d) (w 0x13ec23c89350ac2 0x2ed66d18b16874f 0xf9c44b8305074e 0x22ac1f58881069e))) (q (q (w 0x275c27d891707c2 0xf9c1828bb4874f 0x22ac1f58881069e 0x275c27d891707c2) (w 0x291406a8d80976b 0x275c1d388e5176a 0xfb400e83e7122e 0xf521d3c3e11156)) (q (w 0x28841448a1d1c8e 0x25a461984690d22 0xf9c2d387eb0bb6 0xfb41d389011446) (w 0x33c46cd491787c2 0x15cc1f383ed13af 0x245e5118917143b 0x180a50eca1d1445)))) (q (q (q (w 0x27c42d385db164e 0x745118917143a 0x245e1d3890107da 0xa242cb8cd30cdd) (w 0x741598a271696 0x16bc5d082d693e3 0x120c4f883450cde 0xe9c4808b8711ca)) (q (w 0xc1447d86731206 0xb6445583e7112e 0xb5e1f083ed122e 0xe9c4808459174d) (w 0x25bc67788e485b3 0x38ec386897d08b2 0x220418282d90fc2 0x23ec1d3890107d6))) (q (q (w 0x150216cc4fb122e 0x164c53289f189da 0x35a400285af048a 0xf9c1d3890104e2) (w 0x245c1f683e1190a 0x291c2c94a1d84ee 0x17342d782450bc2 0xb6413b8a1d1832)) (q (w 0x240464282d701aa 0x245c3398903074e 0xfb400e83e7112e 0x2bba16bc3e11156) (w 0x239471d86a98d52 0x17845d3896f0fc2 0x24041f588810ba6 0x23ec3398903074e)))))) (q (q (q (q (q (w 0xf9c44b8305122e 0xf8445583ed003a 0xfc2238094943b 0x8c42c94a238836) (w 0x29bc2538a2314ca 0xfac0028575009e 0x35416b83a71202 0xf9c44b86731206)) (q (w 0xfb400e83e11156 0x9c416c8a1d0b9a 0x197c16c85cd13c2 0x225c33989030d16) (w 0x240450e83ed07ce 0xfb400e85e7074e 0xff45f589c8809f 0x17042fc877f0e1e))) (q (q (w 0x245c47d82b30ba6 0xfb400e83e7060a 0x98206ac3e11156 0x1c642ec876b0402) (w 0x313c233843d0996 0x25f42fc85fb0ac2 0x3334385870d13b2 0x239406a8691073e)) (q (w 0x22ec48d8e39170e 0x240c15983a711da 0xc1448b88fb0ce6 0xfb400e83e7112e) (w 0x15f402783e11156 0x191c5d489c8809f 0xd14387866b07fa 0x246c2fd83610efe)))) (q (q (q (w 0x240419d873d0b2e 0x19cc48182b3074e 0x225c182891711f6 0x22ac1f6801d07ce) (w 0x172a06ac04f07c2 0x287464186910506 0x19cc481804f01aa 0x232c1f683e7112e)) (q (w 0xff41c0876e809f 0x17e206ac70f0d5a 0xca42e982019236 0x240c1cf89c90d22) (w 0x3543bf88cb0ce6 0x23ec159804f11ea 0x225c1f088ab122e 0x741f5888107ce))) (q (q (w 0x80216bc30507da 0x9642e585d3143a 0x3543bf82d70dc2 0x15cc44b83051196) (w 0x220402788f50432 0x23ec45582b307d6 0xfb400e83e1122e 0xd1c587404f87ce)) (q (w 0x1ec21d81f50d3a 0x23b445d8abd00ea 0x13c40f83051092 0x2e0461942019102) (w 0x284c31686590b2e 0x1c24490804f103e 0x316c2b985ea85af 0xfda16cce130bb6))))) (q (q (q (q (w 0x317a19dc3cf03c6 0x310462f436180fe 0x13c1ef83a790d2 0x1fc15288688877) (w 0x1a445a68c190506 0x176c3028d0f0b16 0x2d346dd45759196 0x1fc43482c3057e)) (q (w 0x13c62f88971afe 0x2d345f245e79196 0x15d4506848b1892 0x35fc2f382d91a1e) (w 0x15d60278c5f112e 0x22041a782d707f5 0x122c34883e9073e 0x22ac18282d91202))) (q (q (w 0x15cc46585db0876 0xb5e44b8d7f0aea 0xb5c140829f1b35 0x35fc2ba8573141a) (w 0x13c1d34281912e 0x1d43cc819485af 0xe0c1d183a10696 0x1c3c4a783fd07fe)) (q (w 0x296216cc5f90efe 0xd343ff8901163e 0x78427d896f01b2 0x80c2b4891b0fc2) (w 0xe9e2418c9d11ca 0x174c46582d908f2 0xa7c1f485cb1102 0x22ec42482a705ae)))) (q (q (q (w 0x13c62f830511da 0xa0447d843b1156 0xb5e44b8d7f154e 0x232c6bf8305074d) (w 0xcc42918b30874f 0x15fc343841d11b2 0x23d464684770846 0x1c142c789911372)) (q (w 0xc145a583ff0b2e 0x19bc2db8dba8aeb 0x24045d386871402 0xd141a6834f0fc2) (w 0x172c13182a30aea 0x22ec42482d90ba6 0x2a9c14088fb11da 0x21a41f488811afe))) (q (q (w 0x317c21d88ab00fe 0x15d644b8305009e 0x11542e485d305b1 0xfa444083a70aea) (w 0x22ec424807f10d2 0x13c62f830511da 0xa0447d843b1156 0x232c44b8d7f154e)) (q (w 0x81c26a8b6285b3 0x36ec0bf8031007e 0x1a44510868b07aa 0x13416b8aa70876) (w 0x15fe44b8d7f185a 0xc404a81730131 0x15145c281650e6e 0x23d20b9c2d7009e))))))) (q (q (q (q (q (q (w 0x106c706834f1b06 0x1924502890118f6 0x2d245c888e50c8e 0x2e140b287370652) (w 0x5cc60c85450a82 0xc1402785c50546 0xa0447d843b1156 0xfa4440804d154e)) (q (w 0x15fc44b8d7f185a 0xe1c1c18a1a82e7 0x15fe06c834d0d92 0xf460c8bbb0835) (w 0x1f840ec80990492 0xc1415282150afe 0x15fe1f488811afe 0x106c2df85a51551))) (q (q (w 0x306450081f9046e 0x4b40958021007a 0xa9404b809506ba 0x1440a1826b0fc2) (w 0x13416b87ff1392 0xe9c0b985d1185a 0x35fc55383e91102 0x1ef444b804f18be)) (q (w 0xb6415988690576 0x10ec455828111f6 0xe9c61681730afe 0x1ef443483e91102) (w 0x317c16c82bb0566 0x23ec21d88ab009e 0x225c6bf8aa70502 0x253c100405185ae)))) (q (q (q (w 0x2aac076891f0e5e 0xa945e688d90846 0x17f421f858d11ea 0x11ac5a488e5093e) (w 0xcac23c88cb11f6 0x247c199409788aa 0x23d446c842301da 0x10fc223858d179a)) (q (w 0x7d424f85fd042a 0x1d403d8203054a 0x27240a1826b0fc2 0x23b445d80970ffe) (w 0x225c6bf8aa718be 0xae415b804d05ae 0x11542ba82bb0f7a 0x23ec465805108f2))) (q (q (w 0xfbc2e588ab0502 0x25e027843b0656 0x1c1406c8d1f1435 0xd1455d83fb0fc2) (w 0x11242258b4f04ae 0x11ac5a4849f082e 0x28841cf8dbb07aa 0x25c2e282a30d22)) (q (w 0x11542ba82bb0f7a 0x23ec4558c5f060a 0x232c16b8aa70502 0x30b4026805108f2) (w 0x13c21d832b07de 0x9aa04bc8971afe 0x1f840ca834d14aa 0x27ec0158e0d01a6))))) (q (q (q (q (w 0xc1420b843f0896 0x127a095c545027a 0x1cdc194812b152a 0x225c2a28b8502ca) (w 0x10ec455804f18be 0x25c2e882a30502 0x13c19583ef009a 0x225c6bf8aa70876)) (q (w 0xfa4719405180a2 0x317c46580511102 0x1b7c12f4051809e 0x38c0fa86a10712) (w 0x1bfc0ca807500f6 0x98c15240978d86 0x24c43378c190b16 0xd3c27d89011402))) (q (q (w 0x1d241fd8561068a 0x239424180970e0a 0x212413587e10406 0x15cc18288ed1176) (w 0xae415b82a710d2 0x1cda04bc2bb0f7a 0x2e5c0a985c30186 0x25c1cf89c90d22)) (q (w 0x1442b98d7f027a 0x1fc43483e91102 0x22ac14088fb1196 0x225c0278c5f0876) (w 0x17042a240c3854e 0x225c6bf839f0d22 0x8946dd412b80a2 0x171c2e082a51442)))) (q (q (q (w 0x50c3ff815f0a8a 0x35fc061812b012e 0xfa444080510ae6 0x23ec465807f10d2) (w 0x317c21d88ab0502 0x25e1538897009e 0x13d4061cae51259 0x1f843618abd11b2)) (q (w 0x27241fe826b0e0a 0x22040a980b5017a 0x232c03f886907d2 0x13c62f843b1156) (w 0x4b609e8097060a 0x132c233843d0e35 0x157c2fc85fb126e 0x1a8c10188e50906))) (q (q (w 0x1d403d80e30f7a 0x27644be819500de 0x1c2c38687e10d86 0x21241fe826b0e0a) (w 0x5ce18288ed1176 0x25444a780d30329 0x15042fc8a050efe 0x174c2e087371236)) (q (w 0x1a3c34881570652 0x4b40b9839f1392 0x1442b98d7f027a 0x1fc43483e91102) (w 0x22ac14088fb1196 0xc140278c5f0876 0x164a096c097112e 0x165c20e8dbb044a)))))) (q (q (q (q (q (w 0x17042fd84771442 0xca42a2891b08aa 0x26e44ec87ff02be 0x5cc382870b0286) (w 0x25c096812b07fa 0x1fc43483e91102 0x23ec02885731196 0x317c21d88ab0502)) (q (w 0x225c02783051afe 0x25e234846c80a3 0x2a5a027c04f103d 0x3332095c4d51426) (w 0xdc09b412d8d52 0x7e60ec8c5682e7 0x1d5a100c2c10121 0x127a112c1ab1422))) (q (q (w 0x9444b4425f952e 0xd6c49a42818e0e 0x350a151cdb70532 0x36ec49b8649019a) (w 0x741ef82c1110e 0x1bc03f897d1b66 0x222c24185f90efa 0x22542f185d3054e)) (q (w 0x317c59680cd8bb6 0x22c03342d7829e 0x150c26b818b030e 0x14433a85e305ae) (w 0x158a045c6910832 0x1a4426c85db04be 0x10640458dd70d1e 0xb5e11182a48117)))) (q (q (q (w 0x53c2e28c5f0672 0x15044458dbb1316 0x178c26a86490a86 0x2ef404586910d1e) (w 0x224a045c0510cea 0x1ba420e84231296 0x1bb46eb888b0906 0x11542e08a771432)) (q (w 0x129426984af0256 0x176c44a85430a8a 0x36cc018809a8257 0x155c066806f093e) (w 0x33644585db0832 0x28646f082251b6d 0x375c51f896f0e62 0x106429f84df019a))) (q (q (w 0x53c62f898b027a 0xd409940cd8256 0x2ca45418db701a6 0x28643768dd70366) (w 0x134c257856714ee 0x317c0668541094a 0x53c0bc817502f6 0x1a24095813d1316)) (q (w 0x33664a867912ea 0xd141ad813b1b6d 0x4ae26f862d1326 0x4ac3f5849f0125) (w 0x10640378db30062 0xc60d985571116 0xc427d8ae10dd9 0x375a018cde10aae))))) (q (q (q (q (w 0x317c6a280311b82 0x53c0bc817502f6 0x19e44ba839f1316 0x10640668687192a) (w 0xc46a285428063 0x14433a808b019a 0x94c08081308063 0x10bc2c98db704aa)) (q (w 0x2a9c437857304d6 0x317c13883e90446 0x5e40ba89fb0b9a 0x116409e898b029e) (w 0xc420d85e114de 0xe7c1e98975192a 0x14433a86790116 0x741008db28063))) (q (q (w 0x36da045c07f00de 0x22c44540cd8266 0x36da045cc5f0072 0x22a095c86f04d6) (w 0x262c0a7817502f6 0x14433a8c950062 0x806135886e8117 0x130470683e90255)) (q (w 0x4ae20b8415000e 0x21bc223826b0199 0xfc16083e902fe 0x81c05c80b3178a) (w 0x1054693801d0256 0x150c64a839f082e 0x25d4018818f0116 0xfe02886750cf2)))) (q (q (q (w 0xc0a066c3e90401 0x21bc27d822106ce 0x5fe252826b1652 0x36dc0208ba719e9) (w 0x12ec05c8a1902fe 0x349c00e812b040e 0xfc0cf817d169e 0xe7c0188417082a)) (q (w 0x150c64a867912ea 0x63c02886750116 0x2e40598136807f 0x2e9c1bb89710982) (w 0x16dc20b84150082 0x286c17489a68167 0x6ac33a80d9069a 0x148c4ed84c08173))) (q (q (w 0x36dc05c886f15da 0x22245a785b70166 0x4ae20b8675105a 0xa64670897f126d) (w 0xfa0becde11b6e 0xe7c01881670256 0x150c64a867912ea 0x14433a808b1116)) (q (w 0x105c0598b4e807f 0x2f34084802a8257 0x130401c842b094e 0xe620b8415105e) (w 0x21bc1a286f10ba9 0x3084576866f1bae 0x80671e8ccc82ff 0x375c44a8df50906)))))))) (q (q (q (q (q (q (w 0x5fc27d852f0e8a 0x16dc6db83ed003a 0x2d3c01c84bb1432 0x25d41e7839f082e) (w 0x4ac44584a50cf2 0x22c2a1803f18be 0x14433a8031192a 0xfe0a78b508073)) (q (w 0x222c0ec84830545 0x37840c5818700ce 0x19e01f8c5f0366 0x1a42045c2a31bc1) (w 0x34c67e40398072 0x4ae037893b1b66 0x13ec3768101026d 0xdc095888a82ff))) (q (q (w 0x62e241888a8257 0x262c01b817f0256 0x155c0d98067027a 0x19e20a803f18be) (w 0x224a095c1dd14c1 0x94493844d0b26 0x192c0bf8bb9004e 0x6341538b3d1316)) (q (w 0x76c20381871012 0x4ac6eb8067110e 0x176c44a85d302be 0x1a2431680510cea) (w 0xc9c1908de10072 0x19e01884170c9e 0x5fe1ef856f0039 0x5fc443818b0115)))) (q (q (q (w 0x176c44a8db7035a 0x317c31680510cea 0x1a243278327007e 0x105420b815f0072) (w 0x222a033c0670062 0x29840f08db300de 0xfc62f80671bae 0x57c20a864f064e)) (q (w 0x14433a8031082e 0x317a033c0390d12 0x29840e6888b1be6 0x261c171832e8117) (w 0x65413586c5076a 0x20ba0c5c0d90cea 0x151425d85c505ae 0x740c5813d0a86))) (q (q (w 0x221c51382b3056e 0x19bc1a28373049a 0x20b4448867902ce 0x6b411d85db112a) (w 0x62e33a8aed10de 0x1704211873d1125 0x62c50c89fb0f4e 0x375c2418db70b6e)) (q (w 0x57c3238dbb0116 0xc43448067082e 0x19d401c85db112a 0x108c6e1418b80a2) (w 0x28644fd87a70b82 0x120c0c585230882 0x36ec0458dd70b6e 0x19c20b815f0c8e))))) (q (q (q (q (w 0xc401c85db112a 0x222c6db80510cea 0x150a045c0510cea 0x317c0a7803f1b22) (w 0x105c0af84150116 0x191c01c86890062 0x2e9c488403f80ce 0x191c6dd85b7007e)) (q (w 0xc40af841500ce 0x3832033c68f007f 0xd1c121408b882a 0xff41fd82b7069e) (w 0x260c3828aab155e 0x1b1c361888b13b2 0x28644fd8abd08aa 0x5d44bd886f0116))) (q (q (w 0x20b409e898b02f2 0x32541cf8439082e 0x25d40958dd70366 0x164444941758cf2) (w 0x26ec2cb8599083a 0xaa0bcc48310c2 0x20bc11181010856 0x740bc86ed0976)) (q (w 0x17046f0888b025a 0x150c2a280b308aa 0x4ac6eb81b302ea 0xe7c4ba8c950082) (w 0x174c018867900ce 0x19d401c85db112a 0x118c2aa404180a2 0xa6426d817d0c62)))) (q (q (q (w 0x248433a88891122 0x37841ad83fb0e12 0x2fb20bacdb70356 0x14746d985630576) (w 0x5d46eb8a6103c2 0xd6c1fd870b13b2 0x10e40b38a751bc2 0x21ba0bacdb70356)) (q (w 0x1b0c1f48a8b0172 0xff46938705003a 0x6ac0c7882d1112 0x33205cc6751116) (w 0x2744168889134e 0xacc00e82d7040e 0x171444580b9054e 0x32540ba8a1913f6))) (q (q (w 0x19e40b3839f12ea 0x22542e98031082e 0x14433a80390bb6 0x1a3c0208db7007e) (w 0x734530403f807e 0xfe41a780fa8083 0x2cc387819d1bc2 0x2bbc0cf8df50efe)) (q (w 0xfb400e82b3025a 0x25d464a80411bae 0x222c033839f079e 0xfc62f814f0a86) (w 0xe42e985db112a 0x19e402886750062 0xe60ee85688063 0xfe1a78a7b12b9)))))) (q (q (q (q (q (w 0x289a020c1510305 0x2a8a033c4830566 0x24ca05cc6130c32 0x26842ea40cd8906) (w 0x2b8c66c87050c32 0x23e04781de82cf 0x183a0bac34d0661 0x205a0bcc7670f22)) (q (w 0x6ac6a9417d90c2 0x62e6f787d9102e 0x1f940edc6710fc1 0x2c440f0885e83bf) (w 0x8960e28da68443 0x23220bec17d1039 0x321c471423b982a 0x11241a142a395e6))) (q (q (w 0x67c048895885af 0x224c33988f885b3 0xca672087ac864f 0x14141a1c0e109d1) (w 0xe9e05d81fa86bb 0x204a1dac4a51505 0x2ca4450443b96aa 0x5ca233c80f0fa2)) (q (w 0x254a0b9c369174e 0x7bc04d446b924a 0x132e116873488db 0x254a26dce45026d) (w 0x191434744df97d2 0x15fe281855c8aeb 0x15822c5c2c50c11 0x12bc2a145918a06)))) (q (q (q (w 0x2c3c30c8c088b4b 0x16ce2d986088bab 0x5a441688890d79 0x46c1c18047002a) (w 0x1aec1fd809f023a 0x139c3a1870f129e 0x5606d81ab1506 0x5a622485310ac5)) (q (w 0x14c61668371080d 0x1fc440781a30f5d 0x37e410185e79be2 0x17f620c8a7e8bd7) (w 0xd92298c1e50a61 0x72c601436585a2 0x87e209821e8c1f 0xc8a318c1d9191d))) (q (q (w 0x105c12f4323864a 0xc96329857a84bf 0x97a189c51f0625 0x3fc0b9425f8832) (w 0x15ee2938c9e82e7 0x2ae27380ab0cb5 0x452324c4551219 0x28431b40ad815a)) (q (w 0x46c197830d09a2 0x1424070835313fe 0x1e1c3a186fb0d76 0x254c42140a19342) (w 0x46e59b84e6822b 0x52186c5030e25 0xefc64c40158a12 0x5c406844d18786))))) (q (q (q (q (w 0x18de50a880a82e3 0xfec325c97f0afd 0x29a32fc80f102e 0x2c3c1d580470032) (w 0x1bec1fd8abd198a 0x1faa00cc70f129e 0x29aa344c5690922 0x1bc60e43c98792)) (q (w 0x32ac4e646a98022 0x2054410881d1036 0x321c0eb8c7e8ddb 0x23a4339888e8de3) (w 0x1c6628289ba8dff 0x1f6239bcdf5111d 0x22623b5cd891b92 0x29a3bec7cf06b6))) (q (q (w 0x38b445647998612 0x1f8631b88208f7b 0x23f23ffc9f310dd 0x202643f88a9069e) (w 0x22b43e880cd1151 0x336451889f114e 0x207e40d8ab71041 0x212640e82bb0f49)) (q (w 0x384242fc0f71a49 0x362c4d74869925a 0x231c46487d5119a 0x1fbc1d9889a9103) (w 0x19045c84897938a 0x12fc17d86269177 0x232e21184e485f7 0x174246cc34f1435)))) (q (q (w 0x20ca472c5c9189a 0x13aa476c15d02b6 0x232247ac3330d56 0x3b440d48fb9af2) (w 0xdcc1ea490190fa 0x21ba481c31d1b76 0xce44f1491197aa 0x245e028867507d2)) (w 0x14c141803107a9 0x29bc2e686911442 0x246e6c084590bc2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,460550267830307604527801688089),(12,589388002770738417019819339684221330645021),(13,827042477460455760500823244872),(14,1425454),(20,9150666050926625734753),(24,1139543759115231370),(28,123709018054809),(31,36572404367797585294180384),(32,56826413324833400558870668),(33,1121530463943147702),(38,15168037003),(39,16241279006),(40,16241868914),(43,133605092581515),(51,5131915129334377348525698933186592),(53,139104395567261),(64,76473745663680668939722921),(67,139103456288956),(69,118210990121095),(71,7711585796857854591121),(75,923349534779777160),(79,708186330525489717430808944659),(80,6957173539756478022558477596229657),(82,465561775529117575319551556915063255744546),(83,282270278373146871828672757766),(84,34457485285851971472023562),(85,511841506800300719987525046715560516452374),(86,7896026205551422775430),(88,14362787926),(89,9187568535829147361433),(91,102266997989527),(92,4464630027627306311705),(95,1089987120515678387),(96,1139544310817661106),(97,119311441739929),(102,5030631862445970881631764957560864),(106,1072087206259336866963938205728),(111,1017924578943811722),(116,16980025523),(120,1139547610829037785),(122,864753257372328000),(125,716156463526002742),(129,56825306493165181198278796),(131,12483190862),(135,963870386419859607),(136,963870386017198219),(137,55616823422433217888854151),(138,11806632341641634447392),(140,6494033124652764766344),(141,5131749237812957813606754799583254),(146,711654509541597217),(149,123708548292761),(150,279807093454649707523289243680),(164,188022327369750),(165,6715331001493094449206),(175,16979959965),(177,1532043),(179,19109944591880042468014977448323260438),(180,128108205777049),(182,16980516981),(183,139102785282236),(184,7822230223706865705106),(185,75263159447916880306798727),(186,11437274089914821189654),(188,130568453148416927244681254),(190,4868332949770555592031013840355358),(191,106115354804255),(197,1008911880251703329),(203,1139547609419481166),(222,864776900026572833),(225,1008911879848984609),(228,65288672696703320975310984),(237,133051108532248),(239,138554706690072),(246,9002984002601855721625),(249,1342104577746755594),(250,2028404386284037923462673126735878),(252,65289410557456870878118033),(253,94018043199622),(254,98416089710726),(255,124804368777350),(256,279803768576608877565914243104),(257,15100747921),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(265,23757471843),(270,10846928735012546469894),(271,1139547611097301070),(272,136904298438801),(274,5608319158497346854945),(277,138550948642846),(280,819750800968704134),(281,1035927981531660455),(282,864778000343506977),(283,1035927981128999046),(284,1035927981531652230),(285,1080969468920078383),(286,7302553858654636807934968194465862),(287,239478555724302879372056982676053456799775627191435274),(288,458071970269077539887304269856),(289,297137347494716231541116469282),(295,14362820694),(302,1094501717406695558),(303,1080982672120619165),(304,13282196222757367775272),(308,9150422813659485626426),(309,2398346975798534291481),(312,837765199746654346),(315,13557440685),(320,139104395853993),(325,918831641232777354),(326,1121528813870252205),(329,130302598029450),(332,9150422813660022513722),(337,131956428898385),(346,1008911880251097121),(363,1080992018707652811),(364,67706930240863943483523105),(365,123709554942107),(366,1139547611231740086),(371,7302553929377092452842147573727270),(373,11289920813158069854226),(374,11289920815357093109778),(375,9150548930945954291766),(378,1117024664621293736),(379,1008923974476701785),(380,8486367051903113371681),(381,134156727574675),(382,837769598330101906),(383,1121528812594897041),(384,1089971177462849682),(385,75263602214811197378969750),(386,16241279009),(387,1117015863091470423),(390,36574286124867380379582496),(392,58034269170230913495998497),(393,139103322185943),(394,1085495067303846033),(397,134702188298408),(401,7969952810479152873606),(402,1035928528602734689),(403,138553901662310),(404,837770145669005343),(410,102266997989522),(412,11677589535),(413,139103321989277),(415,1139543211306008777),(416,1094498968695120058),(417,12617969311017995788313),(420,123617129618052973334986786),(424,56825306493165181198278795),(430,12618009843414642122777),(431,65288746582760457151651976),(432,1089973375008890927),(433,869296444452053046),(434,8892371075658583056529),(438,1121529913448865973),(444,75264192533143952200892568),(456,1139544311555858619),(458,1085497817962438868),(461,1121528814205984976),(467,806238351946498182),(468,7084252354570109820987),(474,63774084003459423694700566),(484,139104529948853),(507,139103321948320),(521,139104932995265),(527,3579060206902842753046),(530,75263602025646816876478609),(531,12027736550504451858438),(538,1035946125889290374),(539,136351723749407),(541,711652309243273249),(555,181424519471114),(563,4340911071914721138088384624066586),(565,299616552525263421529146122272),(566,37222603098597377640277620367771664520),(574,13245271208861257801798),(576,7305658338148569120903),(579,279805883864684250897179738129),(580,9335169526510873321641),(581,76473708765689471380701358),(582,117570471175457090184601610),(583,2028478670243140771177216585777168),(585,1013428127685410961),(586,132505379938449),(587,86871082917935),(595,136903762043084),(596,155185875094005305429377127046687840534551),(597,1044962122311319761),(598,1522279351851835410),(603,2398324453952576544793),(613,1040455772226838663),(615,136903762043083),(616,1139535512979595432),(621,75263602169775199091867796),(623,279794095989347741577211330592),(646,123314123386405014953541657),(647,5829855740962542395422),(649,102459378095159737850150922),(652,837765199746654363),(664,869298093518168209),(667,1117015867454570701),(675,1121530463943147701),(678,9150679567770338803846),(682,307039356319737415769300418588),(684,7674638254519522304135),(695,102258474082335),(697,16242229475),(698,139104932765884),(701,1121529912307687559),(703,12987052816778924843040),(706,1134986279256711215),(709,1085495067505189009),(712,12987052816778589241376),(717,9187564034978970435768),(718,15101263953),(720,131955691233424),(721,132506251952273),(722,14430150810),(729,1121528812326486185),(730,9335137992516516282537),(734,9150670557827942711496),(743,16980222139),(746,846844682865367743344960528415),(747,2535581007851665260734022372622370),(748,37480722217142522764345388),(755,864778000343892001),(757,1013415479879106593),(761,710614156725252678529719926816),(766,132506722246861),(767,963853886832238615),(768,9335174030106943537182),(773,98968060395688),(775,716158662347989131),(776,118211593429015),(778,7626953570371634206016490371997718),(783,134706483388595),(792,616566985314505793359047762065),(793,1139547611231625431),(795,7084369466306188484638),(804,12323339334091253866566),(805,11843354684208932642848),(806,9335169527061367193780),(808,9298276039463032750258),(810,1020099166546597742856454406176),(815,37222278495847171376844260680000602142),(816,31435871654542306642878486),(817,9039881982802352586920),(827,224308694499386),(829,96718677764131256539545629),(834,888878731603387024313852297264),(835,1139547610761756872),(836,1139543211977154720),(843,14351864145614343323654),(844,1008893738108371040),(845,14499438098204019736582),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,279805884750272098667825020966),(852,6641602578040927420495),(853,2810167),(854,3547439),(855,3350793),(857,1139547061408661704),(858,1008889889078911009),(859,14942159963120948469778),(860,3449113),(861,3547417),(862,163425615864559321056148537350),(863,26296202859679909463449626),(864,11142099159290017587238),(865,3383583),(868,16926990787607296603275286),(869,64383048328715367900954771),(870,14499591230488700059682),(871,112713499254954),(872,307042076661049923723839471650),(873,217711624732730),(874,3187015),(875,1139547611231617208),(877,1139543212379734217),(878,11031603344631304355874),(880,19647258394225192691089440),(881,1116998272918601785),(882,3481903),(884,26599578134329822517215302),(885,1117015867252736089),(886,886440030384621484789832400926),(888,477893519741567527703582203934),(889,1589801458478759958),(890,139104530112700),(893,3547447),(894,9335137993064728445102),(895,138553499009120),(896,13872496542763753201720),(897,711649014735487006),(899,139104395854000),(903,3547457),(904,3252579),(905,36574286124867380446691360),(906,1035945574924869696),(907,3318091),(908,240186664709775268365698596889),(909,15052993570294320398402),(910,2908499),(911,3187019),(913,1035908187906162790),(915,4612122915974116999197),(917,29319845686869884500394006),(918,3514703),(920,123709622419609),(921,3187027),(922,127008761258150),(923,8265006138415116664865),(925,13208413754460270772294),(926,1121523315976634537),(928,1121530463808970968),(930,139104395927753),(931,1080944184179867760),(933,123616834470152191827386402),(935,7084234306634415071249),(936,963853889651286094),(937,1121529913046130869),(939,10551929459065653248025),(940,702641815480746012),(943,1139544311891157173),(944,3449191),(945,1400676665629884454),(949,8264852999535111446559),(951,11142297321521979711530),(953,1116972981198831736),(956,34156139261156903524630560),(957,139104530301141),(958,9150422813657874776121),(960,1085470326144606353),(961,132506251927697),(962,3579060201952221806617),(964,6774572421017909044438524787998786),(965,31435871780660690543067206),(966,963870386419859479),(969,134156727894231),(970,299616552525258930575983132742),(971,1049465171511795922),(972,282270278373169389826809610246),(973,47153494035810483368894497),(974,7627097208897392872371151748735037),(975,1121529913046376658),(979,3579060207452397232153),(980,9187573055923462799534),(986,9335169527060628766873),(990,9150593972440189042721),(995,1135033562417520711),(996,133053793386560),(997,139104060022955),(1005,9298023790046486437952),(1008,9150449851754554531870),(1012,11806208973589243494429),(1013,139104395927756),(1019,1612380482799722566),(1023,9150449853955188408377),(1027,132506252402848),(1028,9150666030035837517881),(1039,41210936217137444710276021427191939102),(1042,139104933011629),(1043,851282596369686674),(1045,819735405792378934),(1047,837749804301860922),(1049,864771402066083904),(1051,80273610948686),(1052,1121523314298642585),(1053,14315123807345938333762),(1055,1008886590141939808),(1057,1302574),(1059,4612122915974116933661),(1060,8855148803290908991518),(1061,1445717610041311280),(1063,1139543212379611305),(1065,1135006073687965820),(1067,34155991763778153507848224),(1070,702604427185627167),(1071,64986551913254707258335368),(1072,34156139369260888915304480),(1073,14295490707),(1074,16308740243),(1075,8892199937224012447774),(1076,64987289796530653948436616),(1077,133605830647955),(1078,36574286156395326617550880),(1083,133605830877331),(1088,5030631862443314122602504318738464),(1094,8265105217604838694970),(1099,1135009371148263485),(1117,139104529850525),(1125,12618036865563303231567),(1128,6936754982421794029713),(1129,9150404801458388541468),(1132,36572404390318332344270870),(1133,1134992873239355453),(1134,9298167937122211668057),(1138,124258371403944),(1142,864778550032515136),(1146,26297162157928486757777430),(1149,1080990361923018823),(1152,8486322015906839584791),(1153,75264561346424938119397532),(1155,133605160050886),(1156,1639378441399271468),(1157,1139547061408899277),(1158,12322934001327489499206),(1159,119311240405195),(1160,133053390700598),(1161,3383655),(1162,2941249),(1163,133053390708815),(1164,19647258430245742634549270),(1165,133054665851066),(1166,9150621011627119288416),(1168,3449209),(1169,3088705),(1172,9150593986187708997784),(1173,133606233923782),(1174,119311441690777),(1175,3383599),(1176,1121523315305160857),(1178,36574286124865180886564896),(1180,16241868878),(1181,29319698112917294823981078),(1182,36574286156377732552261664),(1183,1040455771018895529),(1184,36573843430029008950460454),(1185,8855148803293056737310),(1186,720663362091008147),(1187,3481959),(1188,36573843362457421347078166),(1190,34156139369251542462447686),(1191,3547423),(1192,1040450275608019079),(1193,11806425149669892284448),(1194,1121524415823773899),(1195,968386083359498375),(1196,1008911880251637793),(1197,127004197142558),(1198,11437526296992653131814),(1199,309519164374091654748703113254),(1200,118211527385238),(1201,1292580927314640918),(1202,10551785325185745502233),(1203,2629947),(1204,139104396050640),(1205,123709219758240),(1206,15100805274),(1207,136904298930380),(1209,1139547611231568050),(1211,12952387614),(1212,138546786983967),(1214,3514721),(1215,2892097),(1216,1445708812874547232),(1217,3481935),(1218,1139543211977023648),(1219,3449143),(1220,1139544311555645621),(1222,1134987379708313724),(1223,108202661326189092844003375),(1224,3383607),(1225,36574286084320138514333728),(1226,11843201539279130247199),(1227,19647073926779507122053142),(1228,1013429227398774944),(1229,3449175),(1230,2810143),(1231,26599578080260235488083990),(1232,3383639),(1233,3088727),(1234,2547999),(1236,9150593984536427307062),(1237,12654903332112488210463),(1238,9150593972441799458873),(1240,9335174031206992150696),(1241,1094502268303753416),(1242,133606502359210),(1243,138550948642863),(1244,3383631),(1245,29319698112943136233275424),(1246,1139543210634641553),(1247,68009198521700650179616796),(1248,2941271),(1249,1544791303614152742),(1251,8486340029205837258813),(1253,13577348635934461657136),(1254,13208413754460270542886),(1255,7674534665130150518817),(1256,534854176828936409132123234440),(1257,1085494518957547689),(1258,9335169526511208628397),(1259,1139543212044009646),(1260,3481969),(1262,63475173277808086433841299),(1263,72846304000435343800713352),(1265,12281397278),(1266,11806208971939372072977),(1267,6494024117452704669832),(1268,1116998273120780461),(1269,118211661627592),(1270,65289669010057027776749704),(1271,1121529363223486666),(1272,119311441674439),(1274,1693488165703065656),(1275,13872496542762679066649),(1276,1116998270905163831),(1278,14094393503),(1281,13208332681418425950255),(1283,15167873163),(1284,8892393616199057277072),(1285,13872496541113814548536),(1286,139104396001450),(1287,16979501165),(1288,86749762154834328348262425),(1289,16980541681),(1291,118211057508499),(1292,133055269781590),(1293,19647258430258388293386262),(1295,14429937811),(1296,16980476085),(1298,7674633757516427788424),(1300,11437765008663691845682),(1301,132506722107441),(1302,1080943079768596527),(1303,136905573990505),(1304,2292179711696996176202508521848911),(1305,702645114417717281),(1306,968361341193633816),(1307,118211594215559),(1308,972895731106144403),(1309,105562780467247),(1310,139102785249468),(1311,123709622509772),(1312,7084401006900703273116),(1313,8302007728900538982550),(1314,132506252378321),(1316,15237406969485557424159),(1317,105563787100214),(1318,133052584837151),(1319,1121529912039489715),(1320,1008905284121591904),(1321,14094393501),(1323,123159598211216),(1324,10551803340134145040406),(1325,1042418959786412277015595376678),(1326,9150598488137598763160),(1327,136905573728361),(1328,15101141152),(1329,139104060383445),(1331,9335151485171711508636),(1332,1121515067961442473),(1334,133605160050838),(1335,1679514),(1336,16309199002),(1337,12986944727638752886809),(1339,136905573990569),(1340,118211594494102),(1342,106115087073334),(1344,1080982122229792827),(1345,26599578134303431016529942),(1346,16242098381),(1347,16309215434),(1348,6973675491067398676618),(1349,10551929440923711389721),(1350,123708817023121),(1351,127007620407462),(1352,134156727935186),(1353,11806479192865420607517),(1356,1139544312226742453),(1357,1544765462204956694),(1358,1121528813870252208),(1359,1544788004408262688),(1360,29319698144468883111936022),(1362,711654513233231905),(1363,16980394189),(1365,100949475365906288218857546),(1366,1292563883072307222),(1367,13577312604388730871887),(1368,26599578080272879938953242),(1369,623993417178057513059625566343),(1370,12987052816778052313120),(1372,1396207697464320050),(1373,1121498023584948377),(1374,10551929453568162258970),(1375,55616491349509745386070151),(1376,139104933011692),(1377,9150679567226287751366),(1378,1139543210836107409),(1379,112163609108627),(1380,133605831123122),(1381,3514711),(1382,1116998272919207993),(1383,123708548259985),(1384,1080963972637270070),(1385,123617277192009961460531234),(1386,14228742344),(1387,116009685147786),(1388,76472122120488911333630093),(1389,139104395894938),(1390,36574286084320138514137113),(1391,8560329705972183711912),(1392,118761685926023),(1393,96718234826095207838384153),(1394,1720525),(1395,819750794995089425),(1396,133606166577322),(1397,1035946675981140168),(1400,102266796220470),(1402,1121529911972389045),(1403,138549068783646),(1404,100059182391327),(1405,9298276039463033012434),(1406,9298167906338033598497),(1407,123709018054801),(1408,500916249596007452038377671161135122415682),(1409,819750794995089439),(1410,123615100291544634567647238),(1411,124258371199115),(1412,11806479223652350337056),(1413,1121530461929537689),(1414,108208048433055081740124230),(1416,123708816728209),(1417,1445722007819452472),(1418,299615645461891771489036132384),(1419,596758433233301074223644999712),(1420,123709286514833),(1421,117269494144196338226946082),(1422,132506251952281),(1423,86749762154834878104272928),(1424,1261651),(1425,679963),(1426,9187573050975660474542),(1429,819734302320672799),(1431,9298253519815964197066),(1433,819754099772031030),(1434,123709286506641),(1435,103674723629439686550159392),(1436,1121528814004502732),(1437,13557522591),(1439,5132066197314019215469570044534936),(1440,14362001441),(1441,819698566514982929),(1442,7121262966551994310710),(1443,8338851670303486361755),(1444,123709554925713),(1446,16980517045),(1447,1139547061408858324),(1449,1139547611298726069),(1451,13098692538595090726982),(1452,1589819052812550214),(1453,65289853522512868277403784),(1454,133606166700245),(1455,972895731106177177),(1456,139104060186781),(1457,14094147731),(1458,14027432106),(1459,1139547061408858329),(1460,68009161628213052516597791),(1461,1085494518957547718),(1462,1094507216106086601),(1463,1040450275608436886),(1464,132506990485703),(1465,132506990485680),(1466,100059853537310),(1467,9298276039463368556754),(1468,133606166577325),(1469,7121294492848293650486),(1470,12953460790),(1471,1139544311555596466),(1473,16617053865335653605904364094353457158),(1474,1654931),(1475,123709554942097),(1476,7261830577983853547571568783458310),(1477,8296332496021207130562548075782162),(1478,103375628089503363965288518),(1479,87971601817750),(1481,106115086336030),(1482,1302667),(1483,1286283),(1484,1044962122311344342),(1485,131952066560054),(1486,10604380207),(1487,16175087821),(1488,16979992749),(1489,968389381894381703),(1490,12323911273100780077126),(1491,136903761952921),(1493,127243907148985244444270679),(1494,1013428127618662560),(1495,1094501717608415436),(1496,851282595832750218),(1497,1094492920508293259),(1499,1851531),(1500,65288783476248604570755208),(1503,1139543210836074669),(1504,16980074669),(1505,139104932552885),(1507,837756402579759239),(1508,711654512695975969),(1509,1072108970797933207916078432278),(1510,972895730300936330),(1511,571996609764109550677863374870),(1512,1008921229120831632),(1513,98416425255046),(1515,8966135548799832473746),(1516,133605831139506),(1517,8966135551548611543186),(1518,3367548648892260790728930442054176270729756678),(1519,8523413684433464967302),(1520,720663362091008139),(1521,1040450824424702118),(1523,128107534688406),(1525,13557293213),(1527,123155973406774),(1528,8486511180284925698087),(1529,133604354621594),(1530,139102516641946),(1531,1121528813870399654),(1532,1013424279059169433),(1533,12550004767),(1534,1139547611231699126),(1535,16980541645),(1536,15168282794),(1538,123155906297903),(1539,16912072763),(1540,12617969311018801094687),(1541,138551350526011),(1542,1134986279256858705),(1543,837756402579128347),(1544,12987070831177165439005),(1545,132506319282349),(1547,105563719991343),(1549,837768498281513018),(1550,810742502202261534),(1551,864790096045736000),(1552,123709554942109),(1553,133606166544550),(1554,1581102),(1555,133606233923750),(1556,1589895470011703334),(1557,139103388934314),(1558,139103388950701),(1559,9187577553474769576146),(1560,62871706577759590912499848),(1561,139104396050608),(1562,8301958174457740894356),(1563,8966153565944704819334),(1564,1139547611231781052),(1565,819711762869313590),(1566,53199082463666751790989448),(1567,65289927304997658451706002),(1569,123709286916241),(1570,108202698242195238399959087),(1571,8892141388779454971934),(1572,132506319184045),(1573,26296534923593984359268377),(1575,12987016787981905813536),(1576,13577348635934797389872),(1577,111225640025577860217970735),(1578,8892141388778314014750),(1580,76473265818621481326051484),(1581,1121528814205984944),(1582,72846488535419628268413101),(1583,133053390503966),(1584,136904768463029),(1585,945858186933665938),(1586,64987622063119905343111321),(1587,132506252411092),(1588,139104597450940),(1589,139104932790453),(1590,1135033558256771143),(1591,8892141388778313211934),(1592,133606166700233),(1593,123709018071185),(1594,1008925627905581208),(1595,7084252339176946802713),(1596,1121523315976298665),(1597,9150666051479267508390),(1598,7121168378859754864656),(1600,8892267487368991449233),(1601,1062973769357050028),(1602,1080969475833340078),(1604,9150296691430516383774),(1605,1135039057291722886),(1608,1116991675178483832),(1609,6715326496793754263686),(1611,9335169527061702738093),(1612,124806650757288),(1613,98967590600871),(1615,133605160050823),(1616,123615100178952994481725446),(1617,13557522589),(1618,136903225057464),(1619,8523413693229625057414),(1620,13208413754460270772262),(1621,1035914781552861214),(1622,127004197232670),(1623,4464580488031405129753),(1624,1121521114201645228),(1625,6641602578040122064974),(1626,98967590600782),(1627,1035927975088218151),(1628,34154552728566677006180377),(1629,75264524642109965081100456),(1630,1139547611231748280),(1631,9150620988537844391975),(1632,16309215386),(1633,133605092892873),(1634,11437373169657520111647),(1635,1085495067505139857),(1636,139103389049005),(1637,123151745146911),(1638,11806425149670160719904),(1640,11437247068317056942099),(1641,8855301948225745174700),(1642,8486213926217247629345),(1643,1121498023584800846),(1644,279794095952431733781381193750),(1645,9150688561780017922200),(1646,15975317252734481530905),(1647,122408351372412926619615298),(1649,100066161770543),(1650,131953677172766),(1651,91284893901607603404111910),(1652,123315045737123898500644930),(1653,1040455772965273766),(1654,138551351525440),(1655,12987016787981637378080),(1657,1121529913381609641),(1659,1085497267669303441),(1660,15839371434),(1661,16174915754),(1663,123705595469969),(1664,132506251927705),(1665,1085466478256726161),(1666,1396207697397170198),(1667,9150404794861318774800),(1669,1022632166377712273343293677590),(1670,15839084683),(1671,1139543212379472041),(1672,711649014735487023),(1673,1139543212379414673),(1674,139104933011644),(1675,139104395681965),(1676,16980517052),(1677,13758849181),(1678,123314123386407213708361757),(1680,151046518514938761147261861910),(1681,9664061471),(1683,102265185058863),(1684,7084274891265917059119),(1685,1121528813870317752),(1686,7674768860558251925640),(1687,240186664156269352916145717279),(1688,37783396393906147640672288),(1689,9334831712004035788945),(1690,138554572750960),(1691,684613669787197518),(1692,7859033637662647066764),(1693,9334867740801054752921),(1694,6862891440529069260833),(1695,1139547611231264925),(1696,65288783476248604570755222),(1699,886434588447054839993682411584),(1700,931005871429744064899861381174),(1701,1121529912375025817),(1702,68623707732133345900019043124610875426),(1703,113643491624268673533354039),(1704,13208332681419566997542),(1706,65289853400915678606860424),(1707,810742502202245148),(1708,1139543762806513837),(1709,9187311809207024689182),(1710,1008911880116879393),(1711,41210449345230768672792641907717226632),(1712,282280252785984991811395010566),(1713,11142342363015744405542),(1714,62871669612204502599942280),(1715,105565599457344),(1716,98967926169768),(1717,6862891410292029530143),(1718,5608458783280471924752),(1719,1035914782559559727),(1720,702614873418506271),(1721,1035907085978165295),(1722,931005871798895159290219675704),(1723,1139535513248047272),(1725,131951999451183),(1726,1135009372759752872),(1728,16913416378),(1730,103375628089502813068115986),(1731,711652310518341665),(1732,711654513232846881),(1734,9187564043226314383574),(1735,123709554942105),(1737,105557411618847),(1738,869295894763380881),(1739,11843318655411645177888),(1740,102262299287583),(1741,9335137993064527020204),(1742,6862900449926139076635),(1743,138555109081147),(1744,138555109621880),(1746,534854175943384603354314457224),(1749,136349106503711),(1751,133605092483211),(1753,133053390389264),(1754,102264782872600),(1755,133053390454808),(1756,9150548933144977547322),(1757,1089973376486047912),(1758,8855148809893817745441),(1762,188030850195478),(1763,1499182),(1765,1035907085978165279),(1766,1094501168389480648),(1767,126454441230383),(1769,126456320385126),(1770,133056343523430),(1771,133055940870240),(1772,131953878524016),(1773,133057014612080),(1774,9150666047630171045977),(1775,136351925076083),(1777,9150593984536695742522),(1778,837748700830187551),(1779,102264245534751),(1781,1720459),(1785,68008940267284168001929247),(1787,1008911879311573025),(1788,864778000343957537),(1789,9298023790048297885727),(1791,9187573055923462799541),(1792,75264524538501884481355806),(1793,12952657951),(1794,123158255108127),(1796,12281569311),(1797,864777999538044961),(1799,1008911880251736097),(1801,139104395796656),(1802,1080950778497736734),(1803,11806425149670160793647),(1804,4381461043096104420541146531512456),(1805,96723215973969593341706272),(1806,8892168412026620747834),(1808,15827815375333176762400),(1809,8855473083357954695207),(1810,72844643617810174343331871),(1811,12550848566),(1813,8855446047466539458593),(1815,8264961087019841667105),(1816,1121528814205796521),(1819,1531950),(1823,11806740428032691372064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742ea83ed18bd 0x1d240b386fb1342 0x33bc070834d0eaa 0x375c44a8db70e6e) (w 0x25bc3f58ba71432 0x3604443891b094e 0x2444028867509f6 0xf8462f4167922e)) (q (w 0x2e5c01845d580fe 0x2ec42e640319b02 0x245e22c85e10d22 0x59c1ef85d50039) (w 0xf7c48b41679272 0x1734537891b00a6 0x175622c8d810bc2 0x3604323816716a5))) (q (q (w 0x178c481866a8c8f 0x106c34386450aea 0xc42ea81671b02 0x36046158dba922f) (w 0x2546d9491b8ae6 0x35a4142891f80e2 0x24e4616801d1236 0x11442db85731b76)) (q (w 0x360448b85ad0892 0x178c3e545b78c8e 0x1f2e6c086471b76 0x2e84348828f123d) (w 0x11146c085e3051f 0x24e42ea8687087e 0x36043238dbb0bc6 0x6640998378922f)))) (q (q (q (w 0x1a446318543079a 0x1c01284c101a2 0x164c1188021179a 0xc40b3801d122e) (w 0x175434384170b6e 0x178c3e585cd08b6 0x866c086471b76 0xfec6eb816b189d)) (q (w 0x1d546d987050406 0x2f2c03786c91322 0x2f3450c80ed198a 0x8c60d28593042a) (w 0x36cc48682031bad 0x3b45e5806f0e5e 0x8c420e84291432 0x317c1bc8887034a))) (q (q (w 0x1fbc01083ed07be 0xc40b380510cea 0x175434385b71bb6 0x173449c845b08aa) (w 0x191c6dd85e30f96 0x24e2010c9111b02 0x15cc616801d051e 0x1a1c0108445087e)) (q (w 0x36043238dbb0bc6 0x4041bc42318baa 0x12ec3488209079a 0x375a147c4f709e6) (w 0x115455584770b3a 0x22aa1bcc9390846 0x36dc182837512a6 0xcb44c780e10c2e))))) (q (q (q (q (w 0x1c3c37d87610662 0x28641bc872f0e52 0x7410c8231051e 0x842b98dd5185a) (w 0x16dc6ed81671222 0x1f2c2e6893908b6 0x36043238dbb0bc6 0xfac1b04021868a)) (q (w 0x841f4801d1272 0x862db81670cde 0x14c0b283ed04e1 0x8c62e28b850a8a) (w 0xa9400e80671271 0xaec3bc40679b02 0x158c24c84791b66 0x34f2033c0671bae))) (q (q (w 0xa3e01883050cea 0x1a442e9823100cd 0x91c1a281671bb6 0x240c2ba841b049a) (w 0x17546c08031041a 0xddc1b987c9051e 0x59c2db866f0042 0x2dcc52086908043)) (q (w 0x8420985db0d0e 0x36042ea80310c8e 0x19e57888848043 0x1bc00e83ed0455) (w 0x1f04467816780e2 0x126c6638d7c8463 0xa3e2d8841705fe 0x19cc3d681671115)))) (q (q (q (w 0x1f1c3c542318462 0x1d7c16e42ff864e 0xc161078c610b76 0x1fe445181bb0f6d) (w 0x113436b41bd837a 0x1f9433987ce86c3 0x104e1f5822a86f3 0x1f04214c6730f59)) (q (w 0x126e1f589b68933 0x22422bac3e9003a 0xc9a2c9c8f10ce6 0x16de2b685710b02) (w 0xde439b81c51815 0x3d607a88a88c8f 0x1f1c1278523120d 0x148e010841d1256))) (q (q (w 0x222a343c45b1765 0x120c69a4737980e 0x1e2e4b7866e8ef3 0x28dc2c387c7049d) (w 0x156a3dbc327042a 0xf8411547c996b2 0x22ae1ba83788f97 0xdd41bc81ad0f95)) (q (w 0x53c090819c8f97 0x60c144811891e3 0x53c01e805f11e2 0xdbc11587c110a6) (w 0x191c0d981c706ee 0x1bfc0cf87cb115e 0x1f1c483824e8f97 0x22ac4434853883a)))))) (q (q (q (q (q (w 0x199a455c1b3035a 0x842d8828f0c7a 0x22ac0d98c0a91e3 0xda403380ed1506) (w 0x36543e0490386ea 0x1eb2483c8af15fa 0x19cc44387ef1b2a 0x69c0d981b1120e)) (q (w 0x1392483c18f0dfe 0x15843a489a10f8e 0x19402e8164922f 0x241c48b847908ea) (w 0x2de437f818f1206 0x12945c285e50042 0x11642a2813d0a82 0xa1467d82a280bb))) (q (q (w 0x116423c847500c6 0xf840de40638bca 0xe144af4065805e 0x8643f788030ffa) (w 0x19c0df83151452 0xdd41b487db037a 0x19409883450cca 0x15840cf83ed003a)) (q (w 0x1d0c4d086fb0e92 0x18c3e384e50f92 0x574068820901f2 0x129402e822b029e) (w 0x13ec2a08b850a8a 0x1bfc293824f0a5a 0x845bc83270a66 0x303202ecba708b2)))) (q (q (q (w 0x120c48b40638852 0x33ec1ef8d35046a 0x2e5c136815d0e6e 0x15142a084a5049e) (w 0x35f40108cf308b2 0xf7c160895880cb 0x84c17f859704ae 0x1584390871107da)) (q (w 0x26844c18749174a 0x1cdc3e388cb0e7e 0xd411183270dfe 0x12941bb845d0c1a) (w 0x8467984590a82 0xc5616185b2846b 0x11e439b84831a6a 0x93c0328207046a))) (q (q (w 0x11645c28d7d0dfe 0x8d62ee8e3080cb 0x26dc0cf814f0225 0x120c4d087490ac2) (w 0x2ba419387371196 0x1164127800504e2 0x5744db4113803a 0x8d469a8113040e)) (q (w 0x15145c283770042 0x7422c8541094a 0x8d652f82fe8227 0x44c23785190b99) (w 0x1746be854500ca 0x14cc37f852709f6 0x2e7a02ecba708b2 0x19a42cb85bb0b6e))))) (q (q (q (q (w 0x1f1c465873f128e 0x8431e820f064e 0x1cdc22c8541094a 0x18943a98a4e80cb) (w 0x18f429a80650ae2 0x1741b785410042 0x116427d8527049e 0x18f42a3405d974e)) (q (w 0x67c61a8df880cb 0xfb4089c22b1562 0x251c033898f003a 0xdb439f8cb1063e) (w 0x165c465866918c2 0x15c417f83270f8e 0x4f425280650ada 0x116429c854515ca))) (q (q (w 0x18f427d84150832 0x17427082110e6e 0x1abc3b642718042 0x107c242802d047a) (w 0x191c6778561023a 0x86c334836d068a 0x16dc2c38597042e 0x268435d89470e92)) (q (w 0x3841ae87430e7e 0xde427d85930ca6 0x1f1c19387370c7a 0x1bfc02e84e1175e) (w 0x1942b6827112de 0x129411a402d8042 0xb40338af51962 0x18f427d80650ada)))) (q (q (q (w 0x841088271175e 0x126c033402d89c2 0x98c2b6801d131e 0x116439b86cf11ca) (w 0x225c666411d841a 0x53c51d87a3036e 0x1cdc0b389b7166a 0x251c016811c846b)) (q (w 0x129419388cb0e7e 0x1cdc27d896f15ca 0x8d40e986f0823b 0x11e42b489b700fe) (w 0x1d6c69a8717174a 0x263c2b68213173e 0x155c39b80210c1a 0x44a0e9c45d14de))) (q (q (w 0x741ef83ed07ae 0x33c09e837903a6 0x1c3c2948a6f017a 0x1cfc4a389830e86) (w 0x25bc57284a51196 0xb402e873709f6 0x2f42ba8066817b 0x2f619387c7023a)) (q (w 0x15c45a38c7911c9 0x25bc5378459017a 0xbf205ec02d0042 0xb42a180bb07d2) (w 0x14e426c84b50c4e 0x8402e84e1017a 0x218c1f582fc819f 0x33c00e807f0456))))))) (q (q (q (q (q (q (w 0x14e425a84d90c4e 0x138439b802d017a 0x270a05ec02100ba 0x2f5c1ae82190ada) (w 0x150c0ad83eb00ce 0x1fc115844d0a46 0x14bc37f8c71064e 0xde40108737017a)) (q (w 0xa3c03140cf80ba 0x260c3748aab1a6a 0x18e39b88cb0e7e 0x34d4677819f1ac9) (w 0x53c0ae8499051e 0x1c403184550a8a 0x129446589a10e92 0x13ec03f822b019e))) (q (q (w 0x113c20a8737005a 0x148c29786ff088e 0x2f46388327089a 0x1e9c11540638042) (w 0xde424183ed019f 0x148c29786ff0e6e 0x7405e805d089a 0xafc6be405d80c6)) (q (w 0x17469a83150c12 0x11342238063003a 0x2a1a016c02d017a 0x84016824f099e) (w 0x2d40ff862a805b 0x116c27a854317a6 0x17654384b915c2 0x18e14781670931)))) (q (q (q (w 0x1f2c37f86731155 0x318c0878abd0256 0xcf40cd80670456 0xb402e824f0cde) (w 0x253c2a1813d0042 0x114c23c84770e5e 0x9c016885308aa 0x106c22d81ff003e)) (q (w 0x15c4313863b08b2 0x2aaa05ec7370042 0x158c3b286ff0e5a 0x43e2cb84490b6e) (w 0x93c0318d35017a 0xc9c39b845500ba 0x18f4016857110a6 0x84313863b0836))) (q (q (w 0x43c12740bd88b2 0xc9c39b845500ba 0x106c016857110a6 0x43e22c80210c76) (w 0x35f455e82bd12b1 0xfb415283770456 0xd7400e837907be 0xb402e824f0432)) (q (w 0xde2089c6ff0042 0x19c1b483eb019e 0x1d843db85870226 0x1cbc394894f1336) (w 0x158c37f84831556 0x1cdc22a805d049e 0x214c1938543027a 0xb4010866f0c7a))))) (q (q (q (q (w 0x1d843db802a819f 0x112c21f84770e52 0x1cdc22a80cf08f2 0x18ec20d802d10a6) (w 0x4e2067c4590042 0x33a08ec03702e2 0x7fc2e3856d021e 0x84313857108b6)) (q (w 0x18c69a40bd817a 0x18ec31e841b017a 0x8439b84590c4e 0xde4323871880c7) (w 0x187419a866a817b 0x18e016802100c6 0x126437f88f10ef1 0x11dc23c81670ac6))) (q (q (w 0x33e39b8455005a 0x1bfc39b84550179 0x3fc1b4811c817b 0x23c469a40ff82e6) (w 0x2f424284830932 0xb402e824f0dfe 0xaa05ec7370042 0x10fc65280b7066e)) (q (w 0xb405e85630896 0x16b429140bd87ba 0xb402e824f0f8e 0x3fc05e810f8042) (w 0x2f5c20d863d03fa 0x18c3cf86230c56 0x116c22c8021005a 0x310c24c40638a86)))) (q (q (q (w 0x1e1437f806f0ac6 0x1cdc02e824f06f2 0x18ec0ad822b027a 0x15c442980bb0c4e) (w 0xb42a1806310d6 0xda426d40bd8042 0x2bc05a802d017a 0x2ec313863b0836)) (q (w 0x1164010854300c6 0x159c089813481ff 0x2af42c3819f042a 0x1ca44a7899b0ec2) (w 0x2d409e80cf0e5e 0x18f42e3856d015e 0x21ac2b88853064e 0x2ec313863b0836))) (q (q (w 0x8ac07f806708b2 0x93c2a1806302b6 0x2f4010802d00ba 0x36c209806680c7) (w 0x1ca44cd84eb01c2 0xb402e824f019e 0x12d420d810f094a 0xde422c802100c6)) (q (w 0xc9c2cb87f6815f 0xda441c866f0606 0x311419340bd805a 0x17412785970b5a) (w 0x358207fc021005a 0x263c089c1f7081e 0x3fc5928327023b 0x3bc11583ed003a)))))) (q (q (q (q (q (w 0x2f403380ed01ce 0x266c3b084eb01a6 0x43c05780cf0e52 0x18c25284b50836) (w 0xb402e824f0c1a 0x18e39b84590042 0x8425a841b168e 0x1cdc3238cee815f)) (q (w 0x34d4057829712ee 0x251c3a485b7173e 0x139420d873f1342 0x4f425284b50f0a) (w 0x141403185450a82 0xb402e824f0dfe 0x2be2cb83790042 0x84c230898316ad))) (q (q (w 0xbfc51886e90e7e 0x120c2a084a509ca 0x16c41938d350e6e 0x18342cb80af0b5a) (w 0x93c37f850500c6 0xde4010802d00ba 0x1fbc3398802815f 0x303447888fe817b)) (q (w 0x1584016873719de 0x1d2405e81b91822 0x139411589a1029e 0x150409e84a50f0a) (w 0x93c28280630a8a 0x33e010802d00ba 0x199c2ee863b0835 0x11e42418d350c06)))) (q (q (q (w 0x2a7a07fc02d0042 0x129405e84e50372 0x8ac2a28541029e 0x1cda087c5050f4e) (w 0x2bc067810f01fe 0xb402e824f0dfe 0x2be1bc80630042 0x150425a8c430461)) (q (w 0x8401680af0ac6 0x8b40fd40af80c6 0x2cbc5038b470b2a 0x15c449585a715d2) (w 0x15145c28853019f 0x2bc20e806301ff 0x3fa057c021005a 0x18c010802d083a))) (q (q (w 0x43e1058d7c81ff 0x35f431e83190c49 0x31e40118027026e 0x281c06f81fb1576) (w 0x15c45bc8ae9019e 0x1514057802d0042 0x17ba011c063170a 0x9e1438abb0b36)) (q (w 0x17421884150b92 0x18c2a080af005a 0x19b2067c0230042 0x846be85bb0c7a) (w 0x289424c4137805a 0xd4240822b00de 0x2e7c23981370446 0x9c55d841508de))))) (q (q (q (q (w 0x33c2e480df050e 0x18c2a080af005a 0x29da013c0230e6e 0xb43354035805a) (w 0x8403185410c36 0xbc0e78090819f 0x744db80710932 0x2aec6b48263050a)) (q (w 0x186c01a80cf06de 0x15040578021004e 0x4ca013c73700c6 0x1e2201ac02f039e) (w 0x4de23b845f0816 0x140427e84850abe 0x12646c786ff037a 0x8ac0a780d1006a))) (q (q (w 0x139427580d301da 0x164c3968acb12fa 0x3fc016805d049e 0x12d42528b850a8a) (w 0x1cdc01080630a82 0xda4033837506de 0x28bc2db40d1815e 0xb406780d10eca)) (q (w 0x18c2a0861b01fe 0x18c01385d10042 0x81c104810e804f 0x9e0318b85004e) (w 0x2bc0168d4b0041 0x1514583802681a3 0x9dc15240ff80c6 0xda411b89b7003a)))) (q (q (q (w 0x34400680ff019e 0x5740028023015e 0x18c2a2802700a6 0x174430d8a76801b) (w 0x15040138053001a 0x18c010802d0a8a 0x8e03288e4801b 0x1d0c3e28cdd102d)) (q (w 0x12942738a8308ce 0x15040c5878d027a 0x2ff42e08beb0a8a 0xd141b9836707aa) (w 0x83c68a839f104a 0x93c4b78ba709f6 0x2b042f08a77094e 0x9e00680210c72))) (q (q (w 0x170420d84d30a81 0x9c65e8b3f089a 0x29dc5d384a712de 0x3456085e10c72) (w 0xd8418240278042 0x9c4d8831d18c2 0x20945608d150bb6 0x2402006c021001a)) (q (w 0x139c2728c091876 0x33a2010c4e51956 0x9e2ae856108fe 0xb63e2835b1041) (w 0x93a029c1e90f69 0x18e27d8503193e 0x1961dd83c51bf1 0x102057c15912d9)))))))) (q (q (q (q (q (q (q (w 0xbc08c4041818a 0x310c24e825e819f 0x3465888bad147e 0x198207fc6751019) (w 0x22b2087c42301da 0x59e45488a71396 0x5c609c831f0265 0x29da0b9c6a91969)) (q (w 0xe9444f41b98c72 0x23ec55841d38fea 0x176c3bd85b48447 0x21c40d787aa845b) (w 0x8d60dc89b08463 0x8de40e81a50ff9 0x1f1211ec2b30bf1 0x227a12fc8210a12))) (q (q (w 0x80c47342638876 0x6ec0df87e30f7e 0x71c3df4271836e 0x1c61b427791ce) (w 0x2c6c360869c850b 0x3342143c3470696 0x1cc46c7428f81ce 0x6e418e89b0857b)) (q (w 0x21aa181cd150dae 0x146c27a43058ae2 0x6fc3e843158962 0x1fe218cc7c30fb2) (w 0x242c3f5431f836e 0x1c1c14082d4866f 0xcf630d8a1285ab 0x32ea181c8250605)))) (q (q (q (w 0x9165fb8c5b048a 0x22a43dd81af1039 0x8c6118880a86c3 0xd9e3d78d010e9d) (w 0x6ac0d78d010f41 0x31c420d436786ce 0x2f442a0436996ba 0x6721b6ccc30972)) (q (w 0x134c099437381f2 0x23dc2c888e086eb 0x6ac41043bb91aa 0x135c1ba44138fc6) (w 0x1056159885686eb 0xd6c2848b1312a5 0xbde17b8adc8853 0x15aa218c9a109c9))) (q (q (w 0x14842f3819f0926 0x31ea21dce0f1bf2 0x16fa225c58f04a6 0x254a12ac45104aa) (w 0x13c45eb444d9b2e 0x32645fb444f97be 0x72c5f044539936 0x1f6465788e688c3)) (q (w 0x784068446790f2 0x1461f2805081a3 0x2ab2239c5031821 0x11d606c896506a6) (w 0x12062b38a8d12dd 0x126e211850309d1 0xb5616a8bbf192d 0x1b42027ca4d009d))))) (q (q (q (q (w 0x14402744cf88ca 0x1461a98330809f 0x2a21a1c5090685 0x169c25540a9808e) (w 0x422b428d851a 0x1b5438f84270036 0x1544580883b0f12 0x15842af8ab50a16)) (q (w 0x1c344dc89d912fa 0x624187050e16 0x6e1ee83e910b1 0x77a213c51d1b99) (w 0x145c28e84270d66 0x15c45cf41df8a3e 0x101470d87d0884f 0x36d40cf82a707c6))) (q (q (w 0x18bc32b87910e1e 0x109c02786b30fca 0x1f8c28e84fb100e 0x181c2fe85970a3e) (w 0x145c5228a3f0bba 0x13b45bb440583be 0x147c33c81db1586 0x10140ef85170a3a)) (q (w 0x76c18987e483b7 0x1e8403887d483b7 0x77e42181db170e 0xfd632c83f50bf5) (w 0x76e6db81db00b9 0x76c3e28bfb0fa9 0x19d402741db83be 0x1d14531853a83bf)))) (q (q (q (w 0x2e7c5d744058bb6 0x308c02744278ae2 0x446088846089b7 0x13a28ccd15009d) (w 0xcf4641451d97fa 0xde40af85db0a86 0x361c0a783ed0062 0x1f7456b8c22867b)) (q (w 0x1ba420e8423033a 0x150c1838455094a 0x894018800d17d6 0x53c1f3833d0fbe) (w 0xc641f587d70222 0x1ad43ec8d8707e2 0x672088c7d5033e 0x53c0888b97146a))) (q (q (w 0x67c1f88d870632 0xf6c1bc41118fb2 0x21945ed85c116c2 0x1f3c0ef83db07ba) (w 0x2a1c6db41df87b6 0xc1e5ec804e844b 0x77e1ed81df0449 0x1daa112c36900b9)) (q (w 0x1f441f087c503be 0x166423341df8222 0x239c5f888e111c6 0xcf634485668633) (w 0x1e34233c0d903b5 0xfde1e783f68a3f 0x13a291c3db1905 0x119c2ff452992e6)))))) (q (q (q (q (q (w 0x14be0f180ae88cf 0x159a142c285009d 0x17ac70745358a42 0x16fc129813a8a73) (w 0x217444f425384aa 0x144e2898d848a8f 0x1e822a8c1110fa1 0x1f122bac7a50356)) (q (w 0x7062ba81c1035e 0x2a422bacd471151 0x13a2c7cb770c86 0x18b46344595936a) (w 0x143e28788208b37 0x13a25cc4b9009d 0x190402742f385e6 0x16c6312804e8b4f))) (q (q (w 0x13a2d9c627009d 0x15c402745b58c52 0x16de306864e8ae3 0x13a2ddc621009d) (w 0x183418045c78c36 0x172631c804e8603 0x13a2f2c63f009d 0x12d402744b18962)) (q (w 0x130630684c0896b 0x13a25fc4bf009d 0x18ec02744bd897a 0x15ce30685728bf3) (w 0x13a2feca71009d 0x2b0402745ff95f6 0x186e3bd804e8c07 0x2d3a30ecb77009d)))) (q (q (q (w 0x2db402746218c1a 0x1896495804e8c47 0x13a313cac9009d 0x18cc02746298f52) (w 0x18ce3068a848c57 0x2d9a31cc60d0d65 0x1834485463b8c1a 0x18fe561804e8c7b)) (q (w 0x13a320c60d13dd 0xe44027464396ba 0x191e432804e8723 0x13a327cbdb009d) (w 0x2cbc02740438086 0x19665f9804e8ca7 0x13a332cbaf009d 0x26cc02746518ca2))) (q (q (w 0x19a664f804e8ccf 0x325a336c793009d 0x30e402746898c1a 0xd061a0804e8d53) (w 0x1932357cb7f009d 0x2f5c027464d8c1a 0x15e02b804e8d67 0x13a35accc1009d)) (q (w 0x262402746c19986 0x1b4630687b48d9f 0x13a36ac75f009d 0x2a4402742dd85ba) (w 0x1ba63068d808daf 0x3562378cdcd009d 0x36bc02747178c1a 0x1c7e3068dd68e33))))) (q (q (q (q (w 0x13a3a2c877009d 0x183424540c18182 0x15362a6804e8917 0x13a3a7c86b009d) (w 0x34fc0274753950e 0x1de66ff804e8ebf 0x13a3bdca5b009d 0x309c02740818102)) (q (w 0x187e30f804e8f0b 0x13a059c60d0165 0x1e7c027457b8af6 0x175630685d48f13) (w 0x14a3c9c825009d 0x8d402740538c1a 0x17602e804e846b 0x13a116c22d009d))) (q (q (w 0x22ec02743c98792 0x1e8630689108f3f 0xc20dcc1b9009d 0x18c02740318c1a) (w 0x1a1e343804e80c7 0x13a17dc2fb009d 0x1bd402740238046 0xc16182804e8deb)) (q (w 0xb521b4c369009d 0x113c02742d58c1a 0xc0e181804e889f 0x13a3d1ca6d009d) (w 0xdb40274315862a 0x2fe30680be86db 0x13a19bc60d066d 0x109c027425d84ba)))) (q (q (q (w 0x896112804e884f 0x13a306ca99009d 0x163c02747a79a96 0x163e68387ae809f) (w 0xd8a2cdc39f0b35 0x33e23d4c3cf11a2 0x389c3d047b58bc2 0x1f0e10187aa8f6f)) (q (w 0x75e0eb81d11599 0x25b23e4cb7d080d 0x2423e5c1cd029e 0xe9410047d78302) (w 0x1d4c3f689a9037e 0x17ea100c55717d6 0x2aac2cc89b90eea 0x1b0431280b110fa))) (q (q (w 0x127c43a82d7087e 0x11e443f845508d2 0xacc44182010aae 0x21c4437800d0f42) (w 0x11e443f83e107ce 0x145c3f5849e8403 0x1b04234841b00ba 0x7145ba42d78ea6)) (q (w 0x6845ba4517835a 0x21e2360c7ed036e 0x6fc0dd87c38f86 0x69c0d187c28fb3) (w 0x1f663ec88711726 0x674049805901f5 0x2d1409381188fb7 0x1f241b587a906c6))))))) (q (q (q (q (q (q (w 0x67c7178871079e 0x80442a47a98406 0x1254101887907da 0x93409842018196) (w 0xf441e980fb1666 0x244100818d0c1e 0x5ec51e80348403 0x3ec0ce814b02ee)) (q (w 0x198a100c20100b2 0xd4098868f049a 0x52c0bb817b01f6 0x26404987db00b2) (w 0x2cca100c20107c2 0xec0a58d331a76 0x67c3d48201005e 0x8043ec87ec8403))) (q (q (w 0x80436087cc8403 0x7143e588788cc7 0x8043e683e110e2 0xfdc43846c18cc6) (w 0x202c0d681ab10f2 0x8043e686630d82 0x4a461a4201833e 0x21e42b387c90e62)) (q (w 0x6a40d883cf0f9a 0x1eac0cf880b0462 0xfb457343f78402 0x8043d583f710ea) (w 0x68c0dd8b7487ef 0x8043d583f70fda 0xfde59d80668403 0x69c0d187c30f99)))) (q (q (q (w 0x1fb41f0880b0342 0x6dc10187cc8cc7 0x6fc43c81bb0f56 0x6ee3f6866310e2) (w 0x3ec7178b7d10e1 0x21c2331c19f0262 0x5dc5a287db1c5e 0x1645fc86630192)) (q (w 0x67c049809900c2 0xdcc71746638376 0x314203882b10e2 0x1640cf818102ee) (w 0x5ec2a141818376 0x38bc2698871080e 0x4c422380fb0836 0x11c40cf81810276))) (q (q (w 0x23604681bb00b2 0x2343988d551885 0x2360dd819f08e2 0x3ea0c0c3c71689) (w 0x21c4717860f8c1e 0x67c098808f0302 0xf9c03341818376 0x2d1443886c19c5e)) (q (w 0x24467f81810192 0x8040cf8663011a 0x2dec0c6408d8376 0x4a40dd819f06e2) (w 0x24c24a8cd28303 0xc7459946638122 0x27a404d818d049a 0x6ec0cf82211886))))) (q (q (q (q (w 0xa2404747a98832 0xfb404880930cc6 0x67c20c87a91c5e 0x21c404681290376) (w 0x4a639886c0811f 0x23e4388201011e 0x21c404780610251 0x602047c1bb0402)) (q (w 0x6ec047836300be 0xdcc415408f811a 0x3ec09980c502ee 0x6ec02c808f033e) (w 0x4a467f8e2e8253 0x6ec02f836310e2 0x9340484129811a 0x27a40c6831d1666))) (q (q (w 0x6060dd819f0442 0x724081828907ad 0x3ec0a6809107ce 0x67c1f881811c5e) (w 0x4a404781bb0402 0x242081c08d0242 0x67c1b58121968a 0x60408188708303)) (q (w 0x38ba046c129011a 0x4a40498c43171e 0x67c04681330196 0x21c2081c1bb011e) (w 0x2340b881030242 0x2360cf808f0252 0x183a047ccff0375 0x38bc0a5819d023e)))) (q (q (q (w 0x6ec0cf8b7b10e2 0x23c046803b005e 0x47c1a880fa8207 0x6ec0cf814b033a) (w 0x3ee081808d005e 0x3240938b45080d 0x101a08fc1bb033e 0x63402f808906c6)) (q (w 0x3ec7178871023e 0x67c046808f0206 0x23653e80898376 0x15a4295890f07ed) (w 0x8c40e388791b1e 0x8040cf808d10e2 0x202a044c0890f56 0x1f3443881ab0f96))) (q (q (w 0x19a046c1bb0112 0x6ec100808d0a5e 0x22428b87cc811b 0x294a044c08d10f2) (w 0x2365a48c4309a6 0x2b341fd89231a91 0xe7c1e7864310e2 0x21fc04680670dea)) (q (w 0xbbc044849d1886 0x1edc068822119fe 0x2360f085691692 0x2343d580711685) (w 0x11bc348408d90ea 0x275201cc3c50072 0x17a4348808f8512 0x17a434882830b2a)))))) (q (q (q (q (q (w 0x345c00640fb8f26 0x40c04786888207 0x17a462e408f81f6 0x40c3448289011e) (w 0xf0c1f7411f81f6 0xcac08f81030d12 0x377a08fc0fb0e2e 0x4d43758d671326)) (q (w 0x150c0cc819b067a 0xcac108837b023e 0xf0c1cf8717041a 0x135426e862d066e) (w 0x284c5b9863d0836 0x40c34482890bd2 0x19d43ff411f81f6 0x34f444341218656))) (q (q (w 0x7fc0cd8675006a 0x6f47078ac70a86 0x48408f819f067a 0x106c26e84d509e6) (w 0xcdc22d85891426 0x2dcc30285cd0b96 0xf4c1448283011e 0x40c31e86890786)) (q (w 0x23e2f480fb0e2e 0x3ee45682711001 0x223a081c2771159 0x47e44387ef037e) (w 0x24f2090cb7116d5 0x11045f14127869e 0x4d61f580888253 0x228a0a5c1c5063d)))) (q (q (q (w 0x52e2a8814b18ee 0x1c7a0c0cd89102d 0x1fba0c6c3db034e 0x6361ed818d0cea) (w 0x238445381bf0ff5 0x1c2c4ec85f68333 0x232a0cdcccd0566 0x26842418d4d0992)) (q (w 0x7263a786b48377 0x187c33642018c9e 0x1d4a118c201060e 0x2c0c43a427188b2) (w 0x12e44fe880b07ca 0x120c2de887e84ef 0x21e425389bb08f2 0x21d437884590b82))) (q (q (w 0x13e420e842b085e 0x115411884b90112 0x8c633484fb0ea6 0x33bc43f87eb00cd) (w 0x13ec3a9845910ea 0x318c04688790cd2 0x6543618749000e 0x22413b81091016)) (q (w 0x150c09e823101a6 0x136456a42318972 0x13e43d185b30882 0x8c441580b50176) (w 0x12e43a9854300aa 0x8c61018b2a80ab 0x12a413bc00d1351 0x2c404488731052))))) (q (q (q (q (w 0xa0e241855700aa 0x14743a489a90861 0x117c32984ad189e 0x1ce422b845d0822) (w 0x2e2c22a804b0e4a 0x2244398829121a 0x17c42ab80550162 0x33ba144c5710906)) (q (w 0xa244dc874904ee 0x154044828310fa 0x91c59942778aae 0x1de45fb828d1a56) (w 0x3940758b828507 0x106c36d888481d7 0x11e407584c30a96 0x15fc55a856108c6))) (q (q (w 0x224439882910f6 0x15c45cf80550162 0x186c090841a81d7 0xa262b88b9f0bb6) (w 0x17fc2cb84170ccd 0x1b5c31682890cae 0x268449084e5094a 0x26a407587490e9a)) (q (w 0x15c421382831106 0x3ae2ab80550162 0x232a141c56d1619 0x176c301428d898e) (w 0x1eac1628b0285df 0x12a423c84850e0e 0x21f403382ef1352 0x155c13b887f01d6)))) (q (q (q (w 0x39404488731052 0x21e2075c0550162 0x63c3c680eb0462 0x209c34a40eb80aa) (w 0x18b436b85b1097e 0x120c430886d0ba6 0x220c31f816910f2 0x22443f806705ba)) (q (w 0x15c4271818f0f1a 0x108c43e86250b2e 0x3ac20e80550162 0x1c6248bde82d3) (w 0x189c36b86b30636 0x2e7c2d4841b096a 0x136c312824b02d2 0x1074211887d0ae2))) (q (q (w 0x3ae02a80b101d6 0x230a0b4c79b1065 0xc8422942318ea2 0xb0c15f8d2b0e82) (w 0x9de1a783fa8497 0xafe0ad815d105d 0xbbe44b83a9115d 0x7ca18dc64b04ed)) (q (w 0x11e42fa41f384f2 0xc7e2908b5e863b 0x16643b786ad02f1 0xd461ef85228643) (w 0x19721b1c311107d 0x22a21bdc4e71346 0x237448243a98366 0xbbc44b888687a7))))))))) (q (q (q (q (q (q (q (q (w 0xf5e4d584e685df 0x7ee0fd81ff0ba1 0x2f7a1fbc3e51111 0x55c0c1441187da) (w 0x14607080508833 0x1c1a218cad307f5 0x11e44a18b4d188e 0x140c23985611046)) (q (w 0x22cc0768dc48883 0x115e1f3881088a7 0xfb4408445d80fe 0x11ce03787b088bf) (w 0xfda26ac153030d 0x5243a1894f14b2 0x1e0c239414981da 0x22cc09e85a488e7))) (q (q (w 0x1f4c1d9814904d6 0x79c1ca88bf113a 0x1824383819f03d6 0x1274162856919ee) (w 0x11cc3f9806f0f62 0x18b431786d683cf 0xe5445f8127095e 0x181c38388bd0b2e)) (q (w 0x31921d9ca9d0c12 0x1f4c1d98495095e 0xf7c44e83a504d6 0x50c16281a7031e) (w 0x22d43f983e51112 0x22cc03787b103ce 0x22d43f981a70292 0xf7c44e414983ce)))) (q (q (q (w 0xf94339888884d7 0x2d9409484a08767 0xb1414f82a10496 0x4a62ed8c5b0736) (w 0x92e13b839f1a31 0x165c1cf816d024d 0x49e2ed86051a32 0x49c14f80310b29)) (q (w 0xf7c44e8129117a 0xf941d988bf0bb6 0x9aa094c14903ce 0x79c45a81290366) (w 0x1fc45841299162 0x15c45cf82248293 0x5260a4885a82db 0x79e22b81298252))) (q (q (w 0xd04112cb9f0835 0xa7e0f385710c46 0x106c17e80bb0bf9 0x8440478b9f0ca2) (w 0xcac09082451906 0x20441f681e70ae2 0x274c21940bb8252 0x1944559860b17be)) (q (w 0x177c2ee85db0ae2 0x2b7c25a83948243 0x18a4090820f009e 0x2ec2ed85dd06d2) (w 0x4a4408832b07da 0x2ee33a829f0ae2 0x204405d83e71111 0x162c3d840bb8252))))) (q (q (q (q (w 0x160403784790b2e 0x1cfc4c1894708ee 0x102c20480ed1b8a 0x2ec45b88b3081e) (w 0x30cc1d988be8243 0x22c4090845e8253 0xb14522836c8243 0x4a42ed861b12d2)) (q (w 0xf944448673117e 0x79e2cb81298242 0x1974122c00d1179 0x1e5c48984fb0f0e) (w 0x79c25c81290b02 0x103c204812107ca 0xfdc33a80bb116e 0x4a633a88888243))) (q (q (w 0xa9c30289f51425 0x22f445f829d0bb6 0x22240068673070a 0x79c22e88b083cf) (w 0x244c3c386fb065a 0x103c2c387670d5a 0x48442d82190812 0x216a090c0bb116e)) (q (w 0x79e45883e508ba 0x9ac122c34f0489 0x1ec2135c1e70242 0x11dc23c8071158a) (w 0x22fc458840b0812 0x1cb41228673113a 0x216c10c85870eca 0x4840f3888904d6)))) (q (q (q (w 0x2ec45b840f0812 0x103c2048a028177 0xf9c0a488108243 0x1ec463988b48293) (w 0x11dc408807108f2 0x1cb40f3c07f121a 0x15c445b81210eca 0xcac20584090402)) (q (w 0x52405d88b910b6 0x4860a488890cea 0x20443e98d8f1169 0x114c1a184fb0a06) (w 0x22cc206840909ca 0x1cfc4c181e6848b 0x48400688bd048a 0x22e442d840b0812))) (q (q (w 0x48645881490176 0x2704122414987ca 0x102400688bd0e76 0x79e05d88b9081e) (w 0x172094c1490251 0x22d4135cae5147e 0x1d9425c872d121a 0x3445e873b03ce)) (q (w 0x102c20488890cea 0x2ec45c88b7081e 0x22d20a4c1491162 0x102448684770b3a) (w 0x1cfc4c188b10816 0x804553824506d2 0x3433988bd117e 0xcac2b883e51112)))))) (q (q (q (q (q (w 0x4a409080bb1172 0xf9410040bb8292 0xfa443941218ae2 0xfac40841298176) (w 0x2ec43988b100fe 0x1e2205dc12910b6 0x34042514129896a 0x298410180390ad2)) (q (w 0x8342df86668073 0x125430341498bde 0x91626c869283cf 0xa763ea87571181) (w 0xa7e1f48d990039 0x1a921cac9791045 0x310c2b2439b855a 0xfde1f286e88767))) (q (q (w 0x208c204c67112f1 0x7433886e907ce 0x12ec2a143f787ee 0x157430986f28817) (w 0xd4c06c81ad0e26 0x24241a48770881b 0x754000871e8693 0x1c46ec87ad12a6)) (q (w 0x2f9c00e8d6712d2 0xf840cf87ff12c2 0xfac20d810707da 0x19c42d28a6f033a) (w 0x346ef83f709c2 0x19d401887ef1122 0x15ca207c0bb07ce 0xfdc245833712a2)))) (q (q (q (w 0x44a94433801a 0x377c338871f023e 0x19d43f78891001a 0x2e1a229c0bb1ace) (w 0x10cc6ec84530626 0x7408380710f5a 0x278c1f683e10ffe 0x340c783f709c2)) (q (w 0xf9c20782bf0062 0x2e140b2440f8cea 0x349c00e44338a8a 0xa8404a44538cea) (w 0xa4c21580330056 0x27ac310882f12c2 0xfdc33a84af0976 0x2562ea8031001a))) (q (q (w 0x4f458f89651b69 0x13d42a184fb125a 0x41c03787ad012a 0x359c21d87ff0f42) (w 0x114c1ef83e90baa 0x20346ef80310fde 0x103c1fb8675001a 0xe3c0b7841a812b)) (q (w 0x5be27a854314f2 0x5f440d8c891039 0x17042c6888100fe 0x30140c5863b0ba6) (w 0xc4c49684a709da 0x305c22c83f709f6 0x13dc2158d1082fb 0x25845f3896902fa))))) (q (q (q (q (w 0x7450f816f13d6 0x103c1fb83db07ca 0x7ba0b7c459012a 0x2e740becd6507b6) (w 0xa866b78cb68527 0xe3e440807f103d 0x24a421dc1ef1ac9 0xe642a2445792ae)) (q (w 0x117604a816f0ba2 0x12bc29e803308ad 0x13e44ab8a3f094e 0x11742b9842f12a2) (w 0xfdc65183db0b9e 0xf9400e840f173a 0x285c0fd809502de 0x20da04ac09502de))) (q (q (w 0x143a0b7c70317f6 0x7ee440838f00fe 0x5be1f38a1f02dd 0x150a1c7c5150819) (w 0x19d441784bb016a 0x7ea0b7c09502de 0x11242238cd30cde 0xa4c0f7849f0122)) (q (w 0x305c0348b9d180a 0x12bc62141fb9bf2 0x310c2578c3e8527 0x103600383130ac6) (w 0x7ea207c0e90601 0x7c24f81fb951e 0x4241f2801d004a 0x2540b7810102b2)))) (q (q (q (w 0x2d34168800888af 0xf6c0f7809108ae 0xf9400e8b9d081a 0x42c084801f0202) (w 0x1a41fb816f012a 0x5f41fb8bc102b2 0x745ce840d02b2 0x42400f810107ca)) (q (w 0xfdc0b780950216 0x5f61cc83f70f6a 0x7c21d849503f5 0x745ce8101004a) (w 0x106c04a810907ca 0x5bc0be8a6f0b4a 0xfdc1e183c507b6 0x7be6218562803f))) (q (q (w 0xf9400e8b9d003e 0x13bc0b785a50212 0x7e04a817d0a86 0x1a442e2840f0739) (w 0x42c0038545003e 0x5bc1fb817d012a 0x1a8c1748474803f 0xe3a0bec0bb1942)) (q (w 0x7ba0fdc0bb1a3a 0x5f40fd888f0626 0x1d420d87ad0872 0x1fbc2d28a6f00de) (w 0x1e844068db5020e 0x20b44488031178e 0x40400f800d1bbe 0x5bc009810b0212))))))) (q (q (q (q (q (q (w 0x7e1fb8675012a 0xc4c2b1829318c5 0x4fc36440958016 0xa942468697042a) (w 0xeac15382b90d3a 0x413b83ff04f6 0x1ec3d680950e3e 0x1e8408381a500de)) (q (w 0xfa46ec8d670ffe 0x9b42e685db07be 0x1384338880d08a6 0x7c22d804507ee) (w 0x2244416800d1bbe 0x2ec33a80310fde 0x7c0b1801f172a 0x11625986ca803f))) (q (q (w 0xccc66280470f31 0x2ec4a786fb157a 0x1ebc0d4880e82df 0x19420bec1c10fa2) (w 0x12e413541a98ae2 0x1e144fa85b08383 0xcc416f82150ae2 0x7be4c38921065e)) (q (w 0x7ee20d836916dd 0x9ae21784b909f1 0xda40fd84b109e9 0x1ad41d3830683f7) (w 0x9ac0fd8c0100ae 0x1dc34b40578ae2 0x25120fdc0bb00fa 0x169c36b427b8396)))) (q (q (q (w 0x3544420404f809e 0x1e820f8c1f103ee 0x2d3465a429387d2 0x26940ca42a58502) (w 0xf9c6bd432f865e 0x136a1c7c3e5003a 0x961358025085e 0x35ea135c1611bb1)) (q (w 0xe9e1f4801d02b6 0x144a05ac0b50509 0x266c46488fb00ea 0x235c0768abd0d8a) (w 0x4f4422809d016a 0xe9c43f815b103a 0x1eea05ac0bb04d6 0x69c0d188e30406))) (q (q (w 0x2d43fe881d1b7a 0x3764182815302b6 0x376425f854302c2 0x41402b40b5871e) (w 0x58610c805082a7 0xa0d1c0f709e9 0x2ec35040038176 0xe9e05d86a284d7)) (q (w 0x20ea1f2c0bb0aa9 0x2ec38d440d8176 0x10be05d8696881f 0x175a21dc0bb0d35) (w 0x2ec58244538176 0x117605d8ca088af 0x2f7222fc0bb19bd 0x2ec05244738176))))) (q (q (q (q (w 0x11d605d86b6814b 0x7d2246c0bb0919 0x2ec2ec41f58176 0x128605d8d1c893f) (w 0x29a253c0bb0d79 0x2ec6a640a78176 0x12ce05d850c895f 0x123a11fc0bb047d)) (q (w 0x2ec254448f8176 0x6605d80188953 0x2013c0bb004d 0x2ec0dd40018176) (w 0x6040c7876a8177 0x6ee0c7851e8303 0xd9e4ac83670bcd 0x136607689631579))) (q (q (w 0x13763f0865f1041 0x203c411867b0fcd 0xba6174833289c3 0x264a271c42f0819) (w 0xd3c30a44ed8c5a 0x13de0e88b1c89df 0xaa00dcc170035 0x33fc3ef402b88a2)) (q (w 0xd840d981ab11c6 0x8de454881d046e 0x1c144d08b2109cd 0x23341a987d486c3) (w 0x14362b886b288a3 0x2072079c0f304f5 0x6cc45743a98752 0x1dd42fa450f9046)))) (q (q (q (w 0x1f7c47d83428a27 0x9b61368d0c8a2b 0x33bc187843d0485 0x1c143a483fd07fe) (w 0xd4c06c832e8487 0x98424f8aae861f 0x10ba130c2b9056e 0xbc0b8435380f6)) (q (w 0x32c20d442f8202 0x127e6b5880c887b 0x145e6c483db0061 0xf6c3a985c10401) (w 0x145e1ee85170d22 0x6b428b83db0455 0xee41e7822a8a2f 0xf840d68d890a2e))) (q (q (w 0x147e1be80308a2f 0x77e2ab851703bd 0xf3c3a980870401 0xf741be851f0dfe) (w 0x21c1ed888e810f 0x2b7a043c0d103be 0x2a3451f41df8ae2 0x21c0c0819f0ace)) (q (w 0xf7c00e8b9d07c2 0x19c4401408787c2 0x67c29a80868303 0x4045cb82068a2f) (w 0x81c3eb8130840f 0x14c401d837110be 0x4c60cf8087059a 0x3264103c0310401)))))) (q (q (q (q (q (w 0x33c104451f87ba 0xf1c1e58d7c819f 0x147a1e5c131079e 0xf2c203836b0262) (w 0x62228fc087033e 0x147c02f80cf02ae 0x33e0cf83cb010e 0xf2c06780c509a9)) (q (w 0x33e1ed819f010e 0x13520abc101157d 0x16420c41898192 0x3240ab81890416) (w 0x19d4100415786d6 0x62664c8c1b07ba 0x67c04383db02ae 0x55e06782c70262))) (q (q (w 0x55c1dc83c70311 0x33e09880cf058e 0x355c60e81a714a1 0x36945ad84f48263) (w 0x4bc51e8c3082af 0x12f427a812f925a 0x3dc33988e9031a 0x21c0cf82c7080e)) (q (w 0x6260d383db111e 0xa5421f85ed0835 0x48c02d89e70136 0x2b8427a84f30412) (w 0x30409784b900b7 0xf6c19a8087031a 0x26e0cf82c7080e 0x26c091c67315f9)))) (q (q (q (w 0x69c1ed888f0312 0x145c06785310262 0x19cc3f7409b810e 0x62604d80cf07b6) (w 0x3dc05b80c100b5 0x4bc0c684b909ea 0xb1c20381891006 0x14c4098819f07b6)) (q (w 0x26c0678517010e 0x1e8c07b8c6280b7 0x2bf409786750972 0x127c16384070ce6) (w 0x14c4098819f07b6 0x16c40b80cf010e 0x26e200805b8a2e 0x16c1e683b70455))) (q (q (w 0x4be29381b8816f 0x4ec06080c7104d 0x9c449640c193a2 0xec1ee80c1018f) (w 0x67c60e83db07b2 0x26c05b805b019e 0x19d424f409b810e 0x33c28b83db102e)) (q (w 0x213c2b9409b8136 0x63404d40b79b36 0x30f20c4c517019e 0x16e412b8239000a) (w 0x17842b883508413 0x4bc292892d0412 0xf6401d812f8182 0x6241ef83dd0262))))) (q (q (q (q (w 0x10040cf8087019e 0x82602d85170806 0x223c10483cd0245 0x48e02d8517019e) (w 0x8260d383cd0179 0xec1b883df025d 0x82409883d9059a 0x21c1ee819f0246)) (q (w 0x26c02d8517019e 0x2baa04dc3db0312 0x12c41a084f30b12 0x2dcc30384950a36) (w 0x62402d82910c0a 0x21c04d83db05a6 0x26f449680c08247 0x4c41ec803b06e2))) (q (q (w 0x26c16983db0246 0xf740cf805b0312 0x16e28b80cf010e 0x2f437f81a70455) (w 0x16c0c683c8810f 0x26e28b80cf010e 0x21c04d80ff0791 0xf6c02d8517019e)) (q (w 0x16c5ce801c80b7 0x6c4528405b87be 0xb3c16488670022 0x7fc0fe86508023) (w 0x16e1f0805a810f 0x4240ce814f0379 0x363a04dc05b033e 0x344f440c18a42)))) (q (q (q (w 0x55c1ba81770cc6 0x16c5af80350272 0x26c017819d000e 0xfac1f383ed0182) (w 0x242003c19f0212 0x1d4a01ac09908e2 0x1c49680970baa 0x30404d802f07ce)) (q (w 0x124c2b44007833e 0x1ebc0da87f08123 0x70c0ed814f1466 0x4240ce800700b6) (w 0x53c0a5409b833e 0x67c0ce809b0122 0x1e003810900b6 0x106c004842b13d9))) (q (q (w 0x2562048c06100be 0x16c0cf89cf0ad6 0x15940c5409b800e 0x16c0cf809b0183) (w 0x67c060409b800e 0x242060c00700b6 0x10bc09c81330196 0x4042b28959005e)) (q (w 0x16c0cf809b0182 0x15ac7074091800e 0x1c02d819f0122 0x26e17c88e08123) (w 0x383c4ac802f1a59 0x16c0cf8521125a 0x5f2048c091000e 0x62c060cdf901a2)))))))) (q (q (q (q (q (q (w 0x1c02d8091019f 0x5f429a89588123 0x48e003805b033e 0xbc0c580d11bf1) (w 0x346003805b0246 0x14d4003805b0181 0x25c2e64123833e 0x4e41268d6908de)) (q (w 0x22c20d8035085e 0x34408081330196 0x25640488e0f0316 0x1c091819f00b6) (w 0x146c48789f08117 0x244091818b0116 0x62a04bc05b000e 0x16c00381231746))) (q (q (w 0x24b42ea84b88197 0x1c091818b0116 0x328c04b80cb00b6 0x22c28d890f1c1e) (w 0x1c04881230316 0x12ec5b1400780b6 0x23a2045c05b1c1e 0x56c20540918a1e)) (q (w 0x32e0cf8566812f 0x1d640db831f03b5 0x150c0ae814f11da 0x34604b800700b6) (w 0x12e40038675057d 0x3460cf896d01a2 0x48e0a781690d31 0x208a097ca790835)))) (q (q (q (w 0x69440641339bf6 0xea447141578fde 0x57620988ac82b7 0x222067c05b019d) (w 0xa120b4c01d07d2 0x344067417781ee 0x53c01886b48313 0x16c06781890296)) (q (w 0x1ad438c8122819f 0x25e003805b012e 0x25c0188675023d 0x32a04bc0d100b6) (w 0x359a067c0cf0a42 0x346018867502ae 0x33c045868706c5 0x16c04b80d10a72))) (q (q (w 0x56435a408b800e 0x25e045805b1c1e 0x32606483bd0305 0xf8c067c3010739) (w 0xd8c0aa82650247 0x84402f83c10082 0x62c0458007033e 0x25c02d89591c1e)) (q (w 0x22c06481228083 0xf141fb40c9833e 0x55400580970192 0x22c02d818b1c1e) (w 0x612005c08b04de 0x2c1b18151018a 0x62c0458007033e 0x112005c05b1c1e))))) (q (q (q (q (w 0xec20d800f05e2 0x54407b80c503f2 0x1841b1892d10d2 0x2564020800b00b2) (w 0x16c0cf818b1c1e 0x302003c08b000e 0x2e02d8007022e 0x67c005853503b5)) (q (w 0x1e04583e7000e 0x81a005c20b010d 0x3e1f383eb03fe 0x180a01ac2510069) (w 0x4245c7403b8bc2 0x9ea007c1cb001e 0xc2007c00f020a 0x53435a404187ce))) (q (q (w 0x2c5a007c00f0082 0xe8c1fe404188f2 0x1662548aa0808b 0x2a2c1c1816b0151) (w 0x1c4c3c884c7129e 0x1b5c316865b05ee 0x16e1ad8015094a 0x1d32030c67d0619)) (q (w 0x1bec685408783de 0x32ac70a8aa08117 0x1d540458748812f 0x2a64ce83428117) (w 0x261c4cd84ef09cd 0x1ccc20640c19242 0xdbc6a040c9971a 0x4163a6857e81ef)))) (q (q (q (w 0x48e2d383d118d1 0x21d20a5c2c503cd 0x163a0a6c0ed01d6 0x5461fe83fb0576) (w 0x556627857f1199 0x1d7201dc03b174d 0x12320abc213074e 0x15c127407580ea)) (q (w 0x21d20b5c0d301da 0x60e44f88cd0496 0x616035879f1931 0x98c15a8d010a8d) (w 0x38244454189831e 0x120c12185fa831b 0x1c241c182768363 0x6d62f981ef032a))) (q (q (w 0x1e1439a843d04a5 0x16520dec3690ae2 0x358c64d82590bc6 0x70e36a8215044e) (w 0x157a0e5c3430fa1 0x9a0edc47b0a9e 0xd5435281f98966 0x34e424a41fd83b6)) (q (w 0x17e0ec805f1902 0x18f47098adb0835 0xb5452b8620840f 0x379a104c6e90bb6) (w 0x343c60d420b8cea 0x8460478b4d1c3a 0x82c14f886f0dd2 0x25f42c8420b8cea)))))) (q (q (q (q (q (w 0x6241870d0002 0x5060a0813f06a5 0x1cac49d85110941 0x1d2c34e814100ea) (w 0xffc1d783ab0572 0xc43f7800104ee 0x1d614f886f0ffe 0x226441688910cf2)) (q (w 0x2254445888f0906 0x6c20a0c6e90416 0x19d40a041b18eea 0x34c40f781048283) (w 0x63443787ff029a 0xa241278de31136 0x223c44c814102da 0x5ac0438590820b))) (q (q (w 0x48443787ff049e 0x120c2b7801d07d2 0x22644478105112a 0xe0c55e40878282) (w 0x41638486c504ee 0x19c090c34f03de 0x93c704814d1b3e 0x21c0a0828902da)) (q (w 0x132c323877282db 0x4f40a186591002 0x1c1402281b08417 0xb841a38a1a808b) (w 0xae43b486cd0742 0x27640228261056e 0x1cac36386c309fa 0x1341058abd1276)))) (q (q (q (w 0x19e4553807f003a 0x220c47e8d9f0906 0x15c42be88ef109a 0x129408d41b1883e) (w 0x140c05a88090a1a 0x82e2b88201049e 0x120c1eb8b231275 0x93c0d885030416)) (q (w 0x33ba105c5710402 0x19c69a834f0116 0x5340d885030416 0x5b47048201049e) (w 0x22e04381410ae2 0x5ac0f78105049d 0x382443c89ad0402 0x15c4043808b11ce))) (q (q (w 0xa2439b40878282 0x2f4c50386b48117 0x15c402b8025060e 0x6f41178836820b) (w 0x74c69181d9172e 0x2a9c1f4801d0e8a 0x15640b2416d8ae2 0xa8c0028659127e)) (q (w 0x97439a8c7b08f2 0x24bc4be81c30b22 0x5b471f87050e1a 0x1d1446488cd031e) (w 0x1cdc55383e9003a 0x230c0458105049e 0x50404385711116 0x5b402d87d482db))))) (q (q (w 0x2334082824f0a06 0x16e0a080871186 0x5ac12785030369 0x16c43a86e30402) (w 0x2334461808b1192 0x5042b880871116 0x302a043cd6700b7 0x221c043808b8512)) (q (w 0x63c00d414180b6 0x136a0b6c05b0037 0x10741c386fb1a0a 0x1644550893b0eaa) (w 0x8040b5824f0a06 0x21c2b8816d10e2 0x22b4443814101ea 0x2dc05b1146)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510960528476104438311727892004893),(1,1787947744971800582),(3,1761313),(4,98967590600839),(5,9298275986130812846194),(6,2039994),(7,118208171581585),(8,596754805902705669437358473249),(10,460550267830307604527801688089),(12,71946777681974601931646337049015083037),(13,105565397712927),(14,1425454),(15,1761395),(16,103371643899066700337438802),(17,1121520565586559090),(18,127008022519922),(19,1010265462141132823407404638240),(20,9150666050926625734753),(21,8597088070736544972935),(22,9150296712868308394014),(24,12483534963),(26,8597106069191733158024),(28,9335065914028267380889),(29,1139547609486270578),(31,36572404367797585294180384),(32,596758430023418982762189094944),(33,1121530462801936498),(34,560805281397808215825753889620395223695392),(38,15168037003),(39,1117019715275235442),(40,11437526309087280939033),(41,9335169517712632389747),(42,118209714733110),(43,127008022642802),(44,18943588268311194510422012579209822240),(45,74961924220780944774397983),(46,14497276018),(47,8892109852585537773713),(48,309521583406471140555536924704),(49,6862796847897752903769),(50,9334903784441547784225),(51,138550948839478),(53,139104395567261),(58,12454946938775611551430919807410507516645740372447942899138591),(64,76473745650164368942637170),(68,12214255649),(69,8892371080602693664827),(70,123707273224246),(71,139104395567159),(72,9298167925029865488417),(74,626465669888693450087720951947),(75,4868347805050621116166544071835670),(77,8486511185786645037089),(79,708186330525489717430808944659),(80,6957173539756478022558477596229657),(82,56831271426894235268499945912483307554),(83,34456525915544701768908806),(84,10588976081697648336921),(85,511841506800300719987525046715560516452374),(86,7896026205551422775430),(87,123707608793245),(88,14362787926),(89,9187428918740993122419),(90,16107331696),(91,626470504780315178158366466163),(92,4464630027627306311705),(93,68623768606604394096035633998932336674),(94,138550948626460),(95,950359589014364275),(96,1042382087327481035551121268758),(97,119311441739929),(99,119311441272946),(100,6936866365004220860874691359342662),(101,15101263905),(102,5030631862445970881631764957560864),(103,465521978768795551508016021619),(104,864793393640661025),(106,1072087206259336866963938205728),(111,1017924578943811722),(116,16980025523),(117,56221765740376878754291735),(120,1139547610829037785),(121,716158662683549841),(122,1080969470195408960),(123,75263602079690012673384598),(125,1116998271174115361),(127,102265185525790),(129,9150593972439249518625),(130,15503908978),(131,12483190862),(135,257522661221303457866307723295),(136,1008889883777048600),(137,4206303548602751008774),(138,11806632341641634447392),(140,6494033124652764766344),(141,5131749237812957813606754799583254),(142,7261384919569305022835929957679110),(143,8265006138415385100321),(144,38383912832128113174204519543524810774),(145,1139543209023873138),(146,711654509541597217),(147,76473450213968882537259040),(148,136904366006386),(149,123708548292761),(150,279807093454649707523289243680),(151,968390482211733654),(152,67706487500997274711064609),(153,9298023791149957742625),(154,10670751777),(155,826974172819597133426425659462),(164,5111781310924000469468921458131058),(165,1085497266796880017),(166,6863008513230136139799),(168,6490985149463174689204974150713376),(169,1040449722094084210),(170,106394622220108017693286432),(171,4206303523861793161222),(173,8855446067260836151329),(174,9150449838560012861473),(175,16979959965),(176,93696215596118192817561625),(177,1532043),(179,911198831170329078187952701488),(180,3624255521),(181,8523233494260357783575),(183,71946777681972486200700469567958466566),(184,7969808679346279465096),(185,810742502202261648),(186,11437274089914821189654),(187,1035946122064060530),(188,130568453148416927244681254),(190,864778000075456545),(191,106115354804255),(192,138548935024668),(193,792358098851404534866204278816),(194,9335137993613074735218),(196,1085473068547317791),(197,1008911880251703329),(198,102266862780447),(203,1139547609419481166),(204,8486511185786510819361),(205,34156139369243294849949728),(209,972895731106128019),(212,9298276032862875959410),(220,1139547609419292786),(221,8301854571868054609943),(222,5030631862747464349683287845970034),(224,15101255794),(228,124259243548786),(229,846809020918896792027456340023),(235,9150598470542459920441),(237,12987070831176561827872),(239,8560329681782390980722),(243,1085497266796888209),(246,9002984002601855721625),(247,127247965455200005283831830),(248,1612415116274950179),(249,1342132616232787978),(250,247605841542286926641138581510),(252,8276094665860160089348510792810521),(253,1751943688910815250),(254,3925101312742167678799194081404364583195639833),(255,124804368777350),(256,1017931725769457778),(257,15100747921),(258,14905419600110310195234),(259,9335169526507584569459),(260,614091105531186536174335426675),(264,76473450461702601539272759),(265,23757471843),(270,10846928735012546469894),(271,1139547611097301070),(272,136904298438801),(273,4868347791147642144683789977378842),(274,132506319487176),(277,138550948642846),(278,9335137992515979124850),(280,1008923974476439630),(281,1035927981531660455),(282,9335174016363585175666),(283,1080969474289303585),(285,1080969468920078383),(286,13577312604387119996975),(287,29233222134314316329594321042099601097795785900042),(288,458071970269077539887304269856),(290,1139540462661181628),(293,96723400707105666021908512),(295,14362820694),(298,136355549880457),(302,1040449172807925874),(303,9150296712869919252510),(305,864778000074915873),(308,9150422813659485626426),(309,1823976541990764550),(310,15839125643),(315,11806461178467179749408),(320,139104395853993),(321,108208048433061136637419590),(323,64473683330876377718920003313610309666),(324,139104396042354),(325,918831641232777354),(326,103366958025213128301256783),(327,11437373171306787553299),(329,102266326376502),(332,9150422813660022513722),(334,86446091993499562355712026),(335,102266863247391),(336,8486322015906839257127),(337,131956428898385),(338,1139543210835935310),(346,1008911880251097121),(350,123708749635737),(363,139102651031666),(364,67706930240863943483523105),(365,123709554942107),(366,1139547610426032242),(371,7302553929377092452842147573727270),(372,11437499269896189689875),(373,11289920813158069854226),(374,11289920815357093109778),(375,1135012671697158205),(377,102816485367922),(378,1117024664621293736),(381,134152969150578),(382,837769598330101906),(383,623991299897116723389880000594),(385,139104932790386),(386,127003996086386),(387,124259243802738),(391,36572035410388216220696601),(392,58034269170230913495998497),(393,139103322185943),(394,968391028141899890),(396,5030631862445970836595770831593519),(397,299610809352780439751368302624),(398,1657439569421631592),(400,20106906193156853304402915175497547814),(401,7969952810479152873606),(402,1035928528602734689),(403,138553901662310),(404,837770145669005343),(407,16926990841650492131721238),(411,1139547061341593715),(412,11677589535),(413,139103321989277),(414,139104395993248),(415,1139543211306008777),(417,12618117929805699014681),(420,2515318405289232470214283121492002),(430,12618009843414642122777),(431,65288746582760457151651976),(432,1445740148687560726),(433,67706930159792552986853409),(434,8892371075658583056529),(435,8892195421527541555231),(436,127008157302898),(438,1008924528057909362),(441,720663361889706119),(444,138550948593688),(445,36573843362474465589395478),(455,16107659376),(456,1139534964834394226),(458,138549069316143),(461,1012665177679242374300905603106),(467,1841990940500246534),(473,1013428677642551441),(474,63774084003459423694700566),(477,871584749544235018415329902624),(484,139101174407282),(489,9298276029016866521177),(491,240186967199498103152007438358),(498,37480390175749196260900892),(506,7627097171416228316218063256559649),(507,2064499),(514,9335169526510336524440),(516,138546183004191),(518,1747451636638908488),(519,1837523629186318408),(520,8523413684433464844422),(522,279805884528870633537433624608),(527,3579060206902842753046),(530,75263602025646816876478609),(531,1085494518353674354),(532,299615645498780756036223762457),(536,8296297847301297351307029624668192),(537,909829389914701962),(538,1035946125889290374),(539,136351723749407),(541,1769933346462318598),(544,58489581627449515658326957772192858141),(549,9150666051479267647654),(550,279803768576604373966018437152),(551,38386042735230309766337391595998986354),(552,1116976275706552375),(553,309519165997517732022256468002),(555,15089702383366206349318),(558,15089589791726120427526),(559,14942425704640249831496),(560,716158662482206859),(563,1013393482733314071),(565,299616552525263421529146122272),(566,37222603098597377640277620367771664520),(569,411077715827796721407849408258558233034758),(570,1823983689890258962),(574,13245271208861257801798),(576,1121520015226699921),(579,279805883864684250897179738129),(580,9335169526510873321641),(581,76473708761177622731669619),(583,247617025176164644919093821456),(586,132505379938449),(587,86871082917935),(588,138550948528144),(589,103367622153040725921095702),(595,17530678889124769464139782),(596,18943588268311194510422012576793886743),(597,1044962122311319761),(598,1522279351851835410),(599,8376917447770183825685918350172194),(602,14295916658),(603,2398324453952576544793),(604,14430134386),(607,14161174642),(608,963886882650996851),(615,307042076661072441721976324130),(616,1139535512979595432),(620,26297162157928485549760538),(621,127006881923186),(622,41210611604507597074156980532410581022),(623,279794095989347741577211330592),(624,6490995052982603582574829605486622),(625,247613398103517339262421909510),(630,74051170959814380025741344),(635,132506251944089),(646,8523341620242357043314),(649,1855545176132223056),(650,846823530906563873359207784503),(652,139104932561010),(654,1139547610090487922),(660,1139547609016713330),(664,869298093518168209),(667,1117015867454570701),(668,105563720744993),(678,9150670508343744839794),(680,1008911879848075288),(684,7674638254519522304135),(696,15504007282),(697,15436898419),(698,886437612163876186140134916160),(701,1121514514984001650),(703,12987052816778924843040),(706,1134986279256711215),(712,12987052816778589241376),(713,16912957541),(717,139104395108413),(720,131955691233424),(721,132506251952273),(722,14430150810),(728,134155586650226),(730,1099002567986659442),(731,1117027411990839411),(733,124808731189362),(734,9150670557827942711496),(739,134705409843314),(740,139104933027954),(746,13758840947),(754,139104664330354),(757,1013415479879106593),(764,136905641074802),(766,14295449714),(767,9298276030116244635762),(768,9335174030106943537182),(769,139104932954226),(773,98968060395688),(774,1139540460714762354),(776,118211593429015),(781,139104060350578),(782,9298276032865023705202),(786,127558852591730),(787,124259109585010),(788,9187564043225642942578),(789,1139547609486778482),(792,616566985314505793359047762065),(793,14362976371),(795,7084369466306188484638),(796,1139547059395297395),(800,1121520016837656691),(803,10537295986),(804,12323339334091253866566),(806,9335169523759611019379),(810,1020099166546597742856454406176),(812,112163609067634),(816,31435871654542306642878486),(818,1040450825297166450),(819,1044962121505898610),(820,118761685311602),(827,224308694499386),(834,888878731603387024313852297264),(835,118208037216370),(847,2312442300355490579888528234397714),(851,279805884750272098667825020966),(852,1139547610761625714),(853,2810167),(854,3547439),(855,1139534962686836850),(857,8338874179505261527154),(858,14429667442),(860,3449113),(861,3547417),(863,26296202859679909463449626),(865,3383583),(868,16926990787607296603275286),(871,1139534963089514610),(872,9335169517710417797235),(873,217711624732730),(878,11031603344631304355874),(880,19647258394225192691089440),(881,1116998272918601785),(882,3481903),(884,16912957555),(885,1117015867252736089),(886,886440030384621484789832400926),(888,1035951623783383154),(890,139102516641906),(893,3547447),(894,9335137993064728445102),(895,138553499009120),(896,13872496542763753201720),(899,139104395854000),(903,3547457),(904,3252579),(905,36574286124867380446691360),(906,1035945574924869696),(910,2908499),(911,123157785501792),(913,1035908187906162790),(915,4612122915974116999197),(918,3514703),(922,127008761258150),(923,16912957518),(926,1121523315976634537),(930,124257096065138),(931,1080944184179867760),(933,123616834470152191827386402),(937,14430060658),(943,1139547606533513330),(944,3449191),(945,1400676665629884454),(951,11142297321521979711530),(953,1116972981198831736),(957,1042382087290659613793833115686),(958,9150422813657874776121),(960,1085470326144606353),(961,132506251927697),(962,127558852329586),(965,1121523865665241272),(966,963870386419859479),(970,299616552525258930575983132742),(974,7627097208897392872371151748735037),(975,139100368904306),(976,102266796138550),(977,118761685434482),(979,1121515066619011186),(987,12214755382),(990,9150593972440189042721),(995,1135033562417520711),(997,15100797085),(1008,9150449851754554531870),(1012,11806208973589243494429),(1013,139104395927756),(1023,9150449853955188408377),(1027,132506252402848),(1047,837749804301860922),(1049,864771402066083904),(1051,80273610948686),(1055,1008886590141939808),(1057,1302574),(1059,4612122915974116933661),(1060,8855148803290908991518),(1061,1445717610041311280),(1067,34155991763778153507848224),(1088,5030631862443314122602504318738464),(1094,8265105217604838694970),(1125,12618036865563303231567),(1129,9150404801458388541468),(1132,36572404390318332344270870),(1133,1134992873239355453),(1142,864778550032515136),(1146,26297162157928486757777430),(1149,1080990361923018823),(1152,8486322015906839584791),(1159,119311240405195),(1161,3383655),(1162,2941249),(1164,19647258430245742634549270),(1166,9150621011627119288416),(1168,3449209),(1174,119311441690777),(1175,3383599),(1176,1121523315305160857),(1178,36574286124865180886564896),(1181,29319698112917294823981078),(1184,36573843430029008950460454),(1187,3481959),(1188,36573843362457421347078166),(1190,34156139369251542462447686),(1191,3547423),(1193,11806425149669892284448),(1194,1121524415823773899),(1196,1008911880251637793),(1197,127004197142558),(1198,11437526296992653131814),(1203,2629947),(1204,139104396050640),(1205,123709219758240),(1206,15100805274),(1207,136904298930380),(1211,12952387614),(1214,3514721),(1215,2892097),(1216,1445708812874547232),(1217,3481935),(1218,1139543211977023648),(1219,3449143),(1222,1134987379708313724),(1223,108202661326189092844003375),(1224,3383607),(1225,36574286084320138514333728),(1226,11843201539279130247199),(1227,19647073926779507122053142),(1228,1013429227398774944),(1229,3449175),(1231,26599578080260235488083990),(1232,3383639),(1233,3088727),(1236,9150593984536427307062),(1238,9150593972441799458873),(1243,138550948642863),(1244,3383631),(1247,68009198521700650179616796),(1251,8486340029205837258813),(1254,13208413754460270542886),(1256,534854176828936409132123234440),(1257,1085494518957547689),(1258,9335169526511208628397),(1259,1139543212044009646),(1260,3481969),(1262,63475173277808086433841299),(1263,72846304000435343800713352),(1266,11806208971939372072977),(1268,1116998273120780461),(1275,13872496542762679066649),(1276,1116998270905163831),(1281,13208332681418425950255),(1284,8892393616199057277072),(1285,13872496541113814548536),(1286,139104396001450),(1287,16979501165),(1288,86749762154834328348262425),(1289,16980541681),(1293,19647258430258388293386262),(1296,16980476085),(1301,132506722107441),(1302,1080943079768596527),(1308,972895731106144403),(1309,105562780467247),(1312,7084401006900703273116),(1313,8302007728900538982550),(1314,132506252378321),(1316,15237406969485557424159),(1317,105563787100214),(1320,1008905284121591904),(1326,9150598488137598763160),(1328,15101141152),(1331,9335151485171711508636),(1332,1121515067961442473),(1335,1679514),(1337,12986944727638752886809),(1339,136905573990569),(1340,118211594494102),(1344,1080982122229792827),(1345,26599578134303431016529942),(1348,6973675491067398676618),(1351,127007620407462),(1353,11806479192865420607517),(1357,1544765462204956694),(1360,29319698144468883111936022),(1362,711654513233231905),(1363,16980394189),(1365,100949475365906288218857546),(1367,13577312604388730871887),(1368,26599578080272879938953242),(1370,12987052816778052313120),(1372,1396207697464320050),(1374,10551929453568162258970),(1381,3514711),(1382,1116998272919207993),(1383,123708548259985),(1384,1080963972637270070),(1385,123617277192009961460531234),(1387,116009685147786),(1388,76472122120488911333630093),(1391,8560329705972183711912),(1393,96718234826095207838384153),(1394,1720525),(1403,138549068783646),(1404,100059182391327),(1407,123709018054801),(1412,11806479223652350337056),(1413,1121530461929537689),(1416,123708816728209),(1417,1445722007819452472),(1418,299615645461891771489036132384),(1419,596758433233301074223644999712),(1420,123709286514833),(1422,132506251952281),(1424,1261651),(1425,679963),(1435,103674723629439686550159392),(1436,1121528814004502732),(1440,14362001441),(1443,8338851670303486361755),(1444,123709554925713),(1446,16980517045),(1456,139104060186781),(1460,68009161628213052516597791),(1475,123709554942097),(1476,7261830577983853547571568783458310),(1481,106115086336030),(1482,1302667),(1483,1286283),(1484,1044962122311344342),(1485,131952066560054),(1486,10604380207),(1487,16175087821),(1490,12323911273100780077126),(1491,136903761952921),(1493,127243907148985244444270679),(1499,1851531),(1500,65288783476248604570755208),(1504,16980074669),(1505,139104932552885),(1507,837756402579759239),(1508,711654512695975969),(1509,1072108970797933207916078432278),(1511,571996609764109550677863374870),(1512,1008921229120831632),(1519,8523413684433464967302),(1527,123155973406774),(1528,8486511180284925698087),(1530,139102516641946),(1533,12550004767),(1535,16980541645),(1538,123155906297903),(1541,138551350526011),(1543,837756402579128347),(1545,132506319282349),(1547,105563719991343),(1550,810742502202261534),(1551,864790096045736000),(1552,123709554942109),(1554,1581102),(1556,1589895470011703334),(1559,9187577553474769576146),(1569,123709286916241),(1570,108202698242195238399959087),(1571,8892141388779454971934),(1573,26296534923593984359268377),(1575,12987016787981905813536),(1576,13577348635934797389872),(1577,111225640025577860217970735),(1578,8892141388778314014750),(1580,76473265818621481326051484),(1587,132506252411092),(1589,139104932790453),(1590,1135033558256771143),(1591,8892141388778313211934),(1594,1008925627905581208),(1597,9150666051479267508390),(1598,7121168378859754864656),(1601,1062973769357050028),(1602,1080969475833340078),(1605,1135039057291722886),(1608,1116991675178483832),(1609,6715326496793754263686),(1612,124806650757288),(1613,98967590600871),(1619,8523413693229625057414),(1620,13208413754460270772262),(1621,1035914781552861214),(1622,127004197232670),(1623,4464580488031405129753),(1625,6641602578040122064974),(1626,98967590600782),(1627,1035927975088218151),(1628,34154552728566677006180377),(1631,9150620988537844391975),(1634,11437373169657520111647),(1636,139103389049005),(1637,123151745146911),(1638,11806425149670160719904),(1642,8486213926217247629345),(1643,1121498023584800846),(1644,279794095952431733781381193750),(1645,9150688561780017922200),(1649,100066161770543),(1650,131953677172766),(1651,91284893901607603404111910),(1653,1040455772965273766),(1654,138551351525440),(1655,12987016787981637378080),(1661,16174915754),(1663,123705595469969),(1664,132506251927705),(1665,1085466478256726161),(1667,9150404794861318774800),(1671,1139543212379472041),(1672,711649014735487023),(1673,1139543212379414673),(1676,16980517052),(1677,13758849181),(1680,151046518514938761147261861910),(1681,9664061471),(1684,7084274891265917059119),(1687,240186664156269352916145717279),(1688,37783396393906147640672288),(1690,138554572750960),(1691,684613669787197518),(1694,6862891440529069260833),(1703,113643491624268673533354039),(1709,9187311809207024689182),(1710,1008911880116879393),(1711,41210449345230768672792641907717226632),(1713,11142342363015744405542),(1715,105565599457344),(1716,98967926169768),(1718,5608458783280471924752),(1720,702614873418506271),(1721,1035907085978165295),(1722,931005871798895159290219675704),(1723,1139535513248047272),(1725,131951999451183),(1730,103375628089502813068115986),(1734,9187564043226314383574),(1737,105557411618847),(1742,6862900449926139076635),(1743,138555109081147),(1744,138555109621880),(1749,136349106503711),(1754,102264782872600),(1756,9150548933144977547322),(1763,1499182),(1765,1035907085978165279),(1767,126454441230383),(1769,126456320385126),(1772,131953878524016),(1774,9150666047630171045977),(1775,136351925076083),(1777,9150593984536695742522),(1778,837748700830187551),(1781,1720459),(1785,68008940267284168001929247),(1787,1008911879311573025),(1788,864778000343957537),(1792,75264524538501884481355806),(1793,12952657951),(1794,123158255108127),(1796,12281569311),(1797,864777999538044961),(1799,1008911880251736097),(1801,139104395796656),(1802,1080950778497736734),(1803,11806425149670160793647),(1804,4381461043096104420541146531512456),(1808,15827815375333176762400),(1809,8855473083357954695207),(1810,72844643617810174343331871),(1813,8855446047466539458593),(1819,1531950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e422d8ad7151d 0x16942a285431486 0x3792043c3130ac6 0x28e204ac18f012a) (w 0x25421981650a7e 0xc4c2b38df3010e 0x16c44586e9031e 0x2c8c18740958cea)) (q (w 0x9a43e7811b0172 0x1eb437480ed0406 0x222c43787ff00de 0x377c04a824f0cea) (w 0x1cda04ac05b053e 0x50600e811b80fe 0x254144816587d2 0x329c5a48bc682db))) (q (q (w 0x112417a86590946 0x2a9c1b485630956 0x320a0d8c1050ae2 0x1cd463d8149041a) (w 0x37c6458459045e 0xfa42b88745020a 0x5b40d88bb70293 0x2542b8818f00b6)) (q (w 0x12d4182850c82db 0x112425541b58bfa 0x2a9c1b4841b0ac6 0x7bc38441c38ae2) (w 0xbba0ecc27703a7 0x1eb462181d915fe 0x226443787ff00de 0xd3c0ec41ef9116)))) (q (q (q (w 0x7666cf82ef00ce 0x367c0ec81210119 0x5340da81c303de 0x5b42b88201049e) (w 0x359c04ac05b012a 0x5b604a801a8243 0x7660da81c31815 0x4842b8816d0402)) (q (w 0x16e04a888700b6 0x25602d818f01a1 0x6a45288d030231 0x466017836506be) (w 0x106c24a842d13bd 0x109c5cf8119036a 0x46601785710512 0x5241178aa70379))) (q (q (w 0x1abc6af41218ae2 0x6f470c8ad70452 0x14342b88aa706d2 0x46437f81218242) (w 0x2e5c323883f005e 0x2564707818b033e 0x16c00381b3031e 0x168c1b34119812a)) (q (w 0x17aa0b6c19f031e 0x63c02d81190062 0x5260d8814883df 0x6d40e181af0931) (w 0x2e5c0b68149000e 0x63c02d81190bd6 0x5240da8b1903de 0x17ac0b68b97033e))))) (q (q (q (q (w 0x7bc0c7805b0232 0x46404588868233 0x484605408b812a 0x191c188802f0116) (w 0x14e4443819f172e 0x228c0c789590316 0x22e04a811900b6 0x1c443814903b1)) (q (w 0x22c04a816d172e 0x63c02d81190a72 0x15fc0aa88fc80b7 0x15dc2bc8aae8117) (w 0x103c2858026812b 0x93a013c1db156a 0x80c5ce41198d6a 0x5265b487f08243))) (q (q (w 0x16c2b982930915 0x2f1c19183d482ab 0x81c68c8a09092a 0x389419b85db0e0e) (w 0x2a9c0c7888b0062 0x122c1368155011e 0x19d402d85730bb6 0x222c241807482ab)) (q (w 0x20b44488ddf0cf2 0x1c7c33a8155112a 0x13ec5a440758dd2 0x1df4101832882ab) (w 0x9fc26741b18ffe 0xd641f98c510bf6 0xc720ecc59906ae 0x27541ea41ef8ba6)))) (q (q (q (w 0x81e5a68d191482 0x10cc23385c51795 0x741f4804d0f42 0x1df46ba846b0f22) (w 0x63c01886750ae6 0x1a446e98dd90b32 0x136374868f0c5a 0xe7c02682031bc9)) (q (w 0x158a026c6751116 0x18b427d868b03de 0x24844ec87010cba 0x16641fd87090e16) (w 0x376402681b103df 0xc46e986e9040e 0x1d402d8ddf0cea 0x1d61618c1e809b))) (q (q (w 0x8b2026c04d1acd 0x1e7434741b18912 0x2c62105c39f0d22 0x92c02a41e183c2) (w 0x42e0858324841b 0x2a82113c13d0d69 0x8b628184830326 0x3b428183610495)) (q (w 0x29bc3f58c66845f 0x8bc4478543096a 0x8be437824f1132 0x3b42818b2106f5) (w 0x1f3c5678de48473 0x29bc00a86591116 0x8e44478543094a 0x1ffc11788950b32)))))) (q (q (q (q (q (w 0x89c127818d10de 0x16c44c889b1126 0xd82113c13d009a 0x8be09e83fd0326) (w 0x8e65378e130cb1 0x284c34885c70df9 0xfa42a182438bb6 0x1fc5c4424d827a)) (q (w 0xbfc39f859f128e 0x84c2a184a51196 0x9ac3e3875d0db2 0x4c031824f08ae) (w 0x51c09e83250d6a 0x214447c832b028a 0x161400e42518e6e 0x94447483e90f06))) (q (q (w 0x93448288030e6e 0x64c1eb424d8286 0xd6410e42518906 0x251c1fd807f0b0e) (w 0x1d0c39f82130e1e 0x9ac465875d0db2 0x211447988fb08ae 0x8760a2814704a2)) (q (w 0x8ba128cb1307f5 0xd5c1ac8205056e 0x20d42cc826b04a2 0x87446488c7118a) (w 0x4c1278543094a 0x4f419286b500c6 0x4e1958145028e 0x7421481dd0fa9)))) (q (q (q (w 0x230c1f4859912da 0x382446488c70fea 0x4c2a184b9049e 0xe0c0a1813d086e) (w 0x89c026805b049a 0x46607681188027 0x234c3f681dd9436 0xb0c1628172843b)) (q (w 0x1e7c03582390486 0x7720b9c18f0a86 0x7764828067069e 0x1cfc47389831555) (w 0x108c3df84eb0406 0x3b446687e300de 0x23dc47e88831896 0x2b442c8422f88aa))) (q (q (w 0x2684387874904ee 0x8628180210e86 0x53446c808d10f1 0x1294127822f0042) (w 0x150c0b985450d6a 0xe0c009821d03ba 0x4f41138143070e 0x4e026805b031e)) (q (w 0x864a9877b0e11 0x23843ee82030f71 0x25a422185bc82e7 0xb1409341dd8bb6) (w 0x89e6908918843b 0x8be2ed833f0b79 0x11642e08245025d 0x1e8c13b8541073e))))) (q (q (q (q (w 0x91625c80550402 0x29145e882430a81 0x186c709870703ce 0x1254152424d8bb6) (w 0x176c126861b0596 0xfa400e807f173a 0x4ba128c04d031e 0x2204085831515ca)) (q (w 0x7403f8c05119a 0x63c25c81c107d2 0x1c140ec83fc8217 0x76636386c313b2) (w 0x96c66689670711 0x1bbc10282eb0746 0x7640ca80e508ea 0x18c58a835706b2))) (q (q (w 0x1f541018c050052 0x741598b9d0852 0x231441a859907d2 0x382446688c9118e) (w 0x63c195810b049e 0x4c02d8251031a 0x72072c165009a 0x186c03f8dab0296)) (q (w 0x81a085c04d0bb6 0x21f424d8879011a 0x1b144cd824b029a 0x1b0c382820d049e) (w 0x8ba0b2c05b009a 0x12e40e081d986da 0x534075824f043a 0x1fc00e804d00b6)))) (q (q (q (w 0x4c0858165032a 0xb5c11740eb81ca 0x534127410b8972 0x654085c10b02cb) (w 0x3ac0c187050d86 0x394009804d00b6 0x33bc27d805c81d7 0x1e8c06187e28307)) (q (w 0x253c0ca80d301b2 0x23f447381830eaa 0x2252102c1c10972 0x34c113888f0306) (w 0x7043828749048a 0x106a106c055069e 0x150422c85c10c36 0x1b0c0ca80d314f2))) (q (q (w 0x1541008205041a 0x120c09b42058972 0x80c473808b083e 0x2ac44fc8d07098a) (w 0x108c113806f09b2 0x23dc44c88fd1106 0x3ac072805b11de 0x1b0c3a486c71306)) (q (w 0x23ca045c013032a 0x836281849b19de 0x223c43c89ad044d 0x82c1018150848b) (w 0x54643e887f0f9a 0x225433b830b0e95 0x89c35f83ff1122 0x28440a8834f04ee))))))) (q (q (q (q (q (q (w 0x7c4045820d048a 0x1d844ec87050e92 0x1b1c36189211336 0x93c0a681950d8a) (w 0x394009805b040a 0x1f52045c0eb009a 0x34c06c87a30186 0x1541a7888b044e)) (q (w 0x53411340eb8972 0x13443a888b0dc6 0x22c46680eb049e 0x22e02680e50026) (w 0x1e8a075c70f0fd1 0x36412787e5018e 0xd3c11380d301da 0x22c44d8905110a))) (q (q (w 0x4e026801301ca 0x22e00986730319 0x39609e804d0d69 0x34c4389867d0635) (w 0x22644478de302a3 0x4ac1bc418d849e 0x129425a80150836 0x1ce200aca6f0a86)) (q (w 0x1f1c10d8d8508ba 0x1c143a18991198a 0x1fbc13b813f0032 0x3b40c6801505de) (w 0x19e409e80e5049e 0x2264416804d0026 0x1ffc437805b1126 0x19a42a640158116)))) (q (q (q (w 0x196c6ba809d09f6 0x85c49086870d3e 0xbbc1d683b10cfa 0x2464364832f0d8a) (w 0x22440098679032a 0x21bc4498899105a 0x22c02680150ffe 0x31c3e7401980b6)) (q (w 0x6406980d90f46 0x66045886f009a 0x2ac6ba8d0104d1 0x19f410b89211336) (w 0x1b2436282ef0762 0x3b455e86bf1232 0x5400c824f031a 0x2264449886f0ffe))) (q (q (w 0x16c04580130cf2 0x319a009c0130ce6 0x12e40ec40158c36 0x90c03580748033) (w 0x1fc409182390a86 0x1d6443813d0286 0xfba00dc0130035 0x126c12780190296)) (q (w 0x42c0ca86c51336 0x176c30d80750036 0x221c0c78673115e 0x13402d88a7115a) (w 0x6e009889f1146 0x227c12787150459 0x15d203ac13d0d6a 0x80427c856d083a))))) (q (q (q (q (w 0x740ca83e901a6 0x1d2460b894f1226 0x63c25c81830eaa 0x227c454804d00ea) (w 0x22e00988ad00b6 0x2ae28184a91275 0x1d4055808b049d 0x227c00d88a901ea)) (q (w 0x229c4568831009a 0x6e00988a300b6 0x4f40a1814912d9 0x36c284899e80eb) (w 0x1bc3d782030fa2 0x704127871500ea 0x1bc203ac89f110e 0x1d2045c4b914f2))) (q (q (w 0x6c02d88ad009a 0x186c24a40138026 0xce200dc5db0502 0x25640c585590582) (w 0x18b41fa404d831e 0x174c49087750d16 0x11dc4a687291372 0x17d450783f480eb)) (q (w 0x1cfc4d089d90f0e 0x11542a084a509d6 0x644026847900ea 0x1c5a088c30846) (w 0x2e5c1b187bd0136 0x6c471891d0c8e 0x14e43cf815f14a2 0x63c06886ff12b2)))) (q (q (q (w 0x13602d80130366 0x2ae5ff85c7154d 0x159c2d0841b1332 0x67c24c856914c2) (w 0x115403a40c781a2 0x12d42cc84230a82 0x8dc23c815d04c6 0x67c2b4820303c2)) (q (w 0x1d629c80071682 0x31c03a8cff06f1 0x5cc068853902da 0x6ac0d9818f009a) (w 0x13602d8013035e 0x1ac3cf801b183d 0x1ddc05d8baa80d7 0x1e5205dc5030eea))) (q (q (w 0x1a44316817b1642 0xb640038b410d16 0x59c2fa82a70ba6 0x22a407a85990176) (w 0x2e5c419802f00d6 0x34433980910c8e 0x221c418889f0e2a 0x62c02d88a70a72)) (q (w 0x228c281818f12b2 0x1c5a0804d115a 0x2ac572406b8026 0x12bc2e985128157) (w 0x2ac20d84c30c36 0x29842b3847909f6 0x34433988af0ad2 0x227c0b688a90b32)))))) (q (q (q (q (q (w 0x20c40038b41033e 0x16c45388ad110e 0x1ac0c78013009a 0x136322841a8027) (w 0x1ae1a582b907fd 0xc0a063cba70fa9 0x3400940db89f6 0x17243158c2e81cb)) (q (w 0xc142a1410b8972 0x380c43a412b8d66 0x25b40f587ac827f 0x2e4187813d00de) (w 0x222c37480530f9e 0x7c12786751132 0x802029c3dd0f6e 0x52602983dd0ae2))) (q (q (w 0x159a0a5c1e312d9 0x6d40e1416783d6 0x52403f873702db 0x14c1ef801d07ba) (w 0xf7409f4053801a 0x41e7018106827f 0x8a464d414982d6 0x191c5cb83c9106e)) (q (w 0x13c4e8416b82be 0xd1422881e5007a 0x2a0c36482a3094a 0x8540b58c0f1276) (w 0xda420d85030e6a 0xa241008aa7049e 0x230c39b8571036a 0x41c0a48e03119a)))) (q (q (q (w 0x34029818f07ba 0x17e45854053827e 0x5260f48b1c827f 0x35b20b9cd371199) (w 0x77a0bdcdab00de 0x106c0c6c5a913a6 0x6462b881b5173e 0x128a0d5c53706d1)) (q (w 0x35c20ecc56914c2 0x1cd403f8c0502d6 0x6d40a08aa70836 0x15c400e8053031e) (w 0x5061ef83dd020e 0x8920b5c5710319 0x2d1a0c6c571036a 0x15a44b681d908d2))) (q (q (w 0x7961ef85710406 0x2e5c095853f01bd 0x19920f8c57112da 0x2a94240816714ba) (w 0xf741ef81e503e2 0x14c003819f031e 0x642029c141020e 0x41c1ee805307be)) (q (w 0x50603f8cb680a7 0x64615782ab03e9 0xc9c6d0849b0e6d 0x6443b741e5801a) (w 0x55e0fb81568323 0x55c19985990ec5 0x35ec4638cb7119a 0x340c7807f00f2))))) (q (q (q (q (w 0x51c0a28193070e 0x2d843f241458cea 0x1d4c57285c1125a 0x2f1c21a41478972) (w 0x12e43d18147828e 0x63c1ee81190402 0x93c06980d900a6 0x466339867501da)) (q (w 0x64e7118183196d 0xe1446388c50321 0x1fc03c80731af6 0x63c0c981918666) (w 0x1b9436289870cea 0x65436187490d8e 0x32fc1068cb68327 0x266c4c3818f0322))) (q (q (w 0x1d2436386e50d8a 0x64c12781950d86 0x55a0c8c00d003a 0x160c03c807305ca) (w 0x238c5f8891d0666 0x1d840c8867511c2 0x4640ca86c5130e 0xf7c00e83dd028a)) (q (w 0x7457c800d00a6 0x7208cc3dd07be 0x32ca0a2c3df1a46 0x2e5c1e4815f0a62) (w 0x1f543fa83cf0c8e 0x6b40a2807f136e 0xf7c00e818f034e 0x7460281190cea)))) (q (q (q (w 0x367208cc18f07be 0x63c4db85db16c2 0x3640a34145803a 0x1e8c02a82010972) (w 0x14c0c783dd0d6a 0x59433a867301a6 0x9320a3c67507ba 0x14c08d801905a6)) (q (w 0x46400e800d0cea 0x35dc3068c9882bf 0x275c12682cf0592 0x93c0f281658bb6) (w 0x266c33a805302be 0x5140a381950d8a 0x420a2c11907be 0x176c1268a2105a6))) (q (q (w 0x51433a818f0236 0x4641ef801d1c0a 0xcc418480a68023 0x11c10c80790666) (w 0x11e4a786fb032a 0x122a008c01102fd 0x29e2b986e907be 0x34c0a6808b049d)) (q (w 0x466008805307ba 0x440bf86750381 0x2ac419d87c6828b 0x52c2b3813d09f6) (w 0x51e008805303c6 0x50c60789bf12d9 0x51c0c78011027a 0x13ec1da8ae48297)))))))) (q (q (q (q (q (q (q (w 0x7a4101856703b2 0x514127814b0022 0x5360bf86750232 0x2a240afc5c10b69) (w 0x1a2c25a8deb0a82 0x298466d853b0d1e 0x282a0c8c96d0ace 0x231c466845102e6)) (q (w 0x5ec4cf41939192 0x6440f58dcb0846 0x1b144908193031e 0xd0c1bc417b832a) (w 0x5340bd8da10f8e 0x52c0ca86c51336 0x14c0a2824f028e 0x5fc33a8119001a))) (q (q (w 0x59c3d541458022 0x108c4cf806f09f6 0x1543f6824f0286 0x51443e808d10ea) (w 0x464008805307ba 0x29a037c17f0cea 0x29e006806f00a6 0x562ed84050029)) (q (w 0x5fc0a580a90329 0x1f1c1bc8067049e 0x70412780151b42 0x14c1ee81190292) (w 0x29c006806f0022 0x4419d811a80a7 0x2f40d0837880df 0x440c7806f0322)))) (q (q (q (w 0x340298007033e 0xf7c00e8121020e 0x1ac2008c011031e 0x4da029c0830876) (w 0x120c6278423012a 0x3fa037c50109fa 0x68a041c01107c2 0x30a410040958976)) (q (w 0x140c02c40a78306 0x2a6053824f1956 0x41e3a186fb02c1 0x204c40285990151) (w 0x20744ad881b07ba 0x2082054c0111c2a 0x206c10c80a9001a 0x4440b801112b6))) (q (q (w 0x8ac1ef81648153 0x25dc054801107c2 0x2e4c041801107c2 0x3fa041c01107ba) (w 0x108c02c40a98022 0x46e03889768233 0x46c3d241379026 0x64208dc0110406)) (q (w 0x2a419d811b0382 0x31f208dc0111026 0x442ab811b026e 0x5842cc87de8237) (w 0x1fac24885bc826f 0x256a0a1c567130a 0xa5c119414581fe 0x52614b83ee828f))))) (q (q (q (q (w 0x2b7a0a5c2970c51 0xa5c06f414d852e 0x58614b8bde81bf 0x122a0b2cc470039) (w 0xa5c4eb4167852e 0x5fe14b8c8482f7 0x720c7c297089d 0xa5c05b41918882)) (q (w 0x64e14b81de816f 0x8220cac2970499 0x87400e41a1852e 0x5ae14b816a803b) (w 0xd220d1c0071681 0x864622894108fa 0x2abc2fd827d184a 0x204c6558e150176))) (q (q (w 0x140c40c88050cf2 0x208440e85990346 0x4440b80a91036 0x2a6008822b0106) (w 0x4c461280b70035 0x176c5b08a211792 0x4440b8083011e 0x3400880a90456)) (q (w 0x20e008814507c2 0x1362d6804d0cd5 0x2e4a041c3e10105 0x46c04183dd0022) (w 0xf8400680110456 0x68c14680a48023 0x26844be8cef0ab6 0x19743c3878f1372)))) (q (q (q (w 0x17440a40838b32 0x385404184fb0a06 0x201440e80ff1026 0x1f8440d8821102e) (w 0x29619580110026 0x2a6008801301fd 0x2de0918165024d 0x25640918c5503cd)) (q (w 0x176c4078817024a 0x49c63780b68237 0x64405841258246 0x25f440b801d0032) (w 0x4943f3824b0e1a 0x2a42ed861b0236 0x2084407832b014a 0xcac0a480110026))) (q (q (w 0x44009822b0022 0x2960088d66803b 0x1fbc08f80010229 0x223c44a888b0062) (w 0x2941a780111122 0x377c33c801d0cea 0x2a40b388428153 0x72054c01d0ae6)) (q (w 0x8444341159086 0x1664008832b0ffe 0x2c2010c2191132 0x46208dc18300de) (w 0x86405388a10a06 0x22a407a889f0b32 0x4441888a71146 0xe1426f40a78656)))))) (q (q (q (q (q (w 0xacc10c80210ede 0x864a98705125e 0x231c24181830775 0x254c386897d0042) (w 0x1d9a092c1150152 0x53c50187fd01d6 0x13e42b68543083a 0xcac54082010212)) (q (w 0x3ae05a8747112a 0x23cc09b86ab0a29 0x5fc56c828a8213 0x6740498099029e) (w 0x42407c802f039e 0x4644a084790546 0x18c07580b10846 0x21141a780110e8e))) (q (q (w 0xcac71188f3016a 0x740928b951192 0x45405480a7069e 0x238401088e2805f) (w 0x2a4053834f005e 0xc390402f822a 0x1bec3968ba5051e 0x1f43b3876508fa)) (q (w 0x86435389cd0096 0x3d444f87150b32 0x20c445388a31152 0x2572001c011110e) (w 0x222c70b804b86fe 0x1e44211870f0df6 0x166410c8d4f1282 0x1c8a049c503069e)))) (q (q (q (w 0x53c5ca864706e6 0x2660cf80110332 0x53c5ca83730e8d 0x26404980b51c56) (w 0x67c00e81c50222 0xbc00381a30006 0x138a053c0a9022a 0x1dc23e84ff0a0e)) (q (w 0x31144a080e701de 0x230c48e84230cc2 0x237c47088e317e2 0xc1a780a7107a) (w 0xcac01780070346 0x46c6774003822a 0x35439787550efe 0x23dc46688990656))) (q (q (w 0x4445688fd0566 0x2e541b98772805f 0x71408880f3029e 0xbc0cf810301f6) (w 0x45400188ad11ce 0xe054801d0022 0xbe28180410b21 0x6425c8495045d)) (q (w 0x103200cc5db0c36 0x232c2bf81fb098e 0x25f423d847f051e 0x1d9408c86fb1596) (w 0x2c44c785030ece 0x228c10c889f0032 0x20c445288a7115a 0x2a41958011110e))))) (q (q (q (q (w 0xc08a817b0ada 0xc05480188083 0x23844c788c2814f 0x25f405380b1005e) (w 0xd3c382870d1226 0x15b42ed832b0496 0x104001811502f6 0x3543b3898e814f)) (q (w 0x65400c82a70162 0x29c44c88f7119a 0x15b4054832b0082 0x106001811502f6) (w 0x16f40a3802b11d9 0xb440ce896903ba 0x34c30d8195092a 0x2b2c038849b0f5e))) (q (q (w 0x228c44f898f0eca 0xcac00888a7115a 0x15b42ed80a9003a 0x67c001811502f6) (w 0x32d2015c0410346 0x35746fb812305a2 0xfe42cd865a814f 0x1d9c489870f0f0e)) (q (w 0x23c15380a7131e 0x2640ca834f0346 0x440e285030222 0x2660bd856d0346) (w 0x1c3c37d804b07f1 0x263c0ca8767054e 0x223c4708bf11186 0x74195834f0132)))) (q (q (q (w 0x4540bd856d0152 0xac02081a30006 0x48c00d8c908057 0x104015810301f6) (w 0x440548003011e 0xae0088cec8007 0x8442140418006 0xd3c3748d35064e)) (q (w 0x86001801d0082 0x34d419380931085 0x840d1802b0dfe 0xc6d08003003a) (w 0x2c444681508043 0x280a025c34f0656 0x264448983310c22 0xec41cd40938432))) (q (q (w 0x9dc1ff8b09004e 0x210c04987050e92 0x12c10084b90ada 0x74195882d1136) (w 0x164c3748041069e 0x9e00183270e6e 0x2794177800f0931 0x15b4049870504ee)) (q (w 0xcac00882010972 0x322007c6e9069e 0x264c38284cd1342 0x12e1a782770636) (w 0x12c1bf8a2b007d 0x11e423d847f0b2e 0xf4c63681191282 0x210c10c800f0162))))))) (q (q (q (q (q (q (w 0xc9c013867310a2 0xcac37485930e6e 0xd3c0108003003a 0x3e00186ff0082) (w 0x2634010c4bf13b9 0xcc416f80d308c2 0x9e0a7834f12ba 0x39c264871d0959)) (q (w 0x13a4272865b0426 0x251c5658787131e 0x12e37b86f91322 0x19cc2308021105d) (w 0xcc401382df01a6 0x1cdc3e3804b12ba 0x126410c814f06e6 0x210c3748327017a))) (q (q (w 0x6fc0e381c50222 0x742818041069e 0x3c0d1819f0006 0xc6d080030dfe) (w 0x1e9442484868007 0x1a3c3f385e503c2 0x16640f7839f074a 0x2dc103400f903a)) (q (w 0x8ac07f8813001e 0x203c40d880d0006 0xcac00880130fc2 0x1d405584a2803b) (w 0x8ac19e856914c2 0x74010c19f01a2 0x4c407881b0006 0x614103401d8022)))) (q (q (q (w 0x204c007817b0362 0x2034001822b01fe 0x7419587e1101e 0x8400880131036) (w 0x44009881b101e 0x3404202401d8006 0x8661081cd100e 0x28ea013c8430039)) (q (w 0x1c540e540418406 0x32bc02087d08133 0x8642cc81c10162 0x4445388a91ace) (w 0x55c65440418656 0x5c02480a3112a 0x1dbc01f8331070a 0x244c4c8892f0432))) (q (q (w 0x5e1a783ff0e0a 0x16644a9870f02f1 0x2c2053cdd9007f 0x70427d8b370a2a) (w 0xacc5168b870406 0xcac10c80a7002e 0x8f2053c041069e 0x13ec23c8993141e)) (q (w 0x1c2c4ec85670ad2 0x7546b940a992a6 0x231c3e589c70152 0x1041a780a711e6) (w 0x29e001801d004e 0x29c054c021040d 0x29e00e80030022 0x1ba469a82b3002d))))) (q (q (q (q (w 0x70405840178056 0x9dc382899100a2 0x13dc3e5837905de 0xac4218219002e) (w 0x4405386e9064e 0x5e00e80030656 0x19d401882bd1a79 0xc5c0af40518baa)) (q (w 0x186c3478a670a82 0xaf420d8cdb09a6 0x1f2c2b38a610156 0x1c0cf80a78022) (w 0x5c013804100a2 0x50a020c003003a 0x67c00180410bb6 0x80c24c4041802e))) (q (q (w 0x32bc1bc873700e2 0xc9c69a82190b32 0x10400b81a30006 0x6dc05e4027804e) (w 0xac27b87cb06f2 0x7400b8041004e 0x1dbc42140178006 0xaec3828385125e)) (q (w 0x1efc1d287e91896 0x7540eb88010fc6 0x1f2c058819f03a2 0x377c6d081c1014e) (w 0x2264001832b11fa 0x440098821115a 0x368200ec01711ee 0x5c410801d0152)))) (q (q (q (w 0xe00880130006 0x5e3af87a70469 0x7607b84251839 0x52200bc03b002d) (w 0x210c40640278022 0x5f45888df88083 0x1c6065853312de 0x10a054c011182d)) (q (w 0x2ce433740438506 0xa1a055cba7027e 0x79a05ac28f03f6 0x1ecc055813f0bba) (w 0x14b40f640b78faa 0xa05ec5f9096a 0x16c0204003801a 0x10600186750022))) (q (q (w 0xbe125897f005d 0x224444780011115 0xc4c16d40019132 0x3840604087810e) (w 0x36d404380b11b72 0x1fbc00085d5057a 0x1ba401886710e12 0x221c3ff889512a6)) (q (w 0x10407f832b1132 0x19d4008800300b6 0x44018811e8003 0x3fc02886750002) (w 0x4008800300b6 0x8440d04001814a 0x1ba402080110006 0x3162018c0010cea)))))) (q (q (q (q (q (w 0x23c2ed8021169a 0x16c40680310002 0x19d437480110006 0x1f3c2788bce8003) (w 0x34c07e850d0532 0x256c195805702a6 0x42b8801100b6 0x256a010c8990006)) (q (w 0xc008805b1086 0x113444540318002 0x225444780211bc6 0xcac00888870ffe) (w 0x42b8803102f6 0x54c0c740218006 0x1062b8802500ae 0x16c439a82df1571))) (q (q (w 0x2a9c31686fb0836 0x33bc49a8755036a 0x5ec454889f01ea 0x2c445185030ae2) (w 0x16c4ad80310082 0xcac00180010022 0xdc222841080a3 0x10740b040378272)) (q (w 0x21e06980f909d2 0x106c0438d29006d 0x1d240da8aa71342 0xd14566889f19de) (w 0x22a4451850300a2 0x6ac058857102f6 0x16c4ad80310082 0x419580030022)))) (q (q (q (w 0xdfc1c286e0806f 0xf92028c2b309be 0x1fa432d8463099a 0x1c143c385610afe) (w 0x29637c899112fa 0xb7c1bf84ed0b61 0x238c6ee80a512ba 0x1cd410a805111d6)) (q (w 0x6d4553841b0872 0x2c42b8817b0cf2 0x16c4ad80310082 0xcac00180010022) (w 0x8601b834f0042 0x6d4553821519d5 0x23f444c832b00a2 0xc000857102f6))) (q (q (w 0xde00888ad0062 0x24bc4c882150169 0x1b8c20d80450e6a 0xacc01b81b5154e) (w 0x213447788fd11ce 0x15f40108899115a 0x16c4ad80410162 0xc42b8817b0022)) (q (w 0x5b419580030002 0x16c4ad80310082 0x419580030022 0x34d422687368043) (w 0x1bfc19580b10a06 0x210c020802b069e 0x16c000895b0656 0x368400880210006))))) (q (q (q (q (w 0xbf40d440378042 0x16a425f814d041e 0x15c40da818d0c3a 0x4402d895b1086) (w 0x40108037008b 0x158a01bc32b0006 0x10b4114862505ea 0x1164332841b0e6a)) (q (w 0x12fc5ca80df0016 0xdc0da80450c3a 0x256c01088430082 0xc2b8801100b6) (w 0x672005c0010656 0x2e5406f8ad70a7e 0x106c39a85710256 0x16c4ad81b5154e))) (q (q (w 0xc2b88031033e 0x2c00880010656 0x1e14124814c8043 0x326a018c57104aa) (w 0x4e40b889e9048e 0x34c54d8086806f 0x1061958215006e 0x4e46a789a3010d)) (q (w 0x1043c2844b0b2e 0x15c40e285030aa2 0xcac01881a3033e 0x840154041869e) (w 0x6ac02086fe8057 0x210c015800b000e 0x4402d895b0042 0x846d080030002)))) (q (q (q (w 0xcac0018001008a 0x25ac06f402b8042 0xac0da861d172a 0x2c0cf80211086) (w 0x16c000895b0ae2 0x6001832b0022 0xe5d3804d0cdd 0x2e2d78b990e79)) (q (w 0x8663580f11441 0x91c3228a8f0835 0x25bc3c58a770ac6 0x34000402b8b5e) (w 0x44072880c8003 0x168448786408083 0x11611085690ace 0x1f02026c5270129))) (q (q (w 0x208c09981af0442 0x135c06284c080a3 0x180a02dc543030e 0x1462043c12d0ba6) (w 0x204c043c087073e 0x2564078817103a 0x4c0008dc71015 0x3442180a58022)) (q (w 0x3160008168816b 0x2d2064c0010f41 0x4452540cb804e 0x403340d58002) (w 0x3866e380ca81bf 0x19d402040a98152 0x166403188568083 0x204c24188210052))))))))) (q (q (q (q (q (q (q (q (w 0x2bda014c81b103a 0x256c1598029012a 0x394406881d102e 0x38402080cb0152) (w 0x18e42180298022 0xa4054c3eb0191 0xfac00080548193 0x26a2065c0c90052)) (q (w 0x21f408c80df010e 0x21c4414887515a2 0x18c06480010022 0xa41f580cb049e) (w 0x3961f5802881c3 0x443a808701bd 0x35606a8028810f 0x333410a83811ac5))) (q (q (w 0x165c497870f0f0a 0x33bc20a86550eaa 0x21d456889a91106 0x384064800110de) (w 0x18c06a82b30196 0x32404340cb81ca 0xfac065806301aa 0xa40008b9b0052)) (q (w 0xa6000802917de 0x29c44181d703dd 0x9c02a80df001a 0x1fb41d2887d0cea) (w 0x44438886f011a 0xa405a800110fe 0x3c090802c804f 0x2034407881315ee)))) (q (q (q (w 0x4400988211036 0x3402080b50052 0x70a007c02707d6 0x37c3d081b500aa) (w 0x9e00780290002 0xfac00880130289 0x3e006800f004e 0xacc2fd80d10175)) (q (w 0x68c40b8e15018a 0x204c4078805001e 0x4c410881b0b32 0x31400740278022) (w 0x44068800e8053 0x203c03a800e805b 0x9c00880131036 0x44009822b005a))) (q (q (w 0x256a013c029173a 0x4c007801101a2 0x2241f580270022 0x3392013c001001e) (w 0x3c04480110026 0x3e00680270002 0x6545ce8b4d18a9 0x4c00780ff0456)) (q (w 0x7e2009c0a50022 0x1fc0c4402783b6 0x4e00680128053 0x288464c402d8152) (w 0x176c0bd801b0596 0x16424287ab032a 0x15412789a90846 0x2d443a8829001e))))) (q (q (q (q (w 0x19c016800110f2 0x81c033401b8002 0x21f400d808d001e 0x4c1f580010022) (w 0xb414480de8023 0x4c1f5800f0022 0x340098001026a 0x2006c37d0003)) (q (w 0xefc000400f85e6 0x4e13380008023 0x200dc1590001 0xf14000402d873a) (w 0x16600682ec8083 0x2031c3e30001 0xf9c00040679c6e 0x21e1cb800080eb))) (q (q (w 0x2046c3990001 0xe2c00040a587b6 0x2a61c68000814f 0x205ac3c30001) (w 0xe4c00040bb8782 0x3260b18000818b 0x2065c00d0da5 0x2f0c00040d19782)) (q (w 0x37e1c8800081ab 0x2070c00d19cd 0x3425340e58d9e 0x3c63c0800081d7) (w 0x2079c4d10001 0x304c00040f59992 0x28600680a081ef 0x2057c0af0001)))) (q (q (q (w 0xbec000406580ca 0x3ee00681f281f3 0x207ecd1b0001 0x340b740398072) (w 0x40e1c7800081ff 0x2084cbfb0001 0x340234001819e 0x1f842818082801b)) (q (w 0x204c40d88211c2a 0x33ba023c81d100a 0x1ec371406f80de 0x3b437d8cc501fe) (w 0x20e04c88ac80f7 0x1a3a04cc99507f5 0x33e0548bf50b6e 0xacc6b1876f0541))) (q (q (w 0x33e06783f681ff 0x1b8a088cc1700cd 0x1c144a9811580fe 0x3fe67180ff125e) (w 0x208431b82190641 0xacc07f881b1016 0x35ec03380a50222 0x29460b40ff80ce)) (q (w 0x80c461411980ce 0x1b8c3ea8d2f0237 0xa6c03f80b11972 0x3fc0528b9d003e) (w 0x338c03381190566 0x86401f40ff80ce 0x206c40588210c6e 0x19c052811901fe)))))) (q (q (q (q (q (w 0x383a01fc0671af6 0x2fc016804112da 0x29401f819f0a86 0x11ca01fc3f7019e) (w 0x382000c001013a 0x65a04ec2750dba 0x29bc65c807f018e 0xfc052814100ce)) (q (w 0x19a05fc0670232 0x2fe05f80c799c6 0x106c3e280b30a85 0xe7c3828bf515c6) (w 0x1dbc3708c1d125e 0x29bc01f82590026 0x206c10c81190566 0x2ce03380bf1016))) (q (q (w 0x106c3e28acf102d 0x1dd45fa8ae300de 0xe7c396897d0e0a 0x1dbc37086e7125e) (w 0x33e03382190566 0x1c1430b89131405 0x3fe10c895309be 0x3ee13c86dd01f5)) (q (w 0x1dfc1cf86ad0001 0x385407d823d025a 0xd343e28203102e 0x33c07f83470696) (w 0x1dc03e80b11956 0x2cc409801f173a 0x206440d880b0432 0x46415980bf100a)))) (q (q (q (w 0x19a000c06714de 0x600080b39af6 0xcb205fc6710729 0x2fa067c2e3068e) (w 0x16a000c0670002 0x383c0c5805b8082 0x2fe003819f00e2 0x2fc45780510121)) (q (w 0x29401f80010ce2 0x176c054864c8003 0x1fc467803f941a 0x146338857300ce) (w 0x14403f821f119d 0x15cc3388b9f00ce 0x208c300803e80a3 0x407b867100a2))) (q (q (w 0x38c17440018ae6 0x28842e2802c807f 0xfdc2a2801101d2 0x31434840018002) (w 0x11ca028ca0d0bb6 0xacc03580cf007e 0x32dc4628835199a 0x1fc03c8d7b182e)) (q (w 0x1b0c4c386e50e0a 0x2c455e86c50d8e 0x144052813d00ce 0x7c2b9800107ee) (w 0x358c04e8ccc807f 0x212a035c2b300d6 0xacc6b1806b01f6 0x25f43ba806e80d7))))) (q (q (q (q (w 0x1b9c497806f8e5a 0x80c40b8e1500d6 0xd2c1a683470f8a 0x1dc0588cab01fe) (w 0x2074409801f173a 0x864052880f00a2 0xfc40288191036 0xfdc000857300ce)) (q (w 0x343a000c06719c6 0x125c5a68c1d18aa 0x4033808f1026 0x14670a8590807f) (w 0x1f143c680b919b1 0x3440158c1c80d7 0xc3e240218042 0x1aa001c345069a))) (q (q (w 0x25f402888170406 0x1f8441089530e1a 0x7c40a8b9d101e 0x19c01f881d014a) (w 0x1f144988c1c8057 0x13ec28280d101aa 0xc052880f089a 0x18cc0158021180a)) (q (w 0x203c409801f102a 0xfc40e8001014a 0x344c65a400380ce 0x1fc5ce8d190022) (w 0x23c001800100ce 0x5cc281811a8043 0x2c438480ed0182 0x2334371801f07fe)))) (q (q (q (w 0x1fc60b8b9d0476 0x19c0108003014a 0x1c1430c8a488057 0x3b43ea8ae319b2) (w 0x18cc05884fb174e 0x305c6bd801f032e 0x19c010802b00fe 0xe0638003014a)) (q (w 0x208a00fc0670812 0xc000801f195a 0x7f4218400180c6 0x1d2401382a9055a) (w 0x6c70740038e0a 0x17aa00fc071017e 0x6cc0cf8c05008a 0x19c00080a50222))) (q (q (w 0xae00d805a8043 0x29436880af1bf1 0x62a01fc001033e 0x67c01f8e0f0056) (w 0x3012015c001000e 0xac0c080af0366 0xfc40108067033e 0x860008119034a)) (q (w 0x7e000801f0055 0x8408c83f10051 0xb2000c00100ce 0x208a009c0130176) (w 0x2940008671003e 0x2fc47108cb68003 0xacc66686e10e1a 0x32dc0ba87d4803f))))))) (q (q (q (q (q (q (w 0x603a80008043 0x147407c80c903fd 0x19a014c0010b92 0x16ec016402b973a) (w 0x1a342e085c30a92 0x111c236402d8b92 0x3cc11a80690102 0xb400880b50082)) (q (w 0x453786590066 0x428c4005800a 0x460008529014e 0x1409e80db1505) (w 0xac0148011094a 0x147408580b10f1a 0x19c0c5809505ba 0x31d43f540058002))) (q (q (w 0xb740858303000a 0x25ba002c00100c6 0x1724181800517fe 0x435a40058002) (w 0x15c0e4810c8023 0x12e421a40298ae2 0x4400080291926 0x84c0498dce8023)) (q (w 0x12e402a80cb0e22 0x254c382800100ce 0x40c0088025019a 0x1456686790002) (w 0x338a008c0670316 0x1074274874300f6 0x256c12e8161042a 0x2c400080670ae2)))) (q (q (q (w 0x22042268d7a8057 0x62c56680cd0632 0x1fc32e88cc805b 0x107427489a10f0e) (w 0x8a43c284db0b2e 0xac07280f50012 0x1bac016857112b6 0x19c00880b10f1a)) (q (w 0x62c0028acd0002 0x6600080188023 0x64012c0250051 0x414440198002) (w 0x2084050835c8053 0x1f1440b880b1956 0x125458b402d8cf2 0x1fc3d988cd0c36))) (q (q (w 0xa460b802d00da 0x176c00c80b10dd6 0x4033818b0022 0x70a008c005159a) (w 0x42b880df0382 0x1fc65b8cb88033 0x4400081c08053 0x97c03f8172805b)) (q (w 0x338c03f80208067 0x35ec4a987051322 0x206c58a88208043 0x305c0198021103a) (w 0x1bd40f04021959a 0x429c817d00ca 0xcc00a80208067 0x6401680b10f1a))))) (q (q (q (q (w 0x1400080670022 0x1c9c075400580c6 0x8c4467829d013e 0x1b0c35c88350faa) (w 0x1cc03c807f180a 0x35ec4a987050e12 0x1f541a688748023 0x364c00880158212)) (q (w 0x944ad800500ce 0x52a00cc18b0002 0x15c403380191b1a 0x364a00cc001004a) (w 0x199a008c18b0022 0x13c20b80090b56 0x262b880f70bfe 0x231441a823f0fa9))) (q (q (w 0x1fc387894f0d76 0x1294273874300e6 0xac00881110012 0x62c00c8acd0dd6) (w 0x2c44ad800500ce 0x2600080250f1a 0x2c0c989550045 0x15c403381290017)) (q (w 0x74c4a940118002 0x4244648875119a 0x44ad80670222 0x17f41b483b28033) (w 0x14e40be801b01fa 0x182a010c001033e 0x106c2d58627001e 0x3dc5cf816b0cce)))) (q (q (q (w 0x4456680210032 0x15c4012878d0012 0x21d2004c00100ce 0x3e03f87d50052) (w 0x3c4098183102d 0x305c4a9870d12fa 0x40c0c580670012 0xd34405400f8002)) (q (w 0x8600a80118f8a 0xb9a007c00f0222 0x19f43ae876d13ee 0x1e4438283fb15a6) (w 0x344c882ad0ece 0x233c06c8331096e 0x1f5443a8cb7118e 0x42446288351186))) (q (q (w 0x8e2f880670002 0x265c19889910005 0x24c2b68306804b 0x264419684b905be) (w 0x206440280010006 0xe03382191046 0x25f40138077074d 0x37400183ff0e1a)) (q (w 0x208c10c802501ae 0x204c40b880b1036 0x8c40288190f8a 0x23467d400380ce) (w 0x8e25c86b5025e 0x62c00780210005 0x19c0028009182e 0x1d543418a728007)))))) (q (q (q (q (q (w 0x231c467800d0132 0x230c3ea8875196e 0x3e033800100fe 0x206c41182190049) (w 0x1f1440988171016 0x19c00788051032 0xc058878d0042 0x14033818b182e)) (q (w 0x2bfc46d40038012 0x1ecc382849d07f6 0xcc4036823b1322 0x21d465b81bb096e) (w 0x19c00281090faa 0x3e00480030222 0x12745498aff0fcd 0x264440e87a50e0a))) (q (q (w 0x265c19882b30562 0x1e32010c82300ce 0x86401080d30116 0x3c3e2880b1036) (w 0x44403380050002 0x54002c0090006 0x44400280110222 0x229c0838082800b)) (q (w 0x554274400f8fa2 0x108c19886f91596 0x5740078cd50432 0x98c3c68221159a) (w 0x68c29c808902fa 0x240018005000e 0xe03a806300ce 0x202c40b802f1041)))) (q (q (q (w 0x29400140058bb6 0xc293805c8007 0x4a400580098002 0x42b8806300ce) (w 0x3e00081048017 0x256c03381150031 0x21c31340118002 0x3b467140158bfa)) (q (w 0x44ad80670022 0x106a007c00f0162 0x540338b9f02d6 0x2c00780010ae2) (w 0x178c354400b80c6 0x1e9c0dc823501e6 0x147401d80030002 0x3442007c0030002))) (q (q (w 0x15ec25c804d1bd6 0x46000800300ce 0x207427089151405 0x5607689011956) (w 0x233a00cc1411a5d 0x1fc15987f5108e 0x114c0cd40219b26 0x1fc41a88cf11b6)) (q (w 0xd2c1a3866f0b2e 0x140427e8019068a 0x966c980210566 0x138470a85531301) (w 0x35ec01288230fce 0x204a012c067180a 0x39c07780150226 0x56000806701da))))) (q (q (q (q (w 0x4f404b80210445 0x13ec5d384590a8a 0x19c00a8c05004a 0x3c00880b10006) (w 0x560338ce30016 0x19fc34080fb003d 0x34039877f0bee 0x231c4628835119e)) (q (w 0xd1c33785970212 0xacc00c83450696 0x3c00080670222 0x1ba00fc00b0162) (w 0x902010c7651226 0x165c3ad866f08be 0x844c78c450426 0x208c40d8813083e))) (q (q (w 0x301400f8819101e 0x4405880670002 0x47200fc00b001e 0x3bc40b88130042) (w 0x7c076890101ce 0x2c400580670002 0x3f45d380b30022 0x19c6718003002a)) (q (w 0xb446b48cfa8023 0x1ecc1a280b70156 0x32dc46d806d0132 0xc08b80010212) (w 0x5600480b100ce 0x1fc66b805f0f65 0x6c07e80ab00da 0x54001800100ce)))) (q (q (q (w 0x244c02140158222 0x12542af85f90e92 0x2e7462a8e0108f2 0xc3d380670aa6) (w 0x3c45ce401f8002 0x3f40558377183a 0x205c40d801f0fce 0x1e9c00a8cab1046)) (q (w 0x4400780030002 0x18c00480b100ce 0x2342a240098016 0xc5d3845919f6) (w 0x3c0048ce2801f 0x2603380630022 0x37ac03386691a21 0x5dc06180010972))) (q (q (w 0x2c00180010972 0xacc08a8018801f 0x2c40338c050222 0x4402388168023) (w 0x400780b10166 0x19c67180090016 0x40428d8022801f 0x5dc6f5854d0cd2)) (q (w 0x4600180010972 0x13a468c867d18d9 0xe7c3a187910cb6 0x233404c800d0a06) (w 0x4243718cb7118e 0x3b400080671b26 0x2400780110162 0x360338ccb0016)))))))) (q (q (q (q (q (w 0x208c698806109b9 0x205c41080050a06 0x2c4006880f0fc2 0x2c004800f0022) (w 0x16031806719c6 0x1403381210005 0xc0008016800b 0x1e1401a81bc8013)) (q (w 0x4ea005c0010006 0x8a41238037015a 0x3d40728a510016 0x19c2b881ab0062) (w 0x2564003819f0006 0x14e40208d190012 0x123a005c001000a 0x276462985fb08ca))) (q (q (w 0x43c21086f709fe 0x247433083311292 0x237c005809b17e2 0x4440d9834f0566) (w 0x2244ac808501da 0x56c00487bd0346 0x1429c80411a32 0x124029400b80ce)) (q (w 0x39c21186ad0ede 0x25244a0879101de 0x140c10c85991a9e 0x205c40d87e10566) (w 0x2c402880f12b6 0x243de8d1902b6 0x429c80670082 0x68c0448959010a)))) (q (q (q (w 0x30140334009800a 0x2e00281110366 0xf45dc8a691839 0x6c05e80130836) (w 0x400180fd174e 0x260c3248548801b 0xccc47a86f7094a 0x4c6ad800c801f)) (q (w 0x864001800f05be 0x32ac00d80671036 0x382006c00112b6 0x263c36f87670d5a) (w 0x740ab826b04e6 0x1f400680d301ce 0x67c11b82b300ee 0x86440788050346))) (q (q (w 0x19c044895b1036 0x1429c80fd174e 0x3072006c0030002 0x3407886310f4e) (w 0xc07e8ba7056a 0x144ac80010a72 0x196a006c00b102e 0x244c02c87870c6a)) (q (w 0x55c135898f0dde 0x3bc03b800100ce 0x12c4ae83310146 0x2404882b51956) (w 0x206c10c880f100a 0x19c044800112b6 0x343de85030fc2 0x2c40b80050346))))) (w 0x13 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,12886196256),(3,1761313),(4,123158188703902),(28,1139534411521564825),(49,183),(51,46),(58,159),(68,12214255649),(82,193),(272,136904298438801),(587,86871082917935),(668,105563720744993),(834,888878731603387024313852297264),(886,886440030384621484789832400926),(1008,9150449851754554531870),(1197,127004197142558),(1663,123705595469969),(1664,132506251927705),(1797,864777999538044961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x19c11084971c15 0x1429c80630012 0x1fc67f8e0a8017 0x18c004800300ce) (w 0x1bb2006c0050a72 0x86415985990d0a 0x208c3f0881d1042 0x34407895b1036)) (q (w 0x2468080390016 0x1c29c80630112 0x40338005033e 0x5280750006) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h61 h95 h97 h103 h109 h110 h114 h117
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3959,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z890 18),(R u95 Z1633 95),Z2901⟩,⟨⟨(R u7 Z321 7),Z4047,(R u7 Z321 7),(R u7 Z321 7)⟩,(R u82 Z1103 82),Z2017,(R u61 Z3186 61)⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1285,Z2228,Z3602⟩,⟨Z714,(R u61 Z1456 61),(R (R Z2615 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,Z948,Z1754,Z2958⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u95 Z1160 95),(R Z2059 u103 103),Z3325⟩,⟨Z594,(R u82 Z1329 82),Z2256,Z3665⟩,⟨Z778,Z1501,Z2665,Z3895⟩⟩,⟨⟨⟨Z187,Z4005,Z187,Z187⟩,(R u18 Z983 18),(R u98 Z1827 98),Z2998⟩,⟨⟨Z455,(R Z4103 u103 103),Z455,Z455⟩,Z1214,(R Z2114 u97 97),Z3452⟩,⟨Z620,(R u95 Z1379 95),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3722⟩,⟨Z794,Z1534,(R u117 Z2732 117),Z3917⟩⟩,⟨⟨⟨Z288,Z4025,Z288,Z288⟩,(R Z1048 u53 53),(R u34 Z1911 34),Z3112⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1236,Z2170,Z3536⟩,⟨(R u109 Z663 109),Z1424,(R (R Z2460 u47 47) u64 64),Z3787⟩,⟨Z818,(R u127 (R u95 Z1589 95) 127),(R u117 Z2787 117),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z391,Z4051,Z391,Z391⟩,(R u82 Z1113 82),Z2025,Z3221⟩,⟨Z556,(R u18 Z1290 18),Z2233,Z3616⟩,⟨(R Z721 u110 110),(R Z1468 u31 31),Z2623,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,Z1780,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1184,Z2068,Z3335⟩,⟨Z607,Z1337,Z2261,Z3683⟩,⟨Z782,Z1510,Z2679,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4011,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z999 82),(R u98 Z1837 98),Z3010⟩,⟨⟨Z497,(R Z4110 u103 103),Z497,Z497⟩,Z1223,(R u34 Z2125 34),Z3465⟩,⟨(R Z643 u45 45),Z1398,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3758⟩,⟨Z804,Z1539,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3921⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4031,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1059 117),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1251,(R (R Z2195 u47 47) u59 59),Z3543⟩,⟨Z677,Z1430,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3794⟩,⟨Z822,(R u127 (R u95 Z1597 95) 127),Z2794,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3967,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u34 Z1723 34),(R u61 Z2918 61)⟩,⟨⟨(R Z400 u71 71),Z4057,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1120 82),Z2051,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z562,(R u18 Z1303 18),Z2240,Z3620⟩,⟨(R u7 Z729 7),Z1479,(R Z2643 u119 119),Z3864⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,Z964,(R (R Z1793 u97 97) u103 103),Z2968⟩,⟨⟨(R u65 Z440 65),(R Z4079 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,Z2093,Z3384⟩,⟨Z612,(R (R Z1366 u31 31) u59 59),Z2267,Z3691⟩,⟨Z786,Z1515,Z2690,Z3904⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),(R Z3017 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4115,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1227,(R u34 Z2137 34),Z3491⟩,⟨Z650,Z1403,Z2344,Z3762⟩,⟨Z810,Z1545,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4035,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1070,(R u98 Z1944 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z534,Z4151,Z534,Z534⟩,Z1267,Z2211,Z3561⟩,⟨Z698,Z1437,(R u117 Z2525 117),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z1606,Z2859,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R u98 Z1739 98),(R u61 Z2931 61)⟩,⟨⟨(R Z404 u71 71),Z4063,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u7 Z1135 7),Z2055,Z3318⟩,⟨Z571,(R u82 Z1322 82),Z2252,Z3639⟩,⟨(R u95 Z753 95),(R u95 Z1487 95),Z2652,Z3872⟩⟩,⟨⟨⟨Z177,Z3995,Z177,Z177⟩,Z969,Z1799,Z2992⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u109 Z2102 109),Z3434⟩,⟨Z616,Z1370,Z2271,Z3706⟩,⟨Z790,Z1529,(R Z2694 u114 114),Z3912⟩⟩,⟨⟨⟨Z275,Z4019,Z275,Z275⟩,Z1023,(R u117 (R u109 Z1886 109) 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,Z1232,(R u98 Z2157 98),Z3505⟩,⟨(R u109 Z654 109),Z1412,Z2448,Z3769⟩,⟨Z814,Z1551,(R Z2778 u53 53),Z3931⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4041,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1083 18),Z2011,Z3177⟩,⟨⟨Z543,Z4157,Z543,Z543⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z703,Z1441,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1628 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z894 18),(R u95 Z1634 95),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u7 Z322 7),Z4048,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u82 Z1107 82),Z2019,(R u61 Z3187 61)⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,Z1286,Z2229,Z3613⟩,⟨Z718,(R u61 Z1457 61),(R (R Z2616 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,Z949,Z1763,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1166 95),(R Z2060 u103 103),Z3327⟩,⟨Z599,(R u82 Z1331 82),Z2257,Z3668⟩,⟨Z779,Z1502,Z2671,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4006,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R u98 Z1828 98),Z3001⟩,⟨⟨(R Z483 u2 2),(R Z4105 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1215,Z2117,Z3460⟩,⟨Z621,(R Z1391 u123 123),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3724⟩,⟨Z795,Z1535,(R u117 Z2733 117),Z3918⟩⟩,⟨⟨⟨Z289,Z4026,Z289,Z289⟩,(R u117 Z1053 117),(R u34 Z1916 34),Z3113⟩,⟨⟨Z524,Z4137,Z524,Z524⟩,Z1239,Z2179,Z3539⟩,⟨(R u109 Z664 109),Z1426,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3789⟩,⟨Z819,(R u127 (R u95 Z1592 95) 127),(R u117 Z2788 117),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3964,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128)⟩,⟨⟨Z393,(R Z4053 u103 103),Z393,Z393⟩,(R u82 Z1114 82),Z2028,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z558,(R u18 Z1293 18),Z2235,Z3617⟩,⟨(R Z722 u110 110),(R u95 Z1474 95),Z2624,Z3861⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3984,(R Z139 u71 71),(R Z139 u71 71)⟩,Z961,Z1781,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1186,Z2080,Z3337⟩,⟨Z608,Z1341,Z2262,Z3684⟩,⟨Z783,Z1512,Z2680,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4012,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1000 82),(R u98 Z1838 98),(R Z3012 u114 114)⟩,⟨⟨Z498,(R Z4111 u103 103),Z498,Z498⟩,Z1224,(R u34 Z2128 34),Z3467⟩,⟨Z645,Z1399,Z2341,Z3759⟩,⟨Z805,Z1540,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4032,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u117 Z1064 117),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z530,Z4145,Z530,Z530⟩,Z1259,(R (R Z2196 u47 47) u59 59),Z3553⟩,⟨Z681,Z1432,(R (R Z2486 u111 111) u128 128),Z3799⟩,⟨Z823,(R u127 (R u95 Z1598 95) 127),Z2795,Z3943⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3969 u103 103),Z88,Z88⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 (R Z1729 u2 2) 34),(R u61 Z2919 61)⟩,⟨⟨(R Z401 u71 71),Z4059,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1121 82),Z2052,(R (R Z3228 u110 110) u125 125)⟩,⟨Z563,(R u18 Z1305 18),Z2241,Z3632⟩,⟨(R u7 Z735 7),Z1481,(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z174,Z3988,Z174,Z174⟩,Z965,(R (R Z1794 u97 97) u103 103),Z2977⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,Z2094,Z3388⟩,⟨Z613,(R (R Z1367 u31 31) u59 59),Z2268,Z3697⟩,⟨Z787,Z1516,Z2691,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1011 82),Z1850,Z3071⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1228,(R u98 Z2145 98),Z3493⟩,⟨(R u109 Z651 109),Z1404,Z2345,Z3763⟩,⟨Z811,Z1546,Z2753,Z3926⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4036,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,(R u98 Z1950 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z539,Z4154,Z539,Z539⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨Z699,Z1438,(R (R Z2538 u97 97) u114 114),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1617,Z2878,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3975,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z937,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2946⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,(R u7 Z1141 7),Z2056,Z3319⟩,⟨Z588,(R u82 Z1323 82),Z2253,Z3641⟩,⟨(R u95 Z762 95),Z1490,Z2653,Z3874⟩⟩,⟨⟨⟨Z184,Z3996,Z184,Z184⟩,Z970,(R u34 Z1802 34),Z2994⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u109 Z2103 109),Z3439⟩,⟨Z617,(R u95 Z1372 95),Z2273,Z3716⟩,⟨Z791,Z1530,(R Z2696 u114 114),Z3914⟩⟩,⟨⟨⟨Z276,Z4020,Z276,Z276⟩,Z1025,(R u117 (R u109 Z1898 109) 117),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1233,(R u98 Z2158 98),Z3506⟩,⟨(R u109 Z657 109),Z1413,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨Z815,(R u127 (R u95 Z1583 95) 127),(R u117 Z2781 117),Z3932⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4042,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1087 18),Z2013,(R u61 Z3183 61)⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,Z1280,Z2223,Z3579⟩,⟨Z705,Z1442,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1629 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3961,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),(R u95 Z1640 95),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,(R u82 Z1108 82),Z2020,Z3195⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,Z1287,Z2230,Z3614⟩,⟨(R Z719 u110 110),(R u61 Z1465 61),(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z950,Z1764,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1178 u71 71) u119 119),Z2064,Z3328⟩,⟨Z604,(R u82 Z1332 82),Z2258,Z3670⟩,⟨Z780,Z1503,Z2673,Z3897⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,(R u82 Z997 82),(R u98 Z1829 98),Z3003⟩,⟨⟨Z486,(R Z4106 u103 103),Z486,Z486⟩,Z1218,(R u34 Z2119 34),Z3463⟩,⟨Z630,Z1394,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3745⟩,⟨Z796,Z1536,(R u117 Z2736 117),Z3919⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,Z1057,(R u34 Z1917 34),Z3117⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1247,(R (R Z2191 u47 47) u59 59),Z3540⟩,⟨Z665,Z1428,(R (R Z2483 u110 110) u111 111),Z3791⟩,⟨Z820,(R u127 (R u95 Z1594 95) 127),(R u117 Z2789 117),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3965,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u34 (R u1 Z1668 1) 34),Z2912⟩,⟨⟨Z395,Z4054,Z395,Z395⟩,(R u82 Z1115 82),Z2031,(R (R Z3225 u125 125) u128 128)⟩,⟨Z559,(R u18 Z1297 18),Z2236,Z3618⟩,⟨(R Z723 u110 110),(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3862⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3985,(R Z164 u2 2),(R Z164 u2 2)⟩,Z962,Z1782,Z2965⟩,⟨⟨(R u65 Z434 65),Z4077,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R Z2089 u45 45),Z3339⟩,⟨Z609,(R (R Z1363 u31 31) u59 59),Z2265,Z3686⟩,⟨Z784,Z1513,Z2681,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4013,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1007 82),(R u98 Z1839 98),(R Z3013 u114 114)⟩,⟨⟨Z504,(R Z4112 u103 103),Z504,Z504⟩,Z1225,(R u34 Z2134 34),Z3488⟩,⟨Z646,Z1400,Z2342,Z3760⟩,⟨Z807,Z1541,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4033,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u117 Z1065 117),(R u98 Z1938 98),(R Z3121 u123 123)⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,Z1260,Z2198,Z3559⟩,⟨Z692,Z1433,Z2488,Z3800⟩,⟨Z824,(R u127 (R u95 Z1599 95) 127),Z2799,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u98 Z1735 98),Z2922⟩,⟨⟨(R Z402 u71 71),Z4061,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1126,Z2053,(R (R Z3229 u110 110) u128 128)⟩,⟨Z564,(R u82 Z1316 82),Z2242,Z3635⟩,⟨(R (R Z747 u31 31) u47 47),(R u95 Z1484 95),(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z175,(R Z3993 u103 103),Z175,Z175⟩,Z966,(R (R Z1795 u97 97) u103 103),Z2978⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,(R u109 Z2096 109),Z3412⟩,⟨Z614,(R u95 Z1368 95),Z2269,Z3703⟩,⟨Z788,Z1525,Z2692,Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4017,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1012 82),Z1852,Z3091⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,Z1229,(R u98 Z2151 98),Z3495⟩,⟨Z652,Z1406,(R Z2354 u45 45),Z3764⟩,⟨Z812,Z1547,Z2767,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4038 u103 103),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1081 18),(R Z1955 u110 110),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z541,Z4155,Z541,Z541⟩,Z1271,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z700,Z1439,(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),Z1623,(R (R Z2880 u55 55) u64 64),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3977,(R u1 Z104 1),(R u1 Z104 1)⟩,Z938,Z1746,Z2947⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z3321⟩,⟨Z590,(R u82 Z1325 82),Z2254,Z3642⟩,⟨(R (R Z772 u71 71) u111 111),(R Z1498 u125 125),Z2654,Z3875⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,(R u18 Z974 18),(R u34 Z1813 34),Z2995⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,Z2106,Z3445⟩,⟨Z618,(R u95 Z1373 95),Z2275,Z3719⟩,⟨Z792,Z1532,(R Z2697 u114 114),Z3915⟩⟩,⟨⟨⟨Z283,(R Z4022 u103 103),Z283,Z283⟩,Z1037,Z1905,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1234,(R u98 Z2163 98),Z3517⟩,⟨(R u109 Z659 109),Z1415,(R (R Z2458 u47 47) u64 64),Z3774⟩,⟨Z816,(R u127 (R u95 Z1586 95) 127),(R u117 Z2782 117),Z3934⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4044,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u18 Z1089 18),Z2014,(R u61 Z3184 61)⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,Z1282,Z2224,Z3582⟩,⟨Z709,Z1447,Z2594,Z3831⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1630 u31 31) u64 64),Z2897,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),(R Z1658 u128 128),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u7 Z361 7),Z4050,(R u7 Z361 7),(R u7 Z361 7)⟩,(R u82 Z1109 82),Z2021,(R Z3203 u64 64)⟩,⟨Z554,Z1288,Z2231,Z3615⟩,⟨(R Z720 u110 110),(R u61 Z1466 61),(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,Z1770,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4073,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,Z2067,Z3333⟩,⟨Z605,(R u82 Z1334 82),Z2259,Z3680⟩,⟨Z781,Z1504,Z2678,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z998 82),(R u98 Z1836 98),Z3004⟩,⟨⟨Z489,(R Z4108 u103 103),Z489,Z489⟩,Z1222,(R u34 Z2122 34),Z3464⟩,⟨Z632,Z1395,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3756⟩,⟨Z797,Z1538,(R u117 Z2745 117),Z3920⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4030,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u117 Z1058 117),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,Z1248,(R (R Z2193 u47 47) u59 59),Z3542⟩,⟨Z671,Z1429,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3792⟩,⟨Z821,(R u127 (R u95 Z1595 95) 127),Z2793,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),(R u34 (R u1 Z1669 1) 34),(R u61 Z2917 61)⟩,⟨⟨Z399,Z4056,Z399,Z399⟩,(R u82 Z1119 82),Z2033,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z561,(R u18 Z1299 18),Z2239,Z3619⟩,⟨Z724,(R u95 Z1476 95),(R (R Z2642 u119 119) u123 123),Z3863⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,Z963,Z1792,Z2966⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1189,(R u109 Z2091 109),Z3359⟩,⟨Z611,(R (R Z1364 u31 31) u59 59),Z2266,Z3688⟩,⟨Z785,Z1514,Z2682,Z3903⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4014,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1008 82),(R u98 Z1840 98),(R Z3015 u114 114)⟩,⟨⟨(R Z509 u66 66),(R Z4113 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1226,(R u34 Z2135 34),Z3489⟩,⟨(R u109 Z648 109),Z1401,Z2343,Z3761⟩,⟨Z808,Z1542,(R (R u117 Z2751 117) u125 125),Z3924⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4034,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u117 Z1069 117),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z532,Z4149,Z532,Z532⟩,Z1265,Z2200,Z3560⟩,⟨Z695,Z1436,(R Z2513 u53 53),Z3813⟩,⟨Z826,(R u95 Z1600 95),(R Z2805 u114 114),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,(R u98 Z1736 98),(R u61 Z2930 61)⟩,⟨⟨(R Z403 u71 71),Z4062,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1129,Z2054,Z3317⟩,⟨Z565,(R u82 Z1319 82),Z2250,Z3637⟩,⟨Z751,(R u95 Z1485 95),Z2647,Z3869⟩⟩,⟨⟨⟨Z176,(R Z3994 u103 103),Z176,Z176⟩,Z967,(R (R Z1798 u97 97) u103 103),Z2990⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,(R u109 Z2097 109),Z3422⟩,⟨Z615,Z1369,Z2270,Z3704⟩,⟨Z789,Z1528,Z2693,Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4018,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1021,(R (R Z1877 u45 45) u53 53),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,Z1230,(R u98 Z2152 98),Z3496⟩,⟨(R u109 Z653 109),Z1407,Z2435,Z3765⟩,⟨Z813,Z1548,Z2768,Z3929⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1082 18),(R (R Z1979 u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3577⟩,⟨Z702,Z1440,(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1627 u31 31),(R (R Z2881 u55 55) u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,Z940,Z1751,Z2948⟩,⟨⟨(R u1 Z411 1),(R Z4067 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1157 95),(R Z2058 u103 103),Z3324⟩,⟨Z593,(R u82 Z1328 82),Z2255,Z3661⟩,⟨Z777,Z1500,Z2656,Z3881⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,(R u18 Z982 18),(R u98 Z1826 98),Z2997⟩,⟨⟨(R u65 Z452 65),Z4101,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1212,(R u109 Z2109 109),Z3449⟩,⟨Z619,(R u95 Z1378 95),(R u109 Z2320 109),Z3721⟩,⟨Z793,Z1533,(R Z2699 u114 114),Z3916⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,(R Z1046 u53 53),(R u34 Z1910 34),Z3111⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,Z1235,(R Z2166 u110 110),Z3524⟩,⟨(R u109 Z660 109),Z1423,(R (R Z2459 u47 47) u64 64),Z3784⟩,⟨Z817,(R u127 (R u95 Z1588 95) 127),(R u117 Z2783 117),Z3936⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4046,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1094 18),Z2016,(R u61 Z3185 61)⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1283,Z2226,Z3589⟩,⟨Z711,(R u61 Z1454 61),Z2604,Z3832⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1631 u31 31) u64 64),Z2898,Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
