import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138549069316126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 14564270279) (lf 1666395641519816754)) (node (node (lf 918828891648401546) (lf 13087752250) (lf 918828891648401546) (lf 918828891648401546)) (lf 3020251149) (lf 6241820693) (lf 3383707)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 53332555817045) (lf 3408215)) (node (lf 120407194820755) (lf 68723570860077) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 14631067738) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 6241755211) (lf 112434528969722038816768052)) (node (node (lf 711647915559436422) (lf 119859653066816) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288719375) (lf 1540278906820018198) (lf 3522847)) (node (node (lf 118209782161559) (lf 133055940280416) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 121510733389981) (lf 3539297)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 59930564976683) (lf 10201186328))) (node (node (node (lf 92919001391241) (lf 105564793733166) (lf 92919001391241) (lf 92919001391241)) (lf 3288670247) (lf 647183) (lf 136905574121656)) (node (node (lf 3422773267) (lf 15033983072) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 66526426865689) (lf 3359031)) (node (node (lf 101715094462601) (lf 138553901154406) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297257) (lf 15101296856) (lf 3424627)) (node (lf 1288047087694594062) (lf 1630403) (lf 132507057873101) (lf 105563585773596))) (node (node (node (lf 10403045515) (lf 105565330604086) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 102157552558725185994768402) (lf 1711436585663037500)) (node (node (lf 86321931657363) (lf 827470) (lf 86321931657363) (lf 86321931657363)) (lf 7852171315) (lf 136904298930377) (lf 3506497)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 1908965) (lf 3441021)) (node (lf 53328528793625) (lf 47834058006599) (lf 647215) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 1400995) (lf 14564270217) (lf 134706483585203)) (node (node (lf 25840603766799) (lf 123157785346106) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 16443416787) (lf 3277077)) (node (node (lf 30238650327047) (lf 15369715802) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957927) (lf 68725718605909) (lf 3359067)) (node (lf 120409073868947) (lf 68723839311901) (lf 132506789404873) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 630797) (lf 139104933028021)) (node (node (lf 79724190736521) (lf 128655746220096) (lf 79724190736521) (lf 79724190736521)) (lf 96218744414351) (lf 118761685926038) (lf 3326245)) (node (node (lf 100615985488007) (lf 15705350250) (lf 100615985488007) (lf 100615985488007)) (lf 66524816023605) (lf 123709890863261) (lf 3260771)) (node (lf 103914386137229) (lf 1441187618913386528) (lf 15906726115) (lf 15369175064))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 6510207049) (lf 2072811)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3522871)) (node (node (lf 119309428007049) (lf 138554169589866) (lf 119309428007049) (lf 119309428007049)) (lf 136901614280857) (lf 15101296856) (lf 3252619)) (node (lf 87421510402190) (lf 630857) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 129204361732267) (lf 133605361377491) (lf 16980484285)) (node (node (lf 117108525703317) (lf 16107044942) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593337364) (lf 9150562459341049888920) (lf 3195205)) (node (lf 50031738740763) (lf 12550824107) (lf 7047274595) (lf 83572547584016)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 925801) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 10773348927599370633250) (lf 58829979639883) (lf 1099011914909499570)) (node (node (lf 43433863667727) (lf 128655343566906) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 14564368533) (lf 3522841)) (node (node (lf 87421443301523) (lf 133055537627226) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 68725987057741) (lf 3539291)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 136905372803241) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 16107044899) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 15906480331) (lf 9298276040562678857908)) (node (node (lf 9731948680) (lf 138551351017536) (lf 9731948680) (lf 9731948680)) (lf 96218677297294) (lf 53332287348821) (lf 3309867)) (node (node (lf 6715326495144419672198) (lf 16643981413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94300641436780481642561560) (lf 9298167940976811344076) (lf 3309929)) (node (lf 990878240020267148) (lf 12953551032) (lf 15772442795) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 15369355310) (lf 2885804043) (lf 2885804043)) (lf 15637749927) (lf 7584096273) (lf 1990875)) (node (node (lf 14161207443) (lf 16241942642) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 136904298930391) (lf 3391803)) (node (node (lf 972878684850667656) (lf 136355683172466) (lf 972878684850667656) (lf 972878684850667656)) (lf 136901614182553) (lf 8634112179769926238370) (lf 3449251)) (node (lf 10671538318) (lf 1745091) (lf 925799) (lf 128653330300956))) (node (node (node (lf 86321394720907) (lf 126456051843126) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 1237015) (lf 119861129461846) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 1558296054712647754) (lf 3342661)) (node (lf 87421711769739) (lf 1548349) (lf 6913024071) (lf 95667175669776)) (node (lf 53328528777233) (lf 963880284776317062) (lf 16175169768) (lf 123155906297886)))) (node (node (node (node (lf 2617319431) (lf 1335374) (lf 2617319431) (lf 2617319431)) (lf 1417385) (lf 1053954476615417994) (lf 66528306159669)) (node (node (lf 96216999387271) (lf 138550948364346) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 48934106587159) (lf 3359007)) (node (node (lf 100615985504407) (lf 15369764960) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813337) (lf 123709890977997) (lf 3408225)) (node (lf 51129505521691) (lf 106115557073053) (lf 7315742819) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 1062970472097464460) (lf 1693419988130267192)) (node (node (lf 1812111379) (lf 14362894422) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 66526426882121) (lf 3277107)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719529) (lf 53332555800609) (lf 3342701)) (node (lf 990895282651824268) (lf 581699) (lf 68726792478765) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 1044936279962468488) (lf 63228026200147) (lf 1794235)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3350935)) (node (lf 50029859676187) (lf 9150449853405299277976) (lf 860261) (lf 3219847)) (node (lf 35736342749213) (lf 1745101) (lf 876623) (lf 138548935098396))) (node (node (node (lf 112710479093899) (lf 136351656640566) (lf 112710479093899) (lf 112710479093899)) (lf 8633913990596238000266) (lf 6241820755) (lf 3416479)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 121510733439131) (lf 3244369)) (node (lf 120407060603027) (lf 68723839311931) (lf 127008828350631) (lf 13087408144)) (node (lf 53330676293657) (lf 860233) (lf 16175169768) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (lf 417827) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 918828892453707914) (lf 12482887738) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 7852433429) (lf 3244301)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828630) (lf 53332555817037) (lf 3424599)) (node (lf 102815008776331) (lf 68723570860061) (lf 1908841) (lf 15369109520))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 783705509597364358) (lf 123158187999296) (lf 783705509597364358) (lf 783705509597364358)) (lf 3154468903) (lf 119311441748119) (lf 3178789)) (node (node (lf 100615985488019) (lf 136354475212896) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136297) (lf 139103322218709) (lf 3162467)) (node (lf 121506572230805) (lf 1581121) (lf 7181459531) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 5302214727) (lf 136905573990584)) (node (node (lf 5570256915) (lf 1876163) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 66526963769417) (lf 3408183)) (node (node (lf 101715094446217) (lf 131957099724906) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 15101296856) (lf 3506547)) (node (lf 1288047087694561294) (lf 1663171) (lf 132507057873069) (lf 13087506460))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 90068884478223274941366282) (lf 120410953392339) (lf 1711436585662906428)) (node (node (lf 117108257235091) (lf 1876046) (lf 117108257235091) (lf 117108257235091)) (lf 4094107701) (lf 123709622395033) (lf 3522881)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 1941733) (lf 3506557)) (node (lf 35736342749201) (lf 56630687899719) (lf 1974385) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 12482723875) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 15638012041) (lf 16309313747)) (node (node (lf 43432789811215) (lf 12483076154) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 14295916693) (lf 3375385)) (node (node (lf 47830836371463) (lf 126458467762266) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 68725718605901) (lf 3391835)) (node (lf 120409073868939) (lf 106115557187765) (lf 132506789404841) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 7315628109) (lf 136905641074869)) (node (node (lf 79724123619464) (lf 131954281152576) (lf 79724123619464) (lf 79724123619464)) (lf 11745444006) (lf 118761685827734) (lf 3162407)) (node (node (lf 118208171532423) (lf 16107044965) (lf 118208171532423) (lf 118208171532423)) (lf 35737953443865) (lf 139103322218653) (lf 3309923)) (node (lf 121506572181645) (lf 1441187618644951072) (lf 130307900334251) (lf 126454038577176))) (node (node (node (lf 1006739467) (lf 119858445107246) (lf 1006739467) (lf 1006739467)) (lf 7046897705) (lf 7584096335) (lf 2072795)) (node (node (lf 12013707411) (lf 15705071722) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 136903762043093) (lf 3211577)) (node (node (lf 828746454143238280) (lf 133057014022256) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288604825) (lf 1859683) (lf 3375481)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 9298240007368016167084) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 117110136348821) (lf 16241279054) (lf 117110136348821) (lf 117110136348821)) (lf 12416622771) (lf 9150593986187708924056) (lf 3227973)) (node (lf 50031738707987) (lf 12550824091) (lf 57731273482279) (lf 85771570872336)) (node (lf 35736342732825) (lf 127008023060679) (lf 7584161841) (lf 10603839518)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 1384611) (lf 50033081278475) (lf 2007157)) (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 16443482325) (lf 3391773)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (lf 100617260679318) (lf 68725987057693) (lf 3244381)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 9150634525732254580904) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 15906611405) (lf 2039929)) (node (node (lf 9731932296) (lf 639043) (lf 9731932296) (lf 9731932296)) (lf 35737416622097) (lf 53332287348809) (lf 3326251)) (node (node (lf 7896026202252887867526) (lf 16644874360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719541) (lf 9298167940976811344028) (lf 3244397)) (node (lf 990895282651873428) (lf 1581244) (lf 1062978719843958954) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 12396716463577138528272) (lf 1990843)) (node (node (lf 12013756563) (lf 16643981379) (lf 12013756563) (lf 12013756563)) (lf 102816619585683) (lf 123709622509721) (lf 3440955)) (node (node (lf 972878684850651272) (lf 138554706460786) (lf 972878684850651272) (lf 972878684850651272)) (lf 7084382990303170461848) (lf 8929260084949279064226) (lf 3506553)) (node (lf 87421510402190) (lf 1679561) (lf 925775) (lf 131951865233436))) (node (node (node (lf 95117487743115) (lf 128655075131446) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 8929188018558074372242) (lf 3293443)) (node (node (lf 17044108140563) (lf 123159664394326) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 1558296054712647706) (lf 3342663)) (node (lf 102815008792731) (lf 35738222026805) (lf 128108608643271) (lf 100065222246416)) (node (lf 53330676293661) (lf 1035937878814244998) (lf 16175169768) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 1482921) (lf 1053962173196812426) (lf 68727329415253)) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (lf 26941189349415) (lf 1540279456911474758) (lf 3408159)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136309) (lf 139103322218715) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 7315742795) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 8486285992611741450374) (lf 647243) (lf 1693419988130136120)) (node (node (lf 3422724115) (lf 14630469699) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 66526426882073) (lf 3309875)) (node (node (lf 84628054252200188107210760) (lf 131956831289446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 6510288929) (lf 3285391)) (node (lf 1302559) (lf 614467) (lf 68726792233005) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 136351119769646) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 63228026216531) (lf 1135040162709586106)) (node (node (lf 15944596496403) (lf 14362001486) (lf 15944596496403) (lf 15944596496403)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3375425)) (node (lf 32437539397651) (lf 1531963) (lf 893029) (lf 3375485)) (node (lf 53328528793629) (lf 1876181) (lf 876591) (lf 10603487262))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695749628042) (lf 7852433491) (lf 3449251)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 14698569883) (lf 3162451)) (node (lf 102814874558603) (lf 33539064504349) (lf 127558852821190) (lf 9664315408)) (node (lf 53330676293649) (lf 598025) (lf 1990771) (lf 131951999451166))))) (node (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (lf 811043) (lf 13490512009) (lf 1666395090623021106)) (node (node (lf 1171471) (lf 117660227125306) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 14564368595) (lf 3178773)) (node (node (lf 47830836371475) (lf 123159932829786) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501730326) (lf 68725987057755) (lf 3490135)) (node (lf 120407194820747) (lf 68723839311925) (lf 108807456308923179341512744) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 761933) (lf 139104933028083)) (node (node (lf 783713206178758790) (lf 15369502784) (lf 783713206178758790) (lf 783713206178758790)) (lf 3154468879) (lf 118211661586583) (lf 3195173)) (node (node (lf 118208171532435) (lf 138553498501216) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136281) (lf 123709890928797) (lf 3195235)) (node (lf 103914386186381) (lf 1441187618913452080) (lf 7181459499) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046766631) (lf 5302214671) (lf 136904768684216)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 3424567)) (node (node (lf 119307280490633) (lf 133056611369066) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703129) (lf 1843420) (lf 3539315)) (node (lf 1288046537603203086) (lf 1728707) (lf 139104396091597) (lf 10469621788))) (node (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 133605092925651) (lf 1711436585126035516)) (node (node (lf 99516339626131) (lf 15435874382) (lf 99516339626131) (lf 99516339626131)) (lf 7852204085) (lf 136904298930329) (lf 3547567)) (node (lf 32437673615371) (lf 12685107379) (lf 2007269) (lf 3539325)) (node (lf 53328528793617) (lf 56630687948871) (lf 925805) (lf 105563719991326)))) (node (node (node (node (lf 1335435) (lf 12483584058) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 1044953874296258696) (lf 16309313715)) (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 11611234445) (lf 14832836821) (lf 3424537)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135846) (lf 68725718605853) (lf 3440987)) (node (lf 8043618172539944263826) (lf 106115557187757) (lf 136904835915945) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 15704342563) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 7315496973) (lf 9150688575524852891828)) (node (node (lf 79724123619464) (lf 133053792796736) (lf 79724123619464) (lf 79724123619464)) (lf 11745443982) (lf 118211594469526) (lf 3309863)) (node (node (lf 118209782210711) (lf 16108003440) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 139103053717661) (lf 3342691)) (node (lf 121508719730837) (lf 12953551032) (lf 15906726059) (lf 128653061865496))) (node (node (node (lf 2885787659) (lf 123156980039726) (lf 2885787659) (lf 2885787659)) (lf 12416524455) (lf 6510206993) (lf 2072763)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 119311441764505) (lf 3277113)) (node (node (lf 972861642219094152) (lf 136355548954736) (lf 972861642219094152) (lf 972861642219094152)) (lf 136902151184553) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 10671571094) (lf 1646787) (lf 9298226494919463764140) (lf 15369207836))) (node (node (node (lf 42333143965709) (lf 123157516910646) (lf 42333143965709) (lf 42333143965709)) (lf 102816082649227) (lf 133605092909203) (lf 3162371)) (node (node (lf 954862087250813074) (lf 16643981390) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 51133398278171) (lf 3260741)) (node (lf 50031738707979) (lf 12550758555) (lf 7047274567) (lf 86871082516496)) (node (lf 53328528777241) (lf 118210990497927) (lf 925745) (lf 117658348077086)))) (node (node (node (node (lf 873787397950750854) (lf 1597603) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417379) (lf 99740291179273090748661770) (lf 68727597867123)) (node (node (lf 96216999387275) (lf 133053390143546) (lf 96216999387275) (lf 96216999387275)) (lf 15906218125) (lf 14832803989) (lf 3490077)) (node (node (lf 118207768879251) (lf 138553095848026) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 1286173) (lf 106115557138589) (lf 9150666052578913616040) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 16241680498) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 14832738445) (lf 66528305946681)) (node (node (lf 1204243) (lf 1597518) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 66526963769431) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 16912449637) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 9298167940976811278492) (lf 3260781)) (node (lf 990895282651873420) (lf 1581240) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 1728595) (lf 1925339)) (node (node (lf 14161240211) (lf 16644595832) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 136903762043081) (lf 3506491)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 8929278099347788546210) (lf 3539321)) (node (lf 18144022470681) (lf 1745097) (lf 925743) (lf 133051376877596))) (node (node (node (lf 112709673787531) (lf 131953610063926) (lf 112709673787531) (lf 112709673787531)) (lf 8633913991695816810658) (lf 8929206032956583854226) (lf 3326211)) (node (node (lf 30238247673875) (lf 14362124374) (lf 30238247673875) (lf 30238247673875)) (lf 12416622741) (lf 1558296054712582170) (lf 3162443)) (node (lf 120407194837147) (lf 35738222026797) (lf 128108608643239) (lf 102264245534736)) (node (lf 35736342700049) (lf 598087) (lf 1974508) (lf 15369224222)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 1679437) (lf 68727597867093)) (node (node (lf 96217938911371) (lf 12885540928) (lf 96217938911371) (lf 96217938911371)) (lf 3288719403) (lf 1540279456911474710) (lf 3440927)) (node (node (lf 100615582834823) (lf 128657893703776) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 123709890977949) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 7315742763) (lf 105563317338136))) (node (node (node (lf 92919001325703) (lf 100067235512366) (lf 92919001325703) (lf 92919001325703)) (lf 8486322021408760414342) (lf 647239) (lf 1693419987324829752)) (node (node (lf 1812127763) (lf 14631329882) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 66526963769429) (lf 3326259)) (node (node (lf 84122774184073) (lf 133056342933606) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184567) (lf 1585320401323098144) (lf 3359091)) (node (lf 18144022454295) (lf 680003) (lf 110016382146554406048989228) (lf 100066027552796))) (node (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (lf 32438747504683) (lf 63227757748243) (lf 2072701)) (node (node (lf 29139004497941) (lf 14630469710) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 123709622493337) (lf 3408193)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 958565) (lf 3391869)) (node (lf 18144022437905) (lf 1026937276964864194) (lf 843855) (lf 10940039198))) (node (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (lf 3288703019) (lf 5704933397) (lf 3514795)) (node (node (lf 30238247673863) (lf 131955757547606) (lf 30238247673863) (lf 30238247673863)) (lf 16443154581) (lf 990912328639266970) (lf 3342675)) (node (lf 120407060603019) (lf 68723570860085) (lf 127558852821158) (lf 117657408552976)) (node (lf 1335331) (lf 7047159881) (lf 64329148424243) (lf 133051511095326))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 15638143177) (lf 16443662547)) (node (node (lf 17043571204107) (lf 119859250413626) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 14832804051) (lf 3195157)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 53332555816989) (lf 3539287)) (node (lf 120409073901723) (lf 68723839311917) (lf 136905372803303) (lf 128652524994576))) (node (node (node (lf 9597689991) (lf 1876131) (lf 9597689991) (lf 9597689991)) (lf 88859811084653856798556166) (lf 893005) (lf 136905641320629)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 3154436111) (lf 118761685926086) (lf 3227941)) (node (node (lf 118209782145171) (lf 15704342629) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 139103322218701) (lf 3228003)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 7181262891) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 11677581358) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825606697) (lf 6510207053) (lf 2072819)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 66526426767385) (lf 3506487)) (node (node (lf 119309428007061) (lf 136355146301546) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 1843416) (lf 3342709)) (node (lf 87421577519247) (lf 1859779) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 12214452278) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 118211795902611) (lf 16980484317)) (node (node (lf 99516339658901) (lf 15704342606) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 136903761928345) (lf 3178821)) (node (lf 50029859659787) (lf 12685107371) (lf 1892455) (lf 3383707)) (node (lf 53330676293663) (lf 47834057990151) (lf 7584194609) (lf 10603749406)))) (node (node (node (node (lf 1597579) (lf 12886237248) (lf 1597579) (lf 1597579)) (lf 368681) (lf 50033081294923) (lf 16309182643)) (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 16443449557) (lf 3490073)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135830) (lf 68725987057749) (lf 3490139)) (node (lf 8043618172539944263818) (lf 106115557187741) (lf 136905372803273) (lf 138548129792016))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 9731948684) (lf 136352327729216) (lf 9731948684) (lf 9731948684)) (lf 11745411214) (lf 1777753) (lf 3244331)) (node (node (lf 118209782145159) (lf 16242221170) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023577) (lf 139103053652125) (lf 3211625)) (node (lf 846763051944411276) (lf 12953551032) (lf 130307900137643) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 11677769774) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 7583948817) (lf 1990891)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 123709622509769) (lf 3359035)) (node (node (lf 972878684850667668) (lf 138554572243056) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184537) (lf 133606435250403) (lf 3424633)) (node (lf 10671571086) (lf 1679555) (lf 925803) (lf 126454307012636))) (node (node (node (lf 9887797121270329483274) (lf 15369420854) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129205167055019) (lf 8929206034056162730178) (lf 3187075)) (node (node (lf 954862087519248530) (lf 16912449614) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 51133398212635) (lf 3293509)) (node (lf 87421711769747) (lf 846779546229620890) (lf 7047274535) (lf 10939924496)) (node (lf 35736342732817) (lf 127008023044231) (lf 62129722695729) (lf 119857371365406)))) (node (node (node (node (lf 1006706695) (lf 639011) (lf 1006706695) (lf 1006706695)) (lf 1482915) (lf 120410282221707) (lf 66528306159701)) (node (node (lf 87420906365063) (lf 136351925076026) (lf 87420906365063) (lf 87420906365063)) (lf 1062952877763674252) (lf 1761367) (lf 3522845)) (node (node (lf 87421443301511) (lf 15033213024) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558581) (lf 123709890978005) (lf 3375457)) (node (lf 33537319477275) (lf 139101174472885) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 53332287348761) (lf 3162419)) (node (node (lf 1253401) (lf 16913309820) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 1843297) (lf 3309933)) (node (lf 8117414155484147122316) (lf 1597507) (lf 68726792478797) (lf 86871887822876))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 50033618231379) (lf 1925307)) (node (node (lf 14161436819) (lf 16912449603) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3522875)) (node (lf 32437673631771) (lf 9150418326558640242840) (lf 827491) (lf 3187075)) (node (lf 18144022470673) (lf 1876169) (lf 876647) (lf 136349911810076))) (node (node (node (lf 95118293049483) (lf 133053121708086) (lf 95118293049483) (lf 95118293049483)) (lf 8633859947400709554314) (lf 8929206034056095482002) (lf 3350935)) (node (node (lf 17044108140551) (lf 15369683030) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 1558295504352788506) (lf 3342667)) (node (lf 102814874558611) (lf 35738222026781) (lf 128108608413863) (lf 105562780467216)) (node (lf 53328528744465) (lf 729161) (lf 1974504) (lf 126454441230366)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 630859) (lf 68727597867061)) (node (node (lf 96217938911367) (lf 117660629778496) (lf 96217938911367) (lf 96217938911367)) (lf 3288719399) (lf 1540279456911376406) (lf 3490079)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558553) (lf 121510733455517) (lf 3514795)) (node (lf 86322065875085) (lf 9298023808194401697964) (lf 59930565173323) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 102266258800686) (lf 110511187370119) (lf 110511187370119)) (lf 1384489) (lf 5302181903) (lf 136905574121688)) (node (node (lf 5570224147) (lf 15033172035) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 53332287332377) (lf 3391797)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 15101296856) (lf 3391859)) (node (lf 1288047087694594070) (lf 811075) (lf 139104396091627) (lf 102265050841116))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 63228026183699) (lf 1711436585663037532)) (node (node (lf 10182981059645553156114) (lf 15033172046) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639475) (lf 136903762026649) (lf 3440961)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 1876195) (lf 3416479)) (node (lf 35736342749209) (lf 1630279) (lf 843823) (lf 95668115193886))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 6241853525) (lf 3547567)) (node (node (lf 47830433718279) (lf 133055269191766) (lf 47830433718279) (lf 47830433718279)) (lf 1499191) (lf 1810525) (lf 3359063)) (node (lf 102815008776339) (lf 33539064438813) (lf 127558852591782) (lf 119856431841296)) (node (lf 319523) (lf 7047028745) (lf 1666395641519816786) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2534491844b11d9 0x17442e988e492af 0x24ec2ea885292b3 0x17442ef885692b7) (w 0x1d9c34c495b92b6 0x6fc4afc6db12bb 0x258e26287aa92c3 0x1b8a4b2c169037d)) (q (w 0x258c48d46e38cfe 0x19f43704963927e 0x1d3a4b3c69f0756 0x25ae36f89698ea2) (w 0xf724b6c1691111 0x1d4438d496f89ae 0x1c5a3a7c74f12e3 0x1d9c3a5497392ba))) (q (q (w 0x1b3e3b386ce92eb 0xc3a4bac9750d81 0x9442ca4977862a 0x1a8633f86a092f3) (w 0x1f4a4bdc26f0561 0x25924bec90f0a0e 0xddc3e9497f821a 0x173c2eb893a9303)) (q (w 0x26160b481c09307 0x261e0f381e30f01 0x1a8c35bc7570d6d 0x74a4c4c211058e) (w 0xc84180498b825a 0x100c2bb8592931b 0x26461bc83a4931f 0x11a4c9c2f70c61)))) (q (q (q (w 0x3e40e1402b8056 0x1b3c36d499583c2 0xde41d3835d132f 0x1a740e1499983ce) (w 0x26762df85f09337 0xf2c38987490dd5 0x8cc2be45158a2a 0x267e27185468e27)) (q (w 0x26863ae875f0e31 0x7424d1c4e50a8d 0x46c0e649a58236 0x22e440e8014934f) (w 0x1d6a4d5c09d1353 0x1c7c38e49ad8d02 0x1b124d7c6e10e3b 0x26b434c467b8cf6))) (q (q (w 0x1d743af86dc8d33 0x26ce3b387089363 0x19f436a49b58e2e 0x26e63af86d0936f) (w 0x26dc38749bb8d36 0x22f44108014936f 0x26f64d9875a9043 0x26fe41d88d90029)) (q (w 0x203e44d880f0029 0x209641288c10029 0x2036440880d0029 0xf724e0c16f02e2) (w 0x25ba291c5270a46 0x146c2a2496f899a 0x63c005818c8a37 0x63e4138014831b))))) (q (q (q (q (w 0x18ea360c7670d81 0x1b0436d482792d6 0x271633e86c69387 0x1a744e3c7510e05) (w 0x1bfa4e5c49f1393 0x27363a586ff8ece 0x524e7c67b0d39 0x52a404c8651012)) (q (w 0xeca4e8c33b0232 0xc8448049d38736 0xc4a4eac89f10d2 0x1d7c3ae49d78466) (w 0x19f633e869e8ebb 0x1a9234fc4d90c85 0x1b2e10886cb0eb2 0x207647b881d0441))) (q (q (w 0x8824ecc6e70795 0x1faa41dc9371076 0x22724edc7fb0ba6 0x1aa24eec8ab0ba6) (w 0x73a33bc2110cee 0x4440e646a9813a 0x190a4f0c17f13bf 0x26bc1d449e38c4a)) (q (w 0x279e23584a893cb 0x27a6103820b0625 0x12b24f5c09d03a5 0x1b0a4f6c3c1078a) (w 0x27c61af89ef9372 0x6040e649f3860e 0x27de3af870a93eb 0x1a1a4fcc4f30e02)))) (q (q (q (w 0x116c27946878eb2 0x1896312863e93f7 0x27f647e858711f1 0x15fa4ffc5c50be9) (w 0x266a500c22b0b16 0x215a362c6c50ea2 0xed24cdc8530b0e 0x6b40774a038676)) (q (w 0x1fe20d6c2f9092a 0x15fa502c7fb0b9e 0x8cc158457f8466 0x1fdc2ee87ea940f) (w 0x1fac2ec87f89413 0xde41bb87d89417 0x228422d88ac941b 0x2522507c6590ca6))) (q (q (w 0x2272508c7d10712 0x28564208a138bc2 0x285e1e083c70b01 0x5250cc9670385) (w 0x52402c805108a 0x3ba4f4c9ed13d2 0x68e06484950346 0x286e46d85dd11f1)) (q (w 0x206645a88190029 0x2412177c2ef01dd 0x12a250ec7cb02b2 0x8ea50fc4cd08ce) (w 0x17444a1423b840e 0x55c3e74a218bae 0x1902511c88f0fee 0x17da512c5610aca)))))) (q (q (q (q (q (w 0x12d442d4a27880e 0x176c48e4a299092 0x14344824a2b909a 0x17da516c7cb124a) (w 0x97c1b04a2f8b06 0x8741ab4a318706 0x1b441ae4a338432 0x1d063a887408da3)) (q (w 0x1d9c39e4a358da6 0x28de2da85f48ecf 0xe9a51cc2550bed 0x28f63318a3b9362) (w 0x1cf251fc75f0d85 0x5bc0e6473d935a 0x290612a840c935b 0x1732521c2f30741))) (q (q (w 0x1d743a64a458ac6 0x292631c865f148f 0x292e1d3899706bd 0x18e2526c7570cd9) (w 0x185c31d4a4f8b06 0x2946262863a8c2f 0x1cfa529c6150ffd 0x1244077473f8ebe)) (q (w 0x251c19088a88923 0x294e529880094ab 0x252bc5910bed 0x180a336c66f0cda) (w 0x604412466f8c2a 0xc144ba863c94b3 0xc7c19087b294b7 0x297e4cb836094bb)))) (q (q (q (w 0x19fc36b4a61874e 0x1b5e30a86628cff 0x154a528c32514a1 0x1d6a2a9c20d0abe) (w 0x11443bd4a638d9e 0x299e19083aa94cb 0x23a2534c74f0c79 0x9bc1564a6b88a2)) (q (w 0x29be4f7830094db 0x2352538c3210fc9 0x1812539c89b0642 0x123c3164a758582) (w 0xe9c4e1830294ef 0x29ee14582ac94f3 0x1bea53ec2c106bd 0x1bd237dc6e70eae))) (q (q (w 0x185447746f58eae 0x2a062c1863c94ff 0x1fea541c4090165 0x88c1824a858bee) (w 0x2a2619288ae950f 0x1f02545c51907b9 0xe42564a8d8706 0x12341ee4a8f806a)) (q (w 0x96c33c86d09523 0x17e445546798d86 0x132426783dc8da3 0x12a406a81909527) (w 0x138627083dc952b 0xd6251fca3f0e15 0xbdc3174a978432 0x2a2a54cc63f0c8a))))) (q (q (q (q (w 0x12ec31d4a9b8a2e 0xac254fc615153b 0x93411d4aa184e2 0x52551c313061e) (w 0xeca3cac79f0f2a 0x1992552c3b505e6 0x1a063408aa78eb6 0x1b9a554c093015d)) (q (w 0x1b9e1e58001149a 0x2a62109c2130029 0x73a526c63f0aca 0x13a42a34aab8126) (w 0x742556c3d307b2 0x1f1a557c1cf019a 0x1542558c8f102c2 0x279429e45518abe))) (q (q (w 0x14cc1ec853493cb 0x14d64b9853c8a67 0xc3a559c0fb037d 0x1d7c34d4ab5859a) (w 0x13cc51f8302956f 0x1b9a51fc45b0582 0xd8255cc40f0826 0x13442544abb9376)) (q (w 0x1b163628302957b 0xe9a55fc389074d 0x10cc2e64827904e 0x13c434087088b9b) (w 0xb420280468d03 0x17da384c253005b 0x2adc3854ac18b0e 0x5a427a89650e17)))) (q (q (q (w 0x138c26e83dc956f 0x138e517863c89bb 0x13d226dc4db09c1 0x882270c41102b2) (w 0x8d4115801504ce 0x2b160ab81be9587 0x2b1e3b481d70f21 0x2cc0578027008d)) (q (w 0x2b2e28284f49593 0x26d627989b50a79 0x1c3c2ff871f0e85 0x2b3e1298044959b) (w 0x105433a86d90ded 0x5d40e74ad18002 0x2b5604981c895a7 0x214a4e2c9c50e09))) (q (q (w 0x17dc42b4ad78bba 0x2b6e4e7830295b3 0x25c429e4add837e 0x112c42b47038e06) (w 0x272e4e581be92e3 0x2b7e117858b0af9 0xec2570c4c50a79 0xcfc1884ae3873a)) (q (w 0xe3c1d8422d845a 0x1bc637883ca95cb 0x1992573c1410155 0xde40fc83a71362) (w 0x1c1638f870495d3 0x1eea364c6e50d91 0xdc25447bb8706 0xe0c1af4aeb894e))))))) (q (q (q (q (q (q (w 0x2bbe18a83b495db 0x129a578c6c9060d 0x14f2579caeb07e6 0x134429f4af5895e) (w 0xc3c01a823a95ef 0x4340df4af9861a 0x2bf64e3849c95f7 0x191257fc0d1061d)) (q (w 0x2c062c6857d049a 0xf2a581c22f0af9 0xe41f846eb8dd6 0x1602582c57b0afa) (w 0x18fa4bcc57b12f2 0x5a427a4b078b0e 0x12b409084ea9613 0x1bbc1e54b0b894e))) (q (q (w 0x1bee37d83ca8ddf 0x1c3a586c5830be1 0x434181470f8e3e 0x2c464b583a6961f) (w 0x151a589c371075d 0x2c5e2a28b15891a 0x198a58cc5830c6d 0x161c2f84b1b94c6)) (q (w 0x73403081d0963b 0x2c861978826963f 0xaa2a9c3c70aa5 0x32c177402b849e) (w 0xbbe1068550849f 0x8e216dc20b05b5 0xf142384239840e 0x15462b2862c88e3)))) (q (q (q (w 0x1552316c5650c5d 0xf041f84555841a 0xb6610582d887e3 0x9ca23ac3c508e9) (w 0x82413a42738412 0x9e6104827884eb 0x11ba13bc20904ed 0xf14239446f878a)) (q (w 0x11de1e2847688e7 0x263a11ec2070479 0xf041f9462f8ac2 0xb5e10582d687e7) (w 0x18c24c7c5651325 0x82413d46318aca 0x10661e1841884f7 0x165220dc3c30835))) (q (q (w 0x158c2e545958ac2 0x164e2b085928b97 0x98a4c9c56514ed 0x15642c242638402) (w 0x10561dd84148b0b 0x1882311c55d0c45 0x80c16446218aba 0xb1e10182c68593)) (q (w 0x16f2162c2030589 0xef423045bd8ab6 0x89e0ff822688c3 0x15321dcc3b907d1) (w 0x45450f43e9840a 0x287e04e8aa08a9b 0x2622116c11d0459 0x82456149898406))))) (q (q (q (q (w 0x2a861dd8ad094ef 0x255cc3bb1571 0x19d400046738ce6 0x633880008ceb) (w 0x842338c6a30421 0x1a9c10846a38d4a 0xba635f82e88423 0xf2a352c6e90795)) (q (w 0x1d7c34943cb8dda 0xba63af82e88d27 0x1a3a346c7510d19 0x1c7c34a468f8e3e) (w 0x1a4637286908d2b 0x1c8a34bc6e50d2d 0x1d5c35546a78eae 0x1afe3ac87248d57))) (q (q (w 0x1a92351c7590d45 0x1d2439346a58eb2 0x63a480008dcb 0x1baa108c7490421) (w 0x1cec39446e98e92 0x1bb639d87348dd7 0x19ca1e5c73b0795 0x1c5437746738e2a)) (q (w 0x1ace36c86b28ddf 0x19d235ec6d90d79 0x81c00a46758db2 0x85e10b8014840f) (w 0x52106c20d0029 0x82400a41fd83fa 0x82e10580148413 0x5210ac2150029)))) (q (q (q (w 0x1f7400a46d99026 0x1c7e41580148e2b 0x52391c8350029 0x1ee400a47259066) (w 0x1ca641b80148e4f 0x5239ac82f0029 0x1c11040158ede 0x360068220800f)) (q (w 0x882008c0110441 0xefc1f44221902a 0x230c0c743e98aae 0xbbe1e382ee831f) (w 0x18ba2aac55f0aa9 0xf1c106462f84a2 0x7f640881fc841b 0x8821dbc3b70db1))) (q (q (w 0x1fa438a42219186 0x1c56463871e8db3 0x1c9238fc8d10e45 0x1f0c3934723919e) (w 0x1c9e46a87288e4b 0x52394c8cb0e69 0x164c2fb40158ef2 0x1cd62fa8a450432)) (q (w 0x82a39dc16115d9 0x15123a4c00d000e 0x13fc2a247518a52 0x1d661bb83a68eaf) (w 0x198a3afc4330be9 0x1dbe27f85290f76 0x1ee600280d11545 0x1aea3ddc70b0381)))))) (q (q (q (q (q (w 0x273424e46bb8ce6 0x56457d47dd8c76 0x204e0aa81ce9023 0xeca40ac5d910a9) (w 0x1764423482b8732 0x1382417c64f10aa 0x34423844e18a1a 0x31c17c80ec88e3)) (q (w 0xbe60e681b1036a 0x702419c6750e59 0x18f241ac6650d32 0x201241bc3ab12d6) (w 0x20160068011000e 0xc3a461c0050321 0x25da4b5c2d50246 0x12ec57e49778576))) (q (q (w 0xc545894ac38d3a 0x13d422f8ab895a3 0x26f4279445f89e6 0x1f7608087dc95db) (w 0x21441a3834d1009 0x2c8e38584f295fb 0x198a592ca370cc9 0x2bb61c1816115da)) (q (w 0x13c42ff859f0cbd 0x26cc279459f8eba 0x214458a83dc964f 0x195c40a4b15908a) (w 0x1cec2fe84f29653 0x170c2fa4b2b8cc6 0x2cbe1608adc965b 0x81a561c0fb1585)))) (q (q (q (w 0x2c542a24b318062 0x1f7619287dc962b 0x2cce2de86ef0e6d 0x1a8c59ac72f0b09) (w 0x20ce41983e8966f 0x205259cc09703a1 0x108c5504b3b8c92 0x2bb62868aec967b)) (q (w 0x215a59fc38d0765 0x11542544b418ba6 0xc5430986429687 0x14340b08b2a968b) (w 0x56428684f29657 0x1ee606b87b8968f 0x13c25a4c7410e19 0xcec1d84acd959a))) (q (q (w 0x2d3601984ac9697 0x1c344b48b0d0c6d 0x18dc523876e961b 0x17c432b8583107e) (w 0x174c2ec885710aa 0x2c542a286150866 0x20bc42c885b108e 0x149c2a2476f895e)) (q (w 0x151c3b7885d162a 0x1dbe42888048a4f 0x1c344e3843d0935 0x201421d84f0900b) (w 0x160c111857c900b 0x201622d8804969f 0xf725a8c11b0951 0x2172296c52d0a5e))))) (q (q (q (q (w 0x2d4e423852f9676 0x12ac25380d108e9 0x198c14385bc96ab 0x6c22f4b578cbe) (w 0x1ccc2de445f8382 0xfac2c4857a96b3 0x5a422f896496b7 0x117c32b883e88bf)) (q (w 0x1d943ad86a11366 0x11545a887df16ae 0x1ccc39583e9159a 0x10ec22386e90dde) (w 0x200c421884f0a76 0x177425785d910aa 0x130c2258b530c2a 0x13143cb8a29097a))) (q (q (w 0xe741d9445f90b6 0x92c3528b348a77 0x13c431b863b08b2 0x1d6c3b089b312d2) (w 0x1ba422c84f08497 0x2d5c2da8733161a 0x1124223824b0cbe 0x18542ec85dd0876)) (q (w 0x216c421884f16a6 0x92e22f844b10ae 0x14ba22fc3e90c01 0x2152125c24b0a0a) (w 0x92c42c85d90c9e 0x106621884188497 0x10c62ec865510a9 0x1182125c24b1096)))) (q (q (q (w 0x14be30085ff018a 0x14f23efc3950019 0x20fe33188039342 0x213e1d389af0a79) (w 0x962297c6fb0a5d 0x100c2be42598082 0xbec31846fb8b02 0x216e1f784aa90ab)) (q (w 0x15ea514c0d3061d 0x17c42a385a90802 0x174c42988570b12 0x10c432d85270bba) (w 0x2ca4417824b109a 0x10c626985408497 0x149e1ea83eb16a9 0x180a2a0c5890bed))) (q (q (w 0x2cec125482f88aa 0x148428f83dc8497 0x844357826290a7 0x215e095885a8d5f) (w 0x25c4566c5bf1639 0xcf41d74b0d8496 0x15ec01c82389653 0xbac16d4b358afa)) (q (w 0x8dc59dc3130622 0x17042f84b538252 0x117408284a096af 0x11762c783dc820b) (w 0x132e26a84cb07b9 0x2d762bd84011609 0x137e27384df07b9 0x2a62273c34f0769)))))))) (q (q (q (q (q (q (q (w 0x161c5838b5f8926 0xf542c78a9896c3 0x2d8e5ab84ca8b1f 0xe9a5b2c34f0c89) (w 0xde41d44b6786f2 0x2dae19b864296d3 0x1dba5b6c2fb0c59 0x17c42d485c31602)) (q (w 0x161c5838a990c56 0x2134125897110a2 0x2c3442645a995ae 0x16442f945a98b52) (w 0x16a456b462b8b7e 0x2a642c38ad68b53 0x21442c78b1507b2 0x16a65a0824b0b52))) (q (q (w 0x266e2ee85d31335 0x2d0254cc4ff0a7d 0x2b5c2d4824b159a 0x92c2c389708b53) (w 0x16a62d4881492e3 0x2b624f2c37913c9 0x2b5c42689710896 0x266e4cd824a92e3)) (q (w 0x214426d8b571681 0x16a41258971108a 0x2daa125c8151336 0x193c12545a98c4e) (w 0xe0c595424b902a 0x1bcc1e483b8902b 0x15c05e86751542 0x126c27884f30046)))) (q (q (q (w 0x1a8c35a4023893a 0x1bd420a42b98572 0x116c01143b993b2 0x180415d830e8047) (w 0x38e07180d88793 0x18da351c74f0a79 0x17942f4865f148e 0x4340e146b58c2a)) (q (w 0xb7e16f89888de7 0x1d3e23681270951 0xb5a422c46d0951 0xa4c1d942d785da) (w 0x162c2f948518bea 0x266e2df85f492e3 0x1c5c37f89b30045 0x1eec27940238a7a))) (q (q (w 0xde41608a788f77 0x2b5e242847494f3 0x191256cc7050e85 0x1272586c58d06a2) (w 0x5bc0e54b1588b6 0x126e22d849a9657 0x7325a0c615104d 0x26dc1b04b6b8246)) (q (w 0x92e125884696df 0x17c2423c0f90d89 0x28fa2f8c3dd0866 0x161c2bd4b718202) (w 0xec42498b6c96e7 0x123c31644938c86 0x2dd6289883e96db 0x20fe28981f1107d))))) (q (q (q (q (w 0x13ca5bbc11903a1 0x3441034b7982c2 0x113443340d1806a 0x21cc2ec886696f7) (w 0x279628289e496fb 0x12aa5bfc16f1011 0x11344364b8189a6 0x21d4225886c9707)) (q (w 0x2e1e2e98866970b 0x8225c4c32f10f1 0xe0c3324b8b80ce 0x2e3e12d82ac971b) (w 0x213a5bfc17116fd 0x19d2427c4c5065e 0xe9a5c8c16302ca 0x198a5c9c329070a))) (q (q (w 0xe141d382e585ca 0xde452f8b68972b 0x14a429283dc94bf 0xdcc19383a68a4b) (w 0x440068808972f 0x18542ff4b9990de 0x174c2fb88749737 0x26d25cec867080e)) (q (w 0x1c5cc4b9f8a0e 0x17742c388709733 0x2e8626d886716ae 0x21c4434858716c5) (w 0x21bc43285dd100a 0x21b42828867095e 0x1414402886696c7 0x25a451786369747)))) (q (q (q (w 0x141432f8ba58ec2 0x21b25d3c615095e 0x12345d38ba98a8a 0x17042df83dd10f6) (w 0x2e7443788650b6a 0x2e762fa887716fa 0x2e7443c84d116c5 0x2df4324887b10ee)) (q (w 0x19245d1887a96c7 0x21c42ee88669747 0x2e8c5d0886c974f 0x2df4257886f10ca) (w 0x2d8e5b1886910ee 0x2d8e5b18b9d10f1 0x2df45b1865510d5 0x2e762f0883c96c7))) (q (q (w 0x2d8e5be864f16c5 0x21d25d0c5050045 0x2d8e5b18b87970e 0x1b5a5d1c099055d) (w 0x185458c4bab86f2 0x20f62ea883c9633 0x27e624d845b13f1 0x2a2a5d6c59d0cc1)) (q (w 0x9e41554a8b891a 0x2ec65ab84da975f 0x17d25d9c22b0af9 0x5cc0e74bb58b82) (w 0x2e0e5c18772976f 0x2e62238c48508e1 0xd2c1da4b9990de 0x2eee1a283b09773)))))) (q (q (q (q (q (w 0x2d8c2a34bbd872a 0x2f061ca83b0977f 0x2f0e1cc83951731 0x2f160da80c90371) (w 0x2cc12b840b1591 0x2f26128823c978f 0x2f2e0e880330955 0x2025e6c22b0555)) (q (w 0x2f3e0d881b30522 0x2e625e8c1611461 0x7025e9c3450696 0x7c43db4bd582b2) (w 0x2d7e5af863e97af 0x34625380d10955 0x16042c1822314b5 0x2b5c2554bd98af6))) (q (q (w 0x2f76095882497b7 0x27d25efc0cf0415 0x10041f949f5824a 0x2f8e25684a917c3) (w 0x113c3c04be588d6 0x2fa6119831097cf 0x2fae10482070561 0x2fb609581251041)) (q (w 0x15ec2c082510471 0x2fbe09581d08473 0xd7a52cc18514b1 0x4940e64a6f94de) (w 0x1e8c092879497e3 0x2fd60c281ce97e7 0x86c12682db061d 0x12b25fbcb3b0476)))) (q (q (q (w 0xb043014bf997b6 0x2896512893297f7 0xc025fec2c10601 0x1ba5ffc6db0d82) (w 0x198a000c0010d06 0xcc5f0406f968a 0x2cea341c4ad0952 0x16025a2cbf70062)) (q (w 0x26a25f0c0310066 0x4ca600c1290246 0x2f7a601c0030016 0x3016188830d0252) (w 0x15f2603ca470cc1 0x5c40e74c098b0e 0x57406d819a9817 0x228c225889c81b7))) (q (q (w 0x234048876c82bb 0x1fac044877a811b 0x2e0c433408d811a 0x3036086849c9707) (w 0x1dda0aec15d1155 0x303e45187e503ca 0x1f125c2cb8510cd 0x304644187eb02ae)) (q (w 0x247c609c5d311bd 0x305e289853c982b 0x1faa60cc10d0d89 0x236a60dc7fb0896) (w 0x1c38f4c1d8896 0x9e260fc92f001a 0x2032610c2ab0516 0x308e446800d000e))))) (q (q (q (q (w 0x45c612c09f03a1 0x30a60c089de984f 0x1c10482070555 0x1d0a615c221001a) (w 0x1845984c2d8e3a 0x26d2598c2ad0556 0x11343ba4c2f88b6 0x308a619c8831863)) (q (w 0x194c16c4c238022 0x446154c3586de 0x13e424384749857 0x1c00686d889f3) (w 0x30de3fa80110fea 0x203a603cc070c71 0x2294003800d0022 0x30ee04f880e9873))) (q (q (w 0x30f6088817f03a5 0x30fe04e809f042d 0x2bb2620c28f0be9 0x27461d4c438c2a) (w 0x99c04f82089877 0x2272622c2ab055e 0x311e3bb88a3089a 0x203a624c6a30c75)) (q (w 0xfc2625c17f0306 0x116c5764c4d8df6 0x314612682aa989f 0xc4a01fc03f0299) (w 0x171c2fa4c5381a6 0x29ae2268a6a98ab 0x315e28285070fb1 0x22240c1817f1049)))) (q (q (q (w 0x316e234819098b3 0x317646e844b121d 0x317e48984c50f49 0xaac04f824d0479) (w 0x5bc5f84c61855a 0x3196549854698c7 0x525f8c17f17e1 0x319e04f809b013a)) (q (w 0x74a634c44b0f11 0x3122635c12b013e 0x8c41894c6d8c2a 0x31c628289b498df) (w 0x4b4049809713d1 0x31d6226878698e7 0x31de476844d0f19 0x315c3e485131229))) (q (q (w 0x31e622688dc98af 0x2fe253fca7f11d5 0x33c61a4bf98ca6 0x1c0c58a4c7b86de) (w 0x544248814a8e07 0xec2248c117007a 0xdb41584c7d8716 0x320622687a098ff)) (q (w 0x247a641c36718a1 0x1dea5f3c8df17ce 0x2f9c535ca6b18d2 0x28b662b8a2c97cf) (w 0xed2634c44d11cd 0x8d41574c85869a 0x1b62644cbe1190f 0xaba645c099012a))))))) (q (q (q (q (q (q (w 0x2f7c646c02f006a 0xabc031827897bf 0x323e126821918a2 0x1902648c0430299) (w 0x324e314866b05e6 0xfca64ac41109e9 0x2d5623a8b55000a 0x1faa64bc5050fdd)) (q (w 0x16342be4c998bc2 0x1f7625d87dc9937 0x17d264ec03901a1 0xcf43224c9f8526) (w 0x12d425d87a69943 0x1ecc25b89229947 0x13143d14ca59946 0x13143c94ca791e6))) (q (q (w 0x48c6298b6a9953 0x182406b82da98a7 0x329c480460985e2 0x31dc4914ca5994a) (w 0x1e8425b88da9957 0x32be178830c995b 0x2bca658c9e91351 0x2482201c4a70806)) (q (w 0xaaa659c7b1096e 0x327c1d04cb580c6 0xc3406782da996f 0xe5461b4cb98622) (w 0x32d41574cbb8732 0x32f626e8546996b 0x32fe1a68347186d 0x330665c83650619)))) (q (q (q (w 0x116c58a8ad90c09 0x330e0928bea95b3 0x22d2662c5dd1271 0x1acc37b4cc78896) (w 0x2b961a78ae48def 0x1fc2022c4050089 0x10164c3876d03f6 0x32f24c3c51d0a89)) (q (w 0x133c5454cc98a52 0x44408b88089517 0x15561e385549997 0x13e2238c4a308e1) (w 0x158c2e644a381aa 0x17360968c0089f3 0x303a5e9c33b17a5 0x328c6534405880a))) (q (q (w 0x303e08c8cca9803 0x2ce23a4c0110e91 0x9a41564ca3822e 0x31be0978c6e994f) (w 0x2d4a2c7c3d70b1d 0xeec1dc4b53800a 0x124610d84908773 0x2fe23a4c2210e91)) (q (w 0x142484bf98cb2 0x213e0fc884e8923 0x332e49281db0fb1 0x2d32446c88d1845) (w 0x8c459d4b4d805e 0x33361c48a3c9847 0x2f22461c0031185 0x14f2667c0390aee))))) (q (q (q (q (w 0xe5c1d74cd18e3a 0x11343c74cd38666 0x11343e24cd591de 0xa3c13c4cd78ed6) (w 0x291266cc2ab196a 0x11343c24cdb87a6 0x15842b185f299bb 0x184c22a861099bf)) (q (w 0xfce1f984aa99c3 0xc42671ccd90be9 0x336c2c94ce5805e 0x336e0b78b6a8b27) (w 0x339e09182d50625 0x2cc2674c1ed0f81 0x16c42aa4ceb80ce 0x15f437d85948b63))) (q (q (w 0x33b622688ec8b2b 0x33be156828d015d 0x28a60918a2916d5 0x20fe1c18615107d) (w 0x732678c397186d 0x8c41034cf38232 0xbec3204cf5980a 0x33e604d81d099ef)) (q (w 0x2faa67dc3830dad 0x443934cfd8022 0x33fe4998007001a 0x27b2626cc4d0b01) (w 0x340600489a90b9a 0x24844828b1511e5 0x23fc30a89029a07 0x1a8e351863c9a0b)))) (q (q (q (w 0x12a2683ca3906ad 0xbc0504d098912 0x17d2685c2af196a 0x9a41554d0d89f2) (w 0x2d1c4de86629a1f 0x102e20580469a23 0x344e1c6838b1855 0x17ca68ac121061d)) (q (w 0x14a45494d178b56 0x24bc30a89369a33 0x185460f49379266 0x340088727137e) (w 0x83249bc937000e 0x157c003800d0022 0x347611985949a37 0x81a165c2cb0e91))) (q (q (w 0x12243164d1f8022 0x253c30a894a8c5b 0x1f5c28689129a43 0x349630a88789a47) (w 0x1fc2693c0610db1 0x12ec58a4d29889a 0x33960188ce49a57 0x17da693c02f1a4d)) (q (w 0x49c18745938b26 0x34be119830c9a5b 0x1b5a39ec73d0dad 0x17da4d0c53d1342) (w 0x2db43224d318b16 0xd342c68b6d8c82 0x34ce1378bcc8b1b 0xc9425d810114b5)))))) (q (q (q (q (q (w 0x34d6160830294b7 0x34de19b83411a35 0x34e624b812b17e5 0x1e5269dc5d30f41) (w 0x1c3d4800d0022 0x1c3944d3d8f52 0x24a64948011001a 0x34fe00880070411)) (q (w 0x4400680071031 0xb341864d4191c6 0x177c2ed89389a87 0x1f226a3c24b1a8b) (w 0x7044c28d4982ae 0x22442eb888e9a97 0x353e3248d469a9b 0x2cd26a8c5db1251))) (q (q (w 0xaac3b74b358b0e 0x82432489290bb6 0x440068007040e 0xe6c1108633144a) (w 0x289652b83af072e 0x354e46f84111209 0x2bf26a4c1691a91 0x81c10482ab0bb6)) (q (w 0x4400389290442 0x158c2df85c7001a 0x16fe512834d068e 0x1c52512c411156d) (w 0x337c6154afd8bbe 0xaaa3b7c76f1aab 0x1e8a6abc22304b6 0x17d26acc10d01f2)))) (q (q (q (w 0x1c41245bf8b7e 0x526adc00d0022 0x1da26aec72503e2 0x32726afc1f103da) (w 0x1eda64ec0030012 0x1efa6b0c16102d2 0x3ec4424d6382b2 0x21a26b2c79b0fc6)) (q (w 0x359e6ac879901f6 0x35a60ee81e10f01 0x356a6b5c00d0029 0x4460f49199232) (w 0x17842ed88e6983f 0x92c6b6c6491ab7 0x35c66ad824a9adf 0x263a6b9c10d0609))) (q (q (w 0x77c1d34d75891e 0x1541314d77863e 0x237a6bcc35d06be 0x21364268d7b8bc2) (w 0x6cc0d7807d0a61 0x2fee22d8bfa9afb 0xd7c30184ed0cc5 0x13b64dc873f0eba)) (q (w 0xb1c31086bd0e8d 0x158431f462185c2 0x143468845658aca 0xd446a046bd8712) (w 0x26c15643518692 0x2a5e10e8a969a23 0x7026bfcb6f09e9 0x16f26c0c1690112))))) (q (q (q (q (w 0x143c37747378e6e 0x73c0b889a89b07 0x144428786f09b0b 0x360e2888d829b0f) (w 0x2eda6c4c5fb1971 0x83c1134d8b8136 0xb045fe80211af2 0x363636786c11a6a)) (q (w 0x19da113c021044d 0x6ba6c7c3230636 0x5bc4ef4d9180e2 0x365604d81ce9b27) (w 0x18026cbc2710559 0x2f846264c2d985a 0x366e28987c69b33 0x114a6cec1711555))) (q (q (w 0x1ba433b86f9056e 0xa142db84c30de2 0x199429e861f0c3a 0x1c7436e875d147a) (w 0x14ba15bc3a70dc2 0x130c28285110ece 0x2d0451e86db097a 0x176446d4453874e)) (q (w 0x16de2c386408a5f 0x326a320c4e50c85 0x8445ac46e98456 0x23f44fe85f68423) (w 0x2d662eb88f88df3 0x326e46d85d311f9 0x36326cfcbc90bed 0x15433986ad0d62)))) (q (q (q (w 0x36863a88cbc9b1b 0x186c2304da38f8e 0x2e4430086050dfa 0x40c08485a502d2) (w 0x1d9c69a835d06be 0xe9c36d86c10d9e 0x23ea230c2c106f2 0x368c479452f8a5e)) (q (w 0x22e447b81e703b2 0x1bf6327852e8c37 0x34d41d3861b1acd 0x1b4c367867b0db6) (w 0x186c3d14da590d2 0x1954478461b83be 0x11841af88fb02d2 0xde440d88b71b4a))) (q (q (w 0x186c43488ff0582 0x326a230c89f0fda 0xab42d68a1b163a 0x1b5433e8985010a) (w 0x1954478816906be 0x1fb4297861b06f2 0x11844ea88ff0582 0x21a444f88850dfa)) (q (w 0x2f40108d8c88c3 0x34d45fe835f06ba 0xe9c36d86c10d9e 0x364c3e34d8d8582) (w 0x26a40fa81ef0f46 0x26c04f809d0efa 0x369e03389a89b4b 0x2caa6d4cc270f45))))))))) (q (q (q (q (q (q (q (q (w 0x32346d34dab8222 0x23ea646c0cd055a 0x168427a4da796b2 0x17746c645a18cca) (w 0x206c45b88db0bb2 0x363647f83790532 0x275450d8ac11935 0x2756434889f1b1a)) (q (w 0x19c18f8da91351 0x88c33d82b11a6a 0x3341af89f30da6 0x7440e780f102aa) (w 0x23fc16089d51b4a 0x227c1bc84610dfa 0x2072230c88510d2 0x2145c749d58732))) (q (q (w 0x20725c7c1c106c2 0xecc1da83990696 0x2141574d8d977a 0x36b611182aa9b53) (w 0x2e3e350867f171d 0xed46d7ca7b1485 0xeca6d8c3b31b1a 0x1acc1314db386e2)) (q (w 0x27561ca89d49b6b 0x290c180828b1b59 0x36b61d983b5062a 0xd846dbc9bb0389) (w 0x36b40ab89f09b73 0xdc4442865d0f8e 0x19e469a49f18766 0x36344ea8d6718a2)))) (q (q (q (w 0x1bf447f82c113e2 0xecc1b8888510d2 0x11843f683b5062a 0x189c1a386428cf3) (w 0x88c07889f293e3 0xecc5528cb69acf 0xd5c2eb89fc9b77 0xa3c1d788fb0be6)) (q (w 0x23f440e828b04d2 0xa4c58e8c609b7b 0x23f440e8dbd06ae 0x13b461488f09b7b) (w 0x2743618d051352 0x36c46d68901013e 0xb0432e8d8d09ce 0xecc1b8888511fe))) (q (q (w 0x23f451c8dbc9b1b 0x2a946c688db0ba6 0x21a437e83b3076a 0x19b2230c67908c2) (w 0x193c47d46798212 0x73c64681d08dfb 0xfdc37348699b4a 0x12c24180b70036)) (q (w 0x6fc29e86630852 0x1d6c0ce819b0382 0x1b3c34a867d0e3a 0x55c289835f0daa) (w 0x162c4ce404b8706 0x10a60188bc8816f 0x2de24cec52b0a89 0x11ec3114c8d8a0e))))) (q (q (q (q (w 0x188e355867088f7 0x236c2ec864911f5 0xd72230c4611206 0x184c41746ab9aae) (w 0x73c08889aa905f 0x309c6c249ab839a 0x5bc4d44d8d9b56 0x309c6c689ab013a)) (q (w 0x1aae3558bfc9357 0x30744794d8d8582 0x1b6c3678a7c983b 0x36c64dc8a7c9b5b) (w 0x236a1cdc39b1039 0x36fe4248dbd8bc2 0x10cc1ee446188c2 0x17e26e0c5f5144e))) (q (q (w 0x2f1e2198435178e 0x89619182250601 0x19e26e1c54107b9 0x25d469a46798206) (w 0x371e1928a511b8b 0x198a6e4c3470761 0x177c47c4dcb8a0a 0x373e26d85469b9b)) (q (w 0x373a6e8c5450a32 0x7326e7c5450a52 0x37560aa8dd381e2 0x1a9e33886a707d1) (w 0x23e42ea8acd11f9 0x180423d8604959b 0x23ea23dc74707d2 0x23ea3a3c5db159a)))) (q (q (q (w 0x177c3a34acd8bb6 0xe6e1cb839a8e8f 0x370223dc72d08f5 0x168452f4dc1891a) (w 0x173c2828169056e 0x194447d88f10bb2 0x206c47a88b70c9e 0x1b743ae86db1366)) (q (w 0x22141bc81e7074e 0x23ea15bc90111e6 0x193c1b086650b3a 0x1b6c36e86cf0eba) (w 0x1f1c55881f3157e 0x141442787a31356 0x22141bc88f311e2 0x36945bb4ab18ca2))) (q (q (w 0x2ac44804da58f46 0x240c6df82b70fda 0x16642b483e8856f 0x360c33086390e56) (w 0x1b7c261875d12d2 0x28f45a084530dba 0x28f2229c1e7074e 0xde4479884f1b4a)) (q (w 0x2d02558c461110a 0x23cc3d18ca503f2 0x26ac6cd4d839202 0x114c3f688f31562) (w 0x2214479837911fe 0x360c6df88b711ea 0xde415b88ff1a0a 0xade48088851206)))))) (q (q (q (q (q (w 0x23ec08e854f1899 0x286c2ec823317d2 0x1e8c18a846111b6 0xadc6df8901065e) (w 0x4645f48a1a88a7 0x1d924d5cdbf08c2 0x14140b486d7171e 0x3132558c1e706f2)) (q (w 0x2fa408e86550aaa 0x2ac44788a1b0466 0x23cc47f8901110a 0x1fb2558cdbf08c2) (w 0x1e8c2298ab11356 0x240415b8315065e 0x16841b042b79206 0xcdc1a0881c88a7))) (q (q (w 0x17dc2e4845c8b43 0x30416f445d8bea 0x286a16fc36106ba 0x178c15b86f90ace) (w 0x21412d8a06856f 0xade15b8c9a8b93 0x2f7a37cc07b015d 0x8cc5f4830d196a)) (q (w 0xade15b889e9357 0x5a44c285c906c1 0x2ac64cd852e8b93 0x23f25c7ccb5175d) (w 0x26a215bc2b71562 0x191c2aa4ab18226 0x118464782330b2a 0xade60e82b6975f)))) (q (q (q (w 0x2122581c2551605 0x287c2e64bdf8bc2 0x172415d87ed0626 0x1184119888509da) (w 0x1b6c367895d0dba 0xe9c18a89aa89db 0x13b44784c1d86f2 0x193c32a88ff1a0a)) (q (w 0x307429789011206 0x240c1bc88b91436 0x2124230889f110a 0x1462244ed9b7a) (w 0x17242d083f10fda 0x2574367858f0c8a 0x1b6c4788bb10afe 0x8cc60e86550b0e))) (q (q (w 0xadc45c88f71436 0x227c442890306f2 0x2406327846109da 0x336c5a98a1f1351) (w 0x20542e487c70fda 0x26cc3ae865511e2 0x1b6c36e895d0d9e 0x174447c8233183a)) (q (w 0x193c47f890111fa 0x221448183791172 0x26122e4c461113e 0x373442449018122) (w 0x170c58e4a1b8b92 0x161c5d886450b42 0xadc45c88f71436 0x1f1a2d0c46109da))))) (q (q (q (q (w 0x195447888151b9e 0x26cc36788b911ee 0x193c47f86dd0eba 0x13b415a8b690db6) (w 0x21242d088fd056e 0x221444f89030b92 0xade32482b58a5e 0x2eba276c233055d)) (q (w 0x8cc4d58cd90bea 0x22e415b88fb16b2 0x2b322d0c2b508c2 0x16862d08849056e) (w 0x175c47c89fd0e25 0xad432385550b9e 0x11842d082b711f6 0xadc3a38848856f))) (q (q (w 0x32e215ac5a1056a 0x21a43f642b78452 0x227c15a8bdf0c36 0x7bc3e342b591b6) (w 0x141429a8d808b43 0x13414480008b93 0x199407980f7085a 0x1d74562819d06c2)) (q (w 0x1c6435086970cfe 0x60ab83830e42 0xad419c89d50765 0x3ce15a83b508c2) (w 0xad419c839b0765 0x3de15a83b508c2 0x23b21cdc6150fb1 0x24e234bc9470bb2)))) (q (q (q (w 0xe9a3a3c9831442 0x176447548698642 0x17644544983928a 0x33b250dc89d13fb) (w 0x116c3374a21896a 0x2d662f088ee959b 0x244a35dc6bb0591 0x180a5d7c9550a0a)) (q (w 0x175c394460388b6 0x17843bd4bdf8e2a 0x273c6b947718ee2 0x2886510853c939f) (w 0x92a60ec5e10f89 0x30435d4c9b855e 0x2cc412542038406 0x33b6155824a8d77))) (q (q (w 0x92a502c64f1409 0x2b6c57d4d058bb6 0x1740db4adb821a 0x366e2ec88ca9b07) (w 0xe243e24da5916a 0x239c22589429b7b 0x37363278a0a9b7f 0x92a6ebc2931639)) (q (w 0x12d429e4dd98bc2 0x14f425a878c9bb7 0x173c4744a219442 0x144c66a4ddd8bb2) (w 0x1e2a510ca2119ae 0x239266bc8eb089a 0x92c6efc5e10bbe 0x378e2e9891e9bc3))))))) (q (q (q (q (q (q (w 0x31e629e850518f1 0x23a26f2c2650559 0x92c6f3c5e10baa 0x37ae2ea87ae9bd3) (w 0x2e2652e8b890f31 0x2a2652e8a890f39 0x1e846f6c5d90f59 0x1a8e28286a29bdf)) (q (w 0x8a6f8c5e10f41 0x23ac28285db0bbe 0x37ce459881711ba 0x34fa6fac5d90e51) (w 0x14d269fc221001a 0x307a408c8110a0e 0x16bc20c4c1f925e 0x81c186406b80d6))) (q (q (w 0x10662f08818861b 0x379c6a080b711c9 0x2de2f08d5b0bbe 0x16be3c785050efd) (w 0x253a64bcc971001 0x243a6fbc7d30712 0xd8a6fcc7d302b2 0xea26fdc3070546)) (q (w 0x26e436d8361053a 0x220a6fec69b12ba 0x5843e24dff8bc2 0x8bc65c4e0191ba) (w 0xa841528a5e9c07 0xde40b48dfd130a 0x15742ac863694bf 0x2bd62828af49bfb)))) (q (q (q (w 0x15ea702c5870c89 0x35ca703c3c70782 0x2bc438349c39386 0x35ce0a180b295e3) (w 0x35ae00380111ad5 0x382600180050325 0x6c2705c16910bd 0x3a40d84e0d80fa)) (q (w 0x39c0a5451f8a3e 0xc36105830c9c1f 0xf1c00483c10471 0x384e2248d869c23) (w 0x38563e284110fa1 0x1daa70bc5e110cd 0x1b6270cc1f303f6 0x25c0e44e1b8226))) (q (q (w 0xc8447641c9822e 0x443924e1d90ce 0x2b5270fc00d000e 0x443914ad582e2) (w 0x1f12710c00d000e 0x116c3024e2383e6 0x14144864e258582 0xa440d84e279292)) (q (w 0x189c2db4e29873e 0x38b60b686729c57 0x38b2717c5c51639 0x177c453416b82d6) (w 0x1b2e36583309c5b 0xee455083e30209 0x13cc27b85010a06 0x76c3e0410588b6))))) (q (q (q (q (w 0x2a8614985f28773 0x1efa718c17b101d 0x88c5fe4e3383b6 0x1fac6c0877a9c6b) (w 0x2440ed8d4a9b03 0x221c46e87ef0f92 0x76c0f2876a9c6f 0x1f5c5e889129c73)) (q (w 0x38ee44b894712aa 0x200271ecbd51c6d 0xe5c5dd4ccb9996 0x38e45eb876c872f) (w 0x220c04887e297af 0x38f671e87be9c7f 0x17846a04e419a96 0x39160eb87ca9c87))) (q (q (w 0x1a744dc867b1bf5 0x76c4084dfb8d36 0x17260f285c89023 0x198c05d847d0c41) (w 0x66c39d8b47102a 0x1a4c4dc89f70eba 0x2240eb8bd50d36 0x7843ce447d8706)) (q (w 0x7e43c9462183ce 0x24043c94e4783ce 0x39263d087a50f36 0x4400680071041) (w 0x7840ed87909c97 0x1e4c0f687b69c9b 0x24b47104e4d9c9a 0x1e8426288ec9c43)))) (q (q (q (w 0x244c0b488969c9f 0x24264848e4a9ca3 0x2404725c4c5112d 0x392662f8e4f1c92) (w 0x11343c684c50ed1 0x1df2729c53d1c9e 0x35aa72ac7a303ee 0x7dc3b54e578f06)) (q (w 0x23ba6afcd5f0f22 0x13144aa4e598a0a 0x38fc71e4e5b8f6a 0x392c3cd4e3d8fc6) (w 0x14f42828cd49c97 0x23bc40b80009cbb 0x1c8435089010f8a 0x394c2828e5a9cbf))) (q (q (w 0x7dc3c94e619cba 0x7843b44e6383ca 0xed2731ce630eda 0x12dc3d54e658672) (w 0x1e840f687c49ccf 0x6d424a80ec9cd3 0x14d44b24495835e 0x19546ad45358a0a)) (q (w 0x39b61ca8c1e9cd7 0x39be2ed86551291 0x39c61cc83951211 0x14d6441853511b9) (w 0x39ac5accb590bc2 0x39ce07d84b703c2 0x192c7394e758c8e 0x2c544e489649ce7)))))) (q (q (q (q (q (w 0x220c46e88eb1cef 0x12dc0f08e730bc2 0x194c739ce7501f6 0x39e632c8e729ceb) (w 0x20a44628ba11279 0x1c0a5d0c90b1282 0x195c48689451c4e 0x78473a8e790bb6)) (q (w 0x193473980fb096e 0xe643e34e739ce6 0x23d4442804b075e 0x2074481881b116e) (w 0x12b401c8be291eb 0x325437e4e758622 0x1414480869b13ee 0x240c44288db02d2))) (q (q (w 0x141455b46fd91e2 0x1044484883b111a 0x24064848d411252 0x16bc48a8c5f18f1) (w 0x38ea2d7ce531cc2 0x25744dc871715c2 0x2b8629b8a2d0d36 0x38f471b81691369)) (q (w 0x14dc5168ae11c92 0x26d263cc1e1026e 0x33fc2828169098a 0x784484883b111a) (w 0x23bc7278534992b 0xeba71dc5e10a6b 0x1dc0dc4e499542 0x22472f4e538732)))) (q (q (q (w 0xef47208e3d1c6e 0xc2c25285809c6f 0x15de2bb85f6894b 0x2d6c2758e3d8956) (w 0xac0598a6a9c83 0x3904729853107a6 0xc4c11b820700ee 0x31e464a80ed094a)) (q (w 0x115423684650c16 0x1bf409b8537078a 0x193c0f08e730ca2 0x1de1da833d0666) (w 0x2440e1882b15c1 0x78409b85351202 0x13ac247861081db 0x12b425483eb0af2))) (q (q (w 0x4dc29b80770626 0x3c40f08e730dfa 0xed4199833d01da 0x14f203bc6510c9e) (w 0x28b45708c791c6e 0x158425787491056 0x183c184857d0952 0x3b407880770c1a)) (q (w 0x14dc1da8333067a 0x78473986510dfa 0xcf41da40778c9e 0x3b40788e748613) (w 0xa6457c82cf0c1e 0x78473986510dfa 0x129618480770c9e 0x115463c882b1929))))) (q (q (q (q (w 0xa641898aa3151e 0x1dc0f08e730dfa 0x129419980ed01e2 0x1836328864f0612) (w 0xf6439a80b114d5 0x1a0c01683ed09d6 0x183c25684a917c6 0xccc07680f10c1a)) (q (w 0x193c03b8309094a 0x194437e81370a6e 0xb673281e11ce6 0x14f4000882b0f8d) (w 0x207465285050b92 0x240c40d88b7110a 0x78409b853711e2 0x1c2420484aa8003))) (q (q (w 0x1c40574047808e 0x49c097820c80ef 0xb6329802c81db 0x161c65084af16b1) (w 0x2be432a81e11bce 0x3c46ad833d0532 0xb6c1768b28894b 0x33e01684a5019e)) (q (w 0x3c406786551c75 0x1f7a067c13703c2 0x33c6ad44a58732 0x220c6c088dc819f) (w 0x16bc39086a10bc2 0x35c31784ac8b93 0x1d2416d88f51c92 0xc241d78cdf05da)))) (q (q (q (w 0xc440f08e73005a 0x1836067830f0576 0x13ac1ed8b2d0e91 0x35c25684a90802) (w 0x429b8b3b0626 0xc2430683330caa 0x39cc09b802d019e 0x2ac03285b287b7)) (q (w 0x9ac2e185f30aea 0x1ce66f800d00e6 0x1cc1038b2d0021 0x27b41998237008e) (w 0x170c003404799be 0x337c023823b0bea 0x195400083db0b92 0x39cc06783090532))) (q (q (w 0x1834199813703c2 0x32c2000cde71ab6 0x380a039cb3b046e 0x9442fb40cf8436) (w 0x410d83391972 0xa64067895b005a 0x60008339005a 0x4016c6571ab5)) (q (w 0x86c1178cc08003 0x347a11dc339075e 0x9ae0068221000e 0x2372000cd6d0001) (w 0x6fc0488e3f02d2 0x34242a843db8386 0x464c44eb9326 0x1546309866a8003)))))))) (q (q (q (q (q (q (q (w 0x38e43c18bbd1ad5 0x12941d645c983ca 0x1a0e0ac88868c1b 0x251c3c3883f0fa1) (w 0x176c7378891128a 0x1c260898ab48dfb 0x48468a860f0951 0x244c0ab847c8e6b)) (q (w 0x255444b878d0fae 0x53c245824e88fb 0x93e0908d150952 0x176c3d68b2d1bd5) (w 0xccc19d83391a7a 0x1f22000c001076a 0x387a3efcac512ca 0x17845d0481b8f9a))) (q (q (w 0x12dc47e483f8bbe 0x339418648b78f5e 0x23d60e681d102e2 0x25ac47a81290619) (w 0x24060498bf491eb 0x256e18682371809 0x7424b5c1291671 0x356a4c9cc73025a)) (q (w 0x2a841d94a6b8c9e 0x2a8603080a2951f 0x290a551c0610321 0x195437e4ab5993e) (w 0x2b8640a89128dfb 0x225c4aa87d712a2 0x2cb638b85ae95f3 0x390a5acc1710399)))) (q (q (q (w 0x2fd619c83331056 0x18ec2c18a8f126d 0x1d744b48af90c7a 0x1c6438d867f1366) (w 0x28b429e87210e2e 0xccc29b8ca50dfa 0xcf45358d5f0672 0x1bf61da83150676)) (q (w 0x4b40e68aa103a1 0xed45fa86fc9543 0x45358b531542 0x1bf66ef8de70532) (w 0x48c1858a170429 0x23bc32a8df28617 0x17846ad8e6911b6 0x196a46dc537194a))) (q (q (w 0x264c4fa8c53008e 0x2bc049830b11b6 0xcec5fa8a430522 0x29ac1da8339067a) (w 0x1bf400083b312d6 0x336c6ce8afc8617 0xecc1858ab512d6 0x379c00086fd076a)) (q (w 0xc4c1b581d28003 0x2185c23717c2 0x95c2054001805a 0x71e0e38d26805b) (w 0x340212bc11b1a71 0x86c2c6436b801e 0x16362ad8b328817 0x12a108c55b0421))))) (q (q (q (q (w 0x87c22e404b83b6 0x71e06681c6843f 0x37021b5c01306d5 0x60c4f4445d99be) (w 0x4b45f881cd0616 0x4a409182088617 0x2d340198bda8dfb 0x2ad61478d3e91b7)) (q (w 0x1e6a57cc161173d 0x354257ec77503ee 0xed419c833313a6 0x60008b338c92) (w 0x1845148ce513d1 0x2e7e09681cd03a2 0xd725edc5dd11bd 0x1cfc2cf4c058506))) (q (q (w 0x2f443f7459f93ee 0x2f4632986510fc6 0x256a639c0011af5 0x554593495b9452) (w 0x31e66ce8824964f 0x246463ec33318f9 0x241264ace65167e 0x19fc4d9875d102a)) (q (w 0x1d543a5874d0caa 0x2fd454e87cb1456 0x280c3d383b5062a 0x249430a8c951112) (w 0xa6449188f31242 0x2c5c2744bf58002 0x1efa64ac54709d3 0x13a264cc8870a1a)))) (q (q (q (w 0x101c64a44e9944e 0xecc14985470bf2 0x280c1da83331c86 0x101e5fa8de71cca) (w 0x1e4a513c1dd0ed5 0x7543ec4ac7958e 0x7543e94bf59002 0xe2c67f4ca18ff6)) (q (w 0x146465e4cb9871a 0x7545134cbd8a8a 0xc242034a27958e 0x2a0c56444079666) (w 0x81c6264a838a8e 0x101e53584069667 0x29ae3e781611215 0x22225edcbdb1235))) (q (q (w 0x23a2442c885096a 0x25664ac893b0bba 0x330647c84bb0f55 0x33961198a171355) (w 0x175c4a04d018496 0x175c49e4d099292 0x164c2fa4945928a 0x347e2ee88ee8b27)) (q (w 0x349e04585dd0f09 0xec268fcd1f1281 0x39143f84d398666 0xaaa5ebcbd70f02) (w 0x256468e82330b62 0x92c6b5c3b50672 0x2a946aa4d6d880e 0x35564288e650496)))))) (q (q (q (q (q (w 0x1d1a6b6c4071ada 0x12d44814dc18c9e 0x141429e4903924a 0xecc65a8c209bd7) (w 0x193c6e08c218466 0x35b420386530496 0x164c1288b8e9b83 0x175c3e84df38bee)) (q (w 0x175c4864e038f9e 0x21446f94e1f9216 0x193c20386530496 0x338a6f9cd6d1b82) (w 0x38de1258ce38466 0x193c2038df30ca6 0x1eba203cd6d1b82 0x7543e54ca19942))) (q (q (w 0xf041e88b0a9adb 0x2c2e282890a87a3 0x3706156825b06c1 0x92a10dc21b056d) (w 0x55c1af42b78baa 0x60432d4df38706 0x4b40e68aa11326 0x316c5a6499396a6)) (q (w 0x184262dc061000a 0xb5425685791aea 0x32c42368c530e9e 0x7340e8806118b6) (w 0x23ba62dc497025a 0x26aa71cc94f0ba6 0x35ac6f443398672 0x153c3298c209357)))) (q (q (q (w 0x285c19c8d1d1356 0xce64ac8de90466 0x93a2a7cb531541 0x24924d5c33b09a6) (w 0x2f0242ec85d0002 0x34e467f4aa18666 0x30867328b3f1972 0x33ea639cc730495)) (q (w 0x15541854cb98a1a 0x11c629430b8cae 0xc2c4c9854f00e6 0x7340e8833b00c2) (w 0x8ec24b812d173e 0x2cfc63e8d50808f 0x290a039c23b0cae 0xed456485f5052a))) (q (q (w 0x32e214ac3b30a82 0x1f1451381c10d32 0x23ac3f58c111106 0x356c32a88dd11de) (w 0x26ac14a808d0bc2 0x11c11d807318e6 0x1ce19c84071bc2 0xc2e2a3845d0a89)) (q (w 0x1cc4158aa11c85 0x370a039cde10476 0x11f219dc5170a32 0x308417f89ab052a) (w 0x101c2a2833b09fe 0x4491893311aa 0x2a8467f447d8672 0x1cc3ff847d1056))))) (q (q (q (q (w 0x378411d80470496 0x2f52023c339080e 0x221c3df87750112 0x11c3278d4680e7) (w 0xe0c6a98d7e8113 0x24145168a1d04be 0x21743f887cb123a 0x612580011112)) (q (w 0x35fc33e84111b01 0x2f446b0850d0daa 0x1fe43f7825f0706 0x11f63f187b71002) (w 0x1a6c4fb84e11105 0x221c3df889100e6 0x1bb435c40739132 0x10b417382c70b7a))) (q (q (w 0x36c332866304ba 0x14341b0819d0336 0x1f443d683831be6 0x1f2206dc5db1292) (w 0x36c48a890d1462 0x1a4c4dc875d1a92 0x1ce0398d4b0d36 0x20ac6588d1b17c1)) (q (w 0xccc62d816f00c2 0x4b45cf81cd03a2 0x11f206dcd31092e 0x1edc3c9876d03d2) (w 0x66c51380728337 0x44d58295011a 0x34c42fd85e305fe 0x6328824b0c9e)))) (q (q (q (w 0x44158aa11aa1 0x194c698824b01b6 0x101c023864f0112 0x176447240018672) (w 0x239a039c5d7008f 0x195c039c073198a 0x414c8d548113 0x36e32680018672)) (q (w 0x2b1c3db81e90ed9 0x8a45c7419b944e 0x23f425a891e84bb 0x221444b4295929a) (w 0x35846a487ee858f 0xcce6a7800085cf 0x334c615899b04b9 0x25641998c5519be))) (q (q (w 0x206dc00101b6 0x3154615425d9ade 0x8ec2b0825d19a6 0x36c19c86470bee) (w 0xb4c69640db8002 0xf341e283d08477 0xcce1148cb484bb 0x365a19cc2d51a59)) (q (w 0x1ec05943d1812a 0x11f609389e6880f 0x13863108e470fc9 0x319a28cc1f70eed) (w 0x1e522a7cc3b03f6 0x7e43cd45db83f2 0x153c0e8469990fa 0x48465846ed8232))))))) (q (q (q (q (q (q (w 0x14144018dca90bb 0xc4c06b8b3a9007 0x264e2838702910b 0x76c3e081771c61) (w 0x2ac24d5cc4b0fca 0x46470d49e78242 0x5fc0b98724943b 0x146628c879c944f)) (q (w 0x52a518ccf31556 0x28740e64aa181c2 0x1e7250ec7950db2 0x7443e0811903da) (w 0x1f92558c06102e2 0x12a415a43b98772 0x27a2563c4af096a 0x1e522e6c1810b9a))) (q (q (w 0x1e424f4c0cd13ce 0x317a564c1710232 0x4843c98e4b12ca 0x21743ca4b9f81e2) (w 0x17b42f4883690bb 0x85c09b83588bd3 0x97442e830d0426 0x79c3db425d892e)) (q (w 0x1faa1dcc3b903e6 0x1fda41bc89d03ce 0x28725e8c8a703ce 0x79c36c4a1d83f2) (w 0xee44d5817717ab 0x2f565ea880e97c3 0x176e40786ed0bb5 0x2b2376c67f1b81)))) (q (q (q (w 0x2744c54c218086 0xbd40a383589317 0x1d3c18980d90452 0x49c16a846d0672) (w 0x18443238d74828f 0xf961f288ea8673 0xfca425c5df1095 0xfce23a83d5090a)) (q (w 0x312e45385d71151 0x316e48585dd11b9 0x31ce2eb85dd11cd 0xab2023c0471271) (w 0x15c449c4c7d812a 0x1d9c2cf849b0bfe 0x14f438b87190dfe 0x2514282861508b6))) (q (q (w 0x369a2b8cda71a12 0x31b22b8c571096a 0x167e68489450a0a 0x24f2425c84b1215) (w 0xf9658a849f07ca 0x2f8a5cfc12d173d 0x297c3fb43f387e6 0x19245fb8941025a)) (q (w 0x177c453888f0496 0x205c0b4810497ef 0x4162ee888311d6 0x42c0828cdd1741) (w 0xf9407889eb1412 0x1bfc4d989691bfa 0x12d472e87170e36 0x4162cb8049056a))))) (q (q (q (q (w 0x14d43508d270385 0xf9672e8a090e42 0xf944b185dd1c9d 0x262c1f980f10242) (w 0x9c43248c7d020a 0x14dc06d8de100e6 0x1aba082c00b0112 0xa1416f82010b3a)) (q (w 0x19945c98dfd065a 0x19fc3ae8969074e 0x1c6c4f283790dc6 0x14f462587210e32) (w 0xbfc25a8d090a0a 0x258c2eb87ac85bf 0x258e32780728a6b 0x12d441f4105820a))) (q (q (w 0x2e4e1bc8802907f 0x31b64a08ba18c2a 0x177c453888f127a 0x1ee45634cc58496) (w 0x33142ef8715024e 0x414324883f056a 0x165c06d80890496 0x1ee66a3864f1a8e)) (q (w 0x203438f8ba1137d 0x15b431b4ba1901e 0x1c6c37f89690936 0x1854282853d0e2e) (w 0x12d444788951132 0x29fc5c9889c998b 0x12d45c9c5dd11de 0x22406d82b5198a)))) (q (q (q (w 0x334c63688a699a7 0x36c15a8cc5096a 0x17744754c6d8112 0x19246368cd3927a) (w 0xc541e44c6d80e6 0x25a431b863b0ad2 0x14f438b871b0ece 0x225444c85050c2a)) (q (w 0x2eac4a043c9911e 0x1c643ae8b93114e 0x2eae09383c90a7a 0x14145c9cb931281) (w 0x49c06d83c91756 0x192463943c999a6 0xf24023c649008e 0x14dc082825d0112))) (q (q (w 0x25621e4cc6d01b6 0x12ac442862f0bee 0x49c1e484af158e 0x14dc06d8c6d04ba) (w 0x2a721e4c1050112 0x193c6a64bab865e 0x31ce3278bde98db 0x229c669c5dd1139)) (q (w 0x200c67089b4914f 0xb7c713837902da 0x33762fd82ef1a12 0xad414c85d70c9e) (w 0x31b463982d5114e 0xf243238089020a 0xd822ebc0db0f72 0x337433f816d04c2)))))) (q (q (q (q (q (w 0x14f4327872105be 0x175c4a0850506f2 0xad463982d5114e 0x191c2fd829901b6) (w 0x4143dc83c918da 0x51c12e42618112 0xad425a8260828f 0x4143dc83c9028e)) (q (w 0x226044853701b6 0xb6c17882ed0cd5 0x51e11482aa820b 0x3422044c08918b5) (w 0x220a114c9451342 0x2bfa130c88f0bba 0x195403942db81ae 0xe2470140898112))) (q (q (w 0x315c1148d091896 0x8a604480db02f6 0x387a16fc5711c3d 0x97411d83150b3e) (w 0x14dc06d822905be 0x3c0058cea8453 0xbc66a380890477 0xbc416f89e90951)) (q (w 0x131425a84af0112 0x19c15642df8452 0x11dc11d885c85e3 0x12d426282df01aa) (w 0x8a66a380890452 0x2e7c090895d1659 0x8a432d42df87e6 0xf265d088208453)))) (q (q (q (w 0x6260c4818b17bd 0x2c0338d450d75 0x28345ba418b801e 0x35346258e030c2a) (w 0x2f7c0bc89451a12 0x93a0c5c1890316 0xde42898a3d062a 0x312c70185350c2a)) (q (w 0x5f44a28d091a9a 0x12d415a84c50a6e 0x11f45ef84af01b6 0x62c25784b5056a) (w 0x22406d82290312 0x62e22d8c708313 0x92a114c6570311 0xad441f824f855a))) (q (q (w 0x62403380610b2e 0x11de06d82290112 0x2c4258bf70495 0x11dc06d82290312) (w 0x4841f28c5a88fb 0x31f41f980f1025a 0x2c114847708fa 0xb7a1f2c08900ce)) (q (w 0x131415a847d18fa 0x2c03383e5096a 0xb7e114808901b6 0x62e456818b1161) (w 0xd84196827d1311 0x1b8c33f83a706be 0x26842ae861f0e42 0xde428288030a7a))))) (q (q (q (q (w 0x33140c58b9313ca 0x316c15a80b502aa 0x8a416f83c905fe 0x3345f1808901b6) (w 0x8a416f83c901aa 0x9720c5c08901b6 0xad44f48ac701aa 0xb7c0c584b5098a)) (q (w 0x8a4044853701b6 0x1c542ee88188113 0x8a61c189a08317 0x9763e785dd0f89) (w 0x11c0c486550111 0x125c0c285cc8113 0x2264b180888313 0xb7e0fd81f90ed1))) (q (q (w 0xcb651881191556 0xf2650481e7114d 0x7341968a1d101d 0x2f42196c1bb16d6) (w 0x92c19683e58bbe 0x289a23bc08901b6 0x11f64d5818303e6 0x7440f981f91591)) (q (w 0x62c29ac0611562 0x38b40f9825c8317 0x36c044818b02de 0x2f820c5c4770496) (w 0x92a23bc3b902f6 0x22406d818b07ca 0xf960f987248317 0x2241968cd317a1)))) (q (q (q (w 0x79c504457181b6 0x36c044832d0ae2 0x1f040f88776865b 0x74404d85719c32) (w 0x14d42ed80cd02de 0x22406d832d0792 0x177447640898316 0xe9c4bb835e8317)) (q (w 0x24fa196c6e10daa 0xbc157418b8316 0x1432886591676 0x14d60ef87a08793) (w 0x1c922cfc00511b5 0xf0425345cd83de 0x4641ac45d7878a 0x81c105830d0626))) (q (q (w 0x2f921acc2170426 0x2c0c06745db824e 0x1ee651d8660819f 0xf72401ca3514f9) (w 0x1344267893311aa 0x212e0f78768907f 0x33e242ec12b1671 0x12ec3d048db8236)) (q (w 0x7ac0fa876a9267 0x21160928844927f 0x1652425c84b0f21 0x28f24a2c2070426) (w 0x2a624b1c3890c2a 0x7d400a4977895e 0xc543098a3c9313 0x2d724d5c6450c7e)))))))))) (q (q (q (q (q (q (w 0x295c59a49e58b0e 0x5fc0c1872293d3 0x2abc09981d0943b 0x28c60958bca944f) (w 0xed41d98a331485 0x37415e82e89467 0xaf60c18aaa81bb 0x35fa174c5d91139)) (q (w 0x24fc4254a3586f2 0x1e6c0f587be9097 0x2ac655283569477 0x2062544ca8910c1) (w 0x17644484ac99bea 0x174c4a14aff9106 0x2b040394b2d9bba 0x34666780d0966b))) (q (q (w 0x2ce6019802f0955 0x2d764a485d911dd 0x12ac307862f0625 0x2894410462f8952) (w 0x4bc36c87291032 0x32741894b7581e2 0x2dd42548cb10c1e 0x183e3a7864f092e)) (q (w 0x1d3e0f181d90ed5 0x13ca3b5cddd11cd 0x17644414b7582d2 0x25943858b749727) (w 0x121c3af8530973f 0x2f2e56084031743 0xde442788ed1356 0x13fc46f889d0f42)))) (q (q (q (w 0x213a4d5c5470c8e 0x251c3d68bdf86f2 0x18ba5f0c91d1152 0x17645f04be5825a) (w 0x2472625c64f17ef 0x2c9a62bc5d918ea 0x2d4436d81cd08aa 0x38744d583a70236)) (q (w 0x1dec44e81fb06f2 0x151c27f88df11ba 0x2ce40b88df4964f 0x2d440e881cd08da) (w 0x1a02636c64f0236 0x2c92340c379146e 0x2fda638c3790eb6 0x2f945938c6d98da))) (q (q (w 0x193c2fb853309fe 0x151c5e585470c8e 0x3432593c6470bee 0x14cc5938bcb9056) (w 0x2c9e32786470a8e 0x356c5f2ccf90495 0xde4427825718e7 0x31b446f889d11da)) (q (w 0x1a02427cd9d0c9e 0x2cd442746818822 0x193c27f8b271796 0x213e32385470a66) (w 0x26fa593ccd51249 0x2c9c6ce8a31108a 0x191c2a38533109e 0x26cc2d38b08909f))))) (q (q (q (q (w 0x239c70e8c7114c2 0x2cd41bc88dd02d2 0xd0c3174a3189fe 0x227239ac1210e6a) (w 0x315c518c7eb1462 0x31b62ec890c98af 0x1e4a62bc40518ad 0x1fc43f287ff17be)) (q (w 0x312e39a8c4a98e3 0x3463ac487043d 0x2b042c885a90806 0x1cd44d58c4b193b) (w 0x13fc2028c570c1e 0x151c66f85f7109e 0x35a43f84c4b8c9e 0x246262bce630f4e))) (q (q (w 0x2f2c62545c98b92 0x193c32385470a66 0x2c9e2a38647164e 0x64c030802d0159) (w 0xbd41798d7d1c12 0x14c4321843506a6 0x100c23684870c0e 0x13fc5fb8ac10b22)) (q (w 0x28c459385330ca6 0x191c2fb8547109e 0x344155402d8c9e 0x297c12d824b18fa) (w 0x251c1bc832114c2 0x5a42ec88731152 0x3463278dcd18da 0x30e449486811211)))) (q (q (q (w 0x181c10f86430692 0x16442018455090e 0x28c401680d11582 0x213c32784ff0bee) (w 0x20dc46f402d964e 0x24740f388a881a3 0x14c60f388a0886b 0x3734303c5d90869)) (q (w 0x213c01680d10c9e 0x31d461b402d8a8e 0x2b042c885a90806 0x17dc39a84ff18e2) (w 0x22845ef87a48807 0x3c451289051226 0x1cd4327862f17c2 0x13fc30789ab193a))) (q (q (w 0x100c66f85f70e6a 0x183e2a3884f005a 0x138445181df0f4d 0x17dc39a84030c1e) (w 0xb6016884f0a8e 0x100e32786471795 0x2adc0788ba10951 0x2454458841103ce)) (q (w 0x2494400894911de 0x13fc4278403005a 0x191c2a385330c9e 0x22740fd877a805b) (w 0x7ec3c3440391be 0x18be387832c8c1f 0x193c340cb2d0ed5 0x14c629887ee8e6b)))))) (q (q (q (q (w 0x1cd221ac4350ff1 0xe546e4402d805a 0xb43278afe8e6b 0x176448e402d8ca6) (w 0x1fbc0ec87c88ed7 0x1e740ea87e4906f 0x97c125484f8f82 0x26ae0ef879084bf)) (q (w 0x10440b083831afd 0x1a0422e802c944b 0x7e43d6402d8c9e 0x1040594a319152) (w 0x2c9e225888894c3 0x226a596c32517b1 0x36940164ba183be 0x18bc5ba402d8c9e))) (q (q (w 0x35dc07c89608c5f 0x183e307891c9797 0xb7c3d381f50f01 0x2f7e0fc882485bf) (w 0x2f8648685d911b9 0x2dd2298c5311209 0x24625b7c16916de 0x2fde52b882b0e6a)) (q (w 0x237261ccc5d1209 0x1ca2625c90f0ba6 0xd0c68a4c5d9b3a 0x31c62e9894e98db) (w 0x31d65dc8bbd1075 0x204a4d5c1d91355 0x1dac46f4c9d8136 0x20ac5dc8d1a8ed7)))) (q (q (q (w 0x28c448e4cc5977a 0x1f2c0ec87f09463 0x532669c3b91146 0x1dfa66ec0e1022a) (w 0x2545ea4ce183de 0x33ee0f38c1a99d7 0x146616f85191145 0x2272684c4cf0a45)) (q (w 0x26044554d0d9c46 0x1e4c0f587b69303 0x23ba427c84f1356 0x134c2a349ab9b7a) (w 0x1f145a387ea9a2b 0x1f445a387f89a4f 0x349e2788d270822 0x24a269cc2351745))) (q (w 0x5cc4d34d478bb2 0x220c59388929a97 0xfbc11a8580964f 0x121c2468af29a9b) (w 0x1a9f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138555109679287),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1282437145588709876344517400990511179273355296),(21,109962371203209),(22,133605495619799),(31,7969898747490334834823),(34,896308694488260742),(35,2072806),(37,2535548817783202240660741470543901),(53,15906463915),(55,114857140314784724117061689),(57,1917158),(59,86321394729099),(68,9150620989088540336225),(70,86871082655759),(91,139100301918255),(103,8929264587446643253417),(104,1008911880251097121),(109,16644579511),(110,8458052024947925037261734990290969),(113,64383048328715367900954771),(118,1022435325195247754),(121,117660227706966),(123,139102583734358),(130,76473487377727441545355410),(163,100617059385513),(174,131956429291584),(181,122407096840672632358789126),(196,8080642278820653785222),(197,16644882552),(198,981886983952629915),(199,125903880405126),(205,711654513233231905),(209,121508115734677),(214,121508719665298),(227,85222285762590),(228,716157013416091783),(254,80273610948643),(257,282270278373146871828672757766),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(264,277331515939561726010775109666),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(269,8929061902373466005673),(271,1121528812595069101),(272,107214464712872),(274,11437526291494759424041),(275,10847144907794660253719),(276,2535600816706162261670368614023197),(278,100616656593031),(284,8523413684433464967302),(285,11745321099),(286,1035927981128999046),(293,1425454),(295,11409670190),(299,968361341193633816),(300,8560118005452541993105),(302,15436316700),(303,95664692748331),(304,15436562490),(305,10994736874783114616842),(309,1026919682631073959),(313,837765199746654346),(314,1053944579064430763),(315,1053937981860438154),(316,1053944578930204810),(317,1053944579064422538),(330,9150666047630171045977),(346,117660630597718),(347,1425521),(348,2271877479334687806636249575604240),(350,102815008694411),(354,11289668611578937106450),(355,9150593984536695742522),(356,11289920815357093109778),(357,8412557571359201657000),(363,851282596369686674),(364,1089971177462849682),(365,116010826260627),(367,1008889889078911009),(370,14020088496554242416693),(371,981871590654828571),(372,12885778496),(375,15705358563),(376,96217670467723),(380,66498742214450520209424524),(388,16711688375),(389,16175079618),(390,7158165463545855164550),(406,1059731987518848873676346228762),(409,100617059377291),(412,74962366951659658565591218),(413,72846304054487886520344770),(424,1121498023584800846),(428,614076899472173896322188918918),(437,107214665932886),(459,139101174407321),(461,9297861641219789971484),(475,80273610948675),(476,864778000343506977),(484,986388935453491335),(485,14794739153262386675778),(488,129204361502859),(493,708167595791306904534069272598),(498,47153494035810483368894497),(500,194620672491619),(504,117661167575174),(505,73148498570861897797746822),(513,1008911879311573025),(514,1008911880251637793),(515,95118293082248),(517,9298280542513239957673),(522,12175328513094859710474),(524,80273610948655),(525,128657491845258),(532,1049465169229701263),(536,123709823836313),(538,8634085138376321482785),(553,63145348290970494991996903881989120026),(558,132505983983810),(559,111838699131638170830815282),(560,117660227911766),(567,1089990970954121427),(568,119861331779735),(569,1089988771796639890),(570,1089990970819895442),(571,58035339135439730027274273),(573,8276139231400080858977336694308914),(574,58035339139943329654644769),(584,6789163014883785252999),(585,76171514204262965718819000),(586,56826155056903920744022156),(589,12618090910408166268998),(593,133055739748507),(594,8412584596254762442891),(613,9187505488733838868674),(621,9187505493132019597506),(622,8412728726838417309849),(623,9187505488733100589209),(624,864778000075071521),(625,1693485959163347000),(627,16711688345),(628,9150670551779756392600),(629,9150688575523980214422),(630,127005875363982),(636,1135037413930541228),(650,2028478672963555933725056765018140),(652,1008911879848984609),(653,16980386011),(655,8080633257327412322444),(657,9335079445721964413122),(658,8412728729037172129949),(659,8929264583050610270409),(662,9335079443521531822237),(663,15705227350),(664,8265123235304366096417),(665,1135030266232520860),(666,684590028676145183),(669,16980123805),(672,16175128777),(678,118211795427475),(679,58034896418080613427060769),(680,1139540462862303349),(681,16242229475),(682,16242262243),(690,16711983320),(696,864776900026572833),(699,132506654924967),(703,1044962120432017583),(706,13282160193960348811304),(710,277331515939597768003812868140),(711,9298280542513911234761),(713,76171477306278366437277864),(714,9150666051479267508390),(719,8929206034601757237383),(720,7895909072372920229905),(724,1121529912375042229),(727,871585959134110364018242494496),(728,16242204843),(731,1121530463808970936),(734,13429734148749316948012),(735,139104932995265),(740,4543737650481146651058823999266847),(741,1135039063399415980),(742,47153494035810481221148689),(747,14497276099),(749,8486488680434569994374),(756,4464621020978478514208),(760,72846340947973834312057026),(769,13651113095329869389874),(771,8634085138371019284511),(772,134704335896755),(774,8412584593505983373451),(775,8634085111984552419361),(779,13872496542212319518776),(781,963817603619627039),(784,864774697848676383),(785,10884029392041627942946),(786,1139547611231748312),(789,1139547611097555113),(790,1135041812513841332),(791,249111617477254935836288426313509052342298),(792,1135043461982617780),(800,1121530462734844057),(822,14351864145614343323654),(823,13651153631026661179442),(824,14315123789751604543522),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,117570471175457090184601610),(829,3449143),(830,3514655),(831,3547451),(832,1966314),(833,8043618117555973234715),(835,3219733),(838,3449113),(839,3514649),(840,3547417),(841,3416349),(842,3514653),(843,16644915320),(844,7084387477404552478753),(847,1121530462063755417),(848,3547423),(849,309521583664748077786442694688),(850,14499591248083033849922),(851,262474119626695491017844785186),(852,96217939001483),(853,6369444191265729078415270944890930),(855,2150183021712667094620374800023562),(857,3350827),(858,4612231017211802386520),(859,3186995),(861,873791796601307182),(862,37783211917454912755327005),(863,3219811),(864,3383607),(866,16926990841650492131688462),(868,3547447),(869,2434136759790973803798492227059736),(871,3383611),(872,1062977068294078528),(875,14020088512500852293692),(876,711649014735487006),(881,3547457),(882,3252579),(883,2028448957264014187361744988487686),(884,1121523315976298665),(885,3285347),(886,15975668575836614123546),(887,14942313105852063088706),(888,15052993570294320398402),(889,10551929453568162258958),(890,3187019),(891,2711851),(892,95118293082254),(893,127008761258150),(894,7158160953350030549130),(895,3383639),(897,284755528881373903497283764246),(898,3514711),(900,828762948898070675),(901,2842911),(903,3514715),(905,1044962122311065775),(906,1035908187906162790),(910,3514721),(911,1089951383434608754),(913,1080944184179867760),(914,702641815480746012),(915,1116972981198831736),(916,1053922586415644778),(922,136902151151773),(923,14905473674646081077292),(925,11585118278274758623261),(926,13688047119174080364604),(927,3416435),(928,3449203),(931,16108044518),(932,1026919683100868776),(935,702640711069343775),(936,15101173917),(939,1843293),(940,11806208973589243494429),(942,3416445),(943,16175046861),(947,3383667),(949,15705309280),(951,1085466477786890286),(952,11678122000),(970,684627416971264024),(988,37783211994006760236449824),(989,27808651527870649867649038),(1006,4464634531228745654297),(1007,86446239585456102966550550),(1025,13688002049638943612954),(1026,4243165518152600313935),(1028,819735405792378934),(1030,837749804301860922),(1031,864771402066083904),(1032,29319808829440772280672285),(1033,10671472667),(1034,940939013525403965817992208413),(1036,80273610948686),(1037,810742502202245148),(1038,963869287847886934),(1040,981864992377716826),(1042,1008886590141939808),(1043,36574286084320138514333728),(1045,12953428125),(1047,1666466566462398514),(1049,262474119589653374185372729350),(1050,309517654212945806846964482062),(1051,8043492070646436339745),(1053,1135006073687965820),(1054,100067235995702),(1055,8302012232500166361208),(1058,1094493471136538771),(1059,16926990841650492131713038),(1061,702645114417717281),(1062,15033811040),(1063,864778000343957537),(1064,16174817453),(1065,8412710713539151020189),(1066,1135043461982617789),(1067,1040450275608092807),(1069,1040450275608019079),(1070,118208171483271),(1076,11806461178467179749408),(1090,8929174493463661822102),(1094,837768498281513018),(1107,15436611648),(1115,8855401009271242760281),(1121,981886983818403975),(1133,968370137823649937),(1146,73449401707052269091135626),(1152,120407194738827),(1153,9298167937122211668057),(1156,981883686357368922),(1164,1008905284121591904),(1172,1053941280395296874),(1177,684613669787197518),(1179,76171477310752275358351477),(1183,702640711069343769),(1186,614090803558139176332473483398),(1195,136355549806712),(1196,1966310),(1197,8523269561548874702986),(1198,3383583),(1199,2629919),(1200,1445673074652561430),(1201,309521584070553915114117136413),(1202,10551947470165694996502),(1203,1292568830941724704),(1204,3449209),(1205,100615985438855),(1206,8264979067335235330075),(1207,8412692696941886718105),(1208,132506990731433),(1209,2892063),(1210,3088695),(1211,15100256345),(1212,74962256293719262832951494),(1213,1058448728514674830),(1214,8855419025868775497821),(1215,86441553801713007995387935),(1216,8855301932278463569979),(1217,16242262130),(1218,10551947470165694996494),(1219,15101288605),(1220,44131105699797613446176793),(1221,7932924206644854997131),(1222,11437526296992653131814),(1223,1135043461982617785),(1224,11806479192865622130736),(1225,284755528844466903997535723542),(1226,10551974489564368805902),(1227,2629947),(1228,309514328670813196232205615135),(1229,16980517099),(1230,16980385949),(1231,15101141145),(1232,309521584070576447957808676896),(1233,16711950489),(1234,118208171548814),(1235,118208171557017),(1236,963850593868234838),(1237,1134992873239355453),(1238,87421711728787),(1239,2892097),(1240,3121473),(1241,3383643),(1242,29319845736440270149648410),(1243,2842939),(1244,3416379),(1245,2580767),(1246,3121499),(1247,1134987379708313724),(1248,6862904954082770862138),(1249,11843201539279130247199),(1250,2810167),(1251,3449175),(1252,2810143),(1253,26599578080260235488083990),(1254,3088727),(1255,10588822942266880737311),(1256,7121267458605139001480),(1257,16980123821),(1258,7896075762190894997590),(1259,1040432131183337622),(1260,14315123807345938333762),(1261,16107421726),(1262,16107700288),(1263,87421510426771),(1264,102815008759955),(1265,1139547611231617208),(1266,75264524642109967430238402),(1267,6752197464743073595478),(1268,9187564043226314096814),(1269,788217356300238987),(1270,14430003350),(1271,2580791),(1272,1121529912375124149),(1273,18136064257745605194104854),(1274,120410952949907),(1275,3416411),(1276,34760011924706101771681818),(1277,12765664863547799822362),(1278,128655745998912),(1279,16980517069),(1280,1085494517078286505),(1281,12953510041),(1282,133606770196510),(1283,1040432130981970062),(1284,15436333086),(1285,15704768542),(1286,1134992872366907451),(1287,864793938631483456),(1288,9298212941231439749181),(1289,12885426223),(1290,12886327360),(1291,15503745190),(1292,19647110820264355939139598),(1293,15705047104),(1294,8855279415932480438384),(1295,1058442130840871051),(1296,871585959133831136440144814112),(1297,8486340030308973068315),(1298,309517351981630540618521722909),(1299,7896026206101245640838),(1300,101167351980179),(1301,128657894260832),(1302,1135030266030686301),(1303,1974377),(1304,8634085138375918829601),(1305,76171477090079192823070872),(1306,309512818472836928721450778650),(1307,1974381),(1308,16174751913),(1309,6862891440529069260833),(1310,37783211921949166198521888),(1311,2332704912893443004169322554933270),(1312,7969898772231695442056),(1313,9298010295746184970396),(1314,1135037413930401964),(1315,3121529),(1316,37783396497499936804012088),(1317,19647258443769736931311642),(1318,9298280542513307254996),(1319,1693481561117065272),(1320,13872496542762679066649),(1321,9298275992726473170974),(1322,9150639008432972570679),(1323,16712081577),(1324,8265127720761850642528),(1325,4464580488031405129753),(1326,1116976274834137143),(1327,37782289463144991374442527),(1328,92919001391244),(1329,3121467),(1330,79172421296206),(1331,11806461178466844147744),(1332,1589837195895308344),(1333,8486484144393913065499),(1334,129205167054990),(1335,18136064262251954405949466),(1336,7084261359569871495198),(1337,1116999922856960055),(1338,13651108582383788974135),(1339,571997214079711165617330774162),(1340,309519768837001462063827255318),(1341,103915594293390),(1342,11585073225236054728730),(1343,1135040155125456974),(1344,1693481561116835896),(1345,1013402285336830092),(1346,127553952940062),(1347,1396207697464320022),(1348,9150449851754151936057),(1349,68917073748282960992985282),(1350,7084252354570109820987),(1351,132506721984685),(1352,8412710712439907877058),(1353,8412728726839155589314),(1354,539807147055622696829560471690),(1355,1116998273120706712),(1356,15101263965),(1357,8412728729038447247554),(1358,13872496542762007986201),(1359,113643639274792352479641625),(1360,6789108968389319221384),(1361,8043618171440365453455),(1362,1581237),(1363,1855551773201891388),(1364,87420906340491),(1365,87421510361227),(1366,1117016417008984216),(1367,10671513742),(1368,9150454357005060866200),(1369,10551929440923711389721),(1370,1067478468093370536),(1371,27808651491856696322809878),(1372,2028466290842674116885172300431366),(1373,1292566082363932698),(1374,1121520016703504534),(1375,11806479192865420607517),(1376,16712081639),(1377,10588976081698453446681),(1378,10551803340134145040406),(1379,63475689917244338323857497),(1380,128652659474566),(1381,12765709902292852490266),(1382,111830250545370408986271794),(1383,900821639964467334),(1384,12952510521),(1385,120407194837134),(1386,716158662482206859),(1387,1089990971155439762),(1388,34760233285634986286137366),(1389,26296202859679909463449626),(1390,16926990841650492131721238),(1391,1085494518957400233),(1392,63145348291007673556275872826944610333),(1393,139101174431901),(1394,1121502422637977753),(1395,6825984441038381629580),(1396,309517654397557380915957006361),(1397,118761685926023),(1398,4612208486017445355549),(1399,1581113),(1400,1544764912113598486),(1401,8486475169637500256450),(1402,12987485177736650776608),(1403,136904298954967),(1404,29319808829438023770046493),(1405,10551929453568162258970),(1406,6862873421734660751393),(1407,15704997946),(1408,1121523315976634537),(1409,1040455771153162409),(1410,8560329705974331408578),(1411,1121530463808970968),(1412,12765561280205473407007),(1413,8486484127351483146333),(1414,1121523315305160857),(1415,11437373169657520209951),(1416,1697892797673570336),(1417,12953518141),(1418,12618090910408166268950),(1419,1843413),(1420,13873000950870357991512),(1421,1418702609883824188),(1422,136905372827879),(1423,10671538315),(1424,36574286084320138514137113),(1425,1292583676697788442),(1426,1711500357941297212),(1427,131956429242426),(1428,136902151209143),(1429,716158662482223246),(1430,571996609764109550677863374870),(1431,284744042757759830836367278102),(1432,873794546387083410),(1433,69823804974943134240817286),(1434,16712081642),(1435,2271889873848535090615370251567138),(1436,118761685377159),(1437,8929061901822569136274),(1438,269902967976462551764787347462),(1439,12953542829),(1440,309521584070535900715876286496),(1441,118761685434451),(1442,599232499111764944048062873743),(1443,12765709898993713274909),(1444,3039579),(1445,106115490046105),(1446,118211594018951),(1447,127008760471591),(1448,972895731106177177),(1449,8929264565456209174663),(1450,599232500292505206097327055048),(1451,132506923630797),(1452,87421711728779),(1453,1085494518957662409),(1454,16913350780),(1455,76171514204269013838307544),(1456,623997044361412295409798979800),(1457,14564114486),(1458,1121523865061171353),(1459,11806479192865622130720),(1460,11806479192865622065184),(1461,100615985512595),(1462,9298280542513306992820),(1463,27808651527886044909617183),(1464,2332704912893443004169322554933273),(1465,1121528813870399686),(1466,12765561280206010277919),(1467,100615985504398),(1468,12765561280206010277917),(1469,100062068129809),(1470,15704965174),(1471,6715331001493094449206),(1472,1013428126947156118),(1473,123157517303862),(1474,131956429209654),(1475,16107618358),(1476,1116992773347090489),(1477,873792346357121158),(1478,14020088505352482938909),(1479,1053944579131539622),(1480,123615100291544634567647238),(1481,12483125306),(1482,114859759342597481028821024),(1483,11806208973589042167833),(1484,819754099772031030),(1485,13651153631026661310546),(1486,100067235717174),(1487,27808651527885493341773846),(1488,878307482668359705),(1489,96218408689799),(1490,1716003957300428888),(1491,15436529718),(1492,120958493655094),(1493,13872496542762008059929),(1494,14020088509751536091179),(1495,9298276025712023183453),(1496,616566986015765833424005963970),(1497,1044962122311000233),(1498,16175161549),(1499,102815008792718),(1500,12953395353),(1501,106115490029721),(1502,106115020071065),(1503,15100985398),(1504,106115221594269),(1505,7121294492848293650486),(1506,990895282651816076),(1507,1085489019989721233),(1508,1049465169229701254),(1509,19647258425742143007178777),(1510,127005338452137),(1511,66498447057536491931697290),(1512,8486367051903113371681),(1513,869296444452053046),(1514,58034269170230913495998497),(1515,1008893188419747873),(1516,571996609764109550677930729494),(1517,15436873824),(1518,67707778714526292569571424),(1519,67705232969259177191153689),(1520,15705260122),(1521,1035946125889290374),(1522,87421241925678),(1523,16107962512),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,8043748777478558138458),(1527,118208171458695),(1528,118210050646163),(1529,48060409819999336426815512),(1530,9297870667660967288857),(1531,9187564039375808602208),(1532,968382784086392978),(1533,111829918476942290041921591),(1534,11437499272096421175334),(1535,1445686270402904102),(1536,1008923974476701785),(1537,963870386017198219),(1538,11585046203638290464813),(1539,37783396497499936803749944),(1540,1121528813870399654),(1541,87421711663243),(1542,12617969311018801094687),(1543,716156463526002742),(1544,837756402579128347),(1545,15033311328),(1546,16107962464),(1547,12987070831177165439005),(1548,26296202859679909463449614),(1549,131951999328286),(1550,10469367836),(1551,1089970077414260850),(1552,905307647472943244),(1553,73146875099735434166681735),(1554,96217938968711),(1555,96217938993287),(1556,120407194804371),(1557,1026919682832433320),(1558,1589834447854518322),(1559,284755528881373903497283764250),(1560,837748702038319162),(1561,102264245854266),(1562,56826413423925238221193362),(1563,810742502202261534),(1564,131956429504602),(1565,7084337941660231131200),(1566,842260551761551502),(1567,7158151948349799022735),(1568,16174653611),(1569,37783396492986989851140125),(1570,7158124925652993040530),(1571,123158188392512),(1572,36574286124867380446691360),(1573,16107913306),(1574,1040455773099180166),(1575,37783212025546253091168285),(1576,101716571013289),(1577,100616455315603),(1578,16980517037),(1579,1008893188151312417),(1580,8264857502583775559738),(1581,15436824666),(1582,70728027219216661935603818),(1583,9150566928848098377817),(1584,8486335539904760856735),(1585,118208171581587),(1586,1026944424528675010),(1587,788217355763310608),(1588,128649974784017),(1589,968370137823658119),(1590,1121514516997619865),(1591,968374537145409671),(1592,138554572243023),(1593,128653531988113),(1594,9298028302446233854076),(1595,136349106503777),(1596,67705712670180088998838368),(1597,56826413423925238221193367),(1598,96218677125259),(1599,842269348727054478),(1600,83569393467409),(1601,851283146326794409),(1602,16711688361),(1603,127005338222727),(1604,127008761045127),(1605,6457072074813548388382),(1606,12765583798204147130397),(1607,1053944579802652841),(1608,7969898747490334834833),(1609,9335174027362191507637),(1610,1117016417008943256),(1611,9298140884736309698590),(1612,8043618171438351753274),(1613,11141234734),(1614,96217938927643),(1615,16174784685),(1616,8855148809893817745441),(1617,87421443252359),(1618,1117015867252736089),(1619,129204361732238),(1620,5829855740962542395422),(1621,136354475409528),(1622,963853889651286094),(1623,1103483076057931942),(1624,6752183951195412414550),(1625,8929233021562488823895),(1626,11745411211),(1627,9298244484576142852252),(1628,114852565094406981922807837),(1629,7121294485151041167390),(1630,1026944424797028505),(1631,9187347845151808798750),(1632,8486466127797655748697),(1633,532372856252041408883350126726),(1634,124807523049625),(1635,13087154273),(1636,8412728729036769173657),(1637,9298167906338033598497),(1638,37783211921949165929889821),(1639,128106460790951),(1640,1932097572630626336),(1641,1008911880251736097),(1642,138548129792097),(1643,133050571571297),(1644,1067481767030939814),(1645,100615985537171),(1646,7969961800084342595720),(1647,1974501),(1648,8043428983966091452445),(1649,8892384612846885331119),(1650,127005942538415),(1651,1094475325906346131),(1652,7084252339176946802713),(1653,3894655970672827581642032573849633),(1654,11409866798),(1655,96218878451854),(1656,76471679385112646035685406),(1657,100615985512601),(1658,58639691477383589835980938),(1659,1121523863249158325),(1660,96217938968721),(1661,1080950778497605665),(1662,4624869764775942602002249773301894),(1663,1116991675178483832),(1664,127005942538286),(1665,846824135148410040490903928854),(1666,1425515),(1667,9150670529787174748312),(1668,76472970819354333613318338),(1669,788221204859379856),(1670,864776896872300577),(1671,129204361732262),(1672,96218677239953),(1673,8412584596256037658792),(1674,15101255833),(1675,1085496718383669419),(1676,68917073748281861346967709),(1677,124806650757288),(1678,74962256293718160435437736),(1679,16913318012),(1680,9298249016208954138736),(1681,9150566931049000927325),(1682,9150404784419448447030),(1683,856725235175804363596653879378),(1684,1008893183251431441),(1685,103367622207080622914215958),(1686,968375087236792467),(1687,1040432681274720431),(1688,16175128745),(1689,1058472918575866025),(1690,11437499272096421175318),(1691,1121521114201645228),(1692,127005338247303),(1693,10201473048),(1694,810742502202212376),(1695,1026919682631098536),(1696,98967590600782),(1697,828762948898177171),(1698,15705358383),(1699,1053941280395296847),(1700,981870484633411611),(1701,968376734893449369),(1702,1040455773166362759),(1703,8486497687635838435522),(1707,11744403495),(1708,963853886832238615),(1709,1916975),(1710,47153494062834282639663137),(1711,702645114417979425),(1712,711654509138894875),(1713,6862891406993494630427),(1714,7896044219949998620695),(1715,50478224155869445255217178),(1718,8264843959342521901081),(1720,1917102),(1721,833250053703475340),(1723,11806208974138932191257),(1724,777516413555760094553181634604),(1725,15033172015),(1729,66497856824778177679360139),(1730,64683398121143515860746326),(1731,123315045737123898500644930),(1732,6863017558368784269427),(1733,842269348257308817),(1734,777520042879117319142489129015),(1735,123617129618052973334986786),(1736,6936682921528617214091),(1737,87421711753363),(1738,96217939001489),(1739,129204361478283),(1740,1040455773099180175),(1741,15705071695),(1742,87421711687819),(1743,1085493966248665222),(1744,1026944423119003801),(1745,68917073716744015410020380),(1746,1917123),(1748,11745411087),(1749,716158662683549838),(1750,11843327642267988451354),(1751,76169300342752747478810766),(1752,15385102504420222361626),(1753,1581117),(1754,15089914059146635075594),(1755,1418650926796947470),(1756,18136064199188363872485390),(1757,1135039610202046620),(1759,131957099675745),(1762,13909362977973501091862),(1763,299616552599018869327990562838),(1765,14020088509750865256508),(1766,16308748318),(1767,1121521666641903773),(1768,1121521666642108610),(1769,10671570967),(1770,10670530583),(1771,1121528813870096557),(1772,1425487),(1773,12987052816778924843040),(1774,1966187),(1775,1884207),(1776,1884334),(1777,131956428505167),(1778,102816082665614),(1779,1966127),(1780,1966254),(1781,12987070831177367224352),(1782,128653061644312),(1783,15704719384),(1784,10200932376),(1785,11585118260681968443421),(1786,1053922586415644751),(1787,9298239962829606625341),(1788,8855419025868774957083),(1789,86742604520875811462660118),(1790,206716307021912),(1791,12482723887),(1792,981870485908709403),(1794,1121528813870317752),(1795,15571148995),(1797,6863008500583537827867),(1798,8117490716677812420753),(1799,6789217056979600720008),(1800,127006680727726),(1801,123315045737123898500702274),(1802,1053928080819183644),(1803,12214255663),(1804,702640713217089569),(1806,1116992768381034553),(1808,1080962878159519856),(1810,111829881506892948957519927),(1811,9298212975316300472413),(1812,5111711971772919562686222809907348),(1813,9187573055923462537397),(1815,1139547611097522381),(1817,6862891410292029530143),(1818,11437733490063571353655),(1819,8892384612846885330990),(1820,16913399932),(1822,8892371093803612037270),(1827,711652310518341665),(1829,9150422813660022513722),(1830,711654513232846881),(1831,1116976276981882958),(1832,9150566947541339070491),(1834,7895891089862395871265),(1835,810742502202146832),(1836,1134960438653182030),(1837,9298275989428407902297),(1842,12953510057),(1843,8486186877131357364311),(1844,702645111263707169),(1845,1794095),(1846,73147133381172415805235314),(1848,8043649714780571410522),(1851,284753715345052498618726211606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db209fc13f035d 0x237a6a8c7b703de 0x1b943994d0d9a1a 0x248c0f387fe8dcb) (w 0x21b40f387e08e67 0x11c6238830e9aa7 0x2d523a7c74f1aa1 0x353e0168af31a9e)) (q (w 0x1cea53fca7f11d9 0x149a65cccb914c6 0x1b5a6a8c5251a32 0x702531c35f14c6) (w 0x13d438886a10882 0x49c1044d558876 0x292a6b4c31318de 0x2fa418983150576))) (q (q (w 0x2a6c6a74a4b8466 0x11c623886109a9f 0x12824f9c38313e5 0xe0c44749c99392) (w 0xc411e4d6b8f9e 0x8f64db8b788063 0x35be1a683471855 0x10a615584290559)) (q (w 0x358e0df89651ac5 0x167a6bac08b0385 0x335c490459f805e 0x381417b862c9afb) (w 0x1c40d8462d960e 0x354628e8d509aff 0x2d9a17bc2f706a5 0x15521a9c98512be)))) (q (q (q (w 0x34e41558c4d04d2 0xb361668d2c9b03 0x32be19b8caf0b6d 0x30e23c80c30dcd) (w 0x2e624080b90dcd 0x96223cc2930369 0x8be117858b067e 0x9660e6816f0e3d)) (q (w 0x1c7a240cad51946 0x2b2373c0970126 0x12043c541a7834e 0x1ec40f987d503f6) (w 0x34b60f387fd03f2 0x44408b8d9d0e3d 0x1ec43ea878b1a5a 0x7e40f981fb0ffa))) (q (q (w 0x367466b4d2d83ce 0x45c088871e9b4f 0x6960d280aa9b7b 0x1c7c0e780290766) (w 0x1e2c69688ad0dce 0x369c6de87b103ee 0x21662f088589b83 0x3340e788eb0136)) (q (w 0x1ec40fb878b1b82 0xed26d3cda71b7a 0x73c573c05b15ce 0x1ec43c58dbd0126) (w 0x369c3ea81ed03e2 0x18326d3cd2d115a 0x18405580410282 0x1ec4456892f00e2))))) (q (q (q (q (w 0xd1460f460d8f16 0x1ec1d68dc18696 0xbc01481a5015a 0x22b4066860d0e3e) (w 0xa63ea878b0f62 0xed20d2cdc10769 0x69403d8399027e 0x1ec43c587d50052)) (q (w 0x1ff40f081e503b6 0xa669688ad1b4e 0xe641da8d73035d 0x298460f413f80f6) (w 0x39b20d2c13f01ce 0x6940a581af0082 0xeb20d2c13f1b82 0x307a306cdc10352))) (q (q (w 0x2f060a580411782 0x4fc6e081a50c1a 0x7940ed878b0faa 0x34b445681cd0ffa) (w 0x37045e0413f8052 0x18360d083ac834b 0x1f544158dc1034a 0x22b40f281db0f16)) (q (w 0x4fe09f80291a5a 0x23aa0d2c48119ad 0x1e2c67c848190b2 0x1ff40d287d503e2) (w 0x74209fc029027e 0x1f540e6816f0dce 0x7dc0f687fd0f16 0xa409f87b103c2)))) (q (q (q (w 0xa42a289208053 0x6962e988ea827f 0x4fa373caa5183d 0x23440d2894b08ba) (w 0xa601489210a8e 0x23440d2830b1295 0x1d7c26e413f9242 0xab20d2c5470a8a)) (q (w 0x68c0a6475f813a 0x267c29141a38a86 0x6c40a280b28f17 0x248604a8de490b3) (w 0x2a725e0c1dd0f39 0x34b66958615139a 0x74a6b9c2330b01 0x4944074c7f98fe))) (q (q (w 0x27240e24da78256 0x370e382849a9b83 0x2fea6e4c45b09ed 0x1c2c27b48039006) (w 0x340038cfc8e17 0x92a653cca719fb 0x161c70342b18562 0x1e7408088609bcb)) (q (w 0xa1c14183609c07 0x2a265c48a889c13 0xc1a5c4c2c114dd 0x1c4c1254e1b8582) (w 0x388e29585429c3f 0x11ba716c5d71171 0x381c582446f96aa 0x15525aac587160b)))))) (q (q (q (q (q (w 0x16443128b010c56 0x5a438589848b23 0x1f7c6b188868c4b 0x140948b3a8c57) (w 0x2c060ef8bca8fbf 0x98a5e5ce1d1139 0x16421084150dee 0xd7c5ba84f704fe)) (q (w 0x1d0c33f870f06c6 0x10860b486050e8a 0x1f12302c1df1565 0x174c71046f783b2) (w 0x38c61c783b29ac7 0xe2c1c885a1113d 0x26401d80b08b43 0x38fe5dc8d129c77))) (q (q (w 0x3dc1da833d0001 0x23ca000c2b508c2 0xd2c3d181ed0616 0xed41c7881d0f8e) (w 0x22e459f83b3154a 0x27844d440f78002 0x1fb2720cca31b3a 0xaf44d4461b8c36)) (q (w 0xaf63f689e11946 0x3dc44f800103b2 0x151c6e784e89c87 0x13a647b88b91b42) (w 0x79c3d18e410fd9 0x427488f303f2 0x1e8a274c0f7113e 0x13a43e381eb1c86)))) (q (q (q (w 0x1e8a07bc0f7113e 0x11840ea84e99406 0x16c5544a038f8e 0x28a44d48aa99556) (w 0x1fb406d896b067a 0x3ce23080f31406 0x94c55580830165 0x32140ea87ed155a)) (q (w 0xe3c3e381ed11e6 0xed41a587a30766 0x3cc59f8aa5103a 0x26a404b80aa867b) (w 0xcf40c1817f0106 0x75447987ed155a 0x94c3e387a303da 0xecc1da838f0696))) (q (q (w 0x2cfc552881d190a 0xaf43d140ab81e6 0x227c15a81eb03b2 0x379c42440f38156) (w 0x2ac15a80f71b16 0x227c30d80f30f8e 0x36ac6c240ab8156 0x7c43e381e50fda)) (q (w 0x2ac4798e550efa 0x11841c78c3481e7 0x26a4030806319e6 0x1fb46c98bbd01e6) (w 0x227c0f887c703ca 0x23cc72a877d03f6 0x6845a540f38156 0x5cc013846113a2))))) (q (q (q (q (w 0x3cc08b81cd03a2 0x79444f87c70fda 0x23cc0fd81f11caa 0x36a079c0ab0efa) (w 0x2ee43d140f79652 0x1f1c0f484e882e7 0x2ac3be8e6513aa 0x7a40b940f781ee)) (q (w 0x16841c687c7103a 0x3dc23083b3071e 0x1e8a07bc0ab0efa 0x227c0fa81ef1b46) (w 0x2ac3be80f301ee 0x702055c8f71172 0xbcc67b40f392ce 0x18fc17b864481ef))) (q (q (w 0xab401882aa82e7 0x79606b82d88063 0x13d215ac78b0a89 0x92459b42bd8a0e) (w 0x14bc32b84608493 0xcf61928c4885ef 0x13d21c6c6eb0d71 0x305a1c7c6650b36)) (q (w 0xe44615446194d2 0x18d45fd44e98726 0x1b240868c0d1a6a 0x1c343a089c70e22) (w 0x12cc378452f88b6 0x177443845a18962 0xaf60b082bc8c37 0x73231fcb7b10d9)))) (q (q (q (w 0x10f44fc464596fe 0x1bae60781cc8d73 0x36e2386c09f17dd 0x13446a7477d86e2) (w 0x2d0c279478b95ee 0x1f1e32b86808f47 0x23a240ec961074d 0x212632b89430bb2)) (q (w 0x49e093812f0e45 0x1f4241bc8371141 0x21f244fc9490a1a 0x224a479c8970642) (w 0x228a47bc90f02d2 0x2eb41ae46218c42 0x37ca4b0c9b90eba 0x174c3bd49679376))) (q (q (w 0x26ee4e28d349353 0x275608089d1893e 0xc844fccac112a1 0x279e08e89e69407) (w 0x52c0a784091521 0x29a60bb81ae8813 0xcfe19f83351211 0x1fdc48d81e10f55)) (q (w 0x1fc40ef86208fef 0x372a310c4e10f4e 0x247a4d8c3a91362 0x122423a48b7916e) (w 0x22ac6fb83a88913 0x2b5c24486429523 0x2ca664b87f08913 0x2e7a59bc703121d))))))) (q (q (q (q (q (q (w 0x38aa5a1c45b0a0a 0x11c42d44b4b866e 0xb3e19b82cf0c4e 0x127a238cde5119d) (w 0x12de25b85a98202 0x2b12313cccf0bed 0xc2406d496792ce 0x2dd42fe8dca81b7)) (q (w 0x27dc3ae835f0613 0x26140b4869b1372 0x14d43f54ac58a0a 0x2ad62b18ab48a6b) (w 0x1dda5bdc34b0759 0x1d3c3e087e503ae 0x328c480872883af 0x132441f474f9852))) (q (q (w 0x1c2619a8708907f 0x1d7a2edc0050bb5 0x1434512426784ce 0x28962eb8af28ebf) (w 0xf6a2b2c56516bd 0x8c41e443db8376 0x3761bd80dc8793 0x1aba579c22119f9)) (q (w 0x156412446af8402 0x30e1de80c28493 0x372044c6330111 0x37944f240dd8632) (w 0xd2c1a280068633 0x2d7e0ba81cc93cb 0x1f825d6c4b51891 0x29ec1d94a7194e2)))) (q (q (q (w 0x1fbc56687fe94f7 0x1a0e6a48682959b 0x1e9a34cc6991111 0x1fda60bce4d1ada) (w 0x1fde48d8bd11772 0x30d63d280f910d5 0x6e264bc07b036d 0x16e0c9818d00b6)) (q (w 0x225a0c6ce290365 0x220a667c79b065e 0x33de3f588dd02d2 0x64a67ec2690061) (w 0xa2c1554d4f80c2 0x1400580a09adb 0x1cce39988ae9b0b 0x217a6c5ca710ffd))) (q (q (w 0xc844a648f391e6 0x18c26d1c8751156 0xc845b3448f891e 0x2a8608a8aa08c63) (w 0x23a26d5c96f19b9 0x362048c7fb0122 0xe2444c40d9822a 0x6ca506ca0d0f7e)) (q (w 0x396446e405b80b6 0x37ce5de8bd69b73 0x203a35fc6bf0e5d 0xd8a714c1850302) (w 0x116c16084f7136e 0x390615d89d69c57 0x17c2721c649129d 0x7bc3c0448d891a))))) (q (q (q (q (w 0x15c62b887cb1146 0x19c22f8ce130a79 0x91c3328b95050a 0x1aba709c3a9074e) (w 0xcbc3ff4e4584fa 0x195c5054e498f26 0x145621585149ca7 0x1fea534c0e114d1)) (q (w 0x319272ac5f50b9e 0xe0c2294e598ea2 0x1edc4278abe88a7 0x2b045024e5d8fca) (w 0x161c2468b609cbf 0x148c72f89db16c3 0x397272fc7f50fd2 0x39763f28793065e))) (q (q (w 0x168c1f4838d0589 0x13cc27885ff0182 0x1fbc22d8acd1886 0x34543f640c18ffe) (w 0xbfc2b383290182 0x1b5c3ad87671366 0x36c3f283890ffe 0x160c2f58a848183)) (q (w 0x39740608639074a 0x1d943b086e312d2 0x1f941c48a530dae 0x1ffc40087b701b6) (w 0xb166e687fc8183 0x148c2928e5f0182 0x13fc3fa87e91536 0xca61608cb88183)))) (q (q (q (w 0xe2618a83b51b15 0x17d42c185b51491 0x116c3ee438d8bee 0x294c1c4838c8b47) (w 0x1ff44ed8b610ffe 0x200427f80c11b9a 0x3063fa87e90a46 0xe261da8aa51a0d)) (q (w 0x1902060c0c11411 0x17743d045eb8686 0x21cc53389468c83 0xc8443947ed9152) (w 0x54417a814c9493 0x2a162ec87d094cf 0x35843df4acd8f8a 0x310e6a4888702b2))) (q (q (w 0x1eba65ccbb90441 0x2c8c0df4d078ba6 0x1f141bb889c9647 0x1f0c0ec889a9a93) (w 0x34d45688a7c9ac3 0x1a7433d869b1372 0x382e705886a9cbb 0x22844898bab0f49)) (q (w 0x7643e948f191e2 0x16c42c04bab8ff6 0x14d629a889c9cbf 0x398649181fb0f19) (w 0x12a22c7c5fb0b1d 0x1e72232c465099a 0x1e463c887a703e6 0x2e2731c1eb0f95)))))) (q (q (q (q (q (w 0x2c6c1b04e6587f6 0x309c0888b8a9637 0x2e2e67c8d951a22 0x203a736c4691699) (w 0x2f02737c1cd02de 0x229444d87771b42 0x1de43c18da09783 0x2f040ef81e30ed2)) (q (w 0x2dd20f1c1d7080a 0x2fea3c1c45b0a5e 0x27c6434bc18c2a 0x39ce0b484f6990f) (w 0x12140a64e7588b6 0xc4c12a82ca9cf3 0x1eba188c5610622 0x18163fd88f70c0a))) (q (q (w 0x39ee5b3895f12c9 0x383a611c0051845 0x10cc0da4e0f866a 0x39e203fc07f052e) (w 0x300459042978916 0xc5e48cb49643 0xc414582790bee 0x1f325e4c3af14ae)) (q (w 0x345442747cd83b2 0x1f343fa4c0199a6 0x76439247cd914a 0x17643e247f5901e) (w 0x15f412a85949cf3 0x12643b3866e8b2b 0x198224cca790db6 0x1c922f7c3a50bde)))) (q (q (q (w 0x308a73ec1230252 0x174c3e24e7f823a 0x3a0e18a8a3e9d03 0x34262a38d090a89) (w 0x3a160b8816f0e4d 0x524d7c9af16cd 0x494095825703ee 0x9ac68d8c089d0f)) (q (w 0x15cc30584ac9d13 0x367466181d08c17 0x3a2e5f38cc38136 0x3a361ca83990021) (w 0xdc59d83690625 0x16c472f8c4d000a 0x397e733891a8627 0xcc01b8c7f16a5))) (q (q (w 0xce1198d73189a 0xeca733c82b1119 0x13143514e3f9c7e 0x1da664087688d47) (w 0x2a9459f82551855 0x32062fb8cdf076a 0x10a2230c32508c1 0x36c2c38d6f1882)) (q (w 0x2eba214c3b519be 0x318c38f4c418c92 0x2542747c85d1b3a 0x27438f4e918c7a) (w 0x5d44d34e93813e 0x3a5e0d581529d2b 0x1aa212ccdbd04b1 0x309c12c8e9982e2))))) (q (q (q (q (w 0xc9418242598902 0x1bf40e187fc9d37 0xd7415d89d701e2 0xe9c36d895d0d9e) (w 0x32d418a808504b6 0x8cc67282af0556 0x154e240855311a2 0x98c2de86b30e71)) (q (w 0xa04026806d0b3a 0x16a2026c19d0cca 0x26c66b406d8976 0xde41d988ac84c7) (w 0x1a6c4dc836106e2 0x120404d8d7c8503 0x21414081c10ffa 0x16d43ab86648503))) (q (q (w 0x2c742c18e908b3b 0xed418a859d0be6 0x174c2ee894b127a 0x1d6c369896911d6) (w 0x2c922cec3610d9e 0x12bc4a5854309fe 0x1d6c475859d0ba6 0x16766d983610d9e)) (q (w 0x16a66728a0310ed 0x174c2ee894b127a 0x1b6c1d3831511d6 0x22b41bc83610d9e) (w 0x16a22cec4810b3a 0x252c49e83a7062a 0x1b3c2e985dd0db6 0x16a6240837906c2)))) (q (q (q (w 0x3a341268281055d 0xed41d9859d125e 0x34e438f8cb70902 0xecc5528d7d07a2) (w 0x174c2ee894b127a 0x19741ad84811306 0x23ac2d488ad0b3a 0x254c32489828503)) (q (w 0xd0c18742818502 0x167617589d6861f 0x23fa2d4c11917d1 0x96612c8cb31d1e) (w 0x1ace11882330111 0x1a8c38fc6551221 0x160c2c38951064a 0xc123abc9530052))) (q (q (w 0x335a47fc6c91ba6 0x14dc014853d04b2 0x964282871e84b3 0x27e212cc9830e42) (w 0x254c12c88ff064a 0x260c3d882230c92 0x177449e85d31296 0x98c157425991d6)) (q (w 0x966240825904c7 0xbac2a98b03183d 0x1bf44a989d706f2 0xaac65a864904d2) (w 0x36c1198ce5115a 0x260c014848111a2 0x154e47585dd127a 0x1b04182822304c5)))))))) (q (q (q (q (q (q (q (w 0x1d640e686db01e2 0x1ec40148481063e 0x154c43b82590faa 0xa040b0871e84c7) (w 0xa424082ab04b6 0x21dc12c87d51306 0x2a3c37342598aa6 0x96411586490eae)) (q (w 0x1ec42408263115a 0x24f42e9894b1306 0x154c43b88eb0bba 0x96c6888cd684b3) (w 0x120412c81550502 0x195c44a42598052 0x9664c1825904c7 0x8ec6de8cf919ad))) (q (q (w 0x3a4a140c2590902 0x154e24082ad13be 0x154c1388dbd0399 0x260c14082590902) (w 0x35540b4826284b3 0x254c32a89110a0a 0x1ff401488eb0c92 0xd5a014c98304b2)) (q (w 0x2a941da8a331906 0x4fa12cc0db0766 0x8cc15540298052 0x35a43278312827f) (w 0x4fc138889b0466 0x174c368413f81b6 0x2c0c12a889d0b56 0xaac17582690e92)))) (q (q (q (w 0x8cc452813f19ca 0x36c50d80db1082 0x8540898a96827f 0x1b5a131c0db04f2) (w 0x1e820cbc199032e 0x2d5c6f741999a0e 0x1d7451b865e84d3 0x9a42c186370e9a)) (q (w 0x1ea43cf8a93095e 0xb401486150332 0x13fc2918a9b0f6a 0x1ea43cf84cf0a8a) (w 0xa2134c4d10f66 0xdc42a842718ca2 0x120632780288503 0x151a2a8c6410f55))) (q (q (w 0xaec697455384d2 0x1b4618a8ce48ca3 0x1be1bc806f16cd 0xb04364867f0d55) (w 0x1b9e6f887968d57 0x1504157802b0161 0x92c3d587af0136 0x1e842f085dd0ba6)) (q (w 0x5c40b782088e3f 0x1ea60b787948eaf 0x27623d8c5051469 0x391a3eac5010a06) (w 0xb7e16f87a70e3e 0x367442e8c630f29 0x2ff414d835c8e3f 0x321469e429b8582))))) (q (q (q (q (w 0x37c459887968ffb 0x1e5404981cf00ce 0x1b9a3cbc85d0f3e 0x1e5c09281d10136) (w 0x21d2373c7a71c9a 0x244a3cbc7af0202 0x128422d87a50976 0x4046814841893e)) (q (w 0x25f459b48778f4e 0xa244ac91f0f2e 0x3e42a946538ca6 0x22b62e2866a914b) (w 0x2a0a304c6090951 0x6fa272c54709ca 0x191c01448d19cba 0x139614884e48c8f))) (q (q (w 0x23ae5578191039d 0xf141e684d11449 0xdec15f835e91ff 0xdee4528d58857f) (w 0x12bc2688b1505ed 0x24460c286a8914b 0x388472b844f1a81 0x40c33a847a889f)) (q (w 0x24f632b8696925f 0x252e42787cd1979 0x22ba327c64f1435 0x4fc56088610652) (w 0x22c444e88a70bc2 0x32f4450889b056a 0x334c42787cd1136 0x193c01489dd0f82)))) (q (q (q (w 0x7647408baa8c9f 0x1bdc44e495193ba 0x25464a88a048def 0x267c060c0c10a89) (w 0x37346b081a492a7 0x334c4a8884f0f9a 0x27dc3ae838e834b 0x237452f8882871f)) (q (w 0x1e723e6c5e111de 0x12bc24e495185be 0x193e327887c9307 0x3702302c6051155) (w 0x116c35e499f8886 0x5a41bc835e93f3 0x281626885469407 0x28d653f8db91891))) (q (q (w 0x1ffa4f7c9ef06c5 0x11a40144a379952 0x1846308802888d3 0xb622aac5fb0aa9) (w 0x17ec23a42d98bf6 0x11ce2fd847288eb 0x196a236c46d0051 0xb54014465b8bf6)) (q (w 0x29362fd8a4c85ab 0x2d4a293c5fb0a4d 0x17ec2494a838bf6 0x2abe2fd8b3a8927) (w 0x1592581c5fb1689 0x17ec25145658bf6 0x2c962fd8d208947 0x16c249bc5fb126d)))))) (q (q (q (q (q (w 0x17ec20545b18bf6 0x278e4f180288817 0xa2275c5fb09d5 0x17ec10d48f591ea) (w 0xce619c80288437 0x22122cfc5fb0b3d 0x17ec1f948858bf6 0x4162fd810487e7)) (q (w 0xa2067c5fb019d 0x2114014402d805a 0x29fe2fd8a7e908b 0x1f7a316c5fb0c59) (w 0x17ec23747df8bf6 0x27c64f8802888df 0xa2598c5fb1b01 0x17ec5b64b379696))) (q (q (w 0x12262fd84889677 0xa256bc5fb15ad 0x17ec5b042cf859e 0x2d2e2fd8c22968b) (w 0x39fa019c5fb0065 0x182c0144b538bf6 0x119623280288c17 0xc4a0f2c5fb03c9)) (q (w 0x339c01443138bf6 0x2d86736802896af 0x21da5b6c5fb1aa1 0x69401448778bf6) (w 0x6962fd8a348053 0x224a2fdc27d0751 0x13643044a359302 0xd0c34f8c6d0242)))) (q (q (q (w 0x31fc01c8bf88c13 0xe604f812b000a 0x37d260fce5b1249 0x60c611c8190cae) (w 0x2062636c17f0072 0x1ca263fc0390bb2 0xe601c8c7f0cae 0xe24b1c32112c5)) (q (w 0x161c039403997e2 0x11344924c7f8d02 0x29fc31c4c838f1e 0x2932654c89d1c3a) (w 0xe2526c4a908ce 0x114a636cc6d0d52 0x1cea229c1610a1a 0x37ac451423d847a))) (q (q (w 0x1b54457871d157a 0x12a439d8329095e 0x120406a87c10582 0x195445081cd02de) (w 0x369c636887d1162 0x32cc61d81d09967 0x2740e84c3b9b4e 0x32de32a88a09967)) (q (w 0x3a640aa89f30f81 0xb0465980f10d52 0x88c636887d1162 0x286c2408c3b143e) (w 0x30ee04e8d9693e7 0x1e42659c17113d5 0xbc46ca47918aa6 0x7ac49f87250136))))) (q (q (q (q (w 0x4ac08d81250f22 0x12bc5ec883e85e3 0x330c1e083cf0bae 0x7d40fc8015104a) (w 0x3a6412b820d063e 0x3c4092812b05e2 0x20946d0879485e3 0x319c2a7818f03ea)) (q (w 0x63e04f809d18c6 0x12a406a85cd18cd 0x15c449f855309a6 0x26c04e809f031e) (w 0xbc44f681cd03a2 0x14f43768720831f 0xddc5428d4885e3 0x23522e6c2c114de))) (q (q (w 0x22d459685d308e2 0x27ac10346ed878e 0x1aa23c8cc6b13da 0x1b0469a493f8476) (w 0x24fc3ca4a6f8db6 0x46c0928d4d063e 0x26fc0c78a78950b 0x20642ec87290c92)) (q (w 0x3534542893f101a 0x31b41d1812501e2 0xbf445683dc831f 0x360a075c52d01d6) (w 0x8cc18942fd80ce 0x36c6cf8cb48627 0x11bc51248ad8006 0x13f41ec847288df)))) (q (q (q (w 0x16b432584f9148a 0x11ce033800b051e 0x21ca512c5ad00e5 0x15544f5898b031e) (w 0xb74084892e9317 0x88c53b8307131a 0x1b4c33d8741055e 0x96c2b182c106c6)) (q (w 0x20b44648a250ace 0x18c024800b1196 0x224414782750cba 0x13b2497c5ad0c9a) (w 0x16b4147827500c6 0x2a144978872950b 0x28944c587f902d2 0x2244147827500ce))) (q (q (w 0x24ba5ecc5ad0c9a 0xc4c439889102d2 0x193413a8a2517b2 0x1fe2497c5ad051e) (w 0x9d4033892f0d52 0x24be2d6828f0c9a 0x19ec65a83151c69 0x5a41b186d3075e)) (q (w 0x21cc16086a90ff2 0xa64497813f1152 0x193433482751122 0x2434512828f04b6) (w 0x35c2497c0670b5a 0x24bc32d8bd984da 0x35a4189492f8b5a 0x3940db4c6b8466))))))) (q (q (q (q (q (q (w 0xc846038a1101cb 0x18541048c811152 0x162c4a38ab51912 0x16d42be8c090b06) (w 0x13e41b3836d0aaa 0x291421b89490b96 0xda463588730c9a 0x24bc147827704f2)) (q (w 0x330e2d68a251196 0xc5419083af1151 0x197c3b089690c72 0x160c30a80e5113e) (w 0x2b042fb8ab5128e 0x330c1158235040e 0x252421b8c6b10e6 0xda427c8a450b96))) (q (q (w 0x9dc326836d06ce 0x16d4486892f04f2 0x16b44658a25051e 0x2ff4568835c840f) (w 0x19bc3a286c90cfe 0x2b041118947125f 0xb044a4825b196a 0x1eb426c862c9987)) (q (w 0x1b6c3378d770d2e 0x1fe436986cf0e82 0x22a41bc898b06ba 0x115443982c11986) (w 0x19c23984fd150a 0x224427c85cb1292 0x1964325827904ea 0xa3c2d6825b040e)))) (q (q (q (w 0x2bfa103ca2500d6 0x2f2a239cc0706f2 0x185423983a30bb2 0x24ba239cb5d0d2e) (w 0x1a5c50d88670582 0x11cc5ae8aff0bb2 0x17dc2c18cb50446 0x13f454284551582)) (q (w 0x16d432d84f90b96 0x81c512806b04b6 0x16b4147827500ce 0xd8c2ec8e0080d7) (w 0xb045fe86c31372 0xc5417a82fd16fa 0x16b4103825b075e 0x1ac33386690c96))) (q (q (w 0x88c53b8b9305d2 0x2c00782070ac6 0x9d414c8a25027e 0x1732174c5ad051e) (w 0x17644338e1d1c02 0x296c00044738746 0x39c07587a116b6 0x11cc43388ed036e)) (q (w 0x81c1748b930bb2 0x19a4325805d00ce 0x8cc111806b0cce 0x158c2aa8cd914ee) (w 0x3c2d6828f04ea 0x2894560800b144a 0x1a0202ec5ad0d02 0x16b402e85830bee))))) (q (q (q (q (w 0x301a02ec5ad17b2 0x286c30a8bcb1356 0x16d45ae85d90d2e 0xda46358ac1040e) (w 0x322410480e50b06 0x17dc2c58ab5079e 0x172c512855504ee 0x193427c8a45086e)) (q (w 0x17413c836d06ce 0xe32035c28f0b5a 0x1a5c30a87c50a1a 0xc545ae85d917c2) (w 0x1964103806b075e 0x322410480e51582 0x17dc2c58ab5079e 0x172c512855504ee))) (q (q (w 0x193427c8a45086e 0x17413c836d06ce 0x1f0202ec28f0b5a 0x1ae454889d0ebe) (w 0x3ae2868e79113d 0x1b8c1d381cf0051 0x283407586650eca 0xbd417e8aff00d6)) (q (w 0x323c55a82f309f2 0x19c03182750c8e 0x174329828f04f2 0x1ae2da825b0b5a) (w 0x6de5bc8e1509e1 0x26cc3ad8b8d1599 0x15d43088455036e 0x22b42fb80eb196a)))) (q (q (q (w 0x172c2da8aff00d6 0xbac52283d9131e 0x191c27c82f505fa 0x323c55a82f304f2) (w 0x194c2d6828f04ea 0x16b43238b5d00ba 0x9c42d68be100ba 0x33942c9406b80ba)) (q (w 0x194c13a82790666 0xa3c2d686470b96 0x9c42d68be0840f 0xebc50d427780ba) (w 0x1414332837106f2 0x18f4257853f0ed6 0x16d42c18aff16ba 0xa3c323865309f2))) (q (q (w 0x9dc02e806b0b5a 0x172c2fb875b0e96 0x17414785ad0c8e 0xde45dd8a1a85d3) (w 0x3e41b087a106e2 0x3c44f58a0b19ee 0x96c1118a77060a 0x2bfc033800b001e)) (q (w 0x9e42b185d919b2 0x194c138828f04ea 0x16b402e864716ba 0xde45dd88a885eb) (w 0x3e41b087ad06e2 0x3c44f58a0b02d2 0x32d41118a77060a 0x2df457f8b5d05ea)))))) (q (q (q (q (q (w 0x158c17486c10d9e 0x2c007827504b6 0xa3c2d6827900ce 0x1ac10386530c8e) (w 0x16b4039827700ba 0x1ae4fe8bca80cf 0x115433289bd036d 0x2d741ca861101d6)) (q (w 0x32d455a857515fe 0x34c42fb82d710aa 0x1ac1d78371115a 0x9d42da8b7d0642) (w 0xf6413c800b0b96 0x191c2d6828f148a 0x19c18a82070ca6 0x1741388be100ba))) (q (q (w 0x19e2d686970b5a 0x1ae59b82ef059d 0xa3c2e58ac100cd 0x1cc2d6805d0c8e) (w 0x64c0da405d8b5a 0x19345c74067978a 0x192434041938c92 0x81e0fc82de836f)) (q (w 0x1fe213ac85d18f1 0xed213bc7d103b6 0x1e6413cc9d317a6 0xa3e29d87bd03da) (w 0x36746518c0f0c89 0x7cc6a987730f7a 0xa3c43081fb040e 0x116c561428f8a6e)))) (q (q (q (w 0x240440442cf9566 0x1e643b98ca31852 0x145433042e98fc2 0xaba17ac6150dae) (w 0xcce11582fd8136 0x7b4430853b0f79 0x2efc436436783f2 0xd9e3cc836706d3)) (q (w 0xad4436427984f2 0xf66432886f03e6 0xd9c1ec827910c1 0x2b8c4e98bd284f3) (w 0x21b41b381fb10c2 0xf6613c87bd0a56 0x69e0e48097034d 0x72c0568071181d))) (q (q (w 0x10dc04986ea886f 0x14b402181a716fe 0x2f4a0d3c86f10ca 0x21841ce83b1080e) (w 0x1dcc02181a71aa6 0x1ef4296852b07b2 0x2194437836704f2 0x1514147886c834f)) (q (w 0x7ec5d441a7834e 0x17d45c2427990c2 0xed41d98bd30526 0x7b45d4428f8a8a) (w 0xa3e3de828f0f32 0x7b40f881db05d1 0xa3c0d3886d0a66 0x52405941a78f7a))))) (q (q (q (q (w 0x2efc0d34149876a 0x21840f98368834f 0x15220d3c7bd034e 0x354a147c4dd1d2e) (w 0xeb440488610392 0x1c40d4819f01c2 0x2d8c0a942e9834e 0xd9e6d08d5282a7)) (q (w 0x2cc03e828f05d1 0x54c0d3886510de 0x67c0e4880882a7 0x2d8c607814d01c2) (w 0x21841b381a700e2 0x2194437807b17a6 0x2ce0598153034e 0x1fa0a9cb9d10cd))) (q (q (w 0x3841ee880900c6 0x219443781af01d2 0x17d45c34063834e 0x54a031c0630526) (w 0xe544308d530136 0x18c5cc80e7035e 0x20ac5e94063834e 0x21845e183ad00ff)) (q (w 0x69c0318b7f1aa6 0x2a4020803b0086 0x21944378da10166 0x21946d04063834e) (w 0x73a054c86f034e 0x2f0c4308d5316fe 0x2cc020803b034e 0x303a0a9c0a900c6)))) (q (q (q (w 0x2dfc0e5813d1b22 0x18c059803b034e 0x5041d8413d82a6 0x2a409e8d5310c2) (w 0x2ba0a0c0b302a6 0x2f4c204406380c6 0x21bc031807d00f6 0x354c43081a710ca)) (q (w 0x18e0a080a9027a 0xeb20a0c1430759 0x18c0dc807b17a6 0x4f46a988610282) (w 0x69c05980a902a6 0xec45dc8bc280c7 0x9e40d3807f034e 0x18fa03fc0630ee6))) (q (q (w 0x21940d3807f1992 0x18e031877310de 0x174443883331079 0x7dc3b983b31786) (w 0x7e443081e10fc2 0x18c3cc8bbf10da 0x28e443a407f834e 0xecc5e183b500fe)) (q (w 0x21b40fc8861034e 0x18e0318799177e 0x1fe5f085071599 0x22ba054c5d91169) (w 0x7cc44440b39cc2 0x1e7a09ec87d0f7e 0x50644d87c303d6 0x1a5a0a9cc270495))))))))) (q (q (q (q (q (q (q (q (w 0x36b20cfc7550c7a 0x22440b0875906ee 0x69e48687d11152 0xc840e4cb110c71) (w 0xa3e2dd866484f3 0x89e18182270601 0x240078bd51181 0xd9e3038a0a85d3)) (q (w 0x4c6d5436981a2 0xd141a5800c87b3 0x2ee461b4409876a 0x11ce57e8888886f) (w 0x22742ec86491151 0x367442e880e89bb 0x3a1c41244f998c6 0x376228acbef03a2))) (q (q (w 0x4945ee45339d32 0x158e0fc8e628a7f 0x25442b18ce91145 0x1f240f487a48ac7) (w 0x39343f845758efe 0x1b245778d348b27 0x395c0f8881a8b5b 0x1efc0f887748b77)) (q (w 0x274c5dc8cf08b97 0x7bc3eb45cd8766 0x153c41246078f1a 0x224a2a7c09d013e) (w 0x30f4611462d8ba6 0xf5c2b08b048c7f 0x8e459802287af 0x2f022b0c6150fb9)))) (q (q (q (w 0x141440246458e7a 0x1c11a8c448ccf 0x1552334c0050012 0xf9440746eb92f6) (w 0x20940fd880e87cb 0x41c419473d802a 0x1d042508e25021e 0x1b4c20984430e0a)) (q (w 0x116c1b18e2b0daa 0x2be43e941078582 0xf40a5410f9126 0x2c541608af0807b) (w 0xf5a250c4af16c6 0x12d434b43d78abe 0x32b446f455f8ed6 0x1c7429e88768ebf))) (q (q (w 0xf4c01547738e0a 0x33bc05780b10106 0x16440b9402b855e 0xf4e5d789228107) (w 0x2b223bfc2d11591 0x60c35447dd82fe 0x20ce3ee81d28307 0x18fc099817f039d)) (q (w 0x60c15782351066 0x344a0c1ca6d01b6 0x18fe66f83b31a62 0x26c2278d330d01) (w 0x60e0c1838b0c7e 0xeca1c5c6570aa9 0xe2c62641838306 0x1854527444f813e))))) (q (q (q (q (w 0x1f743bf836e8c7f 0xaa404e809f0cae 0xbec2db86808eff 0x3ac5ae47dd85e6) (w 0x18e42088a4881d7 0x26cc4b484f11952 0x3ac36b875b0ec2 0x17dc30a845b0b06)) (q (w 0x286c3408b5d17c2 0x195c3ee893d06e2 0x9ac3bf84e90cb2 0x8ac11982f707ae) (w 0xf5e0c1864d089e 0xaba208c65917c1 0x195c6a3444f8456 0x10423bfc44f1a82))) (q (q (w 0x922208c5ff08b6 0xe94654863b07fa 0x1d143b386e30e96 0x286c2dc85990822) (w 0x2d7430a86810bc6 0x17645e588170d2e 0x16e65178c068b33 0x1a042ec8bcb0b32)) (q (w 0x166634b8b5d0c2a 0x2d7434085b90d2d 0x12bc2a1855e8b73 0x1f7634b86150c76) (w 0xa141f486e50b79 0x1b8c3b383a50822 0x10ac3ee87550e96 0x185434085e309fe)))) (q (q (q (w 0x12e412444118d2e 0xe9431d8639050a 0x1d943b086e312d2 0x29542dc84110dae) (w 0x18542cc8873105a 0x1a045ae8a1b0bc6 0x1dfc16e85670d2e 0x26aa16ec65705ee)) (q (w 0x2edc1d2ca110bb2 0xf5c16e86571436 0x163a0c1c64d0306 0x15543408b550632) (w 0x60e32681830cae 0x60c11986eb0065 0xaa0c1c24b07ae 0x34e41e882ad0eae))) (q (q (w 0x2c74449402b8136 0x225c2da88830ba6 0x21f450686d70cca 0x195461389c11932) (w 0x223216ec6491132 0x1d8c16e8bb9154a 0x270464c84f30e1e 0x1954443889908b6)) (q (w 0xb7661381550c92 0xed41a2834f19fd 0xca448443199772 0xd145e9883b1036) (w 0x192432a8319076a 0x88459943199772 0x2ef466281711b26 0xb746138bb90632)))))) (q (q (q (q (q (w 0xb760c180010496 0xc665068a8d1161 0x17a21ebc4d316a1 0x2d2a208c321096a) (w 0x174c496412f825e 0x20922ccc8e319be 0x273431e45b997aa 0x151c20246e5893a)) (q (w 0x25940b4870a8dd7 0x1d862a386208e17 0x17e02f80690361 0x2552034c1e71155) (w 0x283443e47639206 0x7843cd43198632 0x7843d2477f8fc6 0x1c2c42f47dd8fde))) (q (q (w 0x17c669483390d6 0x20ac5de800c80bf 0xbbc308483d8b32 0x166425242ef8902) (w 0x16641cc8408894b 0x21562cc8e588813 0x4c42048b7b1079 0x2062001c0db0006)) (q (w 0x20ac61541319bb2 0x47c09844098b32 0x20f61a284090006 0x20f409a882b13c9) (w 0x1d8a09ac59901b6 0x1d8e31c863d0c2a 0x148a1eec59907b9 0x16644b745238b32)))) (q (q (q (w 0x21be2cc8a92907b 0x136a43bc59912f1 0x166400844db8b32 0x362cc800c8023) (w 0x132a003c599000d 0x166442944cb8b32 0x137e2cc84de90a7 0x14b244fc5991761)) (q (w 0x16643a4452d8b32 0x22b62cc8c2a8e93 0x373a165c5990595 0x16646d048e38b32) (w 0x24be2cc8d3e925b 0x2a6a19dc5990675 0x166468c496f8b32 0x14962cc852492f3))) (q (q (w 0x2bca4bdc599194d 0x16646b7498b8b32 0x13a62cc84e8931f 0xad24d5c59918c9) (w 0x16643c542b58b32 0x9ae2cc826a8f17 0x12324dec59913c9 0x16645a2448d8b32)) (q (w 0x27962cc8e3e939b 0x3a324f5c5991d11 0x166465e49fd8b32 0x28962cc8dd09423) (w 0x2db251cc5991a11 0x16641ec4a458b32 0x29262cc8a8a87b3 0x3a6a2ccc5990cd1))))) (q (q (q (q (w 0x323c45646698202 0x20ac527caa5076a 0x4e4732813a94b7 0x17bc31c4a6d884a) (w 0x20ac5de84368bdf 0xef41df8b9a886f 0x2a162ec88b294ef 0x2ef4545cbb90811)) (q (w 0x2a1432a88c8951b 0xef41df8a749527 0x29d62f088b2877f 0x2a6e1de83bb1ce5) (w 0x2322421ca751085 0x22fa53aca850902 0x13c427f85050a8a 0x192432a88d71176))) (q (q (w 0xeec1df87430e1e 0x29d454288c9077a 0xefc32b887e877f 0x22ca1dfca851192) (w 0x22ca45fc8c50bba 0x204c3f348b38ba6 0xef41dd8a9b09ee 0xef62e788cc8777)) (q (w 0x1ba409ca851191 0x36a40e148c595ea 0x195c4094a858d42 0x27c62983b69587) (w 0x2a6c1dd87e7013a 0x1c3c42183bf10c6 0xede53a8a770e86 0x8cc1db8a931175)))) (q (q (q (w 0xede1df88631086 0xedc46b86491025 0x234c45f8ac310fe 0x155460481b6876f) (w 0x218c1198a750c92 0xef21ddc843077e 0x29d446485551812 0xefc43188430466)) (q (w 0x1f9e0788e40877b 0x161c6578d371675 0x22cc4668c091a1e 0xedc53a83bb077a) (w 0x210c1df88630466 0x59c0e043b7917e 0xe2c32943bb811e 0x25ac6ce880e8717))) (q (q (w 0xcd449743bd99b6 0x204e4248892877f 0x18f431d86190491 0x4ac09289be8c33) (w 0x38e23380e29087 0x102a431c28b125d 0x263c1d78e71073a 0xb9c2e8890b1056)) (q (w 0xd6c46888f702d2 0x102e10c8cfc85cf 0x1e7a2e8cabb037d 0xba23cfc7e91742) (w 0x7ec3bc487f8026 0x1742459c8c11136 0x1d7432f45d182d2 0x22fe4158c749177))))))) (q (q (q (q (q (q (w 0x2fd40f088551249 0x1d62464c8d91002 0x15942a448cd83d6 0x234e3238e268acb) (w 0x8a246bce5f11f1 0x10ec56542298a26 0x3374129814e91f3 0x20d2129c0e109a6)) (q (w 0x253c3fd8bab1bee 0x2e542168210906b 0x37dc4188835033a 0x91c34d875d0d26) (w 0x2a443e9894f157e 0x1fec0e0895d0db6 0x2a4441a82850746 0xe8c0e0895d0db6))) (q (q (w 0x19cc39b42118ff6 0x6c21180530512 0x13d40ce8665017e 0x1a4c3ae81bf168e) (w 0x1b6c36e895d1366 0x92a05fc3b70a1a 0x1204340424793ae 0x20d64b98dda8e6f)) (q (w 0x25324b9c6550d01 0x77c53c4a75964a 0x91a53bc31f01f2 0x2532548c9591bce) (w 0x29bc3ac4a9391c6 0x277c0698a9094df 0x151448f4a9b8222 0x5bc4b984ff12fa)))) (q (q (q (w 0x8f4721497d93be 0x2aee160890f08b6 0x120455d83d711f9 0x287444980d50d02) (w 0x5bc3e98973000a 0x25f454d887513be 0xa541a7814e9577 0x1ae439b4295895e)) (q (w 0x5544878497052a 0x8a44a6429591d2 0x12bc26c894f03e2 0x33e425486490f12) (w 0x1cdc6f386810496 0x324088829511fa 0x1450e889301aa 0x277c0b787d312e6))) (q (q (w 0x32655d891f12fa 0x1b54387843b0579 0x28d439b829594fa 0x2aec48f88e90192) (w 0x224c3e98a9b10ea 0x277c0aa8a1d02de 0x3264b9890f000a 0x2f9a15ec23316ad)) (q (w 0x14dc6f3824b1b2a 0x14ac5e746b982de 0x18cc2b08aad129e 0x31c54987af11fa) (w 0x21d40058013039a 0x1ae448f816f16d6 0x23f44b9890f08b6 0x37a2063c0c90e6e))))) (q (q (q (q (w 0x5bc06385619b2a 0x33467c8de8818f 0xb4c54845618ac2 0x22540bf8b6a85a7) (w 0x116c48f88b7021e 0x7a44b9890f11fa 0x1f4c06487af0f12 0x256452580a2821f)) (q (w 0xb4c4498a3502c2 0x36c09188ab03a6 0x25cc487800b000a 0x3243d7878903d2) (w 0x5fe06385610fa6 0x1522169c31f14dd 0x1b1c27f87051306 0x1ae622d8d3516e2))) (q (q (w 0x1c3c4528a9909e5 0xdc453e86d50e0a 0xc5419283b1129a 0x58416988ab0d72) (w 0x116c43a878903d2 0x5fc3cb881305a7 0x31c3e98561021e 0x3243d7873711fa)) (q (w 0xb4a0bfc973121e 0x21d2169c2ff0202 0x287444982d31522 0x43c0bf80cd01a6) (w 0x23f406387d30ac2 0x1ebc4b9890f000a 0x2daa063c7370192 0x31c0928a9101a6)))) (q (q (q (w 0x1924194894e8193 0x1f4c06a8abd129a 0x25cc4878c63039a 0x224c34081250e6e) (w 0x21d4063800b0072 0x43e6f3824b0192 0x58414a83831c85 0x3a2c449890f0fa6)) (q (w 0x92c01c810f123e 0x144748de70d02 0x1cdc4b9800b0026 0xe60648875018e) (w 0x1bca063c31f1199 0x2152064c86912be 0x12e424d410f8026 0x276418783e3129a))) (q (q (w 0x14c0c6866d01a6 0x1c2427f85090a16 0x27ec6e4810b01c2 0x1c3c4b28605130a) (w 0x2d4196867d0e0a 0x24ec32e892b1062 0x23dc52f824b1496 0x1cdc48780390ff6)) (q (w 0x22ac449837912e6 0x43c47e83b701b6 0x1b6c2fd86ae816b 0x1642d3832b064e) (w 0x207438587af12ba 0x3c408981bf0ba2 0x43c47e845b016a 0xde452f87371256)))))) (q (q (q (q (q (w 0x224c01c87fb11ee 0x25cc48780db1156 0x215447e40b59092 0x43e4ce894e8217) (w 0x4c49640b5816a 0x2d40ef87af0227 0x36c45580390ff6 0x5fe39f8bfa816b)) (q (w 0x1fec55987c711ed 0x25cc71888f685a7 0x23a2193c0390ff6 0xc9c0e28dc9088a) (w 0x27dc16981df1156 0x2c5438387010d42 0xe43fd837b095e 0x44c3d780b510ea))) (q (q (w 0x151c4b9890f0e6e 0x2cba05ac0130216 0x2c52085c89311ee 0x27dc48789fb12ee) (w 0x6fc34e89c70d36 0x1fec4b980b51bf2 0x16435741138072 0xc8c1b1837f0b4e)) (q (w 0x42c16082bf14fa 0x26e43e9892b1126 0x19346fc81bf0d36 0x13dc27f8af7129a) (w 0x1a6c4fb890f1646 0x25cc05a8df9037e 0x44c47e80390ff6 0x2c4c6d140598532)))) (q (q (q (w 0x224c0858a7d062a 0x26e417f86330c9a 0x2d46fc81bf0d36 0x42e01c87fb12e6) (w 0x129c02383eb0a45 0x42c4a684d115ee 0x23f4009805908aa 0x205440940598226)) (q (w 0x1f4c4878059129e 0x1a6c3ae89f71372 0x25cc05a8df9037e 0x1666f480390ff6) (w 0x27944a683291125 0x253c6f3824b09ce 0x2eac65088ab056a 0x1f4c487801300b2))) (q (q (w 0x1664b98039016a 0x23f4085cd1506f5 0xe43fd8059021a 0xc5416d8be280b3) (w 0x2fc1258b671496 0x20c400282110122 0xe45d587fb1bf2 0x143406d88ab1bee)) (q (w 0x1f4c4b9890f129e 0x23a42ec800b024e 0x21d405a88491126 0x17ac4a6409180b2) (w 0x3ec3098b250f5e 0x23f422d8b230d7a 0x243c4a7850d0122 0x25cc3fd8df90fa6))))) (q (q (q (q (w 0x21d406d88ab1756 0x6dc01c80b500b2 0xedc33940598e6e 0x2d61db86748123) (w 0x1bba089c3b70795 0xedc4ec4127876e 0xafe1db86f08423 0x19b2169c3b70d49)) (q (w 0xedc5c842db876e 0xc9e1db858c8647 0x12a196c3b71b0d 0xedc33c404b876e) (w 0x80e1db820286ff 0x2e20b5c3b702d5 0xedc2d040b9876e 0xf8e1db85f08797))) (q (q (w 0xbd224dc3b70fa9 0xedc08342f5876e 0xede1db8a6c820f 0x305a253c2db1c25) (w 0x65434145618376 0x16860dd8c428b1b 0x164a001c00b0005 0x14dc10345618ac2)) (q (w 0x11de23e8476840f 0x1e2a1dec0db0779 0x36c513447d91fe 0x169e06d8ac68b27) (w 0x28ca1acc0db06b1 0x125c3b945f181b6 0x181606d8bc88bf7 0x2bea11bc237155d)))) (q (q (q (w 0x28f2336c10d1392 0x2b3c0a746738a26 0x1216242848b052e 0xecc5528a5b0741) (w 0x189e3138cb48ceb 0x22a44488631128d 0x84233cc94910e6 0x185c161868385b6)) (q (w 0x34543da42c38606 0x22fc45846a59192 0x7843da8ccb03ce 0x1a9640086a5124a) (w 0x2d2a35cc233195d 0xbe240802f0cae 0x1af651185dd1821 0xbe118802f055d))) (q (q (w 0x1561ae805506bd 0x77c48f892d0f5d 0x1fec4678bab03ce 0x36b41d446ef9156) (w 0x1ec455e8c148753 0x2d427b847b08aa 0xb042ee83bb088a 0x40c07881c10036)) (q (w 0x20c413e88e9037e 0x1b4c3a0870f121e 0x368c57d800110d2 0xe9c18b83a305fe) (w 0x1b5433e86cf0db6 0x23dc44983a914fa 0xae4043837e8037 0xc7418b801b0ce2)))))))) (q (q (q (q (q (q (q (w 0x7040df83a70542 0x1b54367867d0db6 0x20c44958a7d0752 0x199200dc8f71126) (w 0x2e2043c3811c12 0x14f41fd80170a06 0x1a3c38e813b0272 0xc0c56e804f0d8e)) (q (w 0x2e607c81e1108e 0x14f400b8167076d 0x1c7409d81bf132a 0x3e40f0868f0cfa) (w 0x140c2fe89b4802f 0xb6c08982c902ce 0x37c34286890d6e 0xffc00c80bb0906))) (q (q (w 0xb840f0813b0272 0xfe416182028033 0x14f40b3801d0a06 0x257439081bf132a) (w 0xb8400c868b0d22 0x1b1c528863d060a 0x3e405c80170ea6 0x1eaa00bc4c503c2)) (q (w 0x356a00cc78503ee 0xc943d0401d8902 0x16ac5d940b991da 0xd5c12a8bcd12e2) (w 0x1eb43d583b5154a 0x17842ec85dd0496 0x4ee04d877a8177 0x8ac4158aa51cad)))) (q (q (q (w 0x357c3bd85dd0032 0x7dc09b85370a32 0x34e43ab81ce8407 0xab455288a71136) (w 0xccc4bd427d8136 0x7e450d88a71136 0x9341da42a18136 0x7e413e82a10812)) (q (w 0xac0e7427d8406 0x9f43e187cf0fa2 0x7b409b85d90bba 0xd5a015c2030136) (w 0xed4552824d131e 0x227404d80db19de 0x7e409b82030056 0xbf40fb877a8057))) (q (q (w 0x2b041c442038056 0x174c00c8789049b 0x146406d82030bba 0x4dc29b802b05fa) (w 0x34c44fe401983ee 0x322c4ed8a090766 0x8ac65d402b855e 0x15840158a090766)) (q (w 0x14dc00c862118ae 0x27aa00cc1e1026e 0x34c41ab402b869a 0x20ac1da8aa50056) (w 0x178447480db026e 0x1784472824b0baa 0x4dc734824b0bbe 0x285400c824b0bc2))))) (q (q (q (q (w 0x1c8a00cc01903f2 0x364c015c8190ba6 0x2ef45dc8d4083ef 0x92c2f082039056) (w 0x9343d5427d951a 0x34ec3d087af0bba 0x93606d801904fa 0x9f61ae82a30495)) (q (w 0x2ee41a288510b75 0xa861da824d1abe 0xb0e15089a90f11 0x7c4164ce810fa5) (w 0x93612682a10586 0x3a646138d930029 0x25443b88571080a 0x5629b824d0032))) (q (q (w 0x3a64150cc271cdd 0xb0e2b88405142a 0x4444078e991429 0x540fd82c3022e) (w 0x9344a884050ae2 0x285200ac0190a6e 0x33e208bc89b1716 0x26b43e242c38222)) (q (w 0x444161824b0bc2 0x120464e81068587 0x8cc41088651102 0x2fac45c825b04de) (w 0x236c68882af15a6 0x7f42f0824b0136 0x159c2cb87251032 0x17846ce87c4820f)))) (q (q (q (w 0x41c0078b8b0496 0x7cc65189510586 0x14dc00c8951022e 0x1a43fd4107802a) (w 0x45e04c8cea80d3 0x45c1dc807717a9 0x3442f0824b002a 0x92c71d81070a6e)) (q (w 0x254400a80d10bc2 0x1de08385370032 0x7f643e81e70fc5 0xb0e40081e71161) (w 0x2bc71d807117a9 0x101408b83b909c2 0x9bc11c41178a6e 0xb862408ac885b7))) (q (q (w 0xc5e39480a90411 0x26fc5e086551179 0x232c238899b11aa 0x1cfc2ec85d30056) (w 0x1fa218ec8190d86 0xc1c078810d03a2 0x8241608223063a 0xc741e08580863b)) (q (w 0x20241708209041a 0x36dc1b1431d901a 0xc741548a16869b 0x18da154c2ff0412) (w 0x3c4257830712ea 0x26fc30a89ed0bae 0xac6f2864911aa 0x160418b85830446)))))) (q (q (q (q (q (w 0x8e415480011c0e 0xf0410682ff0582 0x1742154c209101a 0x1b6407889e70f3e) (w 0xc5e06d836b1962 0x2dbc6b084ff00cd 0xc761bc81bb14be 0x13fc28285451181)) (q (w 0xd844db89fa86d7 0xee66798494876f 0x7341dc81611cf9 0xde41b583b702aa) (w 0xc743f480db101e 0x26fc1bc831708b6 0xa2c32a86491042 0x9ec139821d051a))) (q (q (w 0x36c6b9880f0496 0x83412d82a910ca 0xb8440682090782 0xf046b9813084e7) (w 0x1ca213dc209041a 0xf0410682db0152 0x9ce13d82730412 0x882104c8b50411)) (q (w 0x17741044221954a 0x18ea104c2730e2a 0x2d3c31e42739b8a 0x1bfc364874b0cd2) (w 0x2cb41ef849f0e0e 0xc9408086550aaa 0x34d432c8afe84f7 0x18ec30a8b5c851b)))) (q (q (q (w 0xc9414686c10e96 0x296c12c428d8c96 0x18cc09b8a0b18da 0xbdc325828d01f2) (w 0x29d212cc0db04f6 0x82213dca7f0ba6 0x35a4637828d8026 0xb6e2b586008553)) (q (w 0xde40b48d551139 0xc5e316888285c3 0x2c2a18ec0f915b9 0xdae6dc8d1f0bba) (w 0x312c2828c711b71 0xc76192831c876f 0xc721dcc59d17d1 0x265c434431d8582))) (q (q (w 0xdfc24d43fb94fa 0x24d433e83bb0892 0xd8a1ddc5051072 0x1b1c36a898d1aae) (w 0x96c4f78bfc87ff 0x21415782ad0446 0x22741ff867d0382 0x219c16088ed1796)) (q (w 0x1164261868287ff 0x323429e841f00a6 0x1c3c38e81c11612 0xc02204c5070cfa) (w 0xebc15583150446 0x29f41b1837104b6 0xc0616086c70daa 0x225c725833d0f35))))) (q (q (q (q (w 0x11041bf81c2867b 0x107e33e84470422 0x1d4c1d582490c71 0x92a20fc41f0dc2) (w 0xec533447b8afe 0x38cc3f14483823e 0x138628286d6892b 0x2ee3d080bb1a0d)) (q (w 0x643fe87351c99 0x2ea281ce4d1056 0x2ee00c850301b6 0x140e29b86e71abd) (w 0x2ec281871f0ed1 0x154c3d340bb8032 0x9d663182748a07 0x209428a809f1bb1))) (q (q (w 0x237c13a8c6302e2 0x14cc29f45158176 0x2ec46f8515039a 0x316455588248a2b) (w 0xd6e42e835b17e2 0x1f2c0f48aa90f01 0x14ce05d85030a2a 0x14fc0e8809b1099)) (q (w 0x1f2c0f487810a66 0x145605d85030a2a 0x35455e8a390be1 0x23ac0c881c70026) (w 0x27d420c41c78376 0x71c63184188a67 0x71e42e85150a66 0x1062299c02d0a89)))) (q (q (q (w 0x21740e381cd024a 0x21745f88418838f 0x1efa0e3caa9038e 0xbe220cc77503d2) (w 0x215217cc4c912f2 0x1dea264c5e1116a 0x178426487c503d2 0x1e240f487d28a7f)) (q (w 0x2ec29f85028ad7 0x1f620e3c1c70a2a 0x1e3229fc78f03d2 0x38b22bfc7d703d2) (w 0xf3e1e78497107e 0x3c42ee86ed118d 0x22d42eb84af13da 0x140c06d80630782))) (q (q (w 0x151c28a45818176 0x16ae1948e808b3b 0x29242b5802d0aea 0x28e42a283890a7e) (w 0x13442bf8c6d0832 0x140c06d806310aa 0x92c2c0859d0176 0x36ba20cc515038e)) (q (w 0xecc04d88551472 0x31b42c08419076a 0x71e28a81c70496 0xe842f8821909c9) (w 0x21541da83b305e6 0x17dc7408ca08743 0x2cfc0ea881b04aa 0x2ec28183a11ca6))))))) (q (q (q (q (q (w 0xed41d982f3038e 0xd5a12aca3910aa 0xf3c104863318a2 0x954004800f0026) (w 0x36c1da83b305e6 0x1fa40ee877884ab 0x2ec281885503bb 0x9560e382550336)) (q (w 0xfa41fe86bf0b09 0x18e431d8c130ad2 0x1b0439f874b0c02 0x18541608d350d86) (w 0x14ec19289250902 0x140c11f8c851246 0x1dac32b88890b2e 0x2fdc55883b48743))) (q (q (w 0x3e41d08c1501b6 0x18c12a85610fe2 0x71c05d850301b6 0x92c05d8d7a84ab) (w 0x95412584c904aa 0x95612a82b68743 0x3062a384cf0181 0x9546508bc71355)) (q (w 0x3040ea87c30a8a 0x2ec28183a10ac2 0x14a44d540c1838e 0x66c05d850303ba) (w 0x15140e380c118ae 0x2ee0e380c118ae 0x20ac65c40c19a2a 0xc109419b977a)))) (q (q (q (w 0x6a442c41c7823e 0x52c0d08151035a 0x1041a58aa1038e 0x52e05d819b16f6) (w 0xeb402d81430161 0xe541cc883a8163 0x66e29d86a48287 0x19c5e280610161)) (q (w 0x2424033c07b036a 0x2c673883ad068a 0xd1448c839900cd 0x66c0588505076a) (w 0x13fc0a580bb0182 0x258432a872880cf 0x33fc49b863b0e9a 0x1c1b88315069e))) (q (q (w 0x9c41608539076a 0x27f40a1888d1232 0xe741ca8399094a 0x36c03180670766) (w 0x19e0a580c10176 0x19fc1838a8b04f9 0x298c3b281bd0d92 0x36c03182c10dae)) (q (w 0x1d940de85ac8163 0x139c67f86d714c6 0x50c44682710582 0xe741ca83991976) (w 0x36c03180bb06e2 0x66e1d980670296 0x24a209ac1350769 0x29f4240867504be))))) (q (q (w 0x2dd45b787110cfe 0x18420d0c88d02d2 0x13642478cff0162 0x4d40d084550952) (w 0xb5c0a18d1b111a 0xe6465d89fd1ce2 0xecc1b8839d072a 0x36c03180670336)) (w 0x19e718814b0176 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(1,869281600038428811),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,9664471073),(11,164713282907300581937537245383196120678425),(12,6509830169),(13,326707297479799010224456539914513796038687),(14,933935),(17,156547503123621811077211596800599508926496),(20,864778000343646241),(21,131951194357894),(22,121510666362994),(23,129204898619527),(24,1035927981598785704),(25,69823804974937088873193587),(28,131952066846832),(30,6789163011584847675527),(31,7969898747490334834823),(34,896308694488260742),(35,2072806),(37,309515236545769524621889232925),(38,4237528169261099874800303179665015762296455185),(42,1414163272303001611),(44,131956496031856),(45,544759510679549846363074363538),(46,1941675),(47,554663636010172039685301428257),(49,12214255649),(51,7932969233295145574433),(52,8855301933377975492641),(53,75264524655616365983866994),(54,12618117929805699014681),(55,7708108006276379231926934898696224),(57,1917158),(59,8671010151720326799393),(63,1053962170041901149),(65,5132066196709777698117437411999896),(67,114859537981668596111482906),(68,1035928528602734689),(70,86871082655759),(72,1823976541990764550),(84,1597547),(85,14362001441),(89,9150593972439249518625),(90,1841990940500246534),(91,139100301918255),(92,1116976275706552375),(93,118210453241889),(95,3579439764158967585178246059538173872339894287),(96,123709488111649),(97,2028471242300489109506482273075206),(99,11806208973589176360985),(100,299607786041985620508739362830),(103,8523413677836462268531),(104,1008911880251097121),(108,64987511238522682488291475),(109,1581239),(110,126034796605192810220724249),(113,64987621918987124745617555),(114,66497856869814173953056908),(117,1135035759427559515),(118,1022435325195247754),(121,19647110820264355939172366),(123,136904768463029),(130,76473265944722270825103475),(131,8671010151721199214625),(133,1013428117349589015),(135,1080987616164151408),(137,1805998431794724936),(139,7084337941110474940449),(147,1824012830304206920),(151,7932937721842857205875),(152,95667310641286),(157,788217355561451536),(158,8265006138415385100321),(159,127005874454574),(160,878307490923741217),(163,100617059385513),(164,977387232280322188),(169,87421443170350),(174,131956429291584),(181,14942272559708702466054),(185,75264192533143952200892568),(191,126034796857414182844719159),(193,69823362131476081516896302),(196,8080642278820653785222),(197,16644882552),(198,623988277804297955955510034580),(199,4685796232327512740683547532599351),(201,139099966374054),(203,114852565094406978030247963),(204,16107372568),(207,15939103901042480971832),(209,68010047157495888950247560),(210,41875712444584986988392238206501191712),(211,38884340917427581238689006064270499872),(219,2072816),(228,36574286156377732552261664),(235,864778000343892001),(241,864777999537676319),(242,950359589014364275),(251,8855153314043268251782),(254,7084387480703087362081),(257,106113409425486),(259,83569393803297),(260,94018043199622),(261,873796743799586950),(262,124804368777350),(264,1747451636638908488),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(269,6863017558368448749683),(271,1121528812595069101),(272,107215337128104),(274,11437526291494759424041),(275,767611684168065468537604784168),(276,309521584070576445756839034909),(278,100616656593031),(279,8892371075658583056529),(283,69822329095781459772366963),(284,8523413684433464967302),(285,11745321099),(286,37782326473739374294351901),(291,1040432131183132718),(292,277330306866150144393750085666),(293,1425454),(294,106112536551457),(295,11409670190),(297,68010010214469245141696659),(299,968361341193633816),(300,38884604655603307153002679172822655001),(302,15436316700),(304,15436562490),(305,41210814433556603670356409465697288326),(307,96218878566539),(308,1013429227599626264),(309,98967590600871),(312,1794162),(313,299616552598978336931411582998),(314,8265109706363475468384),(315,8633787881006215995425),(316,36574286156377732552253472),(317,1135043461646295155),(318,11585338937614069547047),(320,1139540462861721661),(326,107213860454534),(327,14020088496555383291949),(330,2332717292293540714572141088186394),(331,959382729375531144),(333,6369444173129812637842476311650351),(336,475421871456965930291498664000),(340,64986515114354248252702858),(344,93469629595694),(346,139103321997465),(348,2271877479334687806636249575604240),(350,8523220017003560591474),(351,1837523629186318408),(353,9298023791147810037793),(354,10604134430),(355,9150593984536695742522),(356,16107405340),(357,842273747646120104),(358,968375087236817043),(359,299616249482075199291347124249),(361,1769969634775760968),(362,100617327632498),(364,819754100241612915),(365,111829918476949987696984103),(366,39050758142697021133752546644544348206),(367,1008889883777048600),(368,475406757412059753390685814815),(370,14020088496554242416693),(371,2776769484514684505565354636363173354138755094),(372,8265019652512937033761),(375,1099004767009914994),(376,3549773284930045095102916887576602),(378,517249969361716922252418954640481151582236),(379,14362787926),(380,4564079491785596557573017956450444),(382,96218408804497),(384,129362183930170934248792090),(388,517286689366230118061172669833153459150879),(389,16175079618),(390,7158165463545855164550),(391,1121496924475826326),(392,8597025012095827361942),(393,8523359632991129526387),(395,16107651130),(396,1135012671697158205),(398,299616248301339463385859964953),(401,15089702383366206349318),(403,33853944816845430664527916),(404,37783396492986988307603485),(406,15053106169082507141192),(409,1040427732532715665),(412,74961739721824905826025586),(413,8892371098751817441474),(414,5030498141343689653481935330533408),(415,8043613682685285965914),(422,17833500702891379806879758),(424,1121498023584800846),(425,309512515282083774287235506190),(428,74960558977053760920043654),(429,8265109721756772474976),(435,8634085138376321261601),(436,1053965470993203233),(437,1135033564565086301),(445,1013393482733314071),(447,14351814606019314769930),(452,1117025211692531864),(453,1859771),(454,8891893660009664053304),(455,126035128862779262621941786),(459,139101174407321),(461,9297861641219789971484),(466,1135035759427330109),(468,284745856294081232413839851546),(475,1135039062123225181),(476,1040432131384664214),(477,71284962681374712409746537798017736727),(478,824246153520488512),(479,6826119560573819879577),(484,120408805597319),(485,15052993577442018517068),(488,129204361502859),(489,9298276029017134923869),(491,1013428127752511641),(492,7933018772341022417032),(493,86446239720557494717898774),(494,116561924391106),(497,1010265462141132823407404638240),(498,58034195383254618657792033),(500,194620672491619),(504,117661167575174),(505,69521278376613707965841523),(509,299616248522722925113529073690),(511,41209962542639362228328426992484737050),(513,1008911879311573025),(514,1008911880251637793),(515,95118293082248),(516,321026965525019457111936381779941646952060755439140870),(517,1058472368484507821),(520,36574175444400187866800160),(522,12175328513094859710474),(525,128657491845258),(527,407816918597724229794445466105931147458471871421546709437184299229194),(528,19109802617489906538005272892369387551),(532,1121528814004347055),(536,123709823836313),(538,8634085138376321482785),(539,869281600038445086),(551,127005338443918),(553,940939013525403961419945697309),(558,132505983983810),(559,111838699131638170830815282),(560,2535600813381616239697596120277017),(562,968391028141899890),(564,120410953375858),(566,118211661160562),(567,69521278381153046150840435),(568,136904701403248),(569,8264979098125117898785),(570,981901281160478835),(571,7084391982655930638369),(572,8744747577974642131084),(573,1044962120432017454),(574,1121522766153703624),(576,1925234),(577,7969961813278482112647),(578,64383085321282157165019270),(580,9187460449436949430387),(582,8892375600152152965314),(583,1135043461982658740),(584,6789163014883785252999),(585,76171514109684623221391475),(586,6862900449929494741025),(588,3579439765654531617179110517549393493321203744),(589,14315123814493904920648),(592,537320987417808517285672173590),(593,121510196109427),(594,869298643206905995),(595,4237577169921693101025309759306218522854637574),(603,12618009843414642122777),(613,1121515618656944322),(621,1121520016837673154),(622,16980115520),(623,1121515617918664857),(624,114852565094406982325723196),(625,1693485959163347000),(627,16711688345),(628,851283145655648413),(629,9150688560678224183411),(630,127005875363982),(636,7932964730245274017856),(641,118207701319704),(652,1008911879848984609),(653,16980386011),(655,8080633257327412322444),(657,1139534415615557826),(658,1013431425616593053),(659,8523377665534265466995),(662,1139532215182966941),(663,859166961513258265664530341919),(664,8265123235304366096417),(665,123709689618546),(666,864778000074915873),(672,16175128777),(678,118211795427475),(679,67706930236360894014677025),(680,15436283928),(681,123709487775768),(682,15705333875),(687,1117021365481447511),(688,1008893188419813409),(689,1008911880117485601),(690,9298280537015279353971),(696,1008911880117420065),(699,132506654924967),(706,13282160193960348811304),(710,981886975428763675),(711,9298280541962477576307),(712,9335174030110903435433),(713,7896075745697146716294),(714,9150666051479267647654),(716,8523206506205282558087),(719,981902925864427635),(720,981886983817388059),(721,36574286205931623916429337),(723,63475468542804654927126617),(724,8523224525002308313241),(725,386275075653531644853609783351),(727,871585959134110364018242494496),(728,15235113075),(731,1121530463808970936),(732,67706930159792552986853409),(734,13429734148749316948012),(735,139104932995265),(740,4543737650481146651058823999266847),(741,6862891436133170233377),(742,1139516819201269790),(749,1035948325248360595),(756,4464621020978478514208),(757,1121530462734835865),(759,63145956778113885530151118148204986424),(760,9298276011972557504664),(765,71284395073505132211378290059744043040),(769,13651113095329869389874),(770,616566985978863318833261117615),(771,9150287701274698194977),(772,1121514517198987417),(773,8597223194671573024882),(774,869295893689622677),(775,8634085111984552419361),(779,13872496542212319518776),(780,511804786755282129721090455014657052999714),(781,126456051654710),(784,1008911880251703329),(785,10884029392041627942946),(786,27506087995559712257204238),(787,1085476923818500235),(789,86446239720617418101612566),(791,249111617477254935836288426313509052342298),(792,96718677800160054364004384),(799,13873000950870357991480),(800,10201391128),(802,2535600816705977789725482202652727),(803,2072690),(807,7084387480707046834209),(808,1040432681274695731),(809,1532018),(813,1135035763589070963),(819,37783175050993312446734415),(820,11437526309087280939033),(822,26297162157928485549760538),(823,13651153631026661179442),(825,309520072249075010235386822685),(827,15089887040847405711394),(828,6490995069910369124448569723273248),(829,3449143),(830,3514655),(831,3547451),(832,1966314),(835,3219733),(838,3449113),(841,3416349),(842,3514653),(843,16644915320),(844,8265006138415116664865),(847,1121530462063755417),(848,3547423),(849,309521583664748077784295014425),(850,1135025314201567265),(851,262474119626695491017844785186),(852,96217939001483),(853,130872676851656352961331255),(855,262473513392659557448776220682),(857,824254950284402785),(858,4612231017211802386520),(860,9187564043223428407471),(861,873791796601307182),(862,1035930179481075739),(864,3383607),(866,16926990841650492131688462),(868,3547447),(869,2434136759790973803798492227059736),(871,3383611),(872,127005875363897),(875,14020088512500852293692),(876,711649014735487006),(881,3547457),(882,36573843362474465589395478),(884,1121523315976298665),(885,972883083232673825),(887,1080969474289303585),(889,10551929453568162258958),(890,3187019),(891,864776895596863519),(892,95118293082254),(893,127008761258150),(894,7158160953350030549130),(895,3383639),(897,284755528881373903497283764246),(898,3514711),(901,27506087995559712257204246),(902,118209245339783),(903,3514715),(905,1044962122311065775),(906,1035908187906162790),(910,3514721),(913,1080944184179867760),(914,702641815480746012),(915,1116972981198831736),(916,1053922586415644778),(921,9150593972440189042721),(922,136902151151773),(923,1966194),(925,11585118278274758623261),(926,67706930105748257946779681),(927,3416435),(931,16108044518),(932,98968060395688),(935,8634062602235907547242),(936,15101173917),(939,7158106903557298151558),(940,11806208973589243494429),(942,3416445),(943,1008923974476439630),(944,972883083232739361),(945,7626810007714493832351594782195768),(947,3383667),(949,15705309280),(951,1085466477786890286),(958,57123921881760154756759566),(959,6862900447730471485473),(961,299616249518986732075724759071),(968,64986219916900675764797586),(970,684627416971264024),(971,8855256894083166822423),(975,878307491057958945),(977,104580053358461655569883162),(980,48060594305462168882036760),(988,37783211994006760236449824),(989,27808651527870649867649038),(998,76170370253843043344187423),(1006,8043492068447883051041),(1007,6863013045421898522739),(1011,1040432130980995095),(1014,792356587177400500631468638240),(1018,58034195383254618657267743),(1019,8486511173142261317665),(1025,287236849089221411937397956634),(1026,4243165518152600313935),(1028,819735405792378934),(1030,837749804301860922),(1031,864771402066083904),(1032,29319808829440772280672285),(1036,80273610948686),(1037,810742502202245148),(1038,19647258430245742634549270),(1040,981864992377716826),(1042,1008886590141939808),(1043,36574286084320138514333728),(1045,12953428125),(1047,1666466566462398514),(1049,4422025862299828705672540457263126),(1050,10588976087196683132960),(1051,8043645194137707954209),(1054,977399330331181209),(1056,846825948315481241548315213846),(1057,9298127374490807648380),(1058,972895727683526770),(1061,702645114417717281),(1063,864778000343957537),(1065,995415927595483293),(1066,123709488119965),(1067,1040450275608092807),(1069,1040450275608019079),(1070,118208171483271),(1073,103915929821352),(1076,11806461178467179749408),(1079,1013429227600052418),(1083,9150666051479267770566),(1087,1008913531800895521),(1090,7785363769252576936051),(1103,75264524660127665011499202),(1107,15436611648),(1110,98967791960232),(1113,1008913531800780833),(1117,1878069771875745884),(1121,981886983818403975),(1122,517287690242628605853346771535619414253600),(1128,477879613958434222971333853206),(1129,8634058073894114041949),(1131,8486511197880870289497),(1133,968370137823649937),(1137,136904298741917),(1144,931005870987166365753912754266),(1145,9150449853955188408377),(1146,58639691477374793608675442),(1148,12765709902292852531226),(1152,120407194738827),(1153,9298167937122211668057),(1156,981883686357368922),(1160,120408268595339),(1164,1008905284121591904),(1168,842269349196734603),(1172,1053941280395296874),(1174,123708078530713),(1175,98967590625448),(1177,684613669787197518),(1182,16644530296),(1183,11745353867),(1186,614090803558139176332473483398),(1189,68010157901031067291451425),(1192,1008911879848075288),(1193,123705662578718),(1195,136355549806712),(1196,1966310),(1197,8523269561548874702986),(1198,3383583),(1200,126035128903319903525101618),(1201,309521584070553915114050027549),(1202,10551947470165694996502),(1203,37781108803955435071840278),(1204,3449209),(1205,100615985438855),(1206,8264979067335235330075),(1207,1013431426891710658),(1209,1966299),(1211,15100256345),(1212,8302030247998388715677),(1213,8670843511938991063182),(1215,86441553801713007995387935),(1216,8855301932278463569979),(1218,10551947470165694996494),(1219,15101288605),(1220,44131105699797613446176793),(1221,810744151738220686),(1222,11437526296992653131814),(1223,1121502422503907500),(1224,11806479192865622130736),(1225,284755528844466903997535723542),(1228,309514328670813196232205615135),(1229,16980517099),(1230,16980385949),(1231,215426352729881618392866275342),(1232,309521584070576447957808676896),(1233,16711950489),(1234,118208171548814),(1235,118208171557017),(1237,123709488201922),(1239,13023964301730452537376),(1240,309520072249192106574746091552),(1241,3383643),(1242,29319845736440270149648410),(1244,3416379),(1245,12654984380961251581974),(1246,869296444452053127),(1247,1134987379708313724),(1248,6862904954082770862138),(1249,11843201539279130247199),(1250,2810167),(1251,3449175),(1253,26599578080260235488083990),(1254,623997044324473765766668763251),(1255,10588822942266880737311),(1256,284752808613717738307371589654),(1257,16980123821),(1258,284752808613717738307371589657),(1259,1040432131183337622),(1261,16107421726),(1262,16107700288),(1263,87421510426771),(1264,102815008759955),(1265,1139547609419415666),(1266,106115422871705),(1268,9187564043226314096814),(1269,9187564043223227007144),(1270,14430003350),(1272,1121515067424546930),(1273,623986766646973886522026549280),(1274,120410952949907),(1275,3416411),(1276,309520072913274905323253260317),(1279,16980517069),(1280,1085494517078286505),(1281,94905288935630121780789279),(1282,16711950551),(1283,1040432130981970062),(1284,15436333086),(1285,15704768542),(1286,1135009371148263485),(1287,864793938631483456),(1288,123709756555417),(1289,12885426223),(1290,12886327360),(1291,15503745190),(1292,19647110820264355939139598),(1293,15705047104),(1295,1058442130840871051),(1296,871585959133831136440144814112),(1298,136904298946754),(1300,101167351980179),(1301,128657894260832),(1302,1135030266030686301),(1303,1974377),(1304,8634085138375918829601),(1307,9150296712870456139806),(1308,139103322169538),(1309,6862891440529069260833),(1310,37783211921949166198521888),(1311,2332704912893443004169322554933270),(1312,7969898772231695442056),(1313,9298010295746184970396),(1314,69823768112991732306780275),(1315,3121529),(1316,8302030249098034733250),(1317,4685689757393953241241532473016346),(1318,623997043992364815143595565171),(1319,1053948428160458924),(1321,9298275992726473170974),(1322,9150639008432972570679),(1323,16712081577),(1324,8265127720761850642528),(1325,1053948428160458909),(1326,1116976274834137143),(1327,37782289463144991374442527),(1328,92919001391244),(1329,309521584070553912365539541018),(1330,79172421296206),(1331,972877035583225992),(1332,6936818031167041331340),(1333,8486484144393913065499),(1335,284745856257174233466464870422),(1336,7084369466306188484638),(1337,1116999922856960055),(1339,37783174906860529969782809),(1340,309519768837001462063827255318),(1341,106114617548942),(1342,11585073225236054728730),(1343,1135043453391888462),(1344,1693481561116835896),(1345,8523233532200489115763),(1346,15975668589028874379286),(1347,1396207697464320022),(1348,1116998272919207993),(1350,106114617417881),(1351,132506721984685),(1354,539807147055622696829560471690),(1355,1116998273120706712),(1358,13872496542762007986201),(1359,113643639274792352479641625),(1361,8043618171440365453455),(1362,1581237),(1363,1855551773201891388),(1366,1117016417008984216),(1367,6863013045421294633075),(1370,130304208887976),(1371,27808651491856696322809878),(1372,2028466290842674116885172300431366),(1376,16712081639),(1378,2535585955985303143781221217329166),(1381,12765709902292852490266),(1384,12952510521),(1386,716158662482206859),(1387,981904029939548275),(1388,34760233285634986286137366),(1389,26296202859679909463449626),(1390,16926990841650492131721238),(1391,1085494518957400233),(1392,63145348291007673556275872826944610333),(1393,139101174431901),(1394,1121502422637977753),(1395,58336389976202473488105611),(1396,309517654397557380915957006361),(1397,118761685926023),(1398,4612208486017445355549),(1399,1581113),(1405,10551929453568162258970),(1407,15704997946),(1408,2398346975798534291481),(1409,569508639874179046496250486899),(1411,1121530463808970968),(1414,1121523315305160857),(1415,11437373169657520209951),(1418,12618090910408166268950),(1419,1843413),(1420,13873000950870357991512),(1421,37783211921946417352228890),(1422,136905372827879),(1423,10671538315),(1424,4543789635498434097596882393235481),(1425,27808651527870649867649046),(1427,131956429242426),(1428,9298167939323516395550),(1429,716158662482223246),(1432,69823362077433436214272115),(1434,16712081642),(1436,118761685377159),(1438,269902967976462551764787347462),(1439,12953542829),(1440,309521584070535900715876286496),(1441,2535585955985303265378411156332566),(1444,3039579),(1445,6863013050369096867955),(1446,118211594018951),(1448,972895731106177177),(1449,6863013050369298194547),(1452,87421711728779),(1453,1085494518957662409),(1454,16913350780),(1455,120407194837142),(1456,986406525491798130),(1457,14564114486),(1458,1121523865061171353),(1459,11806479192865622130720),(1460,11806479192865622065184),(1465,1121528813870399686),(1467,100615985504398),(1470,15704965174),(1472,1013428126947156118),(1473,123157517303862),(1474,131956429209654),(1475,16107618358),(1476,34758831188952601950732314),(1477,873794545648869521),(1478,14020088505352482938909),(1479,1053944579131539622),(1483,11806208973589042167833),(1484,819754099772031030),(1487,27808651527885493341773846),(1489,96218408689799),(1490,1716003957300428888),(1491,15436529718),(1494,36574286124867380379582496),(1497,1044962122311000233),(1498,16175161549),(1500,12953395353),(1501,106115490029721),(1502,106115020071065),(1503,15100985398),(1504,916113412467674390415538610231),(1509,1116998272918601785),(1510,127005338452137),(1512,8486367051903113371681),(1515,1008893188419747873),(1517,15436873824),(1519,67705232969259177191153689),(1520,15705260122),(1521,1035946125889290374),(1522,87421241925678),(1523,16107962512),(1524,1040432681274695830),(1525,7158124910807975280774),(1526,8043748777478558138458),(1527,118208171458695),(1528,118210050646163),(1529,48060409819999336426815512),(1532,968382784086392978),(1534,11437499272096421175334),(1535,1445686270402904102),(1536,968379483605401633),(1537,963870386017198219),(1538,11585046203638290464813),(1539,37783396497499936803749944),(1541,87421711663243),(1542,12617969311018801094687),(1544,837756402579128347),(1546,16107962464),(1548,26296202859679909463449614),(1549,131951999328286),(1550,10469367836),(1551,9298276029012705771609),(1552,905307647472943244),(1554,96217938968711),(1555,96217938993287),(1556,120407194804371),(1558,1589834447854518322),(1559,284755528881373903497283764250),(1560,837748702038319162),(1561,102264245854266),(1562,8043600154838469697559),(1563,810742502202261534),(1564,131956429504602),(1565,129204361617547),(1567,7158151948349799022735),(1568,9150643526327190954077),(1570,7158124925652993040530),(1571,123158188392512),(1572,36574286124867380446691360),(1573,16107913306),(1574,1040455773099180166),(1575,37783212025546253091168285),(1577,100616455315603),(1578,16980517037),(1580,8264857502583775559738),(1581,15436824666),(1582,70728027219216661935603818),(1583,9150566928848098377817),(1584,8486335539904760856735),(1585,118208171581587),(1587,788217355763310608),(1588,128649974784017),(1590,118210050777247),(1592,138554572243023),(1593,128653531988113),(1595,136349106503777),(1597,56826413423925238221193367),(1598,96218677125259),(1599,16712024297),(1600,132504104689839),(1601,1135030261064368207),(1602,16711688361),(1603,127005338361991),(1605,6457072074813548388382),(1608,7969898747490334834833),(1609,9335174027362191507637),(1610,1117016417008943256),(1611,66497856833785376934101137),(1612,8043618171438351753274),(1613,11141234734),(1615,16174784685),(1617,87421443252359),(1618,1117015867252736089),(1621,136354475409528),(1622,963853889651286094),(1625,788217356501565579),(1626,11745411211),(1627,129205501902912),(1629,7121294485151041167390),(1631,9187347845151808798750),(1632,8486466127797655748697),(1635,13087154273),(1637,9298167906338033598497),(1638,37783211921949165929889821),(1639,9150422813657874776121),(1640,1932097572630626336),(1641,1008911880251736097),(1642,138548129792097),(1644,1067481767030939814),(1645,100615985537171),(1646,7969961800084342595720),(1648,8043428983966091452445),(1649,8892384612846885331119),(1650,127005942538415),(1654,11409866798),(1657,100615985512601),(1658,58639691477383589835980938),(1659,981886983951990811),(1660,96217938968721),(1661,1080950778497605665),(1664,127005942538286),(1666,1425515),(1669,788221204859379856),(1670,1008911880116879393),(1671,129204361732262),(1672,96218677239953),(1674,15101255833),(1675,1085496718383669419),(1677,124806650757288),(1678,74962256293718160435437736),(1679,16913318012),(1681,9150566931049000927325),(1682,9150404784419448447030),(1683,856725235175804363596653879378),(1684,1008893183251431441),(1685,103367622207080622914215958),(1686,309521584070549423609117614102),(1687,1040432681274720431),(1688,16175128745),(1690,11437499272096421175318),(1692,127005338247303),(1696,98967590600782),(1697,828762948898177171),(1698,15705358383),(1700,864776895597092923),(1701,968376734893449369),(1702,1040455773166362759),(1703,8043618172539877081231),(1706,3394610780561505247258),(1709,1916975),(1710,47153494062834282639663137),(1712,878307490922766367),(1713,1080962878159519823),(1714,7896044219949998620695),(1715,50478224155869445255217178),(1717,8486340029207381065789),(1718,103915594293414),(1720,1917102),(1721,1040455772025577647),(1722,10551893412126692392977),(1724,777516413555760094553181634604),(1725,15033172015),(1727,8117274542246028517515),(1730,86871284777103),(1732,6863017558368784269427),(1733,9150449851754554531870),(1734,777520042879117319142489129015),(1735,123617129618052973334986786),(1737,87421711753363),(1738,96217939001489),(1740,1040455773099180175),(1741,15705071695),(1742,87421711687819),(1746,1917123),(1747,7932964730244871307328),(1752,15385102504420222361626),(1753,1581117),(1754,15089914059146635075594),(1756,1135026959375114318),(1757,1135039610202046620),(1759,131957099675745),(1761,15827824379233628250182),(1762,13909362977973501091862),(1763,299616552599018869327990562838),(1765,14020088509750865256508),(1770,10670530583),(1771,1121528813870096557),(1772,1425487),(1773,12987052816778924843040),(1774,1966187),(1775,1884207),(1776,1884334),(1777,131956428505167),(1778,136905372786883),(1779,1966127),(1780,1966254),(1781,12987070831177367224352),(1782,128653061644312),(1783,15704719384),(1785,67706967156870089911959585),(1789,86742604520875811462660118),(1790,206716307021912),(1791,12482723887),(1792,981870485908709403),(1793,7084369463005371957271),(1794,1121528813870317752),(1795,15571148995),(1797,8043618185727237677083),(1798,8117490716677812420753),(1799,6752323568832181616776),(1800,127006680727726),(1803,12214255663),(1804,702640713217089569),(1805,11437499272096353927190),(1807,1044962122311065646),(1809,139103322177693),(1810,111829881506892948957519927),(1811,9298212975316300472413),(1812,8080538682834816122944),(1814,14497112150),(1815,1139547611097522381),(1819,8892384612846885330990),(1820,16913399932),(1822,8892371093803612037270),(1825,131957166932080),(1826,262473513392673069347169959946),(1828,9150296712868308394014),(1831,1116976276981882958),(1832,9150566947541339070491),(1834,129752976154654),(1843,7121280980949899911226),(1845,1794095),(1848,8043649714780571410522),(1850,104576326557677776622018591),(1851,284753715345052498618726211606),(1853,309512515282083774287235506198),(1857,3752530530693246216296961308573718),(1858,9150301219222755262584),(1866,986406526565720217),(1868,96217939026059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206c61b81db1231 0x120472a82768163 0x2ff46c6827c826b 0x1b5c3b286c90cfe) (w 0x125428981350582 0x274c59f82931996 0xd2c1a780b10ffe 0x2ec06d8063062a)) (q (w 0x3043f883b306e2 0x4d61da80670f6e 0x19c0588bb90175 0x2c61d98c9f0182) (w 0x4d403381db0591 0x3040588c150162 0x1a9c3004067954a 0x19c6f940b1844a))) (q (q (w 0x1a09ac0bb0182 0xf608f89bd007a 0xe641a585c91975 0x47c01f414397ae) (w 0x50c1d9403f89ae 0x19c06080bb076a 0xfac1ee4067826a 0x4d65dc80108183)) (q (w 0x26f40038ae30921 0x269c4d280610146 0x2ec033839713a6 0x357428d8a588287) (w 0x309c09a8a8d0322 0x1840a18c6d13a6 0x19c1cb89a7134a 0x2dc12541438176)))) (q (q (q (w 0xe5c0a18cf913a6 0x2de05d80670236 0x46c67c801d0495 0x20ac59f81908287) (w 0x269c0308b61000a 0x1834077414b934a 0x140a5803d137a 0xf608d8465134e)) (q (w 0x18409a824d1049 0x50c68a89a7134a 0x3be05d8067007a 0x15e40518d6d0765) (w 0x1364247833905de 0x34c42283b5095a 0xf4077821508da 0x269c4d280610286))) (q (q (w 0x19c08d89ed016e 0x28a01ecaa50176 0x172c62c40a38292 0x236c15582231712) (w 0xdc414582910146 0xc540aa89a500c2 0xed41a5801117e2 0x36c031803d154a)) (q (w 0x3541eb811b0952 0x19c05d8d93134e 0x2d2433740a38766 0x291c31d40ef89e6) (w 0x12a441284af1b96 0x4c209ac11b07ae 0xf54242813199f2 0x46c410813508ea))))) (q (q (q (q (w 0x290a09ac61500c2 0xdc409a818702ea 0x26fc39382150766 0xc541a789ed0146) (w 0x2694030811b076a 0x2dc05d8067134e 0x13ec5a640a3807a 0x4d626981a2816f)) (q (w 0x269a0a1c59f1349 0x28c0a189a5016e 0xf605d8067007a 0x92c033c5e10805) (w 0x28e01e8097184e 0x4ac0e68027026a 0x299c26980a2816f 0x9e013812b016e))) (q (q (w 0x28e2558ad70959 0x9e095802703a1 0x146405bca490a89 0x2401e81d1012e) (w 0xfbc0518857004e 0x1462002c0050256 0x9c01e885d0a66 0x4ac1f784ad08d2)) (q (w 0x27c6f04005800a 0x7a43e04005800a 0x742013c84b0eee 0x2902002c12b000a) (w 0x1ec1ee800707da 0x2b204bc00900fa 0xf4375803b1672 0x1401e8761000a)))) (q (q (q (w 0x1401e87608147 0x14940d5803e8177 0x25a01fc0090a92 0x120c0a8814d01d2) (w 0x47c01f84050076 0x1401e80a30176 0xfc2a38cd2807f 0x246a01fc005007a)) (q (w 0x7f4444409797a2 0x34404c8dd88147 0x20f403e803b015a 0xf42028cd30012) (w 0xfe002803f09a6 0x188404cc855109d 0x14004803d007e 0x19542e78434800b))) (q (q (w 0x11ac0bc84fc807f 0x17d401f86ee8177 0x6d4073839f0526 0x16e4038817d1afe) (w 0x334c31080050176 0xfe32e803d080a 0x247c2c483eb0819 0x188402185d317b6)) (q (w 0x10e01e80d1080a 0x10c2f081170495 0x148441e803d01a2 0xfc31082e910a6) (w 0x3242021c03d19a6 0x4540708853107a 0x148402180130177 0x10146698621007e)))))) (q (q (q (q (q (w 0x192c352403f807a 0x45e16189248087 0xfe01e803f0c96 0x105c28f8c2107b9) (w 0x334c310807100ca 0x1961e1803d080a 0x63205dc5210175 0x36405d81b305da)) (q (w 0x1942dc80e108d6 0x10146698621000a 0x19632e83c3007a 0x1940be81790b71) (w 0xf4669803f0086 0x10c42a9403f800a 0xf440786d903be 0x2152021c51d000a))) (q (q (w 0x10e01f8043001e 0xf4427800f1421 0x1943fa86d880cb 0xfc002803d0086) (w 0x4c01e894a8087 0xfc021801310aa 0x50405b8546807f 0xf40e6811b130e)) (q (w 0x7ac1eb85528087 0x6140ba8e290e4a 0x27d4002803d0086 0x11a4251854480cb) (w 0x2d7a021c04300ca 0x209440781f904ae 0x10c4fa8005007a 0x240428c4065807e)))) (q (q (q (w 0x10c01e80651d2a 0xf944124065807e 0x15c408d81cb0126 0x1401e80650ac6) (w 0x19601f804313ea 0x6140ba83e514b1 0xfc4fa804300ca 0x343201fc005007a)) (q (w 0x33e412580438bc2 0xf42b1811b0ae2 0x46c1038da680cb 0x4c205bcd9d007a) (w 0x2dc56a800518c6 0x2de032827500ca 0xf40028c630e79 0xf428c811b16b2))) (q (q (w 0x2fca032c065016e 0x1de44f683d703ea 0x125c1e2800f1136 0xbe205bc005007a) (w 0x1e6269817100f2 0x9a403c8989101d 0x14a4631854909a6 0x9a203cc005007a)) (q (w 0x151c01e84d3004e 0x2ec03c89aa8177 0x92a03cc065016e 0x8242f080b79a22) (w 0x1409280bb9032 0x28540f58c1c81b3 0xf4009854512f2 0x36467c80bb0496))))) (q (q (q (q (w 0x34542a980050a8e 0x2ba06cc07900ca 0x3c2a3886f00ea 0x19403c80d90126) (w 0x1efc0ec87e280cb 0x174c0348c1480eb 0x1dc50d4069807a 0x2663cf809880f3)) (q (w 0x19401e80d98c42 0x177404b412b9a2a 0x4ac098c0d1012f 0x383209ac065007a) (w 0x153425483dd01aa 0x29320a0c11501c2 0x176421a85b30ae6 0x2bc05289d706aa))) (q (q (w 0x6bc17980110516 0x53c02080d501ae 0x1466e84a90956 0x38408a800b026a) (w 0x296032803d01a2 0x3442e9845d0ddd 0xb405280d7807a 0xf7403e8433085e)) (q (w 0x19401f85250a5a 0x3242052c54d0026 0x12041b3414389ae 0x170421a414981a2) (w 0x52e01e85d900d2 0x45a0a6c03d01a2 0x25a44cd85f91632 0x18c53e86d300d2)))) (q (q (q (w 0x106c2f0824b13ae 0x3440a4814d0872 0x34c1b880a30e66 0x12bc26984d902aa) (w 0x1f40a081b10372 0xf40a183dd014a 0x2c0098065007e 0x38409a854d022a)) (q (w 0x2e040228cdc80d3 0x1a420284d304a6 0x4540328005007a 0x116032803d1802) (w 0x378a034cc7d0495 0x29624b8e2d139a 0x92c0318095140d 0x2c6c2f082c104b6))) (q (q (w 0x294399861514c6 0x14c420281e702d2 0x34400280450b72 0x45c051837909fe) (w 0xfc01685270a5a 0x334c09a84971c5a 0xb601e80650a8e 0xb43f880771415)) (q (w 0x1942a38135008a 0x1e4451402d807a 0xf42a38045005a 0x174c377402d826a) (w 0xf42a3807781a2 0x174c068407980ca 0x17d46a78478814b 0x353c05741178df2))))))) (q (q (q (q (q (q (w 0x34c400640af8362 0x1e408b80af01ce 0x1402285b900e2 0x1942a3840519a6) (w 0x4d401f802d007a 0x2546ec80d0805b 0x101400280450b72 0xf4032802d09a6)) (q (w 0x1c402f8438807f 0x52c06b840519a6 0xfc05680d1028a 0x21fc2dc83dd00e2) (w 0x133426b8cd3080a 0xf4022802d09a6 0x2a22016c065000a 0xaa01fc32f027e))) (q (q (w 0x362022c5d300b2 0xb601e8065005a 0x1660738391035d 0x195c21a89211a09) (w 0x1ec1c98a690b72 0x334c310802d000a 0x3202fc03d080a 0x164202805f14c2)) (q (w 0xb43108cd302f6 0x2984008400d807a 0x342dc817700b2 0x334c310802d000a) (w 0x3602f803d080a 0xf7400882d101c5 0x4540708c910082 0x16e441e83d902ee)))) (q (q (q (w 0x17c006807100fa 0x1884669840510fe 0x360168005007a 0x35843f440599a2a) (w 0xf402c809880bf 0x11dc0e6400d801a 0x158c2b8811b06b6 0xb40068005007a)) (q (w 0x7e427c40058256 0x352c4a8851904ea 0xb4006812b000a 0x367405d4005807a) (w 0x3172006c85d18c6 0x1ca2016c1cd0222 0x328c016817102de 0x183c0f987d1005b))) (q (q (w 0x14dc45484351462 0xe645dc8928807b 0xf41d9803d072a 0x16400c87ac80b3) (w 0x73c57381d080b3 0x1e1c01e82770126 0x1f440f687ad03e2 0x444639403d80b2)) (q (w 0x1eb4651803d0e52 0x9dc0f8878703da 0x64201ec0590fa2 0x33e44f2823b0222) (w 0xb43a78d711b2a 0xb46348786805b 0x1360268360805b 0x190c64282fb1251))))) (q (q (q (q (w 0x363c31c40598762 0x136463f8b6480cb 0x192c204890c80e3 0x23444a481090206) (w 0xb040ab804b0602 0x2a343e88c811122 0x20b46ad86810496 0x36c439803d124e)) (q (w 0x1c44a3802d0ff2 0x17602e85f480e3 0x35541258a8d00fd 0x24340b488e71ab6) (w 0xb43fc803d04e2 0x1c4329889100e2 0x1c5c469853c80e3 0x194c448897f12ba))) (q (q (w 0x21cc03888fb007a 0x243401687f901b6 0x1a6c2f288ba80f3 0x194c448407d92fe) (w 0x184c4a1894900fa 0x190c4698e0513c6 0x12bc25a8947069e 0x36c439803d00f2)) (q (w 0x1c447d802d0ff2 0xd3c3024079921a 0x1f4440884b5128e 0x35143a3824b151a) (w 0x1c447d80790ca6 0xb43fc80db10e6 0x2b943e84079921a 0x2c8c25a8159128e)))) (q (q (q (w 0xf43268e270e06 0x1fe406d8873021a 0x243403c845b005a 0x1f4203ec07111f6) (w 0x389c283831515c6 0xb040b48b9f15b6 0x1e422d807d1122 0x23ec086803d121a)) (q (w 0x1fe406d887300e2 0x1f63258079805a 0x1b341c0828f0225 0xb92049c3310d96) (w 0x12c4259809305c6 0xc1c6ed853d0486 0x1d7433d87171a6a 0xb0434d869d12ba))) (q (q (w 0x1bcc22088e68127 0x25241d181370126 0x23ec086889100fa 0x21cc01687f900e2) (w 0x20b4493803d01b6 0xfd400f80c28127 0x4344e88c0d003f 0x1c1456d8c19009e)) (q (w 0x13e1608b0f0d8e 0x26625a84e7128d 0xf4493882d009e 0x1fe406d88731122) (w 0x144403888fb005a 0x2b603e89490126 0x266038809911f5 0x271c24f843f11cd)))))) (q (q (q (q (q (w 0x2a3412540af8d3a 0x1b1c18382a70177 0x303400f849e81af 0x2bec0b280d70e0a) (w 0x43401e8099015e 0x12c3e8807111f6 0x249c416802d0ff2 0x36c43988910582)) (q (w 0x1f44a480930a22 0xf2c1fa849e803f 0x16204cc511065a 0x12bc25a89471056) (w 0x23ec0868025093e 0x1fe406d887300e2 0xdf433b4025805a 0x941918a7d0702))) (q (q (w 0x271c18382430132 0x1a6c34e89b90cf6 0x2b418a801f0de6 0x252402587d10126) (w 0x20b444882c100fa 0x23ec086803d124e 0x1fe406d887300e2 0x7e03c8659005a)) (q (w 0x7e00f827100f1 0x13144a38b350d01 0x24e2012c01f0f5a 0x112c2ee89431582) (w 0x964039402d91ce 0xb44a3802504e2 0x36c439801f0f5a 0xb62c186a2804b)))) (q (q (q (w 0x17dc4a3858308c1 0xc043238ac11292 0x1fc0b0853d0e3a 0x1eb406d88730fa2) (w 0x3204448890d003e 0x239c225894300e6 0x320452d8025007a 0x166473844b1286)) (q (w 0x27c42f98ab50061 0x320432d84291582 0x251c06d85bf14ae 0x7c3d684c51b7e) (w 0x35c40128059095e 0x963a584e2803f 0x2ff4122856f0b09 0x49c398864d1122))) (q (q (w 0x18541fc84251292 0x25a431d863d0c2e 0x249c36d86df0d82 0x7c454803d0bd2) (w 0x9636080248063 0x88c14f81930495 0x17a44a1802517fa 0x87400f88a9007a)) (q (w 0x943268890804b 0x389c32c8678804b 0xc43f6802500b3 0x7c01e863305fe) (w 0x24a462a8058804b 0x17a44a186330062 0xbfc00f88a9007a 0x34c40394025804a))))) (q (q (q (q (w 0xf42f48943004a 0x235a012c01f1152 0x99412540318bba 0x1c2c221866c80b3) (w 0x244c476845b02d2 0x1e6240869680e3 0x5a03ec3791681 0x5a42ac88331016)) (q (w 0x264c16786e509de 0x13a00bc45b0e06 0x34d436385fb084a 0x207c483886b110e) (w 0x26ec58a4017802e 0x1fe21e89d4809f 0x2852049c9af1bd5 0x242a04cc24b0f9a))) (q (q (w 0x358a056c5dd0cce 0x102a057cd4113d6 0x25b448240d781b6 0x346c1358d9881b3) (w 0x38e0ac8b2281c3 0x386a067c0cf1a39 0x199c44c40e7821a 0x44438883058e)) (q (w 0x45e0868e768227 0x1c60868071112d 0x49e1bc83fb177d 0x22b2095c3791005) (w 0x1c6264135993e 0x50e41a897e800f 0x275a0a2c3430b51 0x89a0a4c26305aa)))) (q (q (q (w 0x273c379414b8c46 0x53e6fe8930829b 0x29f20a8ca4b0495 0x22bc43c895506f2) (w 0x5e646c892c82b3 0x3c4525417b86f6 0x616140863882fb 0x77c0c3c92d0f49)) (q (w 0x228445e81bb106e 0x16840be862a831b 0xbac56f87488337 0x339415582a90b62) (w 0x6861198d0f07a2 0x30c20d1cd85155d 0x224432481130342 0x192467141a99112))) (q (q (w 0x6b644285a68357 0x6ae2f081ab0495 0x6b20d8c3d31aa9 0xc5432841ad8242) (w 0x1a6c4dc8e7b1406 0xaa448141b392ca 0xd8c1ba82bb0c32 0xc5412d83a70756)) (q (w 0x11241e88ce50556 0x6cc49288391906 0x25744dc89690db6 0x159c4b2869b0d3a) (w 0x6c4119813f0bc6 0x92c0d481690356 0xae20dac5d90bc2 0x24d411f80f3014e)))))))) (q (q (q (q (q (q (q (w 0x21418a8d851072 0xde41ba83730e92 0xee42768be9155e 0x6d40788a4b13ae) (w 0x4fc2f181bb1a1e 0x92c0d481690466 0x29e0d585d90bc2 0x3ce3b58e271aa9)) (q (w 0x6a40b481ab014e 0x29e2f0824b0bb2 0x6a62ec899b1121 0x59c26184bd083d) (w 0x35546248385070e 0x226430a8505147a 0x225c42f88f30352 0x2224445880b10fa))) (q (q (w 0x35520b3c5e30ace 0x6a649186971882 0xdfc22a808f0c49 0x130c55c849b0952) (w 0x40c0848001095e 0x2b7456d802501e2 0x355416083210a02 0x1dac416892716fa)) (q (w 0x13740b485d90c92 0x29c0b381690352 0x2ff4120814a804b 0xeec37086c70756) (w 0xfec56e837506e6 0x24d443d82c10642 0x17846aa85051072 0xde41fd408f82d2)))) (q (q (q (w 0x23c492886d0297 0x14146aa408f82d2 0x23c45188b10353 0x59c0b480250362) (w 0xefa012c567014e 0x8bc67282ab1662 0x11144cf40a78466 0x18c086852f09ee)) (q (w 0x1ccc22d8169014e 0x2ac0f186210146 0x92c0dd8025000a 0x92450c40258bc2) (w 0x18ec3ba83fd0116 0x43aa81a10c72 0x178c2b38d2d150a 0xe1430a880b0466))) (q (q (w 0x6846c2408b870e 0x3c46b284ed155e 0x25746ba41678466 0xe9c0d086db0eea) (w 0x59c696808b0002 0x225c0dd879b199e 0x32643688ccc8117 0x1854045892d0f7e)) (q (w 0x225c44886491132 0x2072045c233142e 0x350c0824167830a 0x4161198d2f1b12) (w 0x59e542875502cd 0x31341b884eb0cd5 0x3c45a58a4b0772 0x148c082831502ce))))) (q (q (q (q (w 0x1c4c37d8cd90b06 0x285c32485550d2e 0x5f40d941058466 0x2820b3c16906f2) (w 0xaac65a83130342 0xbc0bec233055e 0x22c0b481050cb6 0x92c2ec81bb027e)) (q (w 0x2045c0250bc2 0x24b43cd85a310aa 0x32644b141059102 0x226430a81050f7e) (w 0x225c448885f0c92 0x22c01285d910fa 0x6163248696820b 0xc740d3892d0f59))) (q (q (w 0x19244658b7d14aa 0x13d20c2c5d9030a 0x24b44c28d23088a 0x1b543d9867d0e1e) (w 0x21e44aa815914ee 0x6860b488d5115e 0x5a4190812710f5 0x1ef405f8352824f)) (q (w 0xfec1d3880710f6 0x5ea0d5c1690632 0xb041fd8add06f2 0x178c09381ab177e) (w 0x49e0d081690bb2 0xca43ce892d0f81 0x226c43088b1063a 0x5a40c281a1024e)))) (q (q (q (w 0x22e012808b020a 0x235405387831011 0x2400780131102 0x15141858c9509fe) (w 0x1405581e30a82 0x92c0dd80250116 0x59c5ae40258bc2 0x4fc323848115fe)) (q (w 0x1204448408b8496 0x191a082c0250bb2 0x6a443d4127804a 0x1764079417b90da) (w 0x4140b481270902 0x24b43e840f3804a 0x39ec1a9837b017e 0x191c5ae867906f2))) (q (q (w 0x232c5be8a5502d2 0x120450d8aff105a 0x17642f1808b01e6 0x822045c0250bc2) (w 0xaac50b84810292 0x8cc6728cb51a72 0x3ce2408434817f 0x15044658b1707b9)) (q (w 0xa407984810ea2 0x17640dd80250116 0x317c1978b40804b 0x3392014c9130f4a) (w 0x6540cd408b867e 0x13044ae875d05ea 0x209c36d86dd098e 0x1e94014832f16ce)))))) (q (q (q (q (q (w 0x245430a83790116 0x241c11986491a1e 0xbd2014c913110e 0x1d742c68323065a) (w 0x4241fd83fd08fe 0x9e44138a3d0dba 0x18543188a7906f2 0x21ac1908649122a)) (q (w 0x221c483881f0052 0x63429840299226 0xa4240408b8376 0x944508be10116) (w 0x23ba012c5e10496 0x220c47688670c62 0x6b47274029913a 0x356c71b408b91da))) (q (q (w 0xffc12540f38c92 0x220c67b86491ab6 0x45a082c0250376 0x3cc0824127896a) (w 0x59c1fd886681e7 0x23b4477809906f2 0x6ec44e888319ee 0x4160b3824a8133)) (q (w 0x3cc04c414994be 0x61632380f3804a 0x63644e814911dd 0x1f146dc892d11bd) (w 0x1d744738453071e 0x1e8424086cf1366 0xa458086db0dba 0x23bc1bc818d10ce)))) (q (q (q (w 0x22d444e888319ee 0x61407980250376 0x16d45d2866081e7 0x61630a83790bea) (w 0x3ce01280f311b9 0x22d4068892d0ded 0x3cc0c6c1bb0a6a 0x19242aa4025804a)) (q (w 0x2fa2079cdd9019e 0x17a404a831501da 0x8cc476808b09da 0x10843f38e76812b) (w 0x254000845b096a 0xa64067854b1bba 0x3cc6f488ed11d2 0x31c204acbe7182a))) (q (q (w 0x2643e6824b02ce 0x2c9c61c8095004a 0x174c4a64095804a 0x11d4245805a8133) (w 0x3b625485270282 0x2640478025036d 0x2992047c0250ace 0x3c4293852d01da)) (q (w 0x352400088ef095e 0x17a456e87a106e2 0xc741fd84110296 0x23b44338bcb0582) (w 0x6ec04788e9116a 0x9404a8b2702d2 0x9461c8025182a 0x2560128316811f))))) (q (q (q (q (w 0x52434085d31c85 0x5240db88ee81db 0x256012809501da 0xfec0a5810f1301) (w 0x25418b816910ea 0x2642e98025011e 0x14ac21840ed804a 0x35243d088ef0002)) (q (w 0xfec18e814b15b6 0x23b44338bcb0582 0x25418b816901da 0x94625808f004a) (w 0x940dd86ee811f 0x6ec0524095811e 0x220a052c095011e 0xc542f740ed8ba6))) (q (q (w 0x34bc371874b0eb6 0xde415d87450ece 0x29fc47784210bfe 0x14d406782b50a96) (w 0x377412588b511da 0x116c07685d50ba6 0x1405580250376 0x33e0528095011e)) (q (w 0x33c45e8187106d 0x29404781df0376 0x29fc09588ee819f 0x174c45a8535056a) (w 0x2ac0dd80ed02d2 0x33c0318c4b000a 0x23c0128095014a 0x1a6c31a817e811f)))) (q (q (q (w 0x25608b897f15b6 0x23e012808f13b9 0x9604780250e6d 0x23e11981a309d9) (w 0xcb2052c6550049 0x4242618559016a 0x28f40b281630402 0x266453c8b4104f2)) (q (w 0x33e1bc86150296 0x23b425a808b0001 0x3b604c88ec8117 0xc9a079cd730495) (w 0x111c224850f050a 0x1d745b486d70cc2 0xde43aa874d0dc6 0x484000410f8c2a))) (q (q (w 0xcbc25a8be90f5a 0x43c31c8637062a 0x155438985830bb2 0xaec4b0410f8c2a) (w 0x18dc18a874d1a5e 0x43c473808b00fa 0x160c5ae83790c2a 0x155438982330c96)) (q (w 0x1a042f18aff0d2e 0x2d72045cd5b0496 0xb04190864b019e 0x1dac57f808b16fa) (w 0xda405280250d2e 0xf8a045c0a50376 0x111c22482bf097a 0x2940458a1a819f))))))) (q (q (q (q (q (q (w 0x2fe05f824a8117 0x22e04582710049 0x10c42a9803f0391 0x160c4b783790c2a) (w 0x285c37d8b5d189a 0x8cc32583c90e26 0x1a5c57f8d5b0496 0x2942aa808b004a)) (q (w 0x9413880a51436 0x147402f896e807f 0x17e0dd85450a82 0x43e0ec89870591) (w 0x17c08789870c9d 0x17e04580250376 0x36944b7403f807e 0x29404580250a82))) (q (q (w 0x4863258024821f 0x1b740ab89610fa1 0xb0443483fb0c2a 0x1a5c57f8b7d16ba) (w 0xfc05281210632 0x2bfc53c8b5c8243 0x24b4544837b0c96 0x22c0128121177e)) (q (w 0x52a045c03f014a 0x236427e812182aa 0x220432588d510ca 0x43c04583c50786) (w 0x294340803f004a 0x29450d802504e2 0x2d2c125402580be 0x11e0128046807f)))) (q (q (q (w 0xa202fc12f0111 0x1b8c000805f0c36 0x26843b28321096a 0x377c12586d7147a) (w 0x347c1bc818b0c2a 0x19541b5405f84c2 0x11c0128bdb00be 0x1d741848a02808f)) (q (w 0x1b6c36e86cf1366 0x11c039408b86f2 0x940c54047804a 0x1f3c49687aa821f) (w 0x5260288e448257 0x940b1c6491a3d 0x4ae463812a82cb 0x5960b2802500e5))) (q (q (w 0x9820b3c5b50f71 0x12bc2a3417f804a 0x11c0b2817f030a 0x177445a4047821e) (w 0x654496812b021f 0x11c4ac4165826e 0x944534047804a 0x14459e4047808e)) (q (w 0xd8c565865f0212 0x1c3c3ad81bf0382 0x1d0c3b386a10cfe 0xc9a028c5050e8a) (w 0x156c330417f87ee 0x24b43d041858aba 0x120403941878f8a 0x11e01280470337))))) (q (q (q (q (w 0x11c0f3802517b5 0x6342ee812a8343 0x940d081df03b2 0x5e43da4047808e) (w 0x9402388a682f3 0x19242aa8712804b 0x68619b82cc808f 0x86a0d1c4d50b1d)) (q (w 0x171c5cc41ab8682 0x38140b98349163a 0x5ce2c38b630b22 0xc5430981671639) (w 0x21ec7028b0706f2 0x184c34f416796c6 0x239c22987c4835b 0x12ac23180c08363))) (q (q (w 0x20bc25440c18952 0x1e841a784d90d3e 0x3c408680f90002 0xd720d9c8830582) (w 0xab44dc825b1b66 0x306469a80850d86 0xb04086824b15de 0x36c57f8b7d1ab6)) (q (w 0x6e649988ec836b 0x6d600086550369 0x1cb406783e91859 0xe046028660819f) (w 0x1a6c6c789b90eba 0x20620dec1c30d8a 0x30208fc003023e 0x356c05d40c1907a)))) (q (q (q (w 0x23bc11487c50caa 0x23b407c87a10c96 0x117a0e3c0db10ce 0x6f434d872d0e7e) (w 0x47a0dec2c10386 0x2ed441e80c10282 0x47e45a854110a6 0x30420a0ce6b0495)) (q (w 0x96446887a1151a 0x9c40e381410caa 0x23b406d88670376 0x206402480b48283) (w 0x12a420e846b057e 0x40c08480c110b6 0x205c45a88e101e2 0x1f1408f808c8093))) (q (q (w 0x29fc477804b037a 0x205c47085670376 0x36c43382c111da 0x92c6828d5b0c92) (w 0x130c25e804912e6 0x5042578e4f11da 0x9c40da80db10ce 0x2a3460888d08097)) (q (w 0x130c25e80490096 0x23b40a084af1c9e 0x9c40da80db10ce 0x195400f40498376) (w 0x124441404b8bb2 0x29142a240498096 0x140c18e8c110097 0x219c47688df1422)))))) (q (q (q (q (q (w 0x6d402480db116a 0x1512046c1bb04e2 0x19543b588cb0676 0x1244b9808d0bb2) (w 0x12432a8afe8093 0x245430a89128093 0xc9400b408d8c02 0x5a425a8a8d0f4a)) (q (w 0x36c4688e510b42 0x371a00bc10d0a6e 0x244c3d289150c2a 0xe0436480b08183) (w 0x2684028831b0e42 0x29fc47781a50a7a 0x23b440b88e11b72 0x1e82058c2c111ba))) (q (q (w 0x37ec1ed411f8406 0x6ec2f08cf71106 0x159c32480b08283 0x6ec67b8d5b1a0a) (w 0x220c16081410206 0x92c2f088670092 0x10425240b181b6 0xa5c243881900b6)) (q (w 0xf742a680e9090a 0x10625488b5176a 0x1b5402dc2a506c5 0x1f1428384090f76) (w 0x216c25484550082 0x42405884af0a4e 0x1e840a080f10206 0xb04093831d0002)))) (q (q (q (w 0x219c47688dd19ee 0x356c4708883102e 0x36c12585e11bce 0x5ea020c0490376) (w 0x219c4358e0b0c92 0x2c629b80db16fa 0x355447486b511dd 0x14dc4ab8649076e)) (q (w 0x12462581690d02 0x42625a807081d3 0x45440c80030b55 0x3bc22a84a915d6) (w 0x23b447488ef1c9e 0x432483b71aaa 0xb0407484af0212 0x1a0405881bb02d2))) (q (q (w 0xe18b80491896 0x94413583970f41 0x31542fb8193063a 0x7c32d81690bb2) (w 0x302074cbe10d2e 0x23e43da40ef986a 0xc0407c870f0f42 0x36c077816911a2)) (q (w 0x28b4668830081df 0x14dc0778a8d0b42 0x307c0b481a881df 0x42629b8e4f18be) (w 0x7043d1844111b9 0xc04078867d0e1e 0x2a342d08a2d11a2 0x192407784af0212))))) (q (q (q (q (w 0x14dc00b800101d2 0x10400180490162 0xcf454685a08007 0x226428286151aaa) (w 0x221c4418aff0c92 0x1040588003112e 0x2e401640038092 0xaba00bc5f70f42)) (q (w 0x21407884af1c7a 0x1c640e081bf0a7a 0x1f141c1838f0d36 0x50c0008017151a) (w 0x2d740b485d90a0a 0x2f8434b8aff003e 0x2c432387370902 0x124001801d0496))) (q (q (w 0xf341e088768007 0x254038402d878e 0x2e2020c1690582 0x9a456e831d0132) (w 0x29142a18d1506f6 0x259c71c40958582 0xb404a82c90216 0x5a402080010c92)) (q (w 0x12462586810582 0xc60a80db170e 0xca43e54095862e 0x1e9c3248a8d124a) (w 0x248c2f0831d0496 0x21b448280d90ed6 0xc02480db11be 0x26406d8bbe8133)))) (q (q (q (w 0x2a94227897a8163 0x245430a81bd010a 0x2f8412585d90c92 0x22f440f890711ba) (w 0x43403880410282 0x2c416080490ace 0x259c42a87c88083 0x2f8432489150216)) (q (w 0x2342038c2c1117a 0x403881690216 0x12404c80b10082 0x168464c8b228083) (w 0x116c2d1879b151a 0x36c42f8887021a 0x160c03240718c2a 0xa1c2de85f30e72))) (q (q (w 0x197c33184230b6a 0x27dc3ae896909ea 0x3264315869b0d3a 0x4085804b0b42) (w 0x192444c861500e2 0x2bfc2ec85e10496 0x221c441885f1112 0x2204445880b112e)) (q (w 0x36c04a85e30082 0x1daa020c0030092 0x26e40d8404b8902 0xc9a032c75d13ee) (w 0x1f444e58b8d0972 0x1942ec840f0886 0x349c55b808708ae 0x1a6c4dc89f70eba))))))))) (q (q (q (q (q (q (q (q (w 0x5a40dd810d12fe 0x1c4299800080e3 0x191c5ae8a5b01d6 0x2bfc5be8d5b0496) (w 0x12c240807917c2 0xc02087370bc6 0xb9a001c0db0092 0x1060dd8001021a)) (q (w 0x1e84028834f0359 0x5a408180f90366 0x10417388170582 0x30541db8d5511de) (w 0x36c5c38ddd0376 0x1a046f3824b0c92 0x2e7a020cc4b02d2 0x43408b804992ee))) (q (q (w 0x2814000404b88b6 0x25cc62580410096 0xc5c00180db170e 0x2b0439b80031582) (w 0x143411e40038006 0x9fc2d286ae8083 0x39d4029824305c6 0x71469a8a7d06c6)) (q (w 0x1a84364867f13ee 0x2b6438387010aae 0x43425784a1162a 0x18c16080050156) (w 0x14e458a404b82d2 0xc0418a8705147e 0x18c00280ab076a 0x18c086816901b6)))) (q (q (q (w 0x312c00280ab01b6 0x379c1258317182a 0x3b2028c00312e6 0x12c2a184ff0f06) (w 0x1405589731896 0x1446f380db00c6 0x3a0c24940538006 0x5a4025854309fe)) (q (w 0x14c32a86491896 0x36c031810d0d02 0x14400180050156 0x2ef473340519bce) (w 0x14418b40539772 0x341401e8a2a80a3 0x26e402d81c480e3 0x16e36386c30cfa))) (q (q (w 0xa8c153877d0759 0x16c69a80e7062a 0xc32a8070812b 0x39c45dd87dc8133) (w 0x6ec0b480d91212 0x2ac08680948163 0x36c03182c1000a 0x25405885a0812b)) (q (w 0x92c69885f50b86 0x264001805100e2 0x160c3b187d6812b 0x31545478dd70732) (w 0x55c12d8bcd115a 0x1d544dc8a7d06ba 0xdc469a86ab0d86 0xed41d98aa5062a))))) (q (q (q (q (w 0x18c08682c1012a 0xc00280ab01b6 0x14c3bf409580a2 0x6ec04a8889092a) (w 0x6e413940538006 0x28444768a7f0172 0x25628d88b5144a 0xd7412d8bcd0269)) (q (w 0xc5469a86c31372 0xecc55283b506e2 0x26616085e10496 0x18c00280950155) (w 0xa9c1a6409581b6 0x43402d80e70546 0x12c2a3405b8582 0x25446e8cf700b6))) (q (q (w 0x18c08681bb0132 0xc00280ab01b6 0xc2a001c05300a2 0x14402980031102) (w 0xf601e891c8007 0x36ea028c0030e6d 0xc6b8864714b6 0xe001848100a2)) (q (w 0x256200fc01f1239 0xc03940518006 0x1af4546855080a7 0x16e07c80030376) (w 0x263c1d78a571ce1 0x1684546899b0182 0x5a4001805b01ae 0x120402980510caa)))) (q (q (q (w 0x2bbc5fe405b80a6 0x88c1b186d30cf6 0x21415682af04b6 0xb04180867d0382) (w 0x16e029848100b6 0x16c06d8003174d 0x26845688c4880b7 0xc02d8de0812b)) (q (w 0x16c0018bda80b7 0x1fdc1a5864080b7 0xed406b8aa5115a 0x7840298de10376) (w 0xc5ed800300b6 0x14c001826080a7 0x18f42b6806c80a7 0x23943d080b90372))) (q (q (w 0x43c463405b8316 0x14c18580508133 0x23ba001c0030132 0x8a028c8dd00ca) (w 0xa240bf4053896a 0x67429e8b8d085a 0x116434a871d0eb6 0x1cec11e86d50d9e)) (q (w 0x223c3e78d6b14d6 0x2822032c90b0a0a 0x263c1da40b18006 0xbf45f340c181ae) (w 0x290c631820881b3 0x1c341da83b318c2 0x377c1258c3b01ae 0x35e32480db0162)))))) (q (q (q (q (q (w 0xecc0c583710c89 0x316c1b5824b0182 0x19241308ddf1a3e 0x2f6c06bc0d70002) (w 0x8d406c40e78caa 0x12d411440d98056 0x379c06c824a81d3 0x3be2cf8bee81b3)) (q (w 0xb24477832911d9 0x3e601c8c630ba6 0x4ea081c93f0055 0x4942e981d108a2) (w 0x40c6f3824b0072 0x306c0778de70496 0x364c3e241038006 0x23bc0118cad047a))) (q (q (w 0x116c01c85d3102e 0x27453d82dc8047 0x36458f8c030d52 0xedc160824b0046) (w 0x462583171bce 0xc06d8c1b0206 0x195432485670b2e 0x232011cc1501ce)) (q (w 0x28da046c2c11c4a 0x92c3db8095151a 0x1ffc52985e10652 0x1fac40087ef1652) (w 0x2a5206cc0030fc6 0x46c54684af0476 0x92c19e8095134e 0x225c2f085050c2a)))) (q (q (q (w 0x25644388831132 0x28b43e4838314c5 0x20840e68c6302aa 0x40e489891517da) (w 0x1f641d983710529 0x26fc0e68c6302aa 0x1dba084c8ef1086 0x85410b88190bc2)) (q (w 0x17846da410b8426 0xe6c3e28413019e 0x13d4043814f0fae 0x1d744b4873b06c6) (w 0x1c6438d867f1366 0x42429e87210e2e 0x12a42578a2d0582 0x4940e6815501aa))) (q (q (w 0xb04081810b18c6 0x393c05c81a4810f 0x3a642f840b991da 0x46c05c85e10496) (w 0x3bc04a8087163e 0x192406c85670b2e 0x21e32a802301ce 0x23744768db900a5)) (q (w 0x2e2c5104053902e 0x1c846988357151a 0xecc18a83710d56 0x178412583b5154a) (w 0x21c000811300a6 0x159c2cb80db01b2 0x39c01186490caa 0xd1c07b83b080a7))))) (q (q (q (q (w 0x295c2c38a8f13d6 0x168c6318000810f 0x2a3474c87a7104a 0x1f2c2f0824b190e) (w 0x249449186150652 0x1fc4444890511be 0x8c324808700a6 0x8e07380030caa)) (q (w 0x31841da40538d02 0x218c1d9409581b6 0x282a05cc095154a 0x30a45f040cf8006) (w 0x1f140858b5d0652 0x296c1338c550be2 0x341434b8c87149e 0x21c0678aff0bb2))) (q (q (w 0x14c011801f00e6 0x14e00182c48047 0x3664768db91bb5 0x1a04073c0230901) (w 0x3de011827081df 0x2692028c0511105 0x2112081c9a71546 0x182c06a80d30672)) (q (w 0x17dc4d3811b0206 0x2f8400b8a5b076a 0x1764682869716ba 0x341200bc05300e6) (w 0x14e00f882b149e 0x176406c80510e31 0x7c00b800100a6 0x1ca00bc76b0c8e)))) (q (q (q (w 0x3bc07b8017010e 0x2e1400bc02301ce 0xc541c6402381b6 0x21c43c8d25076a) (w 0x141443385dd10e2 0x21b432a80db10d6 0x192443d848101b6 0x2df406d80170046)) (q (w 0x230200bc0db002e 0x8e00b88cf198e 0x285c5008aa504d5 0x170c32a80d71c22) (w 0xf041e380db0b66 0x3c10488c10786 0x8c00b80130012 0x7e2ec801e8047))) (q (q (w 0x8e00b88b50046 0x22d40118481003d 0xc9403f401f802e 0x1f1439d88ee8047) (w 0x14e032894080a3 0x23ba018c0310ebd 0x8e3da89550046 0x2ff43648a2f033d)) (q (w 0x2ff416d863880ff 0x255206bc2c10c2a 0x164a06cc89715c2 0x2512073c1cf1186) (w 0x9bc12540ef841a 0x40e118824a81ef 0x92a084c2350495 0x9b4125409f813e))))))) (q (q (q (q (q (q (w 0x44e119824a821f 0x92a04ec09d0495 0x8ac125409b8136 0x45e50f824a822b) (w 0x92a08dca010495 0xa6411c412597d6 0x4d614c8b02824f 0x92a09dcc450495)) (q (w 0x319c1254141915a 0x53e65a824a8287 0x92a0abccf50495 0x281c125417b987e) (w 0x51e0a3824a82ff 0x27a20c9c3d10495 0x1ba4125419d8532 0x6966a6824a833f))) (q (q (w 0x92a0d4cd390495 0x365412541ad8552 0x6ce4c5824a8363 0x92a0dac2670495) (w 0x236c12541bb89d2 0x6fe5e6824a837b 0x92a0e0cbb30495 0x322c12541c394f6)) (q (w 0xce019824a838b 0x92a0e3cb8b0495 0x3a6412541c996a6 0x756355824a8397) (w 0x92a0eccd0f0495 0x1e4412541db8d66 0x77e6c6824a83bb 0x92a0f0c2f10495)))) (q (q (q (w 0xccc125418f831e 0x79e4f9824a83c7 0x92a0f4cc3b0495 0x1c3412541eb8b32) (w 0x7c6636824a83db 0x92a0f9ccb30495 0x320412541fd8a9e 0x80e5c7824a8403)) (q (w 0x92a103c40b0495 0x189c125421b857a 0x8a635c824a844b 0x92a0a2c1450495) (w 0x2e8c125422b8542 0x8ce612824a8463 0x92a11ac3b90495 0x11c125402f805e))) (q (q (w 0x1c614c8070808f 0x92a11cc2991c21 0x6ac125408f811e 0x25604a824a8357) (w 0x92a0bec17d0495 0x342c125423b85fa 0x8fe276824a847b 0x92a053c0a70495)) (q (w 0x4bc12540c18182 0x906643824a825f 0x92a05cc0b90495 0x3c14642439222) (w 0x1405542498012 0x2e45dc83888157 0x25640588ddf01b6 0x2c60398ddf0182))))) (q (q (q (q (w 0x1d940cb851314c5 0x17340ea87b71002 0xecc3c98371086e 0x158205cc2c10032) (w 0x1ffc1a78cbf1056 0x1fc41da83150172 0x120400f80030fc6 0x2a940e1826a8173)) (q (w 0x3060f1809b0476 0x54c6c981cb1019 0x65e44484730b96 0x32940ea87550c75) (w 0xecc614831506e2 0x3054120810b076a 0x23040cb80050486 0x120432489250c2a))) (q (q (w 0x2e406080151246 0x1e9a085c01f0162 0xca42d187cb0176 0x249430a810b120a) (w 0x2ac00a89230c92 0x2c406081970902 0x2f9a05dc01f0172 0x2e406080bb1582)) (q (w 0x2ee06780b98162 0x1dac05d80c10029 0x2e600f80b10172 0x1cd441580e10365) (w 0x6408f40bb990a 0x200a060c01f11be 0xdc470088dd14fe 0x192444180c10766)))) (q (q (q (w 0x7c05586550bc2 0x379a060c4810172 0x2e405880c1010e 0x1e68d8006810f) (w 0x7c05c808700e1 0x21940318016803f 0x276a00bc0db003e 0x5846b3401f8006)) (q (w 0xb2458f81170706 0x3e40f688550056 0x312c71c8de70582 0x13fc6d98662810f) (w 0x180c3b3875b0a8a 0x9ec625808705ee 0x5c06d86551c72 0xc5c16081b7003e))) (q (q (w 0x1143e240878d02 0x39c020809f013a 0x281417b80bb08b6 0x195406d8e391896) (w 0x268c39b8de7002e 0x21c340801712b2 0xc5c0db87370582 0xc2c00b401f803e)) (q (w 0x177c04a401f803e 0x882043c249118e 0x49c016811b1056 0x236445e83290f86) (w 0x36c32484810caa 0x23541e08009078e 0x2545b9802a812b 0x1fa404380a91196)))))) (q (q (q (q (q (w 0xf0400780131102 0xc00f83c70012 0x36c5df80168007 0x9450440038006) (w 0x191405540178006 0xde43f78b29147a 0xc453401f9002 0x2560fe8124810f)) (q (w 0x71c0a98e191b26 0x30a054c1f905be 0x144426188290042 0x35c5fe80550cde) (w 0x17c0a5807d14f2 0x1b0419080030582 0x25a436d87670d9e 0x1b743ae81850dbe))) (q (q (w 0x1e12058c3790c62 0x120205cc44d001a 0x21c13081630162 0x22ca058cbdb0c92) (w 0x2a60548249016e 0x21c6ef80bb83d2 0x2c600180170162 0x2094060cd930ae1)) (q (w 0x33e4608153038e 0x2c60c580b117b5 0x203a06dc2230561 0x3860a9822b0222) (w 0xbda073c2830d5d 0x226c42a892d1c06 0x37c343872e81f3 0x187430f80c50b0a)))) (q (q (q (w 0xf841818139048a 0x19a454e863d093a 0x1eac660806d0202 0xbfc17b805b0bba) (w 0x16c04c885480b7 0x1b0437f89690d1a 0x347c31886db0dbe 0xc842f1819502ca)) (q (w 0x1b606b848080b7 0x242c535850d0099 0x178c0e38a110f0a 0x914073404d8f9e) (w 0xd743dc827901ba 0xb0430a8bfd00aa 0x1b6c36786c10642 0x21a436e875d030a))) (q (q (w 0x1f3c02687ab0902 0x1b04190859700da 0x1a4c36d87670d9e 0x1b7c4b486dd0eba) (w 0x16c68f809910d2 0x21c130805b141a 0x2c400b864912b2 0x5943d0404d9bbe)) (q (w 0x185419485a30f8a 0x347c2ee8c5b04c2 0x2c4185895880b7 0x120432a805a80db) (w 0x1924055806d118e 0x1360c580b1009a 0x6c202dc5ed0751 0x7ec0a987751382))))) (q (q (q (q (w 0x222443e8699027a 0x238c03a406d8006 0x1d6001887d1102 0x3012058c9a31475) (w 0x2312062c3270d9e 0x1b3c38e86db0eb6 0x347c50180d78daa 0x2f6c5048c5b06d6)) (q (w 0x13413082c1010e 0xc09886550c92 0xc7c0808a7881bb 0x11bc233848881bf) (w 0xbdc26c8b510346 0x54c6c9881881cf 0x39c22d80410f8a 0x15405a40e786a2))) (q (q (w 0x3f421380d7057e 0x2ba41fb84bf01ea 0x1e8418f809314f2 0xbfc470881701ce) (w 0x1c5205ac3790582 0xbda073c1531b26 0x39c3d580df0172 0x347c05a85dd00ca)) (q (w 0x2f6c4538c5b06d6 0x195432482610582 0x178c02685970006 0x3740f48959040e) (w 0x2ec453406585fe 0xc06e806517b6 0x11f2032cddf0902 0x61a05ac6490346)))) (q (q (q (w 0x1f0c05cc12b0bba 0x195462d845b0082 0xbdc06f855102ca 0xb043248d1f016a) (w 0x13417f808704c2 0x2d6240806512b2 0x10412e809911c5 0x347c62d82c108b6)) (q (w 0x1954055864904c2 0x12040268065016a 0x1960e580e0809b 0xfea04ccc6301dd) (w 0x2944ed40b582c2 0x26205dc04d0006 0xb601681ed0396 0x312c07683291c71))) (q (q (w 0x192418b802d0592 0xb602680bb0caa 0x1f141fd8dd514dd 0x7da04cc3211a92) (w 0x38e206ec1cb02a6 0x3b40dc807d0c92 0x39e4dd8d2a81c3 0x3842e987af0f2e)) (q (w 0xbfc0768c4b01ba 0x260405a87d281c3 0x3b462580990ba6 0xc84076409981c2) (w 0xc5c4ee86550132 0xb417b80030176 0x4c015402d85fe 0x7a009c009001e)))))))) (q (q (q (q (q (w 0x305200fc7ff14a6 0x2ec001802b820e 0x66204cc04d005a 0x312c4ce827b0b46) (w 0x2d607680dd130e 0x6c460180cd0321 0x386002884b17ca 0x9ec71c8aed0591)) (q (w 0x1954625845b0c92 0x2ec04c8317016a 0x7a016c02d0156 0x1ffc53886490caa) (w 0x31200fc7e505fe 0x1b6c23f84c70856 0xde403e87b9147a 0x19244008a530c62))) (q (q (w 0x178c2cb892d0f26 0x35e204cc2c10ffe 0x1ab43588227041e 0x263401080918122) (w 0x57c0ad86c10d9e 0x1d6453783fb0db6 0x165c04c87b706ee 0xb043ed87ff0ace)) (q (w 0x142a08c948133 0x1f9400f809912a6 0xbfc3ff8a710fc6 0xb4001804d014a) (w 0x22240068c32803f 0x220c0d88c308133 0x2eb4282888702ea 0x225c444809905ee)))) (q (q (q (w 0x26600182ff11e6 0x26418c86730f7d 0x23cc32488990c2a 0xbfc444889710fa) (w 0x141465b40998006 0x22c417b8615175a 0x29617f864903ce 0xbfc05280651511)) (q (w 0x3a417b4065915e 0x1f0432481e71162 0xbfc45788a300ca 0x19600f80990006) (w 0x7b46318121137d 0x16ba052c1cb134e 0x335431886e10e3a 0x19ba05ac0a50caa))) (q (q (w 0x1d9c21580550186 0x28f426380fd0d9e 0x1f453c86db0f72 0x18c430a83790296) (w 0x1e9c4118917124a 0xb0400680a5016a 0x364c4df40a58642 0x1f401181cb02a6)) (q (w 0x1f2011c321096a 0x8c49286310932 0xbfc32480a505ee 0x242011c3210582) (w 0x1540ff8021017a 0x1b043678bfd1a6a 0x8643483fb0db6 0xc8401186490632))))) (q (q (q (q (w 0xc02685670b2e 0x19400f80990582 0x1b0436781de8047 0xde402acb670db6) (w 0x277c393409192aa 0x29740e581531d0a 0x31da048c6490122 0x255402a8a5d038e)) (q (w 0x2443eb83770c92 0x26403280231246 0x41c4514023803e 0x6c40d4875680ab) (w 0x2a40678519016e 0x158a02ac1cb00aa 0x154032c571038e 0x7c02680030046))) (q (q (w 0x18542d188868047 0x22643cd898705ee 0xbfc324892d10aa 0x326202ac8970046) (w 0x192444c89630caa 0x225c43e80550f7e 0x34b445040918006 0x22bc07c88b10f3a)) (q (w 0x40407340999512 0x29e2052c179122a 0x2a6052814b1baa 0x2a44aa80df0f65) (w 0x2a244c382f70132 0xbfc324892d10aa 0x380c6e28a9e8153 0x22845088a890f3a)))) (q (q (q (w 0x22c40f3832905ee 0x8205ac2ff0f82 0x192418c80b50642 0xb0402685670b2e) (w 0x7c01180910152 0x195406c40218006 0x1b7436789b30eba 0x19241bb83a70db6)) (q (w 0x8445780a90fae 0xc00f80230122 0x116c1eb82f6816b 0x2844489804108aa) (w 0x19244aa80b514ba 0x2a401088af0fae 0xc17f80910582 0x1dd2010c023003e))) (q (w 0x28ec3df81c703de 0x7c001887d00aa 0x261c04c40558042 0x32da048c649125a) (w 0x2443e088b10652 0x24605582ff115e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(1,1581242),(2,1761313),(3,8523359631341660733606),(6,118208171581585),(8,98967590600851),(9,1966275),(10,9664471073),(11,136354878406814),(12,6509830169),(13,326707297479799010224456539914513796038687),(14,933935),(15,614089291035625432813113106478),(16,614089291035625409169586503712),(17,614089292142466121425867956270),(18,136352328269855),(19,7084252369418885275673),(20,792357796619728951528634564640),(21,72544220187047066082730017),(22,74962256311710564147978286),(23,129204898291758),(24,1035951073960067161),(25,69823804974937087799091246),(28,131952066846832),(30,128657893703713),(31,6863013036624194723886),(32,4612095891077415190557),(33,1008911880116625441),(34,1080987614889164879),(35,9335097463416457945134),(36,557100524024707129245815791638),(37,537320987417808501891636928543),(38,129208052826167),(39,284753715345052498620337020950),(40,94909974701373114712285234),(41,2810206991017661578817176561220803868230041632),(42,614089291035625409169787904046),(44,102815948431406),(45,284760363588388554500152229914),(46,1974443),(47,41875712474317008984058252680722128928),(49,12214255649),(50,67707004099898383188475937),(51,1008911879311319073),(52,93468220284974),(53,75264524655616365983866994),(54,8264979101967637135393),(55,7708108006276379231926934898696224),(56,128657893220385),(57,1917158),(58,9187491960888700125217),(59,1080987068757426209),(60,16643981426),(62,309521584070535900715809177632),(63,5030634339530953413373386174160934),(65,5132066196709777698117437411999896),(67,15436562496),(68,1035928528602734689),(69,6510963002542203947807878729392159),(70,7505115550092362003010017387044919),(71,571984519952677749451876360238),(72,343045836691098692078948912044364626583585),(73,309514329630174497402702463008),(74,4543740129987522966229906062950433),(75,8486511185786644848673),(77,87420906364974),(78,87420772114478),(79,87420772081710),(81,8265006138415519318049),(82,343042014815641466179571823772743837876279),(83,596756922297666743738085302318),(85,704545),(86,569518309140647909460374380623),(87,1121523312889266344),(88,75263934143599132384116769),(89,9150593972439249518625),(91,93469159858222),(92,1035951622372687896),(95,74961924049639208381202478),(96,67706930164300001508982817),(99,11806208973589176360985),(100,299607786041985620508739362830),(104,1008911880251097121),(107,6389575557072351248608943141249056),(109,93468018196519),(110,1080951332280672302),(111,309519769648685224554079191065),(112,4422025862302669873608939457069089),(113,27808651527870649867673622),(114,66497856869814173953056908),(116,309521584070576445207083221021),(117,1135035759427559515),(121,1040455772025577518),(123,129205167022126),(129,100616522227758),(130,4685689742280203780257419433869343),(131,8671010151721199214625),(132,127004801294382),(135,102815813951534),(137,127005875298350),(138,127004935774254),(139,1058437182568620078),(146,7157994304219489812526),(151,7932937721840172687406),(154,569508639874070957905968783407),(157,7158115914604977733678),(159,127005874454574),(160,98967590600750),(161,716152614697680912),(162,9187518980837264793646),(163,100616723832878),(164,262473513392673069347169959951),(166,26296202859673312393682958),(167,11141210158),(168,4685689749835030899639020742246426),(169,87421443170350),(171,58639691477374792870477870),(172,6369300612286909530330409959120922),(174,131956429291584),(179,5111783787106088913445938946031648),(181,14942272559708702466054),(185,76473745654668519332560950),(189,7158151939552833560622),(190,596758131850675659621425635374),(191,1040432130646196270),(193,69823362131476081516896302),(194,208915598712892),(196,8080642278820653785222),(197,16644882552),(198,105558351028255),(199,4685796232326922408824597243158574),(201,129202348187694),(204,16107372568),(205,1884274),(206,9187564043226314096687),(207,1121523315976249390),(208,1121514516997644435),(210,1040455773166034990),(211,38884340917427581238689006064270499872),(212,127003324899374),(213,9187316318854703898670),(214,64986515114352048893673518),(216,87421510361134),(218,95118427250734),(221,851283145185796142),(222,968361341327908910),(223,127005002899502),(224,1044962122310950958),(226,5829828732562004361246),(227,873785749153128494),(228,6863013038273462165550),(229,87421711638574),(234,130870462994668978352611374),(235,864778000343892001),(236,129204227457070),(237,824250549150687278),(238,64985924732963950345469998),(240,2880342351894699312315700334559258),(242,950359589014364275),(243,623986766646901776700582248480),(245,8523206502356387684398),(248,118210050646062),(249,716158662482157614),(254,67706930164296152949047329),(256,132504104689710),(257,1053944578930163758),(260,94018043199622),(261,873796743799586950),(262,124804368777350),(264,1747451636638908488),(265,873791246241448070),(266,873793445264703622),(267,873797843311214726),(269,8523220008206661992494),(271,1121528812595069101),(274,1085476923818205230),(276,9187564043223428407342),(278,100616656593031),(279,8892371075658583056529),(280,91269196996654),(281,87421241843758),(282,1040432131384459310),(283,69822329095781459772366963),(284,127006680727599),(285,91270136602670),(286,747684409696714798),(287,127005875093550),(291,1040432131183132718),(292,1597611),(295,11409670190),(302,15436316700),(304,15436562490),(312,1794162),(333,6369444173129812637842476311650351),(346,139103321997465),(354,10604134430),(356,16107405340),(357,842273747646120104),(361,1769969634775760968),(364,819754100241612915),(368,475406757412059753390685814815),(379,14362787926),(389,16175079618),(390,7158165463545855164550),(391,1121496924475826326),(392,8597025012095827361942),(395,16107651130),(396,1135012671697158205),(403,33853944816845430664527916),(428,74960558977053760920043654),(436,1053965470993203233),(437,1135033564565086301),(453,1859771),(466,1135035759427330109),(468,284745856294081232413839851546),(475,1135039062123225181),(478,824246153520488512),(494,116561924391106),(500,194620672491619),(504,117661167575174),(505,69521278376613707965841523),(509,299616248522722925113529073690),(514,1008911880251637793),(515,95118293082248),(522,12175328513094859710474),(558,132505983983810),(568,136904701403248),(573,1044962120432017454),(574,1121522766153703624),(576,1925234),(582,8892375600152152965314),(595,4237577169921693101025309759306218522854637574),(603,12618009843414642122777),(613,1121515618656944322),(621,1121520016837673154),(623,1121515617918664857),(624,114852565094406982325723196),(652,1008911879848984609),(662,1139532215182966941),(672,16175128777),(680,15436283928),(682,15705333875),(687,1117021365481447511),(689,1008911880117485601),(690,9298280537015279353971),(696,1008911880117420065),(699,132506654924967),(706,13282160193960348811304),(711,9298280541962477576307),(714,9150666051479267647654),(721,36574286205931623916429337),(731,1121530463808970936),(749,1035948325248360595),(757,1121530462734835865),(769,13651113095329869389874),(771,9150287701274698194977),(772,1121514517198987417),(784,1008911880251703329),(791,249111617477254935836288426313509052342298),(792,96718677800160054364004384),(799,13873000950870357991480),(803,2072690),(809,1532018),(831,3547451),(832,1966314),(843,16644915320),(861,873791796601307182),(864,3383607),(866,16926990841650492131688462),(868,3547447),(871,3383611),(875,14020088512500852293692),(881,3547457),(890,3187019),(894,7158160953350030549130),(897,284755528881373903497283764246),(898,3514711),(910,3514721),(913,1080944184179867760),(925,11585118278274758623261),(927,3416435),(932,98968060395688),(939,7158106903557298151558),(940,11806208973589243494429),(942,3416445),(943,1008923974476439630),(949,15705309280),(970,684627416971264024),(980,48060594305462168882036760),(988,37783211994006760236449824),(1007,6863013045421898522739),(1026,4243165518152600313935),(1031,864771402066083904),(1036,80273610948686),(1042,1008886590141939808),(1056,846825948315481241548315213846),(1061,702645114417717281),(1063,864778000343957537),(1066,123709488119965),(1076,11806461178467179749408),(1103,75264524660127665011499202),(1107,15436611648),(1137,136904298741917),(1144,931005870987166365753912754266),(1146,58639691477374793608675442),(1174,123708078530713),(1175,98967590625448),(1182,16644530296),(1192,1008911879848075288),(1193,123705662578718),(1196,1966310),(1197,8523269561548874702986),(1204,3449209),(1205,100615985438855),(1219,15101288605),(1222,11437526296992653131814),(1224,11806479192865622130736),(1233,16711950489),(1234,118208171548814),(1240,309520072249192106574746091552),(1241,3383643),(1242,29319845736440270149648410),(1244,3416379),(1249,11843201539279130247199),(1250,2810167),(1258,284752808613717738307371589657),(1261,16107421726),(1262,16107700288),(1264,102815008759955),(1269,9187564043223227007144),(1270,14430003350),(1276,309520072913274905323253260317),(1279,16980517069),(1284,15436333086),(1285,15704768542),(1287,864793938631483456),(1288,123709756555417),(1289,12885426223),(1293,15705047104),(1300,101167351980179),(1302,1135030266030686301),(1307,9150296712870456139806),(1308,139103322169538),(1310,37783211921949166198521888),(1321,9298275992726473170974),(1326,1116976274834137143),(1337,1116999922856960055),(1343,1135043453391888462),(1344,1693481561116835896),(1345,8523233532200489115763),(1347,1396207697464320022),(1348,1116998272919207993),(1355,1116998273120706712),(1359,113643639274792352479641625),(1363,1855551773201891388),(1366,1117016417008984216),(1367,6863013045421294633075),(1376,16712081639),(1378,2535585955985303143781221217329166),(1391,1085494518957400233),(1407,15704997946),(1411,1121530463808970968),(1414,1121523315305160857),(1421,37783211921946417352228890),(1424,4543789635498434097596882393235481),(1427,131956429242426),(1429,716158662482223246),(1441,2535585955985303265378411156332566),(1448,972895731106177177),(1453,1085494518957662409),(1454,16913350780),(1455,120407194837142),(1459,11806479192865622130720),(1460,11806479192865622065184),(1467,100615985504398),(1470,15704965174),(1473,123157517303862),(1475,16107618358),(1483,11806208973589042167833),(1491,15436529718),(1503,15100985398),(1504,916113412467674390415538610231),(1517,15436873824),(1519,67705232969259177191153689),(1520,15705260122),(1521,1035946125889290374),(1523,16107962512),(1532,968382784086392978),(1534,11437499272096421175334),(1535,1445686270402904102),(1539,37783396497499936803749944),(1541,87421711663243),(1546,16107962464),(1559,284755528881373903497283764250),(1563,810742502202261534),(1571,123158188392512),(1573,16107913306),(1574,1040455773099180166),(1575,37783212025546253091168285),(1577,100616455315603),(1578,16980517037),(1581,15436824666),(1585,118208171581587),(1597,56826413423925238221193367),(1609,9335174027362191507637),(1611,66497856833785376934101137),(1613,11141234734),(1621,136354475409528),(1641,1008911880251736097),(1645,100615985537171),(1648,8043428983966091452445),(1654,11409866798),(1657,100615985512601),(1661,1080950778497605665),(1664,127005942538286),(1675,1085496718383669419),(1677,124806650757288),(1679,16913318012),(1682,9150404784419448447030),(1684,1008893183251431441),(1690,11437499272096421175318),(1700,864776895597092923),(1706,3394610780561505247258),(1709,1916975),(1725,15033172015),(1733,9150449851754554531870),(1740,1040455773099180175),(1741,15705071695),(1742,87421711687819),(1746,1917123),(1752,15385102504420222361626),(1756,1135026959375114318),(1761,15827824379233628250182),(1775,1884207),(1778,136905372786883),(1779,1966127),(1781,12987070831177367224352),(1782,128653061644312),(1783,15704719384),(1791,12482723887),(1792,981870485908709403),(1794,1121528813870317752),(1795,15571148995),(1799,6752323568832181616776),(1803,12214255663),(1807,1044962122311065646),(1809,139103322177693),(1815,1139547611097522381),(1820,16913399932),(1828,9150296712868308394014),(1831,1116976276981882958),(1845,1794095),(1851,284753715345052498618726211606),(1858,9150301219222755262584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4040e682330f51 0x23c204cc1cb01e2 0x2a2405286151782 0xf9c0b540a585fe) (w 0xfa447689130e56 0x2340528159040a 0x26e439f874b1082 0x1b1c36186c10e0a)) (q (w 0x2a244c380991a6a 0x2362cb82ff125a 0x2963ec81ef0f1d 0xf72054cce10f91) (w 0x2ab42a285410a2e 0x1d1205ac00501c2 0x2a41908bc103aa 0x28440e38607014a))) (q (q (w 0x2440468319016a 0x1405580550c92 0xbfc00f80230042 0xb4001804d0ace) (w 0xde42c18c06803f 0x23642da8e070c2a 0x220446a86490b66 0xf0c1248a731136)) (q (w 0xc026801f078e 0x8600189dc803f 0x1b2433f829b1321 0x7a011c3790dc6) (w 0x2632016c0031426 0x1b04367835d0546 0xa447786db06f2 0xb042f082ff0006)))) (q (q (q (w 0x220c32488ed003e 0xa600f85e1005a 0x237a016cdff003d 0x7c2f080d1020e) (w 0x156001804d0052 0x23bc54f80230ea9 0x2361908a110f42 0x8c3a2860311b9)) (q (w 0xc8404688ef0c2a 0x178416080ab1426 0xb42f088ed0c92 0x7c001802900aa) (w 0x13417f801f0472 0x2714182401f8902 0xa603680a28047 0xb8400d816900b5))) (q (q (w 0x38e44ee89db076e 0x165c0018c4b182a 0x2ffa00dc649164e 0xc7c64d83a70446) (w 0x2f9c0de809b0332 0xb040f38e3906f2 0x66406e82c8805b 0x116c71c804101be)) (q (w 0xb417b815d1896 0xc593801b0582 0x305200dc64905fe 0x6c015802119f6) (w 0x379c32a804d0006 0x6e026801f1582 0x3814586834913d5 0xa2015cde509be))))) (q (q (q (q (w 0x11445a40298006 0x6c004800f005b 0x14342f38aa6808b 0x1443e283a90d9e) (w 0xde416085d31c02 0xbdc268806e80a3 0x1b3c22d86db0eb6 0x1f4c286873b0082)) (q (w 0x312c71c88e300a2 0x195418b82c105fe 0x6c3248021008a 0x19242b24021803e) (w 0x1342c38de5113e 0x8600d8021003e 0x276c2a38de70095 0xbfc03a86551896))) (q (q (w 0x116010801f0036 0x21f4058888111c5 0x24016404b8006 0x10416481cb11c6) (w 0x19546258e3908b6 0x11402582c10156 0x7c324801b0042 0x227c2b240099bce)) (q (w 0x6c0048de50b0e 0x1204026801f0c92 0x1eb406387d08013 0xc0128a528037) (w 0x860048680803f 0x26c0fe80c10a31 0x3c45438c9a805b 0x106001802d03a2)))) (q (q (q (w 0x11600480031435 0x282a025c00915fd 0x1360048003004a 0x502028c00900e5) (w 0x72c4d2817b0426 0x38041fd405598c6 0x16e0d385d91a92 0x63c4f6864b00aa)) (q (w 0x8462a8003034a 0x15619080090aaa 0x3154101822300fd 0xc8402580090042) (w 0x1b6004855f008a 0x5bc07289ff0101 0x7cc006852d042e 0x6c2ec8d48801b))) (q (q (w 0x1b6c1d38371001a 0x4545fe81410d82 0x315400182030446 0x27b40108b5b034a) (w 0x1540048555031e 0xbfc190806d05ee 0x144026804b008a 0x15c2006c0090d2e)) (q (w 0x4cc00781cb038e 0x33464d80351032 0xb40e881cf0bb2 0x1340068005007a) (w 0x3600482ff0006 0x2f8417b8099009d 0x388c4c38a39095e 0x3e6d282ff125a)))))) (q (q (q (q (q (w 0xc84004800300b5 0x24190800f0c96 0x114025800d009a 0x2d200dc0090d2e) (w 0x1cc190800f056a 0x13400d8da50d2e 0x2417f804b001a 0x363238021008a)) (q (w 0x3600680091ab5 0x18a45fe83150b6d 0x67c2be89eb0446 0x3e2c38c550aaa) (w 0x1e6c0808023096d 0x370c3d2401b9112 0x6c00789d50d8e 0x324c2e284cb05ee))) (q (q (w 0xc541a4864b091a 0x2c1c2db84af0802 0x88c1ef89eb0c52 0x15f40ce857b0382) (w 0x315400482ff0aaa 0x342c385e308e2 0x3e02886470042 0x38bc26d802b0105)) (q (w 0x3c02884710b0e 0x31542f182ff0006 0x2ca006c00d0042 0xc8452e8a73038e) (w 0x24b40eb400f8082 0x3e001800e8037 0x88c34b863f0af9 0x1b7c360896917fa)))) (q (q (q (w 0x15540288b670db6 0xc8434b40238012 0x345ae80090046 0x8e02580450012) (w 0x6400a81c70f39 0x5644d87e51146 0x36004800d16b9 0x73c36181551b61)) (q (w 0xde4505800f005a 0x1c40148015001a 0xc01280090046 0x166c21d84148033) (w 0x1bd427984f100ae 0x109c5a8821108aa 0x199425784bd0986 0x9c45f085051bd6))) (q (q (w 0x393a011c379030a 0xae34b84c51bda 0xd6049827117c1 0x1d7438e80230056) (w 0x1b6c36e86e11366 0x1dac34b83210c62 0x157c19080348047 0x8c17b876b0d2e)) (q (w 0x114025800d009a 0x6600c800905fe 0x96c60580690ae1 0x3341b081091032) (w 0x7444dc81551936 0x3c01686c3039e 0xa400a85d906f2 0x1c401e800d1416))))) (q (q (q (q (w 0x9402880090032 0x7d43d0400d8006 0xc2c010400f8ef6 0x2b04004800d1b4a) (w 0x1f2a004c02100a2 0x3628c88251b3a 0x77200ac009170d 0xfcc09685db0312)) (q (w 0x4bc0968aaf0226 0x27c04e820a8033 0x62010c23f048e 0x27c39140238bb6) (w 0xa601c814f1936 0x8ca015c129007d 0x72c1ac802d8252 0x944ed403599b6))) (q (q (w 0x41447740398006 0x174c324865511ba 0x4fc340831713b6 0x243a01ec959002a) (w 0x192432a894f020a 0xf444987fb0d02 0xf64ac8015027e 0x64092820d1b31)) (q (w 0x44c3ef8cdb0396 0x38040918150807f 0x45c01f88191a92 0x174c2408655005e) (w 0xf40018681062e 0x256400a813f0226 0xf400a81130052 0x385a00acde712b2)))) (q (q (q (w 0x4c00a40298012 0x336c6ce8358802b 0x379c089823a805f 0x18c4ac8039007b) (w 0x8201fc009002a 0xd4629884b0232 0xfc6f38113027e 0x54031803912b2)) (q (w 0x268c42740398012 0x1dc00a403f91c6 0xe4001803f0006 0x184186403f802a) (w 0xd0c6798b771452 0xef40fc800c8083 0x25442b1819519b6 0x4d2006c96b0082))) (q (q (w 0x2ddc0ab88f512b6 0x33cc0b883430232 0x342b8851919b6 0x3600480630006) (w 0x24031803d12b1 0x3201ec015007e 0x5401c803f11c6 0x212c013879c808b)) (q (w 0x3401e89a3008a 0x540018039007e 0x76c11840138026 0x101c1168c36802b) (w 0x22401d811d1c1e 0x1f843ff892d0fe2 0x9e0048003004a 0x1ec06980cb035d))))))) (q (q (q (q (q (q (w 0x24bc14581ad038a 0x29c64d814f066a 0x1ffc0ed8d0119da 0xc01287e1045e) (w 0x1fac2f080130012 0x94013892d0fe2 0x9416240278006 0x2002013c0270006)) (q (w 0x28dc101807d0c92 0x44c05f87f1152e 0x1f8c3ff830b1a02 0x943f087e51c92) (w 0x178400980090006 0x943f58027002e 0x24b469440278006 0x94013876d0fd6))) (q (q (w 0x23c32340398006 0x1f8c5b38801047a 0x1f8408980030fca 0x83c2c2403b8012) (w 0x131c16983270e5e 0x142431c87b90a16 0x1fbc1bc86d700fa 0x192432a8801003e)) (q (w 0x1ffc2f18a0b0bb2 0x1fac3f287f30fc6 0x4c00180250ace 0x1b7c3ae8969058a) (w 0x1e4c01d801f8dba 0x9c3f280391c92 0x17840018025002e 0x9e00180250fd6)))) (q (q (q (w 0x1fc200ac0150111 0x5f200ac01512a6 0x4c1628a0b0392 0xc01287e1002e) (w 0x7c3ac40398012 0x5c01c8e490f26 0x9c3db87e50fc6 0x1fac2f08003004a)) (q (w 0x101200bc003004a 0x1ffc00a801b8036 0x2400180250fc2 0xc2c3104015802e) (w 0x2fa00fc0130006 0x5400d8013014e 0xc01287e1003e 0x178400b80050012))) (q (q (w 0x5600180250fd6 0x18ba00bc009174d 0xde422d816901e2 0x316c1b580011686) (w 0x192432a86091a3e 0x9845ed80170902 0x200dc08700e6 0x18243098c5b13f2)) (q (w 0x19242f58d1f0caa 0x1cc05c80170902 0x4dc00a801b010e 0x238419581488037) (w 0x2e5c5b38b6906c2 0x5a404580d71aaa 0xde462d836b158a 0x12043248d1f0caa))))) (q (q (q (q (w 0x9842a88bdb0b2e 0x6c00a808700e6 0x19242c7847c803f 0x4c26880730902) (w 0x39da012c01f002a 0x195462d845b0092 0x9842a8848101f6 0x6c012800100e6)) (q (w 0x6e5048ddf003e 0x2bfc00fc1d91a35 0x387c11481130356 0x4c2c3800910be) (w 0xc09f8860804b 0x11c0b940278012 0x4c2c380090006 0x6ac00f85548073))) (q (q (w 0x59c70f82290226 0x2401280270072 0x284a00fc0130b0e 0x2b0400940258006) (w 0x25a00dc01b002a 0xc00d818d0616 0x4c5608a090026 0x17c5ed4015802a)) (q (w 0x192400dca2d114e 0x82459581d30302 0x2dc00181930dfa 0x26c64d80170206) (w 0x1d5c0d84039802a 0xe601c80728077 0x97201ec0091705 0x62c5ed8d1f01d2)))) (q (q (q (w 0x8c5af800104c2 0x209201fc03d0232 0x54c66d8e850112 0x6c08c81f319e6) (w 0x6e01e8003007e 0x15441bc86151641 0x229c130818b1a3e 0x6c01e80230006)) (q (w 0x2f6c1b5805e8037 0xc324801b114e 0x377c03980150072 0x44c32a8b7c8037) (w 0x2400a809b1936 0xcc62980188047 0x44c32a80338aaa 0x6c00a8023007a))) (q (q (w 0x141c0b081e08047 0x1e643de84c506ee 0x217c436887910d6 0x6a401d8c9b0226) (w 0x2405b809b038e 0x2b7a01cc027002a 0x440a3858b1a2e 0x45c1ac8123046a)) (q (w 0x54541801303b2 0xf408980330226 0x6c00a80230072 0x8a014c0290047) (w 0xa744d840339cd6 0x38046dc8d491636 0x220c53f88ef11ba 0x946ad85e10c92)))))) (q (q (q (q (q (w 0xbc01980230006 0x5400d80291506 0x26c200dc0231af6 0x23743bd83790566) (w 0x19244418a7f11de 0xc6ad8a130bc2 0x35ec00d80330046 0x6e009830b0046)) (q (w 0x8e0018027114d 0x50c49681f50f29 0x72c0928095101e 0x18c016800319b6) (w 0x192014c0150012 0xa601480150006 0xb600d80130616 0x36745ef4025804a))) (q (q (w 0xce28c895112d6 0x6c031823706b1 0x5c46ef80150012 0xc019811919e6) (w 0x18c016801519b6 0xce01280090036 0x3a01ccddf0059 0xe4541802f0bc2)) (q (w 0xcc4968025002a 0xb4004801b00c6 0x195462788dc801f 0x220c3e28a7f11de) (w 0x2ac6ad85e10c92 0x3e007802d0036 0x4200dc01f002d 0x2f8c0d08467043e)))) (q (q (q (w 0x6ac00f812d0032 0x238c006801b0056 0x4600a800f0026 0x3fc371875d094d) (w 0x205c47080bd02da 0x26d438187210e32 0xc422d853d100a 0xde42a880110002)) (q (w 0xdac68f8c5b0082 0x1cc32486550056 0x2f6c0118261002e 0x54471800d003e) (w 0x2b046ef4011801e 0x46008800f0026 0x5e00480630035 0x380446e80d706bd))) (q (q (w 0x192432a8a2d11de 0x237c44e8d4900e6 0x14a00dc0031106 0x17742ec86490caa) (w 0xaec00d85e300e6 0x5140068119061e 0x4400b80131346 0x5145ed8015001e)) (q (w 0x5400780171346 0x2f8c06a81cc8037 0x66015812d0032 0x28b47008c2f11b9) (w 0x1d7c03986490caa 0x14dc00c80011106 0x2b44a04023802e 0xc42ee86490caa))))) (q (q (q (q (w 0x64000802300e6 0x4400b8537001a 0x2f6c00d800f002a 0x4ea006c0130616) (w 0x8a4002800718a6 0x6ac006801f0226 0x3c00a8013002e 0x4c0078ac11bbe)) (q (w 0x544b5802e800b 0x36002819a800f 0x24002848116f9 0x460028270801f) (w 0xc44e85e1004d 0x7401a4017801a 0x6600a8005001e 0x25a423d84bb1501))) (q (q (w 0x1b7c1f88def0002 0xe9c0948119025a 0x86c18a802100f2 0x5c24085411a02) (w 0x1432380190632 0x540078013001a 0x6002801d0006 0x18c001800700cd)) (q (w 0x10c00080290012 0xc2c00080030052 0x4ec05740018026 0x340410d81130682) (w 0x1204008806b001a 0x4c0008005002a 0x6002801d001e 0xf1c07985dd118d)))) (q (q (q (w 0x22d400488650782 0x445a85e10002 0x2001c6590003 0x195c000400585a2) (w 0x2607b8000800f 0x2006c36d0001 0x1934000400f82ee 0x4e1b780008023)) (q (w 0x200ac6530001 0x43c000401780b2 0x6e1b280008033 0x200ec9e10001) (w 0x2fe4000401f941e 0x8e63d80008043 0x2012c2cb0001 0x6ec00040278716))) (q (q (w 0xae18880008053 0x2016c93d0001 0x60c000402f83e2 0x610080008063) (w 0x1a02019c00700e5 0xe602e8035800e 0x1b5a01dc9c3074d 0x1d745f08b5d01d6)) (q (w 0xf650d88690dba 0x1dac5f084e116b9 0x286c43486dd0eba 0xe9401e403f96fa) (w 0x418583688083 0x215401e8b7c8087 0x434b8371007e 0x7c28680e2807b)))))))) (q (q (q (q (q (w 0xc45887c11142 0xec04280da803f 0x43400f83210192 0x1ef469289f8803f) (w 0x7c430887b10d6 0x143451e401f8006 0x1fbc4008a530f6e 0x1a5a01dc7e51b16)) (q (w 0xbdc014803b003e 0xc1b88001007a 0xd40df80110026 0x4e00380390066) (w 0x325a00fc0010069 0x93c25480a108ba 0x1d24011800b0196 0xcc0df82d903ca))) (q (q (w 0x8407886c48017 0x861278225010a 0x1a46238b830642 0x2efc54480208047) (w 0x8c6554021925a 0x85c50580690042 0x6c15d800b000a 0xcc01c801f034a)) (q (w 0xd400385550026 0x2df40208696800b 0xc00880051436 0x532002c007003e) (w 0x214127400b8642 0x2df408683210d8a 0xbdc34b8a1b1416 0x4c15d801f000a)))) (q (q (q (w 0x1c02180070072 0x34002c015006a 0x33406a84ac801b 0xcc35d8ced0aee) (w 0x286c0058a0a8027 0x2df400982f70002 0x93c1118085005a 0xd4006800519da)) (q (w 0x3c35d400b800e 0xd4000830b19a6 0x600680050016 0x9c08985951a01) (w 0x3132002c0330002 0x940158037035a 0x155456f857d01e6 0x44c00480170032))) (q (q (w 0x33b40198001000a 0x5401980010226 0x1656080328003 0x37ba000c001006a) (w 0x2f8430a85a3003a 0x1c0018b7d16ba 0xbc016801105ee 0x6d400281eb042a)) (q (w 0xcc018821d0432 0x5401a8001005e 0x1c2aa8d988007 0xbc018801702fe) (w 0xcc00181130002 0x1c6ad4001802a 0x1c6cd40018002 0x1116a))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h88 h95 h103 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3980,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z296 u66 66),Z4052,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1082 18),(R u34 Z2135 34),Z3341⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3718⟩,⟨Z657,Z1509,(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z2989⟩,⟨⟨(R Z348 u103 103),Z4069,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u55 Z1139 55),(R (R Z2196 u47 47) u59 59),Z3467⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,Z1401,Z2364,Z3764⟩,⟨Z703,Z1551,Z2710,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z184,Z4019,Z184,Z184⟩,(R u18 Z971 18),(R u55 (R u40 Z1968 40) 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4086,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2239,Z3572⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,Z1429,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3837⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u65 Z1689 65) 98),Z2782,Z3946⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4035,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,Z2086,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z486,(R Z4106 u103 103),Z486,Z486⟩,(R u18 Z1297 18),Z2266,Z3618⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3876⟩,⟨Z784,Z1751,(R u63 (R u55 Z2826 55) 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z2948⟩,⟨⟨Z308,Z4056,Z308,Z308⟩,(R u18 Z1095 18),(R u98 Z2151 98),Z3417⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,Z1369,Z2335,Z3733⟩,⟨Z663,Z1516,Z2679,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,Z948,(R u40 (R u34 Z1918 34) 40),Z3004⟩,⟨⟨Z380,Z4074,Z380,Z380⟩,Z1167,(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨⟨Z555,Z4144,Z555,Z555⟩,Z1407,Z2370,Z3771⟩,⟨Z714,(R (R Z1630 u31 31) u64 64),(R u125 Z2731 125),Z3933⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,(R u18 Z983 18),(R u40 Z2016 40),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,Z2250,Z3579⟩,⟨⟨Z611,Z4161,Z611,Z611⟩,Z1436,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3854⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1719 34),Z2795,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1053,Z2102,(R u125 Z3212 125)⟩,⟨⟨Z498,(R Z4110 u103 103),Z498,Z498⟩,Z1311,Z2273,Z3633⟩,⟨Z634,(R u125 Z1491 125),(R u55 Z2595 55),Z3895⟩,⟨Z788,Z1769,(R u55 (R u40 Z2865 40) 55),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R Z900 u2 2) 18),Z1866,(R Z2962 u123 123)⟩,⟨⟨Z320,Z4060,Z320,Z320⟩,(R u82 Z1119 82),(R u98 Z2158 98),Z3439⟩,⟨⟨Z539,Z4130,Z539,Z539⟩,(R (R Z1392 u95 95) u123 123),Z2343,Z3741⟩,⟨Z669,Z1532,Z2691,Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4009,(R u65 Z126 65),(R u65 Z126 65)⟩,Z960,(R u98 Z1937 98),Z3017⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4078,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R (R Z1181 u95 95) u119 119),Z2224,Z3524⟩,⟨⟨Z559,Z4149,Z559,Z559⟩,Z1420,Z2376,Z3799⟩,⟨(R Z719 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u125 Z2744 125),Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4027,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1000 82),(R u40 Z2031 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4098,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,Z2255,Z3591⟩,⟨⟨(R Z616 u80 80),Z4165,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1440,Z2537,Z3861⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1732 98),(R u63 (R u55 Z2811 55) 63),Z3956⟩⟩,⟨⟨⟨Z275,Z4044,Z275,Z275⟩,Z1065,Z2112,Z3321⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u82 Z1323 82),(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨Z646,Z1500,(R u55 Z2606 55),Z3900⟩,⟨Z792,(R Z1794 u103 103),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3994 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z906 82),(R Z1901 u103 103),Z2969⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,Z1129,Z2174,Z3460⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,Z1397,Z2357,Z3759⟩,⟨Z675,Z1540,(R u55 Z2701 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,Z964,(R Z1955 u104 104),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4082,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1205,Z2231,Z3559⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,Z1425,Z2448,Z3817⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1663 1) 34),Z2762,Z3942⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1021 u88 88),Z2070,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,Z1285,Z2259,Z3613⟩,⟨Z622,Z1446,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z780,(R u98 Z1739 98),(R u63 (R u55 Z2820 55) 63),Z3960⟩⟩,⟨⟨⟨Z282,Z4048,Z282,Z282⟩,Z1074,(R u34 Z2122 34),Z3331⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R u82 Z1331 82),Z2309,Z3691⟩,⟨Z651,Z1504,Z2636,Z3905⟩,⟨Z796,(R u40 (R u34 Z1811 34) 40),(R (R (R Z2911 u88 88) u104 104) u128 128),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z298 u66 66),(R Z4053 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u34 Z2137 34),Z3375⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3719⟩,⟨Z658,Z1510,Z2647,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u34 Z1911 34),Z2991⟩,⟨⟨(R Z349 u103 103),Z4070,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u55 Z1142 55),Z2200,Z3488⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,Z1403,Z2367,Z3765⟩,⟨Z704,Z1606,(R u55 Z2712 55),Z3929⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u18 Z972 18),(R u55 Z1970 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4090,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,Z2240,Z3574⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,Z1430,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3840⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2783,Z3948⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1046,Z2091,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z489,(R Z4107 u103 103),Z489,Z489⟩,(R u18 Z1299 18),Z2267,Z3619⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3878⟩,⟨Z785,Z1754,Z2859,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3985,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R u125 Z2955 125)⟩,⟨⟨Z309,Z4057,Z309,Z309⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3432⟩,⟨⟨Z530,Z4127,Z530,Z530⟩,Z1375,Z2337,Z3735⟩,⟨Z664,Z1527,Z2680,Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,(R u34 Z1922 34),Z3007⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4075,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨⟨Z556,Z4145,Z556,Z556⟩,Z1411,Z2371,Z3773⟩,⟨Z715,(R (R Z1631 u31 31) u64 64),Z2733,Z3934⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4024,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z985 18),(R u40 Z2019 40),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,Z2252,Z3582⟩,⟨⟨(R Z612 u80 80),Z4162,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1437,Z2488,Z3858⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 (R Z1729 u2 2) 34),Z2801,Z3952⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z2103,(R Z3229 u128 128)⟩,⟨⟨Z504,(R Z4111 u103 103),Z504,Z504⟩,(R u82 Z1316 82),Z2275,Z3635⟩,⟨Z637,(R u125 Z1492 125),Z2598,Z3896⟩,⟨Z789,Z1780,(R u55 Z2866 55),(R Z3969 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z901 82),Z1867,Z2965⟩,⟨⟨Z328,Z4061,Z328,Z328⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3452⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R (R Z1393 u95 95) u123 123),Z2345,Z3745⟩,⟨Z670,Z1534,Z2697,Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,Z961,(R u98 Z1948 98),Z3071⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4079 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1190,Z2228,Z3525⟩,⟨⟨Z562,Z4150,Z562,Z562⟩,Z1421,Z2378,Z3813⟩,⟨(R Z720 u80 80),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R Z2749 u119 119),Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u40 Z2034 40),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4099,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1273,Z2256,Z3593⟩,⟨⟨(R Z617 u80 80),Z4166,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1441,Z2538,Z3863⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R u63 (R u55 Z2814 55) 63),Z3957⟩⟩,⟨⟨⟨Z276,Z4045,Z276,Z276⟩,Z1070,Z2114,Z3325⟩,⟨⟨Z513,Z4115,Z513,Z513⟩,(R u82 Z1325 82),(R (R Z2299 u47 47) u61 61),Z3651⟩,⟨Z647,Z1501,Z2623,Z3901⟩,⟨Z793,(R Z1795 u103 103),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z907 82),(R Z1904 u103 103),Z2971⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,Z1130,(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,Z1398,Z2358,Z3760⟩,⟨Z694,Z1541,(R u55 Z2703 55),Z3924⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,Z966,(R u55 (R u40 Z1961 40) 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,Z2233,Z3560⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,Z1426,(R u40 Z2453 40),Z3823⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),Z2773,Z3943⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,Z2076,(R u125 Z3175 125)⟩,⟨⟨Z460,(R Z4103 u103 103),Z460,Z460⟩,Z1286,Z2261,Z3614⟩,⟨Z624,Z1447,(R u34 (R u18 Z2560 18) 34),Z3873⟩,⟨Z781,(R u98 Z1742 98),(R u63 (R u55 Z2821 55) 63),Z3961⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1075,(R u34 Z2125 34),Z3333⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u82 Z1332 82),(R u125 Z2321 125),Z3697⟩,⟨Z652,Z1506,(R (R Z2641 u119 119) u123 123),(R Z3906 u103 103)⟩,⟨Z797,(R u40 (R u34 Z1812 34) 40),Z2912,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z300,Z4054,Z300,Z300⟩,(R u18 Z1089 18),(R u98 Z2145 98),Z3412⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3722⟩,⟨Z659,Z1513,Z2670,Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,(R u40 (R u34 Z1916 34) 40),Z2992⟩,⟨⟨(R Z352 u103 103),Z4072,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u55 Z1145 55),Z2211,Z3489⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,Z1404,Z2368,Z3767⟩,⟨Z705,(R (R Z1628 u31 31) u64 64),(R u55 Z2713 55),Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z974 18),(R u55 Z1974 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,Z2242,Z3575⟩,⟨⟨Z606,Z4159,Z606,Z606⟩,Z1432,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3841⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2793,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4037,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z2093,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z491,(R Z4108 u103 103),Z491,Z491⟩,(R u18 Z1303 18),Z2268,Z3620⟩,⟨Z632,(R u125 Z1480 125),(R u98 (R u82 Z2587 82) 98),Z3879⟩,⟨Z786,Z1763,(R u55 (R u40 Z2862 40) 55),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1850 u104 104),(R u125 Z2956 125)⟩,⟨⟨Z310,Z4058,Z310,Z310⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3434⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3737⟩,⟨Z667,Z1528,Z2682,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,(R u34 Z1924 34),Z3015⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4076,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,Z1412,Z2374,Z3774⟩,⟨Z716,(R (R (R Z1653 u80 80) u88 88) u95 95),(R u125 Z2735 125),Z3935⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4025,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z998 82),(R u40 Z2020 40),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,Z2253,Z3585⟩,⟨⟨(R Z613 u80 80),Z4163,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1438,Z2511,Z3859⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1730 98),Z2804,Z3954⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,Z1063,Z2106,Z3317⟩,⟨⟨(R Z509 u66 66),(R Z4112 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),Z2283,Z3637⟩,⟨Z638,(R u125 Z1493 125),(R u55 Z2600 55),Z3897⟩,⟨Z790,Z1781,(R u55 (R u40 Z2869 40) 55),Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3992,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z902 82),Z1875,Z2966⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,(R u82 Z1121 82),(R u98 Z2161 98),Z3456⟩,⟨⟨Z542,Z4132,Z542,Z542⟩,Z1394,Z2351,Z3756⟩,⟨Z671,Z1538,Z2699,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,(R u98 Z1949 98),Z3087⟩,⟨⟨Z406,(R Z4080 u103 103),Z406,Z406⟩,Z1191,Z2229,Z3546⟩,⟨⟨Z564,Z4151,Z564,Z564⟩,Z1423,Z2379,Z3814⟩,⟨(R Z721 u80 80),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z2753,Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),Z2064,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4100,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,Z2257,Z3595⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1442,Z2539,Z3864⟩,⟨Z778,(R u98 Z1736 98),(R u63 (R u55 Z2815 55) 63),Z3958⟩⟩,⟨⟨⟨Z277,Z4046,Z277,Z277⟩,Z1071,Z2115,Z3327⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,(R u82 Z1328 82),(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z648,Z1502,Z2624,Z3902⟩,⟨Z794,(R u40 (R u34 Z1800 34) 40),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),Z1905,Z2977⟩,⟨⟨Z340,(R Z4067 u103 103),Z340,Z340⟩,(R u55 Z1133 55),(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,Z1399,Z2359,Z3762⟩,⟨Z695,Z1542,(R u55 Z2704 55),Z3925⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,Z967,(R u55 (R u40 Z1964 40) 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,Z2235,Z3561⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,Z1427,(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z725,(R u34 (R u1 Z1668 1) 34),Z2776,Z3944⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1025,Z2080,Z3177⟩,⟨⟨Z471,(R Z4104 u103 103),Z471,Z471⟩,Z1288,Z2262,Z3615⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3874⟩,⟨Z782,(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2823 55) 63),Z3962⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,(R u18 Z1077 18),(R u34 Z2126 34),Z3337⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R u82 Z1334 82),(R Z2324 u111 111),Z3706⟩,⟨Z653,Z1507,(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨Z830,(R u34 Z1813 34),Z2922,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R u125 Z2944 125)⟩,⟨⟨Z302,Z4055,Z302,Z302⟩,(R u18 Z1094 18),(R u98 Z2148 98),Z3413⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3724⟩,⟨Z660,Z1515,Z2678,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,Z940,(R u40 (R u34 Z1917 34) 40),Z2995⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,(R u55 Z1148 55),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,Z1406,Z2369,Z3769⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),(R u55 Z2716 55),Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4022 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z981 18),(R u40 Z2013 40),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,Z2243,Z3578⟩,⟨⟨Z607,Z4160,Z607,Z607⟩,Z1433,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3849⟩,⟨Z761,(R u98 (R u65 Z1695 65) 98),Z2794,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4038 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,Z2094,(R u125 Z3211 125)⟩,⟨⟨Z497,(R Z4109 u103 103),Z497,Z497⟩,(R u18 Z1308 18),Z2269,Z3632⟩,⟨Z633,(R u125 Z1482 125),Z2594,Z3881⟩,⟨Z787,Z1764,(R u55 Z2863 55),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3988,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z890 18),Z1854,(R u125 Z2957 125)⟩,⟨⟨Z315,Z4059,Z315,Z315⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3437⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3739⟩,⟨Z668,Z1529,Z2690,Z3917⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u98 Z1936 98),Z3016⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4077,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2223,Z3521⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,Z1413,Z2375,Z3794⟩,⟨(R Z718 u80 80),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2736,Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),(R u40 Z2021 40),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2254,Z3589⟩,⟨⟨(R Z614 u80 80),Z4164,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1439,Z2525,Z3860⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1731 98),(R u63 (R u55 Z2808 55) 63),Z3955⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4043,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1064,Z2111,Z3318⟩,⟨⟨(R Z510 u66 66),(R Z4113 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2285,Z3639⟩,⟨Z645,(R Z1494 u95 95),(R u55 Z2601 55),Z3899⟩,⟨Z791,Z1792,Z2872,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3993 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z903 82),Z1887,Z2968⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,(R Z1126 u88 88),Z2170,Z3458⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,Z1395,Z2356,Z3758⟩,⟨Z674,Z1539,Z2700,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z963,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4081,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,Z2230,Z3553⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,Z1424,Z2435,Z3816⟩,⟨Z722,Z1659,Z2761,Z3940⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),Z2065,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4101,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,Z2258,Z3596⟩,⟨Z621,Z1444,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z779,(R u98 Z1737 98),(R u63 (R u55 Z2817 55) 63),Z3959⟩⟩,⟨⟨⟨Z281,Z4047,Z281,Z281⟩,Z1072,Z2116,Z3328⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3670⟩,⟨Z650,Z1503,Z2630,Z3903⟩,⟨Z795,(R u40 (R u34 Z1810 34) 40),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u40 (R u34 Z1906 34) 40),Z2978⟩,⟨⟨Z343,Z4068,Z343,Z343⟩,(R u55 Z1136 55),(R (R Z2195 u47 47) u59 59),Z3465⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,Z1400,Z2362,Z3763⟩,⟨Z702,Z1548,Z2706,Z3927⟩⟩,⟨⟨⟨Z176,Z4018,Z176,Z176⟩,Z970,(R u40 Z1965 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4085,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,Z2236,Z3564⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,Z1428,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3835⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2781,Z3945⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,Z2083,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),(R Z4105 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1290 18),Z2265,Z3616⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨Z783,Z1746,(R u63 (R u55 Z2824 55) 63),Z3963⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,(R u18 Z1081 18),(R u34 Z2128 34),Z3339⟩,⟨⟨Z521,Z4121,Z521,Z521⟩,Z1341,Z2329,Z3716⟩,⟨Z656,Z1508,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
