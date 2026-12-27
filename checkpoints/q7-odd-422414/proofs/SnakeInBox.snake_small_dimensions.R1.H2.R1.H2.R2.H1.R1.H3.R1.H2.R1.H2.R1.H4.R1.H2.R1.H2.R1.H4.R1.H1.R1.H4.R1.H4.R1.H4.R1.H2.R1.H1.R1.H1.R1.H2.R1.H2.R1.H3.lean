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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 7047159881) (lf 16175136944)) (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446929) (lf 6241820755) (lf 16980484285)) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3506497)) (node (node (lf 157232243359758) (lf 133057014022256) (lf 157232243359758) (lf 157232243359758)) (lf 106115557187741) (lf 127008761233574) (lf 3375485))) (node (node (node (lf 2617434119) (lf 10604027934) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 7315497035) (lf 2007157)) (node (node (lf 1812111379) (lf 128655075131446) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 1761367) (lf 3227925)) (node (node (lf 10330573028832560988168) (lf 16643981390) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953443865) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 15101075615) (lf 1441187618913452080) (lf 59930565173323) (lf 13087408144))) (node (node (node (lf 5033271307) (lf 1597603) (lf 5033271307) (lf 5033271307)) (lf 7315234859) (lf 5302214727) (lf 9150688575524852891828)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 66526426882121) (lf 3522847)) (node (node (lf 32437673615371) (lf 128657491050586) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184553) (lf 9298154428528259072156) (lf 3490145)) (node (lf 319523) (lf 1663171) (lf 68727060930637) (lf 95667712540696))) (node (node (node (lf 15944059559947) (lf 16241680498) (lf 15944059559947) (lf 15944059559947)) (lf 3154468903) (lf 63228026216531) (lf 2072795)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 119311441666201) (lf 3326259)) (node (node (lf 120407194820747) (lf 16107044965) (lf 120407194820747) (lf 120407194820747)) (lf 12550824107) (lf 1941733) (lf 3359091)) (node (lf 1482925) (lf 47834058006599) (lf 876647) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 15638143177) (lf 1666395641519816786)) (node (node (lf 96217938911371) (lf 138550143057966) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849709) (lf 7852466261) (lf 3187075)) (node (node (lf 118209782145171) (lf 16644595832) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 990912328639266970) (lf 3195205)) (node (node (lf 10671579279) (lf 138554706460786) (lf 10671579279) (lf 10671579279)) (lf 106115557138589) (lf 132506789404873) (lf 3506557))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 630797) (lf 68727329415253)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 1540278906820018198) (lf 3424537)) (node (node (lf 119309428007061) (lf 14362124374) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 123709890977949) (lf 3490135)) (node (lf 12953297041) (lf 1441187618913452080) (lf 13355929156955920744490) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 5302231057) (lf 1693419988130267224)) (node (node (lf 10182981059645284720658) (lf 12885450816) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061901273685835922) (lf 66526426865689) (lf 3260709)) (node (node (lf 85232590957988797898440714) (lf 138553095848026) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9150449853405433594008) (lf 15101296856) (lf 3228003)) (node (lf 1368227) (lf 11953940565911115726914) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 112709673787531) (lf 100067235512366) (lf 112709673787531) (lf 112709673787531)) (lf 96218744414351) (lf 102158438002440724053245970) (lf 1990843)) (node (node (lf 30238650327059) (lf 14362894422) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 136903762026649) (lf 3424567)) (node (node (lf 8043618172539944263818) (lf 16644874360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026805) (lf 57731273482279) (lf 3539315)) (node (lf 30239724216359) (lf 127008023060679) (lf 843823) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 58829979639883) (lf 16443662563)) (node (node (lf 783713206245908618) (lf 13087719478) (lf 783713206245908618) (lf 783713206245908618)) (lf 132504104607919) (lf 14832804051) (lf 3326211)) (node (node (lf 118209782145159) (lf 14630469710) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136309) (lf 68725987057755) (lf 3342661)) (node (lf 10671595665) (lf 139101174472861) (lf 136905372803241) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361715851) (lf 15906480331) (lf 112434528969722038816768052)) (node (node (lf 10134659219) (lf 12482887738) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3375389)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 123709890863261) (lf 3440987)) (node (lf 15100747921) (lf 12953526449) (lf 130307900137643) (lf 131951059927056))) (node (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 6510206993) (lf 136905641238745)) (node (node (lf 117110136348821) (lf 119859653066816) (lf 117110136348821) (lf 117110136348821)) (lf 7852171315) (lf 66526426767385) (lf 3309863)) (node (node (lf 102814874558611) (lf 128657893703776) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 8634112179769926238370) (lf 3309929)) (node (lf 368681) (lf 1679561) (lf 132507057627309) (lf 119856968712216))) (node (node (node (lf 918828892453732493) (lf 13087653934) (lf 918828892453732493) (lf 918828892453732493)) (lf 96218677297294) (lf 133605361377491) (lf 1135040162709586106)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828646) (lf 136903761928345) (lf 3391803)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 128108608643271) (lf 3375481)) (node (lf 100616656707719) (lf 1035937878814244998) (lf 7584194609) (lf 10469531676)))) (node (node (node (node (lf 2617319431) (lf 10603839518) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 1053954476615417994) (lf 16309313747)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 106114751733905) (lf 16443449557) (lf 3547567)) (node (node (lf 1253401) (lf 15435874382) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 68725718605853) (lf 3244369)) (node (lf 12953313433) (lf 9298010295745849426076) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 900812294652559497) (lf 12482723875) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913991695749628042) (lf 1062970472097464460) (lf 136905641320629)) (node (node (lf 14161207443) (lf 12483076154) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 1777753) (lf 3359007)) (node (node (lf 50029725442067) (lf 123159932829786) (lf 50029725442067) (lf 50029725442067)) (lf 136901614297241) (lf 9298167940976811344076) (lf 3318163)) (node (lf 1008893188419813520) (lf 614467) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 15704809578) (lf 11476885643) (lf 11476885643)) (lf 1433647) (lf 12396716463577138528272) (lf 136905573990584)) (node (node (lf 17044108140563) (lf 128655746220096) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 123709622509769) (lf 3211569)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 893029) (lf 3260781)) (node (lf 1417379) (lf 1876173) (lf 925803) (lf 126454038577176))) (node (node (node (lf 43432789811215) (lf 123156980039726) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688721) (lf 8043744303020015894674) (lf 1711436585662906428)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957927) (lf 51133398278171) (lf 3350935)) (node (node (lf 1302559) (lf 131957099724906) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 127558852821190) (lf 3506553)) (node (lf 127005338427527) (lf 4899528713) (lf 16175169768) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 7047028745) (lf 132506990739632)) (node (node (lf 96216999387275) (lf 131953073193006) (lf 96216999387275) (lf 96216999387275)) (lf 91882494582086001678942224) (lf 7852433491) (lf 139104664395965)) (node (node (lf 118209782161559) (lf 16241279043) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135846) (lf 1558295504352788506) (lf 3522881)) (node (node (lf 157232243326990) (lf 136355548954736) (lf 157232243326990) (lf 157232243326990)) (lf 139101174472891) (lf 1908841) (lf 3391869))) (node (node (node (lf 4764917767) (lf 15369224222) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 5167996941) (lf 68727597867123)) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (lf 8855301943827363070096) (lf 1540279456911474758) (lf 3277077)) (node (node (lf 10268893333) (lf 16912449614) (lf 10268893333) (lf 10268893333)) (lf 66524816023593) (lf 123709890978005) (lf 3359063)) (node (lf 10537345169) (lf 175926223011896) (lf 59930564976683) (lf 9664315408))) (node (node (node (lf 1812062219) (lf 639011) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 5302214671) (lf 9298262528114529304756)) (node (node (lf 1220629) (lf 133053390143546) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3178789)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184537) (lf 1843297) (lf 3514795)) (node (lf 352291) (lf 1728707) (lf 68727060930605) (lf 100065759117336))) (node (node (node (lf 42333143965709) (lf 16644333688) (lf 42333143965709) (lf 42333143965709)) (lf 3154468879) (lf 63227757748243) (lf 2072763)) (node (node (lf 30238247673863) (lf 639043) (lf 30238247673863) (lf 30238247673863)) (lf 12416622741) (lf 136903762043033) (lf 3391797)) (node (node (lf 120409073868947) (lf 16108003440) (lf 120409073868947) (lf 120409073868947)) (lf 12550758555) (lf 2007269) (lf 3391859)) (node (lf 1876141) (lf 56630687899719) (lf 876623) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 14564270217) (lf 1666395641519816754)) (node (node (lf 96217938911367) (lf 102266795671606) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 6241820693) (lf 3195139)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 1515577) (lf 1810525) (lf 3227973)) (node (node (lf 10671546511) (lf 138555109113976) (lf 10671546511) (lf 10671546511)) (lf 139101174472885) (lf 132506789404841) (lf 3539325))) (node (node (node (lf 11208417415) (lf 133051511095326) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 7315628109) (lf 68727329415221)) (node (node (lf 3422773267) (lf 105565599039546) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 119311441748119) (lf 3490073)) (node (node (lf 14563877001) (lf 15369683030) (lf 14563877001) (lf 14563877001)) (lf 101717107974297) (lf 139103322218709) (lf 3539287)) (node (lf 15100780689) (lf 106115557171377) (lf 15906726115) (lf 15369109520))) (node (node (node (lf 5033385995) (lf 14630469667) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 6510207049) (lf 1693419988130267192)) (node (node (lf 10182981059645553156114) (lf 13087801408) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 66526963769417) (lf 3309861)) (node (node (lf 87421711769747) (lf 15033213024) (lf 87421711769747) (lf 87421711769747)) (lf 9150418326558640242840) (lf 1859683) (lf 3309923)) (node (lf 1400995) (lf 1646787) (lf 132507057873069) (lf 13087473688))) (node (node (node (lf 95118293049483) (lf 102266258800686) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688294) (lf 120410953392339) (lf 1925339)) (node (node (lf 47830836371475) (lf 14630469699) (lf 47830836371475) (lf 47830836371475)) (lf 16443154581) (lf 136904298930377) (lf 3506487)) (node (node (lf 8043618171440365453450) (lf 16912449637) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 35738222026797) (lf 7047274567) (lf 3309941)) (node (lf 88859811084653856798556166) (lf 118210990497927) (lf 647215) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 50033081278475) (lf 16443662547)) (node (node (lf 783713206245908614) (lf 12214452278) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849681) (lf 16443416787) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 15033172046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558569) (lf 53332555816989) (lf 3342663)) (node (lf 12953313437) (lf 139100905971869) (lf 8855486620552901755048) (lf 86871082516496))) (node (node (node (lf 40134926082057) (lf 11678277678) (lf 40134926082057) (lf 40134926082057)) (lf 8633913991695816810658) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 118761685926038) (lf 3391773)) (node (node (lf 32437673631771) (lf 133055269191766) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184567) (lf 139103322218653) (lf 3490139)) (node (lf 15101075609) (lf 106115490054320) (lf 15772442827) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 15435874339) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 7583948817) (lf 136904835801273)) (node (node (lf 954848893111279762) (lf 123158187999296) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 123709622509781) (lf 3244331)) (node (node (lf 120407060603027) (lf 131956428636256) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 8929278099347788546210) (lf 3359083)) (node (lf 434221) (lf 1745097) (lf 139104127393965) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 11677581358) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 120410953375891) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 827459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3440955)) (node (node (lf 10478164998020038606868) (lf 133056342933606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 68723570860077) (lf 128108608643239) (lf 3408249)) (node (lf 127005875314855) (lf 1646665) (lf 925801) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 117658348077086) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 1679437) (lf 16309313715)) (node (node (lf 792713258540826760) (lf 12214640694) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607913) (lf 14564368533) (lf 3244301)) (node (node (lf 48932092846103) (lf 15704342606) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 68725987057749) (lf 3162451)) (node (lf 15100797081) (lf 9298023808193998979228) (lf 7315742819) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 647243) (lf 139104933028021)) (node (node (lf 12013756563) (lf 15369453626) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 66526426882133) (lf 3408159)) (node (node (lf 32437539397643) (lf 14630559834) (lf 32437539397643) (lf 32437539397643)) (lf 106115288703129) (lf 8265136760400524181660) (lf 3375457)) (node (lf 1008911880251736208) (lf 680003) (lf 68727060930667) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 3288719403) (lf 1728595) (lf 136904768684216)) (node (node (lf 30238247673875) (lf 131954281152576) (lf 30238247673875) (lf 30238247673875)) (lf 12685058227) (lf 136904298930391) (lf 3162419)) (node (node (lf 102815008776339) (lf 15436914790) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 958565) (lf 3309933)) (node (lf 1482915) (lf 1876181) (lf 925799) (lf 128653061865496))) (node (node (node (lf 43433863553039) (lf 11677769774) (lf 43433863553039) (lf 43433863553039)) (lf 35737416605713) (lf 8929188018558074372242) (lf 1711436585126035516)) (node (node (lf 87421443301511) (lf 15704342595) (lf 87421443301511) (lf 87421443301511)) (lf 101717107957911) (lf 51133398212635) (lf 3375425)) (node (node (lf 17044242358287) (lf 133056611369066) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 127558852821158) (lf 3539321)) (node (lf 127005875298439) (lf 729161) (lf 132506990739632) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 14564270279) (lf 1990771)) (node (node (lf 96216999387271) (lf 133052584837166) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 5704933397) (lf 1139544861982818492)) (node (node (lf 100615985488019) (lf 16241942642) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135830) (lf 14832853203) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 138554572243056) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 103916399665309) (lf 108807456308923179341512744) (lf 3416479))) (node (node (node (lf 10134610055) (lf 126454441230366) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 761933) (lf 66528306159701)) (node (node (lf 1812127763) (lf 133053121708086) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1540279456911474710) (lf 3211543)) (node (node (lf 12416393367) (lf 119861129461846) (lf 12416393367) (lf 12416393367)) (lf 66524816023577) (lf 123709890977997) (lf 3408215)) (node (lf 12953297049) (lf 175926223011888) (lf 7181459499) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 1335374) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 5302181903) (lf 9298276040562678857908)) (node (node (lf 15944596496403) (lf 136351925076026) (lf 15944596496403) (lf 15944596496403)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3195173)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 193520556802136) (lf 3539297)) (node (lf 417827) (lf 1859779) (lf 110016382146554406048989228) (lf 102264782405656))) (node (node (node (lf 9887797121270329483274) (lf 16912449571) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510375) (lf 63228026183699) (lf 1990891)) (node (node (lf 47830433718279) (lf 1597518) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 136904298930389) (lf 3359031)) (node (node (lf 120409073868939) (lf 16241279077) (lf 120409073868939) (lf 120409073868939)) (lf 846779546229620890) (lf 1892455) (lf 3424627)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 876591) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 15638012041) (lf 1666395641519685682)) (node (node (lf 711647915559436422) (lf 105565330604086) (lf 711647915559436422) (lf 711647915559436422)) (lf 132503030849705) (lf 7852433429) (lf 3227907)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 53332555817045) (lf 3260741)) (node (lf 87421510402190) (lf 106115557073053) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 7315496973) (lf 68727597867093)) (node (node (lf 5570256915) (lf 12482797626) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 119311441649815) (lf 3522841)) (node (node (lf 14564139161) (lf 126458199326806) (lf 14564139161) (lf 14564139161)) (lf 136901614297269) (lf 123709890928797) (lf 3359067)) (node (lf 15101075613) (lf 12953559225) (lf 130307900334251) (lf 126453501706256))) (node (node (node (lf 5033517067) (lf 14631067738) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 5302198289) (lf 1693419988130136120)) (node (node (lf 99516339626131) (lf 12885540928) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 53332287234073) (lf 3326245)) (node (node (lf 87421711769739) (lf 15369764960) (lf 87421711769739) (lf 87421711769739)) (lf 9150449853405433495704) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1466531) (lf 1679555) (lf 139104396091597) (lf 10201186328))) (node (node (node (lf 95118293082253) (lf 105564793733166) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688270) (lf 133605092925651) (lf 1925307)) (node (node (lf 30238650327047) (lf 14631329882) (lf 30238650327047) (lf 30238650327047)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3522871)) (node (node (lf 8043618172539877081226) (lf 16913309820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738222026781) (lf 7047274535) (lf 3342709)) (node (lf 100617059377319) (lf 127008023044231) (lf 1974385) (lf 102265050841116)))) (node (node (node (node (lf 873787397950750854) (lf 10603749406) (lf 873787397950750854) (lf 873787397950750854)) (lf 12416589993) (lf 99740291179273090748661770) (lf 16443662515)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 14295916693) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 827470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 68725718605909) (lf 3162443)) (node (lf 15100797085) (lf 9298023808194401697948) (lf 9150634525732254580904) (lf 10939924496))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 14832738445) (lf 139104933028083)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 118761685827734) (lf 3490077)) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (lf 101717107875993) (lf 139103053717661) (lf 3539291)) (node (lf 15101075601) (lf 1597507) (lf 15772442795) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 15436374118) (lf 11476787339) (lf 11476787339)) (lf 15906349229) (lf 6510157841) (lf 136905574121688)) (node (node (lf 954862087519248530) (lf 15369502784) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171285) (lf 136903762043093) (lf 3309867)) (node (node (lf 102814874558603) (lf 133055940280416) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 827491) (lf 3178861)) (node (lf 10773348927599370633250) (lf 1876169) (lf 9298240007368016167084) (lf 10201374744))) (node (node (node (lf 17043571204107) (lf 117659421818926) (lf 17043571204107) (lf 17043571204107)) (lf 35737416622097) (lf 133605092909203) (lf 1711436585663037532)) (node (node (lf 87421443301523) (lf 1876163) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 9150593986187708924056) (lf 3506491)) (node (node (lf 10478164998020038606860) (lf 136354877866086) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570860061) (lf 128108608413863) (lf 3424633)) (node (lf 100617059360903) (lf 598087) (lf 925745) (lf 10469621788)))) (node (node (node (node (lf 2617368583) (lf 119857371365406) (lf 2617368583) (lf 2617368583)) (lf 32438747504683) (lf 630859) (lf 16309182643)) (node (node (lf 1204243) (lf 15369420854) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 16443482325) (lf 3326221)) (node (node (lf 10330573028832560988180) (lf 16107044942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35737953542169) (lf 68725987057741) (lf 3277139)) (node (lf 12953313425) (lf 1581121) (lf 7315742795) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 647239) (lf 136905641074869)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 66526963769431) (lf 3440927)) (node (node (lf 50031738724379) (lf 15369715802) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 9298167940976811344028) (lf 3408225)) (node (lf 1008911880251703440) (lf 811075) (lf 68726792478797) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719399) (lf 50033618231379) (lf 2072819)) (node (node (lf 17044108140551) (lf 133053792796736) (lf 17044108140551) (lf 17044108140551)) (lf 12148170901) (lf 123709622509721) (lf 3277107)) (node (node (lf 120407194820755) (lf 15704342629) (lf 120407194820755) (lf 120407194820755)) (lf 12685107379) (lf 1876195) (lf 3342701)) (node (lf 1417385) (lf 1026937276964864194) (lf 925775) (lf 131951596797976))) (node (node (node (lf 43432789794827) (lf 15369355310) (lf 43432789794827) (lf 43432789794827)) (lf 35737416572945) (lf 8929206032956583854226) (lf 16980549869)) (node (node (lf 100615985504407) (lf 15705071722) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 1558296054712647754) (lf 3408193)) (node (node (lf 1288046537603203086) (lf 136355146301546) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 106115557187765) (lf 1044962122311188646) (lf 3187075)) (node (lf 6715398561535624495238) (lf 860233) (lf 132506990739632) (lf 126454307012636))))) (node (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 15638012103) (lf 64329148424243)) (node (node (lf 96217938927759) (lf 136351119769646) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 6241853525) (lf 3162371)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 14698569931) (lf 3178821)) (node (node (lf 10671579287) (lf 136355683172466) (lf 10671579287) (lf 10671579287)) (lf 103916399599773) (lf 136905372803303) (lf 3441021))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 893005) (lf 66528306159669)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 1540279456911376406) (lf 3375385)) (node (node (lf 14563877015) (lf 123159664394326) (lf 14563877015) (lf 14563877015)) (lf 66524279021593) (lf 139103322218715) (lf 3424599)) (node (lf 15100780697) (lf 175926222979120) (lf 7181262891) (lf 119856431841296))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 6510207053) (lf 2039929)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3227941)) (node (node (lf 50031738707979) (lf 136354072559706) (lf 50031738707979) (lf 50031738707979)) (lf 7084382990303170461848) (lf 15101305049) (lf 3162467)) (node (lf 811043) (lf 630857) (lf 139104396091627) (lf 105563317338136))) (node (node (node (lf 95117487743115) (lf 16912769148) (lf 95117487743115) (lf 95117487743115)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 1990875)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 12685058197) (lf 123709622493337) (lf 3408183)) (node (node (lf 8043618172539944263826) (lf 16242221170) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1548349) (lf 7047274595) (lf 3506547)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 843855) (lf 10940022812)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 50033081294923) (lf 1666395090623021106)) (node (node (lf 783705509597364358) (lf 12214362166) (lf 783705509597364358) (lf 783705509597364358)) (lf 106114751783057) (lf 14564368595) (lf 3293443)) (node (node (lf 118209782210711) (lf 14362001486) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 53332555817037) (lf 3293509)) (node (lf 10671595673) (lf 139101174472877) (lf 136905372803273) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 14832738507) (lf 68727597867061)) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3244315)) (node (node (lf 7969822186296669536392) (lf 128657222615126) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 139103322218701) (lf 3391835)) (node (lf 12953264273) (lf 12953559217) (lf 15906726059) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 7584096335) (lf 1693419987324829752)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 66526963769369) (lf 3162407)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 133606435250403) (lf 3211625)) (node (lf 1859747) (lf 1745091) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 918828891648401546) (lf 11677491246) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 118211795902611) (lf 1794235)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 136904298930329) (lf 3359035)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 6913024071) (lf 3252619)) (node (lf 127005338443943) (lf 963880284776317062) (lf 925805) (lf 105563585773596)))) (node (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 1053962173263995074) (lf 134706483585203)) (node (node (lf 11879456911) (lf 119858981978166) (lf 11879456911) (lf 11879456911)) (lf 132503030833297) (lf 14832836821) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 1876046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524816023607) (lf 68725718605901) (lf 3342667)) (node (lf 10671562897) (lf 9298023808194401632412) (lf 9150666052578913616040) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 15906480269) (lf 136905641320661)) (node (node (lf 12013723795) (lf 123157785346106) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 118211594469526) (lf 3522845)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 139103053652125) (lf 3244381)) (node (lf 864778000343957648) (lf 581699) (lf 1062978719843958954) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 15704342563) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 7584096273) (lf 136905574121656)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 119311441764505) (lf 3326251)) (node (node (lf 120407060603019) (lf 136354475212896) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 860261) (lf 3244397)) (node (lf 1384611) (lf 1745101) (lf 9298226494919463764140) (lf 15369175064))) (node (node (node (lf 25840603766799) (lf 119858445107246) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446959) (lf 8929206034056162730178) (lf 1711436585663037500)) (node (node (lf 100615582834835) (lf 15435874371) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 1794139) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 138553901154406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 127008828350631) (lf 3449251)) (node (lf 127005875364007) (lf 5973286983) (lf 132507057856689) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 14832803989) (lf 3178773)) (node (node (lf 84628054252196339615170568) (lf 16241279054) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023605) (lf 68725987057693) (lf 3293523)) (node (lf 15100797073) (lf 1441187618913452080) (lf 7315742763) (lf 9664225296))) (node (node (node (lf 2885787659) (lf 1335363) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 647183) (lf 9298276040563618513108)) (node (node (lf 14161436819) (lf 128655343566906) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 53332287348761) (lf 3490079)) (node (node (lf 32437673615379) (lf 126458467762266) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280857) (lf 9298167940976811278492) (lf 3440993)) (node (lf 1008911880117485712) (lf 1630403) (lf 68726792478765) (lf 10939990040))) (node (node (node (lf 1155085) (lf 16241279011) (lf 1155085) (lf 1155085)) (lf 3288719375) (lf 63228026200147) (lf 2072811)) (node (node (lf 30238650343447) (lf 136352327729216) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 136903762043081) (lf 3309875)) (node (node (lf 102815008776331) (lf 15705350250) (lf 102815008776331) (lf 102815008776331)) (lf 12685107371) (lf 1908965) (lf 3285391)) (node (lf 1482921) (lf 1630279) (lf 925743) (lf 133051108442136))) (node (node (node (lf 43432789794823) (lf 126455514972206) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446953) (lf 8929206034056095482002) (lf 16980484317)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 1558296054712647706) (lf 3440961)) (node (node (lf 157232243359766) (lf 138554169589866) (lf 157232243359766) (lf 157232243359766)) (lf 106115557187757) (lf 127558852591782) (lf 3219847)) (node (lf 8486285992611741450374) (lf 598025) (lf 16175169712) (lf 128653330300956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9e613c828110d9 0x9e43cb82770f39 0x255c227892084f3 0x177448c498d9306) (w 0x177c43f498f8bb6 0x17a4441499192e2 0x1ae24c8c9910bb6 0x264e37d86b98f1a)) (q (w 0x133c3ec499582fe 0x26663c686fa932f 0x260c4a984cf0fb9 0x26760a2817e9337) (w 0x253a381c6990e05 0x1c024cbc975132e 0x267e35f83a70d2e 0x1bfc4d0c7770ee9))) (q (q (w 0x26961d3864b1347 0x15e24d3c145116d 0x13841ee49a98a9e 0x26ae3bb873e89c3) (w 0x1ae439d49ad8eea 0x1dc24d8c183135f 0x1e3437749b38f1a 0x1c3c39c86ca8ddf)) (q (w 0xe9a365c3c903aa 0x1b924dac64d1346 0xc2c18249b39366 0x1b0634c86c0936f) (w 0x1ed24dcc22f04e1 0x9dc1d349bb88ae 0x250c2898800937b 0x2706078899c937f)))) (q (q (q (w 0xc124e1c36d1001 0x17844b849c581ae 0x5140c049c78bb2 0x1b6e3be86da9393) (w 0x272e0ea82b10d86 0xbc24e6c10f0319 0x15d42ca49cf862e 0xdbc1d049d1880e)) (q (w 0x2756172864493a7 0xb0a4ebc0df0305 0x1bbc37d49d985b2 0xe8c4eec35313b7) (w 0x1af40c149df86de 0x6940d388d293c3 0x27962e385f893c7 0x1c2a350c76f0d41))) (q (q (w 0x14841e487370ede 0x1cde0fb857a8a43 0x60a4f3c4e30cb5 0x1c324f4c3a51326) (w 0x1cf24f5c6a30ebe 0x524f6c7830f0a 0x1d024f7c8e91092 0x27c638087418e86)) (q (w 0x1bf24f9c6950dd1 0xe944fac7830f0a 0x54c0ab801493ef 0x27ee3c6872c93f3) (w 0x1a5c37a49fd8e76 0x1bc63c286f093ff 0x27fc3994a018d76 0x20ec4fc88b493ff))))) (q (q (q (q (w 0x213400a49f9915e 0x5440aa884d91da 0x1e020acc9f902b2 0x243400a49f993f6) (w 0x20f400a490d90ce 0x23c400a483d9196 0x20ec00a485190a2 0x27ac064483b915e)) (q (w 0x14ac1ee40c98792 0x135c27049eb8a5e 0xa440fb826a89af 0x11c623884b089c3) (w 0x59e0b4800b02cd 0x19320b4c78d0dc9 0x5a437d46e59346 0x1baa502c2f51407))) (q (q (w 0x1ddc3934a078d2e 0x129c505c6bd1413 0x283e3c68722941b 0x27cc35e4a118ee2) (w 0x224441b80149427 0x225418b8934906f 0x7dc1844a15919e 0x1e0e3c28782942f)) (q (w 0x196234bc6970d7d 0x84c0f246bf89c6 0x1c8e4cc87229433 0x5f24ccc28503c9) (w 0x21240f24a1b941a 0x1c1c1e448499256 0x25b443381e4943b 0x20a42ee881890cf)))) (q (q (q (w 0x236c2ee88cc943f 0x75434986cc9443 0x1b3631a86588d27 0x28624ccc28b1331) (w 0x196432d85630c72 0x27c41d24a198392 0x289623984b29447 0x289e0e481cd0611)) (q (w 0x57c514c0890319 0xefc1e184b69457 0x28be14883b2945b 0x1cba518c6f10dcd) (w 0x27ac2a44a338f0a 0x28de23084fe946b 0x24b251cc6350ca9 0x17fa51dc9310b0e))) (q (q (w 0x1ddc4f04a3d8b9a 0x161c44146e98dd2 0x73418149e190fe 0xb6c1814a3f8392) (w 0x290e50681829483 0x10bc292816700b9 0x7dc5208998948b 0x17644134999947e)) (q (w 0x7dc2bf4a3f9052 0x291e0fb82709483 0x292641285e71031 0x292e4b98461127d) (w 0x293640c85e3104d 0x293e1b7836d100d 0x19a4468846111b9 0xdec4444a518cde)))))) (q (q (q (q (q (w 0xdec4bf4a538fd2 0x17ac4664a558ffe 0x160252cc86d14af 0x9aa52dc3bf078a) (w 0x60a52ec5ff049a 0x161c50f4a5f933e 0x21c400a4a619492 0x289c00a48339066)) (q (w 0x179c4964a27945a 0x211400a4a63921e 0xb7406a484591ca 0x1fec09a893881ab) (w 0x2996116826c85bb 0x12ca533c2890c01 0x7240ff4a6988de 0x17842ed897883ff))) (q (q (w 0x7b4145826e94d7 0x209409987fc94db 0x158c32b4a6f917a 0x10243004a718abe) (w 0x25e42f2888294e7 0x177c2ec888094eb 0x12f44434a7594ea 0x17944a84a7790ea)) (q (w 0x24e253dc87914f3 0x29f63fd89590a32 0x18023a9c78d0ea5 0x2a063278a7f8b06) (w 0x2a0e1ba821f06ad 0xd261a681df0691 0xd360ee81e10695 0x1d823b2c7770ec9)))) (q (q (q (w 0x16e42ff47618f1a 0x2a1e2dc85fa950b 0x1e9a544c215053d 0xe8a545c94308ae) (w 0x2a3e33c8a8d93ea 0x1e1a548c4571261 0x1a563ba86790d2a 0x1dca3bac5610bad)) (q (w 0x192c33a8a938f06 0x2a5e4ed8354952b 0x1df43434a998746 0x2a762c1864a9537) (w 0x1932312c6250c99 0x188c4164a9f899e 0x1d8e3c287629543 0x17e2551c2730bfd))) (q (q (w 0xc5c46c4aa58b72 0x2a844174aa792fa 0x2aa62c886009543 0x1a1e34486870001) (w 0x1832344c2910c01 0x26cc3274aab8c46 0x92411b4aad85ea 0x9c2557c27104de)) (q (w 0x2abe55781c90396 0x2ac618a83170fc1 0xe8c559c9db06ad 0xa6c1cc83b2956b) (w 0x2ae60ee81df156f 0x1bda55dc3151115 0x188c33c46998d32 0x2af61ba87f88def))))) (q (q (q (q (w 0x1e0254fc31b153d 0x115c3d14abf8dde 0x2b0e18b83a69583 0x2472562c9ad0c9d) (w 0x86c1384ac788ae 0x9b2565c1e71593 0x28c41784acd845e 0x2b4618b8812959f)) (q (w 0x183a548ca910f49 0x2b0448e4ad38556 0x12643204ad59226 0xe8c50182f295af) (w 0x92c127826c95b3 0x2b76107826c95b7 0x2b7e557805904e1 0xeca570c2ab06a9))) (q (q (w 0x16242fc4ae3865e 0x2b9e139860095cb 0x1c6e383877d0e35 0x248a38ac77d0e29) (w 0x149c2a44ae98c46 0x2bb62c1864e95d7 0x1ec22bec5830af9 0x9dc577c88304ea)) (q (w 0x9e45774af184b2 0x2bce2dd867a95df 0x236a57ac31b11bd 0x14942a44af788a6) (w 0x2bee29283dc95f3 0x12da57ec3750fdd 0xf7257fc02b005e 0x85c2ca4b01892e)))) (q (q (q (w 0x236a581c5f90bfe 0x13641ee46038c06 0xc1c4464b0589a6 0xf72583c30b0636) (w 0x16e45514b0989d6 0x2c2e0ee834e9547 0x195432d82e50c85 0x2bee2918afa961b)) (q (w 0x188c587c4c30c99 0x196410c85929623 0x85c32d4b138caa 0x9c411382a3042a) (w 0x8c41384b1584de 0xc1410881fe962f 0x1efc00a4b198612 0x1e0433d47bf8f96))) (q (q (w 0x454d87069637 0xba432247078792 0x75c00a46838d06 0x19542b18b0c83af) (w 0x1e9c22989429537 0x249409e87f6963b 0x15462ae8550963f 0x1512590c40507dd)) (q (w 0xf5c29f4a239446 0x114c441453d8a7a 0x2c8e50183a68a7f 0x123421682470d95) (w 0x19e433d831f0646 0x1e041d1817302ea 0x1512358c6fb0d62 0x3840bf4b25935e))))))) (q (q (q (q (q (q (w 0x2ca615b8304964f 0x1c1a595c7850d75 0x1ac2207c40f0826 0xd5a358c37b026a) (w 0x4cc5938b2d9402 0x2cc626d84b2965f 0xe8a374c6e905e5 0x1b941d14b3386f6)) (q (w 0x175e21985d68dcb 0x1cba59ac5870c01 0x14044ce8b2b9656 0x139c1ee4b37828a) (w 0x9cc53f4b3989da 0xe9c59ec64f1677 0x13945844b3f864a 0x104409a85009613))) (q (q (w 0x17e412985d69683 0x89c0f24b438c02 0x2d160fc81ef002a 0x2d1e335866508f9) (w 0x28325a4c13302fd 0x2d2e59380e1097e 0x9c25a6c5110a01 0x27f42a24add95ba)) (q (w 0x1d0c3b349fd89fe 0x1c5a5a7c7330c12 0x420a86910df2 0x281e503872896a3) (w 0x220a5a9c5e710fd 0x284c1794b558c02 0x15125acc17f16af 0x60a393c7271356)))) (q (q (q (w 0x220a4d5c4a51416 0x28340bf4b5b889e 0x162c2bd4a0d81e2 0x133c2a24b5d83e6) (w 0x1c4638883c896bf 0xe8c5b0c9f50cf5 0x1ca25b2c36f16c7 0x1c0c59947298e86)) (q (w 0x1c143764b678e8a 0x12c401684b28ddb 0x2dae1ba835496d3 0xeca5b6c4b90a91) (w 0xfc42584b6f8536 0x26bc0c04b7196d2 0x2dd625c854496e7 0x7fa5bbc4db0a91))) (q (q (w 0x2de618183050056 0x15225bdc0f102fd 0x8541834b7d8866 0x2e0650484a496ff) (w 0x16342bd82110cb5 0x2e160f9857a9707 0x1c2c1e44b878b1a 0x15ec01783ee8e17)) (q (w 0x161c32a4b898af2 0x2e3619983069717 0x19e25c7c2130b25 0x5142804b918c42) (w 0x12dc08184f49727 0x1c3c1e44b958962 0x2e5e26d8b708e1f 0x17e238dc71b0791))))) (q (q (q (q (w 0x1d0c3994b998b06 0x2e6e07882f28e67 0xe8a5b3cb670a89 0xd9c1d94b9d9346) (w 0x2e8655f8678973f 0x1b925d1c5870bf1 0x6d43cb4ba5864a 0x604529807910da)) (q (w 0x1e143c086bb0cf2 0x13fc396872f0f1a 0x1cb644487e9026a 0x1962397c0790301) (w 0x2cc06a478d8666 0x15460e7855081ab 0x7f2163c1cd058d 0x158c31f41fd8392))) (q (q (w 0x11e61e184788c7f 0x190a320c5630c81 0x73c2a946438ac6 0xfbe1df83ee8aa7) (w 0x11f2162c1cd0589 0x72c119447d8786 0x8de0e582368467 0x11da11ac1cb0469)) (q (w 0xf0c23d44778786 0x11fe1e1847e88f7 0xb22100c1c90401 0x157c4e842c9839a) (w 0xfc61df83f093a3 0x2752161c1cd0585 0x158c32249d58ac6 0x8e60e582388c8b)))) (q (q (q (w 0x105a20cc3c10831 0x157c2c943c18782 0x164e2af8596882f 0x16522cbc5610ba9) (w 0x7344ec45958abe 0x27661ce8aee8bab 0x2c82529c56315ad 0x12743414ad7877e)) (q (w 0x2bbe1e18b468d07 0x1612111c1c30445 0xee420a45858aae 0x18ce2ad8632882b) (w 0xaca318c55b0c61 0x71415842b3838a 0xabe0e282ae8563 0x119a2e2c5590b89))) (q (q (w 0xeec23444678776 0x7ae0e081ea88d3 0x15321f3c3b707cd 0x22458b41c7838e) (w 0x272e0e289ca8a9b 0x2c1a1d5c3ab1331 0x72c5a24999864a 0x2c5e1dc8b50960f)) (q (w 0x103a522c5311489 0x22458a440f8772 0x1a3e3478000962b 0x2348c6910001) (w 0x1a34000468b8d16 0x1a3636181d48003 0x752361c6c503a9 0x1b240ea46c58d8e)))))) (q (q (q (q (q (w 0xb5e37182d683ab 0xf22363c7090791 0x1e1435943c98e1a 0xb5e3c282d68d67) (w 0x1aaa354c7770d51 0x1d0c35a46ab8e86 0x1ab638286ac8d6b 0x1d1a35bc7050d6d)) (q (w 0x1df436746c98efa 0x1a2e3bf868a8d9f 0x1b1a361c77f0d85 0x1dbc3a446c78efe) (w 0x63b780008dc7 0x1c2a362c76f0d89 0x1d7c3ac47058ede 0x7563af81d48e13))) (q (q (w 0x1c7a1e4c75f0791 0x1ce4347470b8e72 0x1c3639c870e8d1f 0x1b5a34ec6f90d39) (w 0x1be437046d78df2 0x1a4637c86908dc3 0x520e4c1c90029 0x73c00a41db83b6)) (q (w 0x72e0e58014839f 0x520e6c1cd0029 0x20fc00a41d983b2 0x1c3e40580148df3) (w 0x5238fc8550029 0x217400a473990c2 0x1d1e3f380148e87 0x523a4c8630029)))) (q (q (q (w 0x1e5400a475990b2 0x1e00381e4802b 0x792006c00d03c9 0x21040f240118022) (w 0x15541de81c683cb 0x15461e28550838f 0x27422a9c55d0aa5 0x158c341475f8426)) (q (w 0x73e1e281ce8d07 0x79237cc3b50df1 0x205c38741e591ea 0x1c7e47c871e8e1f) (w 0x1d0a39cc9050e71 0x1fcc3a347439202 0x1d2648487488e8f 0x523acc8fd0eb1))) (q (q (w 0x10d452240158f42 0x130425d870c8edf 0x1dde37883548977 0x94c0ee85950c01) (w 0x2daa3becb030eea 0x43c434477f827a 0x175617d85d48f0b 0x1e5600680070399)) (q (w 0x1f044068145164d 0xe8a3d0c1a7032a 0xc9459947e786da 0x202e21985fe8fe7) (w 0x14bc2a4483f8762 0x210619283a68a5f 0xac4234870b0dbd 0x1405c8b188e17))))) (q (q (q (q (w 0x2166595818090ab 0x129236fc68f0dbd 0x1aea42ec64d1422 0x4d45bd47778eee) (w 0x218e2f1888090c3 0x17e430082530ee9 0x19ec4fc850091eb 0x27461ba8519027a)) (q (w 0x2032522c6371715 0x4140e747858f0a 0x178c4394b218216 0xe8a5a2c6651102) (w 0x2d025a3c36f064a 0x2d841d24b518a32 0x11e605c847896d7 0x193a5d3c2730749))) (q (q (w 0x160c5d4c3a71346 0x2eae2ff85f904e6 0x3400880071065 0x2eb6002816a9067) (w 0x1f043f48135164d 0x2d0a5d7c1b3035a 0xa944db4bb18b0e 0x16e41398b6a936f)) (q (w 0x2dae2c385f90c02 0x2e024e8c5bb13a1 0x2e7a5c0c6bd0986 0x17e44414b9f8616) (w 0x2ed610783029767 0x29125dbc3ed096d 0x11942074bb989ca 0x13fa5ddc4ff0a02)))) (q (q (q (w 0x39c42e4bbd93f2 0x220c2ee887290bb 0xcf41a08832977f 0x2cac27f4bc190fa) (w 0x2a16542867a9787 0x2ef433c4bc584e6 0x19d25dec375027a 0x1e0c27e86090b42)) (q (w 0x1dcc4fd87610b43 0x13fa5e3c6230ee2 0x2034358813513f6 0x1f040d9819b10da) (w 0x2f1c32484c30982 0x19b444088f50b06 0x21d42308bbd10d6 0x142c418886f10f6))) (q (q (w 0x148c43b852d0fd2 0x2d1444288870c46 0x21f41ee852b1112 0x1e12358cbbf10e2) (w 0x1dfc22182ab030a 0x1b0434c89fb0a02 0x4f433c878b0f02 0x35c311886b06ea)) (q (w 0x2f1e33688628f0b 0x1ac425988730f0a 0x1fa424884970a16 0x221c29188770a5a) (w 0x14ac4448b45110a 0x1ac6438887d07ba 0xea63c587030751 0x21a41998b3310d9)))))))) (q (q (q (q (q (q (q (w 0x1c0c34c877f0556 0x21ac09e84ff0e6a 0x17844404bc98616 0x1dfc30384fe9797) (w 0x172c2ff4bcd8cf2 0x2f465e083b1179f 0x1e0c3bf86070cf1 0xe8c37d86fd0dde)) (q (w 0x2f241ba8bd110da 0x2f2c185866d10d6 0x142c5df8b8b10fe 0x14b43f4852b1112) (w 0x2d14442852310ee 0x125c24e86b10cb2 0x1524438887d07ba 0x129439183a68a57))) (q (q (w 0x2034261832501c2 0x65413c886d0f82 0x1ac60d581ad034e 0x19e2391c2ab16b1) (w 0x188c28c837b13ee 0x1c0c3f987c090ff 0x19e413c878b0362 0x21b428c837b10fe)) (q (w 0x3845c047f38c46 0x20342308baf13ef 0x2e060d987c10342 0x27125d7c0270391) (w 0xc6c42e49c5854a 0xdec34a864c90bb 0x26aa34ac6230a32 0x12925dfc4c301c2)))) (q (q (q (w 0x2f26507880d01c2 0x2f2e2e2870d0eb5 0x1b0c5e8c74f0b09 0xf9403c8a1a97a7) (w 0x2efe03c8bbe9437 0x1ae44d086fb167d 0x197c4314b3f8d7a 0x222428c878497ab)) (q (w 0x29d23c2c65f0cda 0x1fcc4448bd78cbe 0x118435887e91702 0x108458b46b19106) (w 0x2ef628c8bbc8fe7 0x17062e185c10d95 0x1fa43b881951791 0x118431186950c9a))) (q (q (w 0x169c28145c3864a 0x1bec37789fb06ae 0x1fa41b6813d0746 0x21ac3588b3f0f42) (w 0x222432f86631102 0x2e0443683250b86 0x1e0c33b45c388c2 0x2cbc0bf859f0d76)) (q (w 0x20341ba80e10266 0x1a560d681a10fd2 0x21b4192836f0dc9 0x21ac44486230d2a) (w 0x19ac33786611102 0x21d43e085c310ee 0x14ac25c84d309ce 0x221c438887d07ba))))) (q (q (q (q (w 0x220a269cb45110a 0x116c25945c38bba 0x1ac62e585fa8d2b 0x1b2e18586210cb1) (w 0x1e8628c813d1799 0xf7426984e50a55 0x13fa269c87110fa 0x2152295c1350a32)) (q (w 0x2efc3e04855817e 0x2efe0d581a70f2e 0x19cc31185190e59 0x46c324472d8fd2) (w 0x1b044d0817d0c96 0x2d4409a87350e62 0x1e14259411b80f2 0x1cb408d845b1102))) (q (q (w 0x20343e088750f2e 0x6840d98b81036a 0x160c139887f10da 0x14c42fc85ff0fd2) (w 0x177444185490866 0x14bc444411b8c46 0x21dc43984d30236 0x46e5a28885110e)) (q (w 0x13f20bec7650e61 0xa425b452f969e 0x26845cc86488e5b 0x145438647858e62) (w 0xf840e384fd0e96 0x1d8425186090882 0x15943248771141e 0x1e142fc8b030b06)))) (q (q (q (w 0x188c20d85990b92 0x21f441943e188c2 0x282421e84a29067 0x10ec27e47318e62) (w 0x79c2bd47318e62 0x11843984b4f8b06 0x2e0607f84b28e63 0x14d629a853707b9)) (q (w 0x21cc29bcbd51111 0x12c405c847c9733 0x9142e24bc9896a 0x2eea5e6c6750cf2) (w 0x15e25ddc1810036 0x2a925ecc3e90b12 0x2a9632486750b06 0x2eee0a28bbb1339))) (q (q (w 0x27ec5dd866d10d5 0x2f343c587810d82 0x14bc22d8b81101a 0x1c343ab874b038e) (w 0x21ec21d84470e0a 0x178c440883110de 0x2e6431185e70972 0x29dc26284cb089e)) (q (w 0x14be44384cf0f82 0x117c10686c717a1 0x268427e86490c9a 0x8363c0878713f6) (w 0x1e14382845f09f9 0x19d45e685b90eae 0x10ec2258447041a 0x2e6431185e30bce)))))) (q (q (q (q (q (w 0x220c443886f10f6 0x182a106c52f089e 0x144429b452f838e 0x1994440420d841a) (w 0x83610688850bc6 0x180229bc273074d 0x10c420c4785853a 0x178c33588809063)) (q (w 0x83453bc87710f7 0x18240578466841b 0x4445db4b998c16 0x2eee4f68544976f) (w 0x27c42a24bd18cf2 0x1d6c5e64bdb8746 0x1c6c5cc4bdd8e1a 0x35606a812e8e37))) (q (q (w 0x2e662c084070af5 0x12d25efc2e90c89 0xb6c1624be187da 0x2f9637d83a697c7) (w 0x1fa40ca8bbf1019 0x21ec43b8461177a 0x21e444388850c46 0x21ac43a8889041a)) (q (w 0xe82435cbc7168a 0x18b42e0832304fe 0x9fe33d86790c5e 0xc9444085c91755) (w 0x2c1426e87c10bc6 0x21f443885490972 0x221c106887910d6 0x2f222e0c86d0b86)))) (q (q (q (w 0x2d4c3e0c3d307d2 0x21e443585470236 0x2d1443d85c1041a 0xf442c488f48a8f) (w 0x134c57c811a8b83 0x2be622d860c8237 0x2a963c189a11549 0x4d439786bb0d7a)) (q (w 0x203443d88770a32 0x6b40d087970fd2 0x22244428623036a 0x151c08d84b9110e) (w 0x150208dc20d10f2 0x13642a481ad10f6 0x21ac08d83d107a6 0x14fc10688790a8e))) (q (q (w 0x21e42a381b50f2e 0x46e5ea8b45041a 0x88a106c2bf0605 0x2f8229fc6c50da6) (w 0x171c5d14547821a 0x1fa608d8b5b0f2f 0x19ea435c3330765 0xbc0fe487b93da)) (q (w 0xb1a5dfc57b0af2 0x2f1e184830705b2 0x17e25eac10b03f6 0x3ac2544be78b92) (w 0x163c1ee40eb88c6 0x137c26a83dc88c7 0x2fae0888be097d3 0x2fb62bc84051711))))) (q (q (q (q (w 0x13a627884e907b9 0x2e2c278c49d1619 0x163c5864bef8b0e 0x2f9c5f44bf187a6) (w 0x2fd61a1865a97e7 0xe925fbc36f0745 0xcb432b4bf986de 0xaf41844bfb8c76)) (q (w 0x2ffe196865897fb 0x16ac2e58b831065 0x2e2c586863d0bf2 0x46c5ad887d0b0e) (w 0x21e2600cb5310f2 0x196a600cc010fd2 0x196a601c58d066e 0x171c2c885fb042a))) (q (q (w 0x30066008b52980b 0xf5c586858716a5 0x300443e8bf109a6 0x2782269c5c30236) (w 0x15224f0c5e70bba 0x77c3214c018a16 0x1e5c2e14c07882e 0x134e5a984d30236)) (q (w 0x2d6a51ac7c11469 0x218a5adc11b0b0e 0x2f9c44044d389a6 0x113c44185870bc6) (w 0x21d4438887d17d2 0x29dc28884b90e62 0x2206269811b110a 0x2222441c36f1445)))) (q (q (q (w 0x2eca3f4c8810fd2 0x2e1c419844f0ba6 0x21f44388be917f6 0x220444484d30236) (w 0x2fb426945d396b6 0x1fa4438855316b6 0x83c2278b549103 0x22042e9857b177e)) (q (w 0x2d6c43887e90aa6 0x46a2e9cb5310f2 0x2f9c2e147e993c2 0x174c438887d1612) (w 0x218c3f484d30236 0x134e31c8bfe8237 0x2daa2e1c4ab0609 0x37c0bf45d386de))) (q (q (w 0x218c332811a8fd3 0x218e1bf83b28237 0x13fa438c2bf16f1 0xdd43d0417b82f6) (w 0x21f610b84168f43 0x2c5c38983c707cd 0x8c02580a50d22 0x129425184fd09fe)) (q (w 0xf9e31e8658878f 0xa0e14186c30db1 0x1b6650e87150829 0x1c4e2c8858703fd) (w 0x1cfa1e3c461078d 0x22062a2873d154a 0x278633a842717b9 0x29de30582a50609))))))) (q (q (q (q (q (q (w 0x19224d6c9ad0a89 0x17bc2f986751526 0x3c40c14aa58c46 0xb3616689ca96a7) (w 0x1dae386876b0c61 0x2d5623a81090965 0x19ea218c4310bf1 0xb6c1614a87950e)) (q (w 0x2d6e14a85fe8587 0x17fa218c43111e9 0x27ec1e348f58b8e 0xf1e2a2873b141e) (w 0x29d242cc85909fd 0xaac56c4b878cd6 0x123c23e4ad986de 0x2ffe26a847c9767))) (q (q (w 0x196a604c20f0afd 0x7f2605c58d068a 0x11842524c0d841e 0x304623084a2981f) (w 0x26aa609c6230dc9 0x26d260ac0e108c2 0x27fc1ab49b5864a 0x3066139887e982f)) (q (w 0x21ca60dc3251755 0x18ec32c411b8236 0x307606f8b3690e7 0x17e260fc0df0dd1) (w 0x15e2610c3dd0866 0xd0432d4c238b0e 0x21ee43d8544984b 0x195c613c4990c85)))) (q (q (q (w 0x2f4628f8bd09853 0x722615c13d09fd 0x224a05cc02b0172 0x178c4494c2d88a2) (w 0x14444414c2f9142 0x30c622788929107 0x30ce44984530f31 0x226261ac4511131)) (q (w 0x2d9a61bc8a3089e 0x147c5114b678a3e 0x11443cc4c3986f6 0x30f62ee88929877) (w 0x1e6261fc325114d 0xdec4544c2d985a 0x310e1ba867a9883 0x228a622c21b04d9))) (q (q (w 0x2d845fc4c319862 0x133c1928bda988f 0x4fc0a0869097b7 0xc7c1bb83a29893) (w 0xe8c16986789897 0x2acc5fc42d386ee 0x14b41ee4c4d86de 0x31462a48c4f8a62)) (q (w 0xc761b4831d0745 0x2274008800d106d 0x310662087ea98a7 0x30ea62ac6230c11) (w 0x22645398c3b8526 0x21a42ee88a309d6 0x26d43e14c578bd6 0x1e64228889909da))))) (q (q (q (q (w 0x9cc1488293111a 0x188c2f588690972 0x27944548c57114e 0x26a445285dd1146) (w 0x179c44f85e31142 0x228c3008409080a 0x3032276c4090bba 0x26a6300802704ce)) (q (w 0x2f42276c4ed1125 0xa4413549b586ea 0x188c288888093cb 0x303628989fc9103) (w 0x227a629c00718a5 0x224c5f385e70b0e 0x161c5f94c579612 0x179c398889f112a))) (q (q (w 0x224c25c889d1122 0x18025f9c8990a22 0x316e44c8c599876 0x317628887311125) (w 0x224a440c4b91101 0x27ec60884fd0882 0x118433a8781141e 0x318603c889298bf)) (q (w 0x6543cc880f182a 0x317c28c87eb0356 0x2ce458287c3112a 0x22a431188811132) (w 0x22442dc85c90b8e 0x229461784b9113a 0x1f0c420888c9103 0x22643f584dd035a)))) (q (q (q (w 0x47a420c5110a32 0x1e8419380330196 0x2f7415786c501ae 0x119422f82cf096e) (w 0x71c304860b08b6 0x1d5c36486db0d42 0x106c3e18bcd0eaa 0x22744488b0509ba)) (q (w 0x12e444d8835111e 0x188c33c8675048a 0x223414e8c2c8067 0x19e4019836f1132) (w 0x27ec3b087831082 0x1dcc38186ad0d32 0x1594324877b0ee2 0x17fc581858304e6))) (q (q (w 0x191c44086230bf2 0x166427684b9113a 0x197c45488a50bda 0xce617866d1116) (w 0xcc45384db17e5 0x30bc32f88a9114a 0x197c62e88a88067 0x227c2f38892823f)) (q (w 0x47c62b8898855f 0x30bc25c889d1122 0x47e0198895114a 0x51c44984410a05) (w 0x71c053874b0d1e 0x1294304860d0046 0x283c4fd87611822 0x160c2b286490ee2)))))) (q (q (q (q (q (w 0x220431185f91606 0x2254230811f114e 0x19b4454888b0066 0x20d4447889d0cbe) (w 0x30bc2cc84ed0972 0x19ac44b4023914a 0x30bc3328c2f0046 0xce28883c68047)) (q (w 0x8c053cc3d1145 0x216042826e8047 0x9b208fc36f0ded 0x80413842cf8512) (w 0x152c2d4432795ba 0x1f0c5a3888c8b53 0x139427381ad114e 0x19ec55183a489cb))) (q (q (w 0x1a862cf867689cf 0x290a3aac23704d5 0x2f9c584484181c2 0x22442c38c5b1103) (w 0x227c2f188a1113a 0x21a42ee88a30bce 0x228a521c8930bd6 0x17ac43485dd18b2)) (q (w 0x7bc2bd4aa39126 0x2d1e2d785fe9673 0x2a8c61d857504d6 0x227c2f188a10046) (w 0x21a42ee88a30bce 0x17fa551c8930bd6 0x22842ee88a30b92 0x26646094bcd8bc6)))) (q (q (q (w 0x1374256836f0f86 0xa4444a8575111a 0x22745e683e117ce 0x13b425c889b111e) (w 0x21a42f3889f0046 0x226452188a70bd6 0x22a42ee88a31546 0x2294336888b0cbe)) (q (w 0x228433588970cca 0x1faa1f0c8930bc6 0x1cac5de870309ca 0x2c1444a8c1108c2) (w 0x225c31183e107ba 0x19ac454888b114a 0x224432f866d0cca 0xf7c27684b9113a))) (q (q (w 0x229c2f188a10046 0x224c55188991486 0xf8661a87988047 0x314a23cc48f08f1) (w 0x84c10044e5913a 0x21a60f7826a89db 0x60244dc13d1505 0xa442ff4999826a)) (q (w 0x2a0c55f8af29487 0x13c432a4aa386ea 0x2c346038b1289e3 0x2c4e16f82c4961b) (w 0x2e625880b90969 0x16042c181e71559 0xa242ff4bcd8af2 0x281650283a697bb))))) (q (q (q (q (w 0x7325f9cbb30969 0x10141f84c07816e 0x30ee25b84b3186b 0x114c3d44c3d88e6) (w 0x315e2c3868898a7 0x9c262cc1f7060d 0x6fa62dc1cb0392 0xc545024c5d8522)) (q (w 0x434083884c940b 0x160410981fc98bf 0xdb41d241fd8af2 0x2b3e567835498c7) (w 0x77c10882c70609 0x12da632cbc703fe 0xaac3064c6797e6 0x31ae538896898d3))) (q (q (w 0x218a636c2ab05e1 0x101c25a4c6f852a 0x5a41784c718812 0x1a6c0324c738df6) (w 0x1b2c33c469b8002 0x12cc0148c348d97 0xa42c04c35896e 0x188c3254c75804e)) (q (w 0x19d263cc9a118ef 0x12ca63dc7830c46 0x4144f74c7d89ea 0x2c08b4c7f8216) (w 0x42c60341178006 0x19da640c3070606 0x161c2bd4a939526 0x4e406281729907)))) (q (q (q (w 0x4e622788cc818b 0x2043c94c8591a6 0x1dc3d1407b80f6 0x224a03dc07b1032) (w 0x3c425243e187c2 0x321664288da990f 0x322640c844f103d 0x1fd261bcc371125)) (q (w 0x322e45888190266 0x230441481331001 0x254c2ee8912991b 0x324628f8544991f) (w 0x1ba2644cc891051 0x113c4874c9381e2 0x1ce264bc931192b 0x32664b3800d000e))) (q (q (w 0x326e14582850f29 0x22ec00680071075 0x274620889d0993b 0x1c0e581c904d5) (w 0x2eba64fc1e5001a 0x2ebe136826b00a6 0x1e6a650c46113f9 0x32964588ca388a2)) (q (w 0xb1264ec0111939 0x327a653c3650cd2 0x114c40c4c9f8022 0x1c006870e9953) (w 0x208e41180111046 0xdec28c83a915e5 0x2a4e549864a9957 0x20f2656c4530f25))))))))) (q (q (q (q (q (q (q (q (w 0x114c4664caf8022 0x1c0068cae9963 0x22c41e4caf91aa 0x32d622888d29967) (w 0x63265bc35f04d5 0x76a65cc0f502b6 0x17fa65dc0890116 0x188c5de4cbd849a)) (q (w 0x32ce0448cb2997f 0x9bc113808b0395 0x2332660c28904d6 0x330e3ce88d308a2) (w 0xfba662c9ad0c99 0x11845de4cc79732 0x854108826a9993 0x22dc22888b09997))) (q (q (w 0x8a45574ccd8f36 0x173c5ee4ccf84e2 0x65c65188b699a3 0x2b1e2288ac699a7) (w 0x33562888513100d 0x250a66bc48f09e9 0x1ee266cc911089e 0x1f4266dc805099e)) (q (w 0x165266ec947099e 0xea437b4cdf98e2 0x106428486708753 0x33862ff85928833) (w 0x236a671c5c70bf5 0x113c3d841398272 0x434045818c99cb 0x33a63118cc499cf)))) (q (q (q (w 0xc22675c10f144d 0x14444fe4ced83ea 0x33c629e843899df 0x301c679c08f0319) (w 0xf5c23e8c7c99eb 0x11443d74c7d87a2 0x33e622787cc99ef 0x248467dc4510f69)) (q (w 0x1fe428f894899fb 0x11444884cd599aa 0x2ba6574891e99ff 0x1eca4ddc9bb1305) (w 0x2512680c7b70c46 0x125c29d4d038c46 0x319e3348c668a77 0x329a682c66d0469))) (q (q (w 0x303a683c365016e 0xd8c13847278e4e 0x342e22987cc9a13 0x244c686cc5312a5) (w 0x243c22887a49a1f 0x2b1c67287a29a23 0x1502672cd0f158f 0x29f2687c3d107a6)) (q (w 0x114c3d54a7d99aa 0x2da40894d13922e 0x7e41374d158966 0x154c2bd4d1798ea) (w 0x9ba68cc66d0cd2 0x301c68dc0250056 0xa3414488229a3b 0x46c0fb88249a3f))))) (q (q (q (q (w 0x2e3a690c5e50bc2 0x348e32b86590812 0x12641e98b8f0cb5 0xc0a692cd230c86) (w 0x15411b4d2784ca 0x8440ee8ccb04de 0xe0c1d94d29842a 0x34ae2c385fa8707)) (q (w 0x34b640c84510f25 0x195a697c28d0c01 0x34c631d868505c2 0x1c92699c4110a01) (w 0x141f84d358f06 0x164a69bc47d1792 0x194e32982190812 0x206269cc5111039))) (q (q (w 0x16342bd4d3b8bd6 0x2176261885c9a7b 0xe5a406cd3b1019 0x218a1cac39503c2) (w 0xccc18143978666 0x231426187c49a7f 0x229c26187c29a83 0x351601780b89a87)) (q (w 0x196a6a3c2550bfd 0x130c3e94d498666 0x12fc4ab4d4b897a 0x1f3a6a6cd4b0fc2) (w 0x1eea6a7c927099e 0x2fc1634d51899e 0x72230bc2df0c2e 0x24d26a9c15d02c2)))) (q (q (q (w 0x255a6aacd4d1a9e 0x12fc4874d5799fa 0xb7c1814d598f9a 0x357651389ee9ab7) (w 0x1c3a654cca91051 0x101c5b84d5f8212 0x340e44d618962 0xa141c783b29ac7)) (q (w 0x17fc12a8c9e9acb 0x35a602a826a9acf 0xc1c18180b7058d 0x35a66b4826e9ad7) (w 0xc0a6b6c6651055 0x9ba6b7cd6b06ba 0x196a6b8c2170426 0x25ba203c4b1080e))) (q (q (w 0x179c4b74d738bd2 0x29960448a649aeb 0xbb238bc6d70e2d 0x19e406182a50c42) (w 0x1bc43c1817306aa 0x20da6bbc3750d66 0x154a07ac0f501f6 0x12ac23c40fb878a)) (q (w 0x12ae2b085d688f3 0x31fa2a9c55f171d 0x352c6a745d7821e 0x3d607e80f4971f) (w 0xb3a3cac0110f29 0x4446764c7f8452 0x2fc61ea8bf099db 0x2f52203c4df080d)))))) (q (q (q (q (q (w 0x156c3b54bd5800a 0x1b661dc86d88ed7 0x24a691ca711a45 0x1e52048c0910006) (w 0x19bc633409383ca 0x319e1408caa8f2b 0x1cb264ec8bb1939 0x7d45e3472d804a)) (q (w 0x352e1bd8a8e9957 0x13b25d6c0031759 0x15126a7c02f0aea 0xe2c1d94d798e82) (w 0x11443db4d7b8652 0x11443fa4d7d9246 0x93411b4d7f8f22 0xeca6c0c26b1ad2))) (q (q (w 0x2c243c64d838652 0xf461e887749b0b 0x1eb2594c1051651 0x140ff4d8788a2) (w 0xb6c6b78d89858e 0x157c2b085fa9b17 0x248c1f289769b1b 0x188422d861e9b1f)) (q (w 0x364e1f884b49b23 0xc1a6cacd810bfd 0xf442ca4d97804a 0x36660fb8d2287a3) (w 0x366e08282c10611 0x32b640f81b51959 0x3ea6cec059175d 0x2e642c94d9f8b6a)))) (q (q (q (w 0x32a43c945938af6 0x368622889209953 0x1e4a6d1ccc91039 0x32b26d2c81f036a) (w 0x2ca40084cad889e 0x369e4fc86f69653 0x36a61ba862317a1 0x195a656ccad1031)) (q (w 0xb7c1824dab85d2 0xdd437b4dad8cae 0x36c60088c5a9b5f 0x1c00680110e91) (w 0x331c2c04db392d2 0x27bc2eb8a2c998f 0x303c4934db58012 0x24da6dbc9551272))) (q (q (w 0x32d26dcc9330c46 0x26b43274cb5832a 0x36ee2e785fe935b 0x2326dec4930965) (w 0x36fe1378d69004a 0x28ba6e0c22904d5 0x27e433c4dc386ce 0x14c0464dc58a56)) (q (w 0xdfc1be8c9e9b8f 0x372e14a83969b93 0x2c05a8d0506c9 0x2b8e14d8ae29a0b) (w 0x17ea6e6c1030609 0x14c45824dcf8b5a 0x21c4107820c9ba3 0x259c311896c841b))))) (q (q (q (q (w 0x188c64c487192d2 0x340088749121a 0x73a438c871000e 0x1574003800d0022) (w 0x25b60fb859292d3 0x7226e9c2b50125 0x7940068dd58022 0x218e14288629baf)) (q (w 0x26026ecc4930c85 0x251a6edc9850c46 0x25126eec8050a32 0x37226efc8030a32) (w 0x124c1764de183da 0x188c4534495892a 0x350e6a188949bc7 0xd926f2c29304d9))) (q (q (w 0xc121c0c38102a2 0x7c601581f11ba6 0x2c026f3c451103d 0x12cc25b8a2d080a) (w 0x37a62618c0e9603 0x15f26afcced1abd 0x9c6cb457d87be 0x136c27781149b2f)) (q (w 0xafc15a86429bd7 0x37be0fa82709bdb 0xaf41b280b50609 0x37ce10b85929be3) (w 0x18026fac2650c01 0x42418243d187a2 0x37e60fb83029bef 0xc1418381f31ba5)))) (q (q (q (w 0x37f614d86009bf7 0x27b62a289ed0ded 0x16446ffcc291a91 0x380e310878c9c03) (w 0xa6c702c58b0c01 0x382614588689c0f 0x382e4158665104d 0x383632b8c270cb5)) (q (w 0x3822707c3410b1a 0x39c5564e09845e 0x195a556c31b0986 0x43c62c4e118682) (w 0x2f540fb8cc69c27 0xaac1794e1581f6 0x384419e89689c2f 0xcdc4b44e118cae))) (q (q (w 0x27d437b4e19865a 0x443df4e1b874a 0x1f5c00387d7001a 0x3400387589c3b) (w 0x72a70fc95f0022 0x2112710c011000e 0x245c008800d000e 0x389615b83029c47)) (q (w 0x389e2f485e512dd 0x4cc3fc4e298236 0x38b60c089c91c57 0x38be45f85e11179) (w 0x161c718c65f1c51 0x387a719ca2f0cae 0x161c5df4e358bca 0x20cc32f8e349c6f))))))) (q (q (q (q (q (q (w 0x2dbc5178e330c76 0x20ca5b7c3b3052a 0x197c70f85e513ca 0x3400381c90396) (w 0x7943238c6b0022 0x2dbe5b7838b071e 0x17e2719c5e11c3d 0x2aa271cc55f0ac2)) (q (w 0x2dbe5b78e3b8536 0x38f630587650d79 0x24e231ac6350cad 0x38aa71fc9130822) (w 0x17945e04e2b828a 0x7940e481cb13ca 0x3400880071c3e 0xcf42b085c70b9e))) (q (q (w 0x2cda4f2cb6f0682 0x17a438f4bc18822 0x390e2f4895a9c83 0xd0419e8e41000e) (w 0x390c0064e4196de 0x2dbc19e83411c82 0x390472180109c83 0x38dc5b78341067a)) (q (w 0xd044b4833304b2 0x327a720cb6f067a 0x390441982911b1a 0x20ce5b78341067a) (w 0x9aa5b7c2011ad1 0x2252720c1e70436 0x1f3a721c7cf183e 0x20ca722c0f101be)))) (q (q (q (w 0x389a419c9e516b6 0x279608d80fb177e 0x46c4f283291c69 0x2d6e2f2894093cb) (w 0x279610a829113c9 0x351600180091a89 0xc013823704d9 0x4f40a287e49c6b)) (q (w 0x392609a87ec9c8f 0x1f1440880e11165 0x1f0c07088949c97 0x27943004e4d9c8a) (w 0x197432f85f90b9e 0x393e34085fa93cb 0x1c7a00ac00d0029 0x256c0068011000e))) (q (q (w 0x279472783b292b7 0x32660088c9893cb 0x17ac727c5e51235 0x46c729c65f1ca3) (w 0x27964f282911cab 0x46a72bc5e512f9 0x3c417a4e599ca2 0x397609987e89cb7)) (q (w 0x88a72fc3150745 0x39861a983550092 0x21e4731c5eb1225 0x3996595852a90f3) (w 0x1612733c5e9129d 0x11846344e698802 0x183427c867898d3 0x1bc43b1878306aa))))) (q (q (q (q (w 0x18c4370876c89f3 0x1952306c2d10562 0x236a2b1c5630abe 0x236213ccaf104f2) (w 0x274a318c97f13a6 0x14646e246e196c2 0xd147114b6186f6 0x21c6f24345867e)) (q (w 0x2c2e0f08b0a9b8b 0x60260bcc170a01 0x39b60a28e6b80ee 0x1c323adc75b0b89) (w 0x146c3884e6f8a36 0x14747374e718a3a 0x39ce3028d6a9cdf 0x37ce39b81f71be5))) (q (q (w 0x8473081d103d5 0x5a470b82ab18da 0x840f54e758dde 0xc64188869283d7) (w 0x39e60a889ee9cef 0x24b273dc0d702fd 0x8c41364e7d8a9e 0x31d663a8cc69cff)) (q (w 0x1162740c4551795 0x1c14349871904fa 0x90c2de84cb0e22 0x19ec2a2862f0c5a) (w 0x1d0437e8783151e 0x1c6a22cc3a30e02 0x132c288851d0ec2 0x304c54786fb098a)))) (q (q (q (w 0x178c48745bd8746 0x1c162c386568d27 0x34f238cc4ef0cb1 0x4cc3fb471b83de) (w 0x24c451d86009a7b 0x3a162f0892c9d07 0x3a1e48785dd1261 0x39d2744c4ed0c01)) (q (w 0x12434786d10daa 0x3a2e2dc8ba29ceb 0x183c390862908cd 0x16940a28c490c16) (w 0xd4c1aa80e901da 0x5a437787611c2e 0xaac1b783a30df6 0x1696349892e88cf))) (q (q (w 0x1bec1d146938cca 0x19ac49247218dde 0xd5449781451d1b 0x211c473872108ce) (w 0x225449982ab06de 0x3a1a233c8cf1036 0x9b42d78a631a56 0x27241d2807304e6)) (q (w 0x1bd437786970df6 0x19ac492814506aa 0xaac40d85a506de 0x1a4c2338a151266) (w 0x119e44a88cf1166 0xd4c05280211ce9 0x1bbc70b8c6d06aa 0xaac1d186fb02d2)))))) (q (q (q (q (q (w 0x39d6742892e8e43 0x168e33d85a30a01 0x243c2f185e70e41 0xdbc12c884711ce) (w 0x2dac74347219266 0xdbc492851114c6 0x3a3c33585a49d1f 0xc543e7819b124e)) (q (w 0x22544678721142a 0x119e45984670d26 0x1c86148828f1521 0x6041ab80731889) (w 0x2a46039826e942b 0x311609981ad0fed 0x3a3e03c81a90f49 0x285636086991429))) (q (q (w 0x3932748c2911d0d 0x27c0644e938366 0xfec314862b084e 0x19e433d817302fe) (w 0x1e2c35a86970a8a 0xd5450a86f50e8a 0x6943fb81330a3e 0x32649488e70232)) (q (w 0x2d244eb8e8f0fed 0xd4c72082f68c53 0x1aec35e86f113e6 0x1f3c726890f0c52) (w 0x32644a82ab0192 0x1bd434b8e9302fd 0x3244938c4506aa 0x22cc44a82ab1d22)))) (q (q (q (w 0x1c8449340c99266 0x390c03c890e8c53 0x6940d4830b0f4a 0x225449982ab0766) (w 0x6b4314462b9166 0xd9c1ba87f70c56 0x1a4c40d88b30192 0x28040c240c988ce)) (q (w 0xcf432c462986ae 0x3444493462b8c72 0x32423381a1033a 0x119e2c486008193) (w 0x24ba349c0ed0d0d 0xfec38347218cca 0xf4246809f0036 0x5fc2a286790852))) (q (q (w 0x1e040ba81730302 0x1bbc35a86970e82 0x4cc28f83550dea 0xb64424403d86ea) (w 0xb6c16c8a2e813f 0x22563108a9c8853 0x13b2206c40d0c01 0x144c6154c45804e)) (q (w 0x176c73e892e9c87 0x120c3194e7d8bb2 0x3a3e367868c8c67 0x243c2f1865f125d) (w 0xd4a064c0c9126e 0x188457c4e919c82 0x3a4e2c7860095f3 0x3a461558e9118d9))))) (q (q (q (q (w 0x2aba64acc95124d 0xa4c6884e9580b6 0x1bbc5704d11924e 0x17ac4874e978df6) (w 0x188474586769d33 0x3a2e49689310e0a 0x32474dce9910e9 0x29cc21983dc8193)) (q (w 0x7a41784e9d8bfe 0x17041ee41e98632 0x1a4e07486928633 0x385a74fc295179d) (w 0xc6c54f8ea19366 0x3a9628886789d47 0x71a753c5e91259 0xe82364c68d0d92))) (q (q (w 0x1e5c4984ea993ba 0x183a3cbc92d0bbe 0x1db40e3860b0c66 0x17943cb892e8c67) (w 0x1e5e2f2892e8edb 0x18ca3b6c5e90ed9 0x393440d46338e9a 0x3a7624b8e9c9d57)) (q (w 0x51422c85a31899 0x24942f185d90a22 0x239c3328667125e 0x1bec4fd88471252) (w 0xdbc1d186fd0f06 0x116649a89271166 0xd5c33d859f125d 0x1bf437787830cca)))) (q (q (q (w 0x1fdc58f8b330df6 0x14445ed87cf031e 0x22cc1b78927124a 0x116440d89350cce) (w 0x159c0e34459926e 0x19dc325874b0b36 0x132c3c189a11cde 0x304c2de86fd0dfe)) (q (w 0x2a3a2dec3a3151e 0x16f44994b1f86de 0x24a4459892706de 0x24dc22c8db911ce) (w 0x153c6634459926a 0x7dc62c892f0202 0x3244878a630bc6 0x24d419287cf0616))) (q (q (w 0x298a2a7c4591d36 0x3a6c06480fd18b2 0x1e2c1398a148b7b 0x14440a286f71c36) (w 0x3ec6634a1586de 0x7dc62c81010cd6 0x22cc50a892514c6 0x3244938933126a)) (q (w 0x16f440d4a159d36 0xc943e7854f142a 0x24dc49a84590616 0x153e2d1835688b3) (w 0x16f619683371091 0x17fc30085d108c5 0x2f2c10f835288c7 0x12243b581d305a2)))))))) (q (q (q (q (q (q (q (w 0x1e0c33d8679084e 0x1bec37e83fb0dde 0x14441b783a51106 0x12263c18a8483a7) (w 0xd5c1a980ab0599 0x1f3e2b28a62859b 0x16f437e87831d16 0xdbc1398289074a)) (q (w 0x32422c88b3126e 0x1f3c7414a158bda 0x17b443a8459142a 0x1cc10d8a4688b3) (w 0x116622c8e868f9f 0x31641818d691a39 0x3a6422c4a1583ee 0xb7c6924459919e))) (q (q (w 0x1f3c1ab4a859a46 0xd523e7c1451392 0x1ae4377899d138a 0x27160a283a50df6) (w 0x16942e38d110bfd 0x1d566b487549a23 0x344622c8d111261 0x3ea4f7c0f713dd)) (q (w 0x34a40fb85930cba 0x32546884d1d8192 0x102443e4c9590ea 0x196243ec6cd0c6a) (w 0x2fec31d84170812 0x2e1610c8b8497f7 0x32543cb865f08b1 0x325613988f488b3)))) (q (q (q (w 0x344616d82e10605 0x206c184854d0bad 0x22cc27c87cf054a 0x1ae437e80c903ee) (w 0x285227cc6fb0dde 0x2fe41d182730616 0x13e44924d2386de 0x199433589331b72)) (q (w 0x348c2d28935126e 0x24dc1b788e914c6 0x21d406488cf1166 0x1466044f99d32) (w 0x1f3c2de83ef1036 0x1ae43778bf10cb6 0x1bec49288811482 0x7dc691866b0b0e))) (q (q (w 0x1164474892b14c6 0x233c459893706de 0x386e33280c909f2 0x1fdc737c1951035) (w 0x19ac49287a10f9e 0x1ae437789fb0f06 0x24b469186fb0dfa 0x24cc70d89310bb6)) (q (w 0xdbc22c88e90cca 0x32446788b3126e 0x348e04089c88f9f 0x386e3e78ea710e9) (w 0x196c2de85cb1745 0x24ac70d85871102 0x32427c845911d2 0x39b40d587a489f3))))) (q (q (q (q (w 0x24943d087f71cde 0x1e0c4fd86ef0cd6 0x1ae433289330dfa 0x116413b8bf90df6) (w 0x1f3c43a84f91262 0x169445988cf126e 0x27a2dec65f09f3 0x9bc1848d290492)) (q (w 0x3a140fb8c59148e 0x27244ce807301ae 0x24bc06488b30d72 0x17dc16f8684813f) (w 0x28541818d6b1be6 0xe941d383670616 0x34723e7c73703ee 0x9cc50a8d810bfe))) (q (q (w 0x7dc5cc89eb0f9e 0x1bec32e8e8501f6 0x24ac2de892f013e 0x13e422c80c911d2) (w 0x24b204fc8cf124a 0x27c40d85e11c2a 0x13e432e85bd125e 0x27e27c86610192)) (q (w 0x27c43a85bd0f2d 0x24b451d8736813f 0x197407d85d90bc2 0x27c2de892f09f2) (w 0x1db443a44598192 0x27e04f84f908b2 0x39b222cc1ed1ad5 0x1a6a27cc511164a)))) (q (q (q (w 0x374216803f048e 0x5d41ab867b01b2 0x1adc34c87831692 0xdd43a2873d0d82) (w 0x188c40340dd8266 0x178c49045bd9006 0x29ac4b7469b92fa 0xc5c1d1476d938e)) (q (w 0x25ec2f1891e8f9f 0x24ae2f188d890eb 0x12f46d049c7919a 0x29ae2f589229477) (w 0x251a36fc6df0565 0x139268ec98b0a22 0x24826d0c385070e 0x17843ac4df380f2))) (q (q (w 0x1cc4f44e1b8e3e 0x284e5098e5a9cdf 0x52251dca3b0a89 0x25f2000c0010d5e) (w 0xeec25441498bc2 0x9bc08d46af876e 0x71405586de9d07 0x46c2f288a08157)) (q (w 0x3a165d7811a8dbf 0x46a22ac4551ce1 0x179408d4e8784d6 0x3c45ab8b7a9d17) (w 0x3a6e028817696af 0x2394753c5e311f9 0x3abe1bd87f49d5b 0x3ac648d844f12f1)))))) (q (q (q (q (q (w 0x3ace08d82931669 0x34aa75ac6651499 0x46a127c255049e 0x2e443824eb78bd6) (w 0x3ae62ec89429723 0x1ed275dc4bd0a89 0x28ee51d8545097a 0x3af62f185d91239)) (q (w 0x3afe6bf851f1af9 0x161c4514a3b9476 0x11443d94ec1913e 0x11842954ec3923e) (w 0x17ac2f489189d8b 0x15fa764c11b1d8f 0x1ec08d4ecb8b1a 0x15142888cfe9d9b))) (q (q (w 0x125c20484f299ff 0x2472767c6590cae 0x46c768c5eb0bbe 0x3b562ef87dc9da7) (w 0x30fe5588c3f0f85 0x2bd65588af50f8d 0x1f3476bc5e30fb5 0x3b6e28889ac9db3)) (q (w 0x128472680e70f75 0x3b7e2f587cc9dbb 0x14442f285e9078d 0x238c4218911123e) (w 0x3b8608d85eb1246 0x3882771c5e30eb1 0x2c92710c1e5001a 0x1eba430c8610a26)))) (q (q (q (w 0xf1a772c7b10b8e 0x1ffc47d88570a26 0x259c64c43c792f6 0x177c2e3891c9933) (w 0x1e62773c5eb1ca2 0x20c2774c7b5062e 0xc0a02dc05b0b62 0x5244ba45b18392)) (q (w 0x1edc28887a68293 0x34e669c882e9063 0x3bae400837b1309 0x3bb617b826106b1) (w 0x1bec1ab825b0749 0x3bbe35d86b90de2 0x1fd2778c5eb1161 0x1e82779c911027a))) (q (q (w 0x35aa77ac9fb0f06 0x98c6264ef783e6 0x51477789c904be 0x155c3244eef86de) (w 0x14445ba4ef98ab6 0x3bee2c3865a96eb 0x3bf649280f1112d 0x3bfe1e283bf0af1)) (q (w 0x2782501ca031cb5 0x374c5bc4e5b8f06 0x39e60aa8e789e03 0x25f44a084bd078d) (w 0x1c0088014878f 0x3c0e0a2888a802b 0x16c2782c2131ad5 0x1a9407945b1839a))))) (q (q (q (q (w 0x14de37d853681e7 0x1ffa352cded0cb1 0x3c1e3fa8ded8822 0x1c7a784c5eb1125) (w 0x208a785c00f0026 0x2472786c387070a 0x2482787c91b0b76 0x1d0a788c893062e)) (q (w 0x3c4e00680070022 0x3c564bf85111281 0x1c12773cee71745 0x17345d14f178c72) (w 0x3c6e31c86569e33 0x1b6458b83e301d5 0x13fc281850d0a1e 0x9542fd40eb88c2))) (q (q (w 0x2c5e1248e2087c7 0x60278ec1e718d9 0x20cc4be4f1f8266 0x279a790c97f12f2) (w 0x39b43d14f238686 0x2047164f259032 0x3c9e45a8911103a 0x262c402889b128d)) (q (w 0x2a0a794c8c512fa 0x20144168f2b8266 0xeca796c8c51316 0x3c9a797c2951a8e) (w 0x87c4bc4f319332 0x27244174f339182 0x3546e64f35918e 0x78415040d58206)))) (q (q (q (w 0x2044084f3783be 0x3cc43f64f399162 0x1eda79dce2d1e63 0x248c4c28f3d88a6) (w 0x34f669e88b29e7f 0x1af437889f31dd9 0x177c4a94eed8d76 0xf1e1e3892e9e83)) (q (w 0x18327a1c2950765 0x1e8433c80a3090a 0x1e0c0b9877f0a56 0x1aec35986f11466) (w 0x12161ba80771332 0x1f443e28d230f75 0x1c426460d8f9a 0x6e27a2c011001a))) (q (q (w 0x3c4a7a3c3b3053a 0x133c4904f1392c6 0x266c2278f498f9a 0x3d2e0d48ac69337) (w 0x3d364a381451189 0x231249ec93d1e89 0x18346918f45899e 0x1e3a306ccdd1e92)) (q (w 0x3d2422887b5099e 0x1eac00a4f4f8a8a 0x1eae2888922802b 0x3d463f184cf1315) (w 0x3cc64088f391e61 0x2c9a7a2cf450f89 0x20127a9c7cd1916 0x147c4914f558a3e))))))) (q (q (q (q (q (q (w 0x14446be4f578fea 0x210c06e4f598a8a 0x1b0469187f51246 0x14447a84f5b8e8a) (w 0x12fc49b4f5d9e9e 0x3d544c54f5f8fc6 0x3d767ae8f589eab 0x39ae3d28e6b1035)) (q (w 0xc1a1e3c5e5078d 0x2044cc4f61950a 0x15127b1c8071246 0x298a7b2c5431336) (w 0x12fc3ec4ee19dc2 0x3da60ce8ac69ecf 0x3dae4918f0f0cf5 0x24dc49a8db90cf1))) (q (q (w 0x1444592899c9edb 0xc140fd8114964b 0x39427b7cb790606 0x31ac0494f718cd6) (w 0x1794335897e9ee7 0x3dde5f68d489eeb 0x3de61c683891279 0x2c964588b251221)) (q (w 0x3dc47bdca6b0bd6 0x19747bec0e1097e 0x3e0603b8c149eff 0x26727bec6611ef9) (w 0x247c7c1cc0f1416 0x3df42f588b11222 0x3df67bf80e1097e 0x19bc7be4f7f8cd2)))) (q (q (q (w 0x23dc01989729f0b 0xce49f897710a6 0x25044bd8f150e4d 0x3dfc7c285e50cda) (w 0x198c7be80e1097e 0xe343fb4f7d9efa 0x22cc14a803d0766 0x24dc42388e71252)) (q (w 0xbc61d48499092 0x6e27bfc307096e 0x77c1cc83b30532 0x34cc390429983ba) (w 0x144469186bb1466 0x24dc459890f028a 0x137c20b4721924a 0x243e199878d0cae))) (q (q (w 0x1b04798899d1e4d 0x9440bb4f858e8a 0x3d927c3c38d0766 0x3e162a18a7d1f0a) (w 0x27ec79d817b1e4d 0x3d943a2873b0d82 0x5ee2a18a7d1f0a 0x3d646be8cff0f4d)) (q (w 0x33fa7c2c6b90e76 0x3d74418894919ba 0x2d7c79448319e9e 0x1aec35c86f10e76) (w 0x27f25afc54314fa 0x18347988f27028a 0x4642a18a7d16be 0x51426789fc8c1b))))) (q (q (q (q (w 0x219c64e8db30a22 0x3cd44a44cff927a 0x1ec4d888309e53 0x248c7a48b249363) (w 0x35c79ac5eb164b 0x170c3c64f89860a 0x187a2e1c6130c3a 0x15e27c5c6570ae6)) (q (w 0x3522328c4b10ca2 0x184432884ad0aea 0x170c1828d3f1f16 0xbfc25685808c23) (w 0x3e2e2ba84b68ca3 0x1e3432b8651060e 0x170c308861b0c2a 0x184608c8f888b87))) (q (q (w 0x6a40408b5f0305 0x35c328c9b1164a 0xf8c1d94f898232 0x1dc7ad43e3852a) (w 0xeec79d8f311e4e 0x5ec5af8f651e4f 0xf8c0bdcf4b14fa 0x15d427a83db0126)) (q (w 0xc1c25b84b307d2 0x184415c861d1f12 0x1c8408c85430b86 0x18463328f7d0cce) (w 0x3cc617e84af0b01 0x3d9625a85750c01 0x3e265ec829509ea 0x33fc79883091e96)))) (q (q (q (w 0x116c23686190c1a 0x199c39081190a86 0xccc19486651efa 0x4643284cff8c22) (w 0x13d424c861e8ca3 0x12dc25983e90aee 0x4642a18cff0612 0x194406b8f7d0e42)) (q (w 0x199c33286110666 0x1ec5b9883099ff 0x1ac0bb81a90262 0x3c9c2a2406b871a) (w 0x1ac53e8b5f0c1a 0x12e424d84970126 0x12cc27a855f144e 0xbe45cc857b176e))) (q (q (w 0x33fc160861b0c3a 0xca4199865101ae 0x1c8408c85430c22 0x1ae3328f7d0cce) (w 0xed44768f5b115d 0x6e42a2809508c6 0x13541d9838d14fa 0x1e3448782950972)) (q (w 0x2de415c86151ee6 0x964323833314e2 0x199c39081190a86 0x3dfa24dc06b1efa) (w 0x2de430e865101ae 0x3df4333872104b2 0x184624d806b0cca 0x13d41d88a731e95)))))) (q (q (q (q (q (w 0x2bfc22d846d0c1a 0x9641848b191a8a 0x3df439081190a86 0x184432880d700d6) (w 0x183633386650936 0xf6c1eb877d02f5 0x12cc61d83eb09ea 0x35c306861d096e)) (q (w 0x1994035849b0ca2 0x199c39081190a86 0x6a44d8406b9efa 0xc1c06b85c30532) (w 0x5ee197854303e6 0xa640d48e3b158d 0xa621f5c32f0a86 0x18747bf42998352))) (q (q (w 0xa644d880d7060a 0x1ac197817b07d6 0x3df408c85430e42 0x5144a4406b8cce) (w 0x351c435417b918e 0x6a43fb43eb852a 0x13e42a287a501ba 0x239c4598d550a22)) (q (w 0x150c4928937108e 0x96453a40dd8232 0x1e9c0a2879a8937 0x18360c1817f00ee) (w 0x18460848111039d 0x3dea035c66900d5 0x19462c38d490972 0x6e4390c3891b05)))) (q (q (q (w 0x3b42150c1e10542 0x9645bc866b0ca2 0x161c7bb46518666 0x3942457c8e9192e) (w 0x3a32328c0d70ca2 0x1fdc0d487a509f2 0x239c49488b3007a 0x33c2474c937108e)) (q (w 0x16ac15080690352 0x1c140ed8be90b66 0xccc5388a5b0b02 0x60a2d9c66b0f1a) (w 0x243c14e807b1f0a 0x444256866b0b66 0x35c2a1825911d2 0x389a2d9c78d0972))) (q (q (w 0x3ec3cb84ad0b02 0xb7c435878d0b66 0x2dc17f82c705b6 0x3df408c8651054a) (w 0x19ac79a45b380d6 0x16ce08c80d70b66 0x3942328cf2d12f9 0x17a44cb45b38b66)) (q (w 0x362c2c38dfe921f 0x3dfa4d8c33305b6 0x1c1425c88e917fe 0x24c16f82b70f1a) (w 0x19ac4d8886b052a 0xc141528a7104b2 0x12743214aff8666 0x2fc7c384b71d9e))))) (q (q (q (q (w 0xb1c2ba80bb0166 0xa840dc8dff1ee6 0xc145388a850c8e 0x12da150c333060e) (w 0x12e447484d515de 0xadc6d6878d0aea 0xc14152830705be 0xf43fb44d58666)) (q (w 0x211c47389291166 0x6a405f84b7126e 0x13546ff82c70aea 0x96457f8a850542) (w 0xa941838a710a86 0x37fa26ac333060a 0x389a321c3331b5a 0x165c21c48478b0e))) (q (q (w 0xb1c6ae806903c2 0x2fc283850517d2 0xc1451684b7096a 0x15d445786710666) (w 0x211c54282a103f6 0xc1c26a80fb0c86 0x9641998a71060a 0x3c9448840698a86)) (q (w 0x1b042f582a19162 0x46421cc8310e8a 0x4647be806b00d2 0x12da26ac66b0b66) (w 0x21241f180bf0ebe 0x363416d8093058e 0x1a426a829d0766 0xc1c08c8f7d00d6)))) (q (q (q (w 0x39442d98305054a 0xf6c74f809289ab 0x12dc259840509ea 0x150c5e38309017e) (w 0x1354194866b01ba 0x46403585b300d2 0xeb412b45059efa 0x34033822b0b96)) (q (w 0x42033c29d1b1a 0x19c0e4822b979e 0x3634516832903f6 0x172c0034067853a) (w 0x363403381ff0bfe 0x3742828439053a 0x16cc03482590cd6 0xca408c8f7d00d6))) (q (q (w 0x337c300406789aa 0x125c1eb841880d3 0x12dc259840509ea 0xc2400580bb017e) (w 0x19c72840dd978e 0x77c77b40679da2 0x35ac1098dfc83ff 0x1ac03381df065e)) (q (w 0x1ac12c81ff1322 0x3942033c067065e 0x372c780406b8cda 0x19a12bc33314e2) (w 0x3d845bc406780d6 0x35ba14ec33314e2 0xa6c1d981df03e6 0x77c700429b865e)))))))))) (q (q (q (q (q (w 0x19b453a4419865e 0x13561c78f428873 0x340f280071ba9 0x1a142fb89e48a0b) (w 0x141e1c58d8305be 0x2442033ce5300cd 0x5fc0408f39028a 0x101427a40818306)) (q (w 0xeca27ac4b3096e 0x16ce1818b79041e 0x19065298dbd0c81 0x34ea2e1c3330b85) (w 0x1884342406780ce 0x95e20c8256908f 0x212601684ad15ad 0x250427c81af0f5d))) (q (q (w 0x199c3ed88bf12fe 0x22be03386650bca 0x39aa474c0671da9 0x1a6477a4a539a7a) (w 0x1d1439d873d0f72 0x13e43c785450352 0x1f8c3ef87d10a22 0x1ec79d4ad78f8a)) (q (w 0x2bfe09a88b495df 0x15143a286c115dd 0x2b5c2a181a514fa 0x6bc03388af0cd6) (w 0x19ac457806715ae 0x2bbe2f287da95af 0x161c6a481270c85 0x25f46d487fe9633)))) (q (q (q (w 0x17947ba88bf12f6 0x2bbc58c81a516bf 0x2b5c45780670ce2 0x22be12c8ad714ea) (w 0x12ca56bc5871a91 0x2c660818dcd0c3a 0x2c643cb84bd1cad 0x2b5c033866515de)) (q (w 0x1aea3cbc8af0972 0x2dce2888e6d1cb6 0x20144a381330909 0x2ede4c588c50f6a) (w 0x24a44598db916e5 0x1e9449b892511ce 0x2454421803c8f4b 0x248c3fa88b111c6))) (q (q (w 0x12f43d28dcd054a 0x17ac5db84c50996 0x3b7c0d781a514fa 0x150c17785990cd6) (w 0x12e456b85ed00ce 0x2bba494c797115e 0x352577c92900ce 0x2f64259803508d6)) (q (w 0x2a0a06ac10317d6 0x34f445986bb0de2 0x294c49787f7126e 0x69406a8e57097a) (w 0x3ec3388aef035e 0x2b5c3cb81ff1252 0x23a406ac8af0972 0x3cdc174886a8f2f))))) (q (q (q (q (w 0x6bc06a8ac6915f 0x17a43ec40d58f2e 0x3b82474c0670f2f 0xb7c3c684b909c6) (w 0x26c443582951ee6 0x1994335841916f2 0x34946b542958c8e 0x49c3c6492994e2)) (q (w 0x24a40ef88af053a 0x96447482950cca 0x6a43dc429581aa 0xa645bc82a5007a) (w 0x1ef43e487c50fc6 0xa540d785430faa 0xa5606a806704b2 0x25dc3d684f9127d))) (q (q (w 0x319214cc5e9117a 0x12cc183802f017e 0x1e940818dcd096a 0x12e426284cb097a) (w 0x69453e8bb70532 0xbbc2f686650cd6 0x23a42cc854304b2 0x9644c880d5052a)) (q (w 0x36246b5429581aa 0x6bc3cb429996f2 0x389c06a8067052a 0x3b5206acd3b01aa) (w 0x38742f287db1d3e 0x3541948331065e 0x26743fc406780ce 0x394c03340d59692)))) (q (q (q (w 0x85c2bd406780d6 0x12f45e8429583e6 0x25cc3fe892d0c46 0x18dc279429d92ee) (w 0x2b5c38285c30b82 0xf6c27a44f98cca 0xc1415c861d0126 0x18747c54637821e)) (q (w 0x18dc182830707c6 0x64c03343e3821e 0x8fc2168e808c6f 0x5d433d845d06ae) (w 0x1e0c1ba8c2b027a 0x250435b869913f6 0x23ec4ae87ff0f5e 0x1cec39e88bf12fe))) (q (w 0x15142f28e990e8a 0x199c2f6863714fa 0x199470383e31aaa 0x389c2a184f900ce) (w 0x3e38cca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(17,14564114486),(25,41875590779867242140325605497897672782),(30,2535548817783202240660741470543901),(45,15906463915),(51,869295344000442415),(52,74962293182696660443398294),(53,1531951),(61,86871082655759),(64,86446239720618518619873302),(66,792729752825897095),(72,95668115996815),(73,1026919683100868776),(79,117660630597718),(83,16107618358),(85,282270278373146871828672757766),(92,7969961822627082592394),(98,85837127803408787347546131),(100,117660227911766),(106,10552519480646496935958),(110,343045836833097851293010259015054686093462),(117,2121229753846818468416880760213483324064971360622711226374),(121,118477903405421912725274630),(122,716156463526002742),(125,16242262243),(139,963870386017198219),(141,1425454),(143,114852565094406981989965883),(156,131954281029696),(164,136355147202680),(172,707150362641645626),(179,981886983952629915),(180,3383607),(189,9298140900131283918875),(190,3039579),(227,194620672491619),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(233,1393959929388056814236432653625227009948254255),(234,14794739135668052885538),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(242,107214464712872),(244,11437526291494759424041),(245,10847144907794660253719),(248,68915671629080378624761991),(254,8523413684433464967302),(255,8929264565456276480169),(256,1035927981128999046),(262,73450729886136926427553966),(273,10994736874783114616842),(277,72846451628415734164816019),(281,1053944579064430763),(282,1053937981860438154),(283,1053944578930204810),(284,1053944579064422538),(295,1121528813870096557),(299,5111783787408689519474229879693486),(316,8855301942176215605295),(319,4237577169922119083631047376055497164277121058),(321,2271877479334687806636249575604240),(330,1040455771018895529),(332,599232499111769452597506064552),(333,8929309626192165789865),(334,5111766452620365607820552903073852),(336,86446239720618525129818159),(343,15436529718),(344,11289920813158069854226),(345,11289920815357093109778),(353,851282596369686674),(354,1089971177462849682),(355,1089973376486105234),(356,1089973376620322962),(358,52174511276858908223245567086349860904),(359,1085463729074946190),(361,14020966716625669070901),(363,126034796609696959604080660),(366,8265123215508995563547),(396,623994626214580123325481713858),(398,1441187618846318617),(403,8486322025257252274310),(418,1121498023584800846),(420,1116998273120780440),(422,1116994424628682904),(448,7121285483450149871763),(449,1139516821147680944),(458,1135012671898730652),(459,9187347846252058771629),(468,309521584070553915114385768496),(469,69823878667341090608521391),(480,128657491853515),(483,41210976791878308502896661217474625583),(484,14794739153262386675778),(488,5111781311226231937892171847663784),(496,123157517303862),(497,343045006045216553547777624529763090309167),(499,1121515068766748853),(501,1121528811319910573),(503,117661167575174),(504,126457260597382),(515,1121514518809747640),(518,132504641470601),(519,2028466290842674116885172300431366),(522,12175328513094859710474),(523,1080992019110232232),(524,76171514204273959291510953),(532,1085473625216540847),(536,1135039612953886923),(540,16107659438),(554,123315045737123898500595729),(556,73146875104243433854066857),(561,75264524628591470422917293),(563,132506654941360),(564,12470512451469814947858),(568,1094495120471548102),(571,1089990970954121427),(572,119861331779735),(573,1089988771796639890),(574,1089990970819895442),(575,1089990970954113170),(578,170161123746613011926532778396934891323409),(580,15385670021749374943292),(586,7859263338288086687922),(589,16108044335),(597,1135037413930541228),(605,122408203798455938494070850),(617,1121529912375042229),(618,1139543209829400749),(619,8412692696941886718105),(624,8892371081157080899754),(626,819754099772031030),(627,114859759865033181557694524),(628,9187505488733100589209),(630,1049465169229701254),(632,76171514204269013838307544),(634,74961665925842512922214550),(642,1026919682631073959),(643,76473450412166856480039091),(656,2028478672963555933725056765018140),(661,12765709898993713274909),(663,111838699131638170830815282),(666,9335079443521531822237),(667,226511274123320),(669,8265136760400859725980),(670,1135030266232520860),(671,2150183021712667094620374800023562),(675,1040450275608092807),(678,1058442130840871051),(679,63145348290970494991996903881989120026),(680,15705358563),(681,1080992019110232231),(689,16711983320),(702,1040455769877454919),(706,13282160193960348811304),(713,9150666051479267508390),(714,1117020816129196200),(715,1135039063399415980),(720,69293514628534381390676508779802746962),(721,7708172341677700124820318760296474),(722,15705227350),(724,13356465085861937627178),(728,7158165463545855164550),(729,69520355917831526730317998),(734,9298248970029465772060),(736,1135039612953878729),(737,9187573050424830730423),(738,13429734148749316948012),(745,75264524642054433703206971),(746,837771247530205330),(747,824246153117778006),(769,8707908143469386661952),(774,86446239720610822038478870),(776,1022435325195247754),(779,134704335896755),(786,13872496542212319518776),(788,18136064199188363872485390),(789,1121529912375124149),(792,792357796103220073476047437872),(793,8276139231400080858977336694308914),(794,1139547611231748280),(799,1135043461982863572),(800,9150688575523980214422),(801,76171514204269011489185942),(802,1135043461982617780),(808,6369300612288459074867893543829551),(809,131957033476281),(833,136355885326525),(835,14351864145614343323654),(836,132506721984687),(837,14499438098204019736582),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,117570471175457090184601610),(842,118761685434451),(843,3514655),(844,3547451),(845,16644915320),(846,3350797),(848,14020088509751536091179),(850,623997043402050974995499638963),(852,3449113),(853,3514649),(854,3547417),(855,188022327369750),(856,1085496718383251629),(857,3416349),(858,3514653),(859,3547421),(860,3383583),(863,1121530462063755417),(864,3547423),(865,14499591230488700059682),(866,14647165183078376472610),(867,14499591248083033849922),(868,262474119626695491017844785186),(869,114857140314784724117061689),(870,1139547611231617208),(871,3186983),(875,3350827),(876,262473514573395310948597170186),(877,3186995),(879,128655075688502),(880,309517654212968340240143417392),(881,3252579),(882,4464634531777360658488),(884,2066283061724846407694),(886,3547447),(887,3383611),(888,3416379),(891,14020088512500852293692),(892,80273610948675),(897,3547457),(898,1121530463808970936),(899,2028448957264014187361744988487686),(900,3285357),(901,282276323961615250046836957202),(902,14942313105852063088706),(903,711649014735487006),(904,15052993570294320398402),(905,9187564044322335940742),(906,3187019),(907,2711851),(908,1121530462734844057),(909,1121523315976298665),(911,1035908187906162790),(912,869295345544593565),(913,34758794281953104282992662),(915,34760196396652087829258262),(916,3514711),(918,118211594018951),(919,1288072926217846801),(920,4243165518152600313935),(921,3514715),(923,1044962122311065775),(924,1089951383434608754),(928,3514721),(929,1080944184179867760),(931,702641815480746012),(932,1116972981198831736),(937,3383659),(938,8633913992795529773222),(940,1053922586415644778),(941,14905473674646081077292),(943,136355079839911),(944,3383667),(945,3416435),(946,3449203),(949,297140974714950986839901093940),(950,16108044518),(951,557139818393957665187208216715),(954,1135037413930401964),(955,1292566082363998234),(958,623996742093032377857938653384),(959,11585118278274758623261),(961,3416445),(962,132506721984657),(966,1121530462130938039),(970,968382784086392978),(976,940939013525403965817992208413),(981,1134960438653182030),(991,684627416971264024),(992,8929264583050610270409),(999,1441218405574606903),(1011,1441187618846343197),(1012,1288059732078313497),(1017,269902967976462551764787347462),(1029,132505983885488),(1030,11678236702),(1041,810742502202261534),(1048,106394770402113081545195617),(1049,139104932995265),(1051,819735405792378934),(1053,837749804301860922),(1054,864771402066083904),(1055,1085489019990057145),(1056,3247018808625449869326),(1058,80273610948686),(1059,1139540462862303349),(1060,14564253847),(1062,981864992377716826),(1064,1008886590141939808),(1066,1035943925054292115),(1068,3394610782210705539086),(1070,4464634531228745654297),(1072,29319808829440772280672285),(1073,869297544769167533),(1075,1135006073687965820),(1076,1040428282691272873),(1077,1121502422705299632),(1080,76171477310752275358351477),(1081,1139547609419415733),(1082,16242262130),(1084,15033811040),(1085,4612172460519632601148),(1086,76473745663680668939780273),(1087,37783396492986988710199325),(1088,616566986015765833424005963970),(1089,37782510941183410327478320),(1098,1693488165703065656),(1101,94905289007702009469853725),(1146,139104396075184),(1158,1134987379708313724),(1159,9150621011629736402991),(1173,128655745998912),(1182,981883686357368922),(1197,1035926881885814886),(1204,124806650757288),(1206,74962256293718160435437736),(1222,136355549806712),(1223,1884273),(1224,16108011694),(1225,2629919),(1226,176473696845846),(1227,9150621011629736509529),(1228,1288079523287638030),(1229,9150666047626010173529),(1230,1288079525166702614),(1231,157784281120816),(1232,3449209),(1233,3088705),(1234,4464634540573453647920),(1235,8264979067335235330075),(1236,1085495065760293007),(1237,3247018815222519611406),(1238,4464580493531446706232),(1239,2892063),(1241,3088695),(1242,4612208489316382892061),(1243,100615380738099),(1244,1058448728514674830),(1245,1117024658647875681),(1246,1441214007528063023),(1247,8855419025868775497821),(1248,10551947485560669921311),(1249,8855139778499468304443),(1250,455617246170867498827846647839),(1251,15705047104),(1252,1288079525166702606),(1253,282280554095039643588122443794),(1254,968374535870169230),(1255,11437526296992653131814),(1256,37783101309053013278023709),(1257,11806479192865622130736),(1258,1135043461982617785),(1259,1288059732078305294),(1260,1080959577744744497),(1261,2629947),(1262,1445688469694595114),(1263,4611978784842518511658),(1264,63140865388219903370051416335550316610),(1265,86321931223104),(1266,139104396050625),(1267,1121523864993988761),(1268,2398346971950243561486),(1269,9335079445721964413122),(1270,37783396492990289057349692),(1271,64684283546847403920375894),(1272,2892097),(1273,3449143),(1274,3121473),(1275,10588976081698453446681),(1276,3121499),(1277,3383643),(1278,3579082731499056414746),(1279,2842939),(1280,2580767),(1281,11843201539279130247199),(1282,2398324453952576495638),(1283,2810167),(1284,3449175),(1285,2810143),(1286,3247018808627060531226),(1287,3383639),(1288,3088727),(1289,10588822942266880737311),(1290,8523269561548874842287),(1291,1040432131183337622),(1292,9187573042176412975271),(1293,255042247670909128711262617617),(1294,14315123807345938333762),(1295,16107421726),(1296,16107700288),(1297,3579082729848245289008),(1298,986407080079573139),(1299,7932924192900087103622),(1300,788217356300238987),(1301,842269348257251467),(1302,14430003350),(1303,1085473625686343855),(1304,2580791),(1305,3416411),(1306,5132048862526765552783929569370306),(1307,12765664863547799822362),(1308,1139547611231748312),(1309,106394770402078996147478615),(1310,139104395829424),(1311,131957100101662),(1312,1044962120432017583),(1313,132506990420143),(1314,9187573055923462799573),(1315,1040432130981970062),(1316,15436333086),(1317,8929260079443331440723),(1318,15704768542),(1319,1134992872366907451),(1320,864793938631483456),(1321,5801299041202072369854832013860895),(1322,9298212941231439749181),(1323,12885426223),(1324,12886327360),(1325,15503745190),(1326,1085464278965002406),(1327,2398328957551734079502),(1328,136904835317790),(1329,15436791894),(1330,842269899086880907),(1331,132506721837229),(1332,972895731307430035),(1333,16912449583),(1334,869295345141883022),(1335,8486340030308973068315),(1336,16711983288),(1337,132505715417264),(1338,16108044462),(1339,111832427540413526741770338),(1340,128657893621807),(1341,128657894260832),(1342,1135030266030686301),(1343,16174678121),(1344,13873037007704923242552),(1345,94905289007684416478355482),(1346,5111783787408652626005323712716967),(1347,114856845238965178563526716),(1348,7084382987553988771984),(1349,1080983767000817754),(1350,209461327659064),(1351,4612208486566060326968),(1352,96768768655375),(1353,37783396497499936803749944),(1354,37783396497499936804012088),(1355,1445688469694595098),(1356,2398346977999235465242),(1357,9298280542513307254996),(1358,1693481561117065272),(1359,13872496542762679066649),(1360,9298275992726473170974),(1361,309519165923766777377276010522),(1362,4612231017211802386520),(1363,9150639008432972570679),(1364,136905372336297),(1365,13651153631026661179442),(1366,4464580488031405129753),(1367,8633913992245169733770),(1368,1116976274834137143),(1369,1445688469694529562),(1370,2398346977999235399706),(1371,5111763965556690314089785361506460),(1372,76171218835662161023672476),(1373,6863008486290155315225),(1374,8043483046404751335483),(1375,3121467),(1376,79172421296206),(1377,1441218405574565936),(1378,1589837195895308344),(1379,16107307105),(1380,96218408665131),(1381,96216797241383),(1382,1058448728581857422),(1383,18136064262251954405949466),(1384,7084261359569871495198),(1385,13651108582383788974135),(1386,131956428898382),(1387,9187564043225643098295),(1388,37783174906860530037088278),(1389,103915594293390),(1390,96218677321870),(1391,8633913992245169840270),(1392,11585073225236054728730),(1393,1085473625686335657),(1394,132506990731465),(1395,16175136817),(1396,1135040155125456974),(1397,139103322202328),(1398,1693481561116835896),(1400,1080943079768596527),(1401,14020088508102268911676),(1402,1116998270905163831),(1403,1080969468987310097),(1404,1666466566462398514),(1405,8412728729038447247554),(1406,7084252354570109820987),(1407,8043618117555973234715),(1408,8412710711340798935190),(1409,9150670557827942875336),(1410,8412728726839155589314),(1411,571997214079711165617330774162),(1412,9187505493132019597506),(1413,1116998273120706712),(1414,5111783787408652626005325860470984),(1415,13872496542762007986201),(1416,113643639274792352479641625),(1417,1103514961828012178),(1418,5050914267817201515230301978230923),(1419,1026919682966642856),(1420,8966090515552203628697),(1421,1855551773201891388),(1422,1080983767000760399),(1423,4612208486566060318776),(1424,1022417731398590602),(1425,170978420654128),(1426,5111781304273026537844242173386774),(1427,1288077324264357913),(1428,68915560944106289157628051),(1429,2842911),(1430,1292566082363932698),(1431,26296350451642499535708185),(1432,1121520016703504534),(1433,1441220604597829661),(1434,136905372786864),(1435,3394610777814538117142),(1436,1044962122311000233),(1437,16174096433),(1438,13873036977466138624049),(1439,10589516532345838510105),(1440,104576031414278396255133725),(1441,9298244509318241878237),(1442,16308879406),(1443,132506923172011),(1444,1288061931101593622),(1445,3579060201952221806617),(1446,12765709902292852490266),(1447,127008760471591),(1448,104576695564619044209549341),(1449,1288077325875011598),(1450,1094493471136735379),(1451,3209985700644520189978),(1452,2066283061724846440470),(1453,128657490919471),(1454,1085494518957400233),(1455,41875712504040264865818229758937989167),(1456,37783211917454912755327005),(1457,4612172457769041363000),(1458,4612172457769041354808),(1459,4612122915974116999197),(1460,118761685926023),(1461,75264524642054433703206972),(1462,15101296729),(1463,69519950035413760782459014),(1464,8486475169637500256450),(1466,1585386374235431003),(1467,136904298954967),(1468,8486331036855090659496),(1469,1288077325875011610),(1470,130307229155533),(1471,824256049930616982),(1472,972895731106177177),(1473,1121523315976634537),(1474,1040455771153162409),(1475,16107921582),(1476,8560329705974331408578),(1477,1121530463808970968),(1478,1121502422369616022),(1479,1008923974476701785),(1480,940909694381531095794845450300),(1481,12765561280205473407007),(1482,614085967264501865862003212471),(1483,75264118786712700272050370),(1484,127008761258150),(1485,11437373169657520209951),(1486,207262304403512),(1487,106114683740217),(1488,1418702609883824188),(1489,136905372827879),(1490,4464634531777360658457),(1491,175933739245628),(1492,4464580488581832179760),(1493,8892393559566422908984),(1494,981886983818403975),(1495,7158129430352400441490),(1496,76171514199766513923948765),(1497,1089990971155439762),(1498,828762948696940713),(1500,9187573055923462873301),(1501,209463475404888),(1502,4612208486017445355549),(1503,8560329705972183711912),(1504,32342160285471893740576790),(1505,1292583676697788442),(1506,14020610932255106760753),(1507,8929061901822569136274),(1508,8929206035155875692742),(1509,2271899778577775247328590166507564),(1510,571996609764109550677930729494),(1511,132506923172013),(1512,4612208489316382900253),(1513,2271889873848535090615370251567138),(1514,8929264565456209174663),(1515,16980508846),(1516,1085494518957662409),(1517,4464548965583463874585),(1518,132506990272685),(1519,1135043461982617789),(1520,1040450275608019079),(1521,1089975025887764626),(1522,226503757856816),(1523,132506923630797),(1524,9187505488733838868674),(1526,8560329705974532849858),(1527,623997044361412295409798979800),(1528,9298280542513911234761),(1529,73148055835491134084399250),(1530,1121523865061171353),(1531,1441220604597854264),(1532,1441220604597854256),(1533,626472924366146514227314466984),(1534,842273746773524627),(1536,15101263965),(1537,1121523315305275561),(1538,9335174030111171870889),(1539,873796744135131270),(1540,1044962120431968425),(1541,1121523315305160857),(1542,3579078226249758515226),(1543,12618090910408166268950),(1544,12618090910408166268998),(1545,37783396492985339442855992),(1546,34759975017706601956188174),(1547,27808651491857247890653210),(1548,53499579748964551306518557),(1549,8892393559566422908953),(1550,27808651491856697866313753),(1551,2066283061724846432270),(1552,72846340947973834312057026),(1553,1121528813870399686),(1554,1121523865061171369),(1555,1135041812513890484),(1556,76171514204269013099806900),(1557,12765561280206010277917),(1558,100065222598710),(1559,15704965174),(1560,131953609941046),(1561,100065222729782),(1562,1035946125889290383),(1563,131956429209654),(1564,4612122915974116933661),(1565,1035946125889290374),(1566,8486488680432355401862),(1567,1116992773347090489),(1568,9297978754048064987190),(1569,14020088505352482938909),(1570,1049465169229701263),(1571,37782916774043986845720624),(1572,123615100291544634567647238),(1573,1441220608355999797),(1574,4611978784841981575194),(1575,8412728729037172129949),(1576,8412728726288393060509),(1577,1008885488952279119),(1578,13651153631026661310546),(1579,1121528813870129327),(1580,1040432681274695830),(1581,7158124910807975280774),(1582,72846045570359781437407376),(1583,8043748777478558138458),(1584,819684821075894287),(1585,1441187618846277661),(1586,599232499111764944048062873734),(1587,309519165923762277076787503121),(1588,111829918476942290041921591),(1589,15369437304),(1590,11437499272096421175334),(1591,1085473625619234989),(1592,128107534688406),(1593,1445686270402904102),(1594,1040455773099180175),(1595,13872514559911175979064),(1596,15532721526545035624504),(1597,15385147573955359244380),(1598,5030636812392518036413970671386770),(1599,1085496714558021774),(1600,7158165463547197513866),(1601,1121528813870399654),(1602,131956429291584),(1603,12617969311018801094687),(1604,131956429013022),(1605,837756402579128347),(1606,8855274911783164182555),(1607,16107962464),(1608,1585335794821431325),(1609,3209985700644520189966),(1610,139104396075057),(1612,1089970077414260850),(1613,564559297937638673671957897362),(1614,837768498281513018),(1615,8412526042313250930856),(1616,34760196396652087829258266),(1617,837748702038319162),(1618,102264245854266),(1619,56826413423925238221193362),(1620,131951999713310),(1621,73146875099735434166681735),(1622,106113476206622),(1623,864790096045736000),(1624,105560700092433),(1625,7084337941660231131200),(1626,7084265882962184634385),(1627,851283145722814630),(1628,842260551761551502),(1629,7158151948349799022735),(1630,132502963724459),(1631,37783396492986989851140125),(1632,72844938756707060769087634),(1633,123158188392512),(1634,4464634536726975152184),(1635,1040455773099180166),(1636,37783212025546253091168285),(1637,101716571013289),(1638,123157785739322),(1639,6862977020473640075402),(1640,139104395583661),(1641,8264979101974012747834),(1642,1135026963334570077),(1643,9150593986187641815192),(1644,131956025860186),(1645,9150287705671201398812),(1646,9150566928848098377817),(1647,9150634525731381903510),(1648,9150648038178524889256),(1649,1139543212648366256),(1650,16107962512),(1651,968370137823658119),(1652,37783396492990289057349688),(1653,7932924197847889428614),(1654,968374537145409671),(1655,4612122917624928157722),(1657,52594139911488624389079174),(1658,480374841093338395980164317318),(1659,1053921484756230223),(1660,83570467807256),(1661,1116971880478941263),(1662,136349106503777),(1664,9298248963432396005392),(1665,8929205985121787617370),(1666,56826413405907541311021203),(1667,56826413423925238221193367),(1668,842269348727054478),(1669,83570467209233),(1670,1080987065535692879),(1671,1135028616763613340),(1672,103916131229862),(1673,15369109617),(1674,65289927304997658451706002),(1675,1040455770549117063),(1676,1044962120163614886),(1677,96768768532615),(1678,9298276025712023183453),(1679,8892141388779454971934),(1680,824250551633797150),(1681,10551947481162623344671),(1682,5111783787408652626005323712725159),(1683,6789226075725338370219),(1684,1053944579802652841),(1685,1121528814205984944),(1686,86871083065374),(1687,132506721837225),(1688,9335174027362191507637),(1689,12765628834750780792858),(1690,3121495),(1691,599232500292505206097327055048),(1692,9298140884736309698590),(1695,1121502422369714342),(1696,9150422813659485626426),(1697,9150548930945954291766),(1698,118761685573767),(1699,132503836164269),(1700,1121523865061171383),(1701,4612208486566060294173),(1702,1117015863091470423),(1703,128106460790951),(1704,5829855740962542395422),(1705,8080547694432385982598),(1706,1117015867252736089),(1707,136354475409528),(1708,963853889651286094),(1709,1103483076057931942),(1710,6752183951195412414550),(1711,532369531816789994538309599262),(1712,8597218685024632193218),(1713,564559297457987292910505312390),(1714,1139516820946280621),(1715,72846193198358316763701416),(1716,96768768655499),(1717,8929061902373466046630),(1718,129203220398110),(1719,8929075413172348158118),(1720,128104850071694),(1721,128658296356911),(1722,128658296356943),(1723,8458230325794783856397525666996250),(1724,235851754471512),(1725,1139516820879220912),(1726,138548129792097),(1727,85771571437596),(1728,8744810635517526139046),(1729,869298094457921712),(1730,616567892451844588970341572791),(1731,1035907085978312783),(1734,16175112368),(1735,1135033558256771143),(1736,1094498966211305555),(1737,8486475169636828758150),(1738,8892384588107202551974),(1739,101167351849095),(1740,75264635363083714307678375),(1741,1094475325906346131),(1742,7158129430351393734795),(1743,16242204843),(1744,6973711533059362496566),(1745,4421956520431690358131421092233245),(1746,869281595943796752),(1747,12802603403636021887036),(1748,37783396492990288788676637),(1749,1121523863249158325),(1750,9187523484988258820246),(1751,114852565094406981989916701),(1752,4624869764775942602002249773301894),(1753,1116991675178483832),(1754,7195054434899507363926),(1755,846824135148410040490903928854),(1757,139104395591853),(1759,6494042135150621548688),(1760,1058442681200779430),(1761,1085473625417834557),(1762,1085463728873529489),(1763,711653962940539014),(1764,68915893012529460567990440),(1765,9187564022332975931565),(1766,968375087236792473),(1767,8892389116999019921579),(1768,68917073748281861346967709),(1769,8412557571359201657000),(1771,8412526040113757872262),(1772,1135041812513841332),(1773,9298249016208954138736),(1774,9150566931049000927325),(1775,8929206002164486258781),(1776,564558995558641344821335548071),(1777,9150404784419448447030),(1778,1085463728873414798),(1779,1008893183251431441),(1780,103367622207080622914215958),(1781,75263934283211826116313222),(1782,8633778838071021232156),(1783,824254950485901447),(1784,6936818046012461760659),(1785,1116958680366063631),(1786,1085495065290563751),(1787,968375087236792467),(1788,1040432681274720431),(1789,69823878640316744065187990),(1791,623997044361371742119478616244),(1793,1121515067424563317),(1794,132506654736553),(1795,132506654875817),(1796,8671010152272834715817),(1797,86869069873182),(1798,9298280542513306992820),(1799,76171514204268461733347497),(1800,9187577554575019221164),(1801,8523364137141049614495),(1802,599233709697931143498830307487),(1803,11437499272096421175318),(1804,1121521114201645228),(1805,1053968766440915078),(1807,1053941280395296874),(1808,1026919682631098536),(1809,98967590600782),(1810,828762948898177171),(1811,15705358383),(1812,15705358510),(1813,981870484633411611),(1814,10552519480646496935950),(1815,128658297012282),(1816,16980426926),(1817,1053941280395296871),(1818,70729023428980979902242951),(1819,75264524642109965081100456),(1820,1974501),(1822,1292596872448065586),(1823,1008926170479853643),(1824,96768767647783),(1825,12765583798204147130397),(1826,963853886832238615),(1827,711654509138894875),(1828,6862891406993494630427),(1829,7896044219949998620695),(1830,963870386016215063),(1831,15704113199),(1832,1916975),(1833,2072623),(1834,2072750),(1836,1917102),(1838,10551803352778528759833),(1839,1441187618913443865),(1840,777516413555760094553181634604),(1841,15033172015),(1842,10588994098295986184221),(1843,126458870366255),(1844,13282160193960348950568),(1847,5276061572045281157142),(1848,123315045737123898500644930),(1849,6863017558368784269427),(1850,128658297241686),(1851,123617129618052973334986786),(1852,7896048723000072126550),(1853,157240296464410),(1854,1094499518383005782),(1855,1058442681200525451),(1857,96768164479022),(1858,7158129427602614665262),(1859,96768433111086),(1860,8892366571509669748870),(1861,1425515),(1863,10884029392041627942946),(1864,6369444191570174390306302847287351),(1865,136905372541104),(1866,70729650663315482233585806),(1867,11843327642267988451354),(1869,66497856824778177679360139),(1870,8892357585753643434160),(1872,13909362977973501091862),(1873,299616552599018869327990562838),(1874,14020088509750865256508),(1875,15705071695),(1876,19647258443769736931442730),(1877,7896026205551489368087),(1878,1917123),(1879,702630266581557309),(1880,131957099675745),(1881,1121528813869735982),(1882,16308748318),(1883,1425487),(1884,131956025942106),(1885,1585333595798208599),(1886,1966187),(1887,1134992877668802653),(1888,9187527987483609186358),(1889,133050571571297),(1890,104576695600647841765384221),(1891,1884207),(1892,1884334),(1893,1121523314097201318),(1894,95668115996687),(1896,1966127),(1897,1966254),(1899,128653061644312),(1900,15704719384),(1901,37783396443450693089165368),(1902,6715326495140123959319),(1905,1053922586415644751),(1906,9335119933581074186256),(1907,1139547611097522223),(1908,9150404794861318774800),(1909,9298239962829606625341),(1910,86742604520875811462660118),(1911,4612095881731566329887),(1912,12482723887),(1913,981870485908709403),(1916,206716307021912),(1917,1121528813870317752),(1918,8043744286519219970071),(1919,15571148995),(1921,6863008500583537827867),(1922,73148609107194111763841193),(1923,1053928080819183644),(1924,12214255663),(1925,126456924520550),(1926,6973711525362110013470),(1927,1080992561818869838),(1928,1116992768381034553),(1929,1080962878159519856),(1930,9298212975316300472413),(1931,9187573055923462537397),(1932,1139547611097522381),(1933,1121529913448792245),(1934,11437733490063571353655),(1935,1288061931101593614),(1936,8633945489401927565418),(1937,1121523864994062489),(1938,86444025922141657565192239),(1940,86447494243346119557873678),(1941,94905289007684416478371869),(1943,132504104665261),(1945,8855491099955487432747),(1947,1080963428250927248),(1950,1134986279256989775),(1951,138554572406908),(1952,131956428505135),(1954,9150422813660022513722),(1955,596754805902741702082668232856),(1956,1116976276981882958),(1958,9150566947541339070491),(1959,12987624804171660402780),(1960,9298275989428407902297),(1961,708157923351723369901733822495),(1962,9298275991627162722397),(1963,1134992874514653262),(1964,12987642814168969207896),(1966,106394770402076797124223067),(1967,9298122867041077305433),(1969,86447493964088853303517215),(1970,72846304000439190413435030),(1971,8486186877131357364311),(1972,131954348646497),(1973,114857251103395480815124540),(1974,940910601334199779885021052988),(1975,4340891272430838562644104739750034),(1976,1794095),(1977,6789212565475876470904),(1978,138553162956847),(1980,8043649714780571410522),(1984,284753715345052492021589286929),(1985,34759975017706603835285526),(1988,2765620475205551811751204051486628568527732886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308a22ec1dd156d 0x13cc2028ae50b56 0x1c143218499021e 0x244227ccad70b0e) (w 0x247c3fa89230f42 0x27ec3c185eb1162 0x1d1439d873d0d32 0x19ac0c98a7d1e9e)) (q (w 0x150c03383e309f2 0x126425684f287c7 0xf8e1f18e508933 0x13e62f485eb0065) (w 0x24c21f1c3e31d8d 0x250a31bc7dd097e 0x199453a464395e6 0xf8e1f18ac68f2f))) (q (q (w 0x23044008ddb1369 0x1e964dd85df130a 0xf8e033819d07c5 0x7ee2d881fb1901) (w 0xf8e033819907c5 0x2d7a457c6651ca1 0x1e844a348e98cd6 0x262c40289871253)) (q (w 0x1ac443849b1918a 0x26c4327864d0b06 0x1a644fd87831342 0x1d1439d873d0e7e) (w 0x23a453e86710a8a 0xcbc19485431aaa 0x22bc03381930762 0xf8c18583310666)))) (q (q (q (w 0x142402b808e91d3 0x26d61eb846b1602 0x13d47c484731ac5 0x3746a9818d136a) (w 0x28b45ea866b01f6 0x363411540dd821e 0x7245e7800c8457 0x374338822b178e)) (q (w 0x3634474810f145a 0xcc4194854304b2 0xf8c1d8832f0666 0x37603388af17aa) (w 0x8ae2a18d550f49 0x13d606e8259170d 0x27ec474c73b1061 0x3374259845b1856))) (q (q (w 0x1e9425c8cdb1e8a 0x8ac08784f514fa 0x19c0c9854301ba 0xf8c1988333115e) (w 0x296c0ec40dd9d8e 0x372115c10505fa 0xf1a06ec067033a 0x1ac06e43c78bd6)) (q (w 0x9e612c827881bb 0x36d21f1c2ef1db9 0xcb46d644f5801e 0x26d605b8d048f4b) (w 0x357a4ddc1df1c1d 0x20cc20c4ab7821e 0x2bbe2ac8bca8833 0x118a115c10b0455))))) (q (q (q (q (w 0xccc6ff41e383c6 0x2c065388d2488c7 0x13d2542ca711509 0xdbc37044f58026) (w 0x2d7e6c68e9c8dc3 0x151214bc29703c5 0x1dd42ff4b739d7e 0x42c08281ca970f)) (q (w 0x7ee00681fa976f 0x1cb6396802917e5 0x30325e5c24d1c41 0x17a41e34beb827a) (w 0x2fce32f80dc878f 0x3745f98661078d 0x126a1e3c0670326 0x20cc53a449b97e6))) (q (q (w 0x79459481fa97e7 0x3745f983c683f7 0x3cdc6c143c784b2 0x197c1e34bf38716) (w 0xf1e06e865d01ba 0xb1c00580bb19e9 0x77c1978f0497ff 0x197c7134c0d99be)) (q (w 0x14ec25a4c9781ba 0x7ec283875f18fa 0xc1426a83071652 0x19840cc8193021e) (w 0x27942af865d0536 0x12d466b84b683f7 0xca45ff83090ebe 0x27945ea8c7103f6)))) (q (q (q (w 0x126c3318c970cba 0x43c06e854304b2 0x6741e384a109ea 0x2ffa0fdc0670332) (w 0x13d433182c7000a 0x43c19983050942 0x19740ce883317e6 0xf1c06e825903f6)) (q (w 0x6847a0406780ce 0x179c48940dd80ce 0xf1e120835283f7 0x126e03381a11ccd) (w 0x135651987630b41 0xc2c06b8c6f1bf5 0x1dcc392864d1b6e 0x24e453e846109aa))) (q (q (w 0x2534336866f12a2 0x25644aa8623124e 0x14ee0338a788a0f 0x19ac2d0ccc91271) (w 0x126c28388b70a76 0x188c49381930ff6 0x19c0d0895912aa 0x249c0cc8d4d12ae)) (q (w 0x37606e80670342 0x37424dc66514f5 0x37603381a104b2 0x37412c865f14f5) (w 0x1ea206ec0670342 0x6940d487d31f02 0x24e42308bbd0ff6 0x14ec33688b70cd6)))))) (q (q (q (q (q (w 0x25644aa8623124e 0x168445b450780ce 0x1fec53d866d0cd6 0x9642838d5513c6) (w 0x25544ab8623073a 0x374493881f12b2 0x368c408450780ce 0x2a84413866d0cd6)) (q (w 0x252229dc82f0fca 0x1f8c7ba85a1982a 0x1c96680862300ee 0x1af45048c0f1221) (w 0x2ef43f1460d8c1a 0x392c3dc87d108c2 0x19b4335860d01c2 0x14ec39285eb1ca2))) (q (q (w 0x17ac48f453b8bca 0x33243e8453b8a76 0x1f6c336866b1a82 0x1f7c3f186230bca) (w 0x14ee29d84c30f72 0x1aec28c87831ed9 0x22cc529892506ea 0x1794497866d0cd6)) (q (w 0x14ec49b881b0fee 0x183633589b08a77 0x1bc451987830cda 0x60c2f286bb12fa) (w 0x1f8449a807701c2 0x6cc29d882d0f6a 0x37428381ad036a 0x126e12c849a81bb)))) (q (q (q (w 0x199c408889b1039 0x22bc06e45078cd2 0x14ee656882881bb 0x1f7206ece5301b9) (w 0x398a392c78f1a16 0xdd459747a980ce 0x121628c84849137 0x19ac53788bd127e)) (q (w 0x1ff4412897704ae 0x9644c88e270f5a 0x95e2f4864705de 0x22be2c3888115ad) (w 0xccc53888171052 0x20042428942924b 0x32344c287b11182 0xb7c0098f6e924f))) (q (q (w 0x161c56b84631102 0x19ac49289270e0a 0x95c4dd8e510cda 0x191c17782590bbe) (w 0x6d40d6833314e2 0x1ea40d080dd0366 0x95c4198bd684af 0x121212bc0dd04b2)) (q (w 0x1ebc45f89410266 0x199c4bf88270ffe 0x191c17785e50cca 0x95c33481b5035a) (w 0x197406e87a90342 0x4f440340dd84ae 0x22d428c87ec84af 0xe0615e8380890b))))) (q (q (q (q (w 0x118e0ef821708c5 0x129c60783e5127d 0x1abe35788e6924b 0x1f6a493c13d1545) (w 0x24fa49ac92f0986 0x46a4a6c7fd027a 0x7b46b749918516 0xecc0ef811b13c7)) (q (w 0x264619780dd1322 0x25d20fdc1fb129d 0x1db2529c9830bb6 0x46c4c880fb12da) (w 0x12f445b4a7981ba 0x179c48e48b39166 0x339253dc98f12e2 0x1b047164b29851e))) (q (q (w 0x9ac04b8ce4965f 0x7dc2c985b5148e 0x37408d8a7914f6 0x130c3ee4a799322) (w 0x130c3ec4bbd9262 0x286c48e4bf3925a 0x1f74646882901c2 0x263c4b889310f62)) (q (w 0x2fcc2ed8bbc92e3 0x1db43368a5312e2 0x6d40d081b3035a 0x25b408d497194f2) (w 0x452529c0fb1437 0x31641818d97016e 0x16d4523826b0762 0x294c08d81f712da)))) (q (q (q (w 0x29e40d981a112e2 0x35ba4b8c99101ba 0x28524c8c1f71a22 0x46c529c1f714b6) (w 0xbe40c4836494f3 0x327c126826b04da 0xa4419485ff1b1a 0x2ef608d8ae3145e)) (q (w 0x160c53e89ad03f5 0xa4418586010cde 0x3745de811b1e8e 0x26b60a48d5512e2) (w 0xcc45ffca2f0235 0x1f2c60a881698df 0x2ebc0ac8e79120a 0xbe4039838106ca))) (q (q (w 0x9ac13689ad03ea 0x363464f824d0b96 0x28bc14883290bfe 0x2b8c1a88bbd0236) (w 0x3744b88c6f1aaa 0x1fec1ba88b682b3 0x1e0c3a0867716e6 0x188c32687730ef2)) (q (w 0x25fc2f089768703 0x52443a8381135b 0xe066aa8193033a 0x6047a985e714dd) (w 0x2934531877b0d82 0x160c0a48d550c9e 0x2ef603982910c02 0x115263ecd21104d))))))) (q (q (q (q (q (q (w 0x1f543de87c91892 0x38407787d30f1e 0x60c0c086751c96 0x1dec3b986c10f06) (w 0x17844b944558c9a 0x188c22a478f92f6 0x31f43c789ad1cea 0xe045de81a90292)) (q (w 0x172c135826d00e6 0x363464f85b9049a 0xa4418583290bfe 0x2b8c0ac811b145e) (w 0x3744b88c6f1aaa 0x363465e8c9e82b3 0x7dc148832904d6 0x2b8c0ac811b145e))) (q (q (w 0x37220acc97101ba 0x37408d8d8d13c6 0xdf41d783ad12e2 0xf442ff438182b2) (w 0x3d5c3c18c4287a3 0x179c39e88b10fea 0x248a22ac29d16e6 0xa7422a87bd8bce)) (q (w 0x11562dc829d83f6 0x255c4c58f5510f5 0x1f540ce84548fab 0x60c52444558b72) (w 0x16f243dc78b0d82 0x278e33d86770a3e 0x10f42f388410fb1 0x1e2c3608f53087e)))) (q (q (q (w 0x7ec5248a6313c6 0x363c5a549e38b72 0x20bc3f188c70266 0x278c4ac8937100e) (w 0x17fc2dc87d508aa 0xe046aa83af06ce 0x23222ac97102b2 0x29b44f1cd691b2e)) (q (w 0xe241c68c9f03da 0x363422a81a90326 0x37408d8991075e 0x11564b88159075a) (w 0x16e41b3829d0fa9 0x18a214ec9910bfe 0x1c3c41d87470266 0x1cc6cb80d701ee))) (q (q (w 0x9bc6b483010436 0xd2314c36704d6 0x21ec7b6440d881a 0x21ec33d47d580e6) (w 0x1f540fd84bd1316 0x19ac1368a7d00e6 0x103409780d70b5e 0xa7425c862903ea)) (q (w 0xe641e8842905ce 0x2ae42ff85b904aa 0x11540d78199034a 0xebc1c0811b1322) (w 0x3740ac8367075a 0x371c1b2415992e2 0x9ac13681f505f2 0x28bc6c18c9f044a))))) (q (q (q (q (w 0x36340da81a115c6 0x346c046429d8522 0x9ac6b4835b0602 0xeb46e481ed14da) (w 0x36340da81a1053a 0x142c63d429d8522 0x193c2a4878f0ee6 0x18043be858314e6)) (q (w 0x17845f942f99b1a 0x26b40a482f9126a 0x7dc2dc85d10b96 0xc2c64f8a5d0bfe) (w 0x6cc5718a2f1b06 0x37408d82911b1a 0x9ba0a4c97102b2 0x14642de42f993c6))) (q (q (w 0x19dc681867b0cee 0x1e42f387ac8603 0xe063de897686b7 0x23400581150609) (w 0xbe40fa85af04da 0x9541cc83d10852 0xeb44c88ab90bfe 0x46c148829d0292)) (q (w 0x6b40d981a1036a 0x52606e897102b2 0x5660a486650ed9 0x25b40fb861b0605) (w 0x46c1d8828b02b2 0x24da14ec0dd0292 0x246a17cc959097a 0x15121d6c5dd0bb2)))) (q (q (q (w 0x254c4a1840d8a22 0xeb66aa83ad130a 0x22fc3ed889b0ffd 0x115673e85d912fe) (w 0x23043ee889b1001 0x6b422a89851262 0x60c35c873b075a 0x35c1158073147e)) (q (w 0xcbc4b6861b0612 0x285410d82370662 0x9bc52d826b1ad2 0xa740ac81f70cce) (w 0x374334811b0cca 0x351c1e841598292 0x8ae1488a2f1572 0x18041e882130ea9))) (q (q (w 0x1ff42f087fe853b 0x1d042a281fa875b 0x355453e8c430f12 0x250222ac3ad135a) (w 0x1e2a2dec93f0bc2 0x6846218c7d165e 0x1cc1d684550a32 0x255a22ac5bd135a)) (q (w 0x268439d8a81081a 0x35544e486bd0d72 0x11540c981ad18fa 0x28bc1858e2f0b7a) (w 0x9b40398255135a 0x2f742dc824d1b02 0x46c1488667053a 0x56433280dd0cd2)))))) (q (q (q (q (q (w 0x7dc6ca42558292 0x954334811b0522 0x5240ac866501ba 0x8ac1c6829c84ab) (w 0x19a408d8291145e 0xa4452944558cca 0x95419884550236 0x37606e814902b2)) (q (w 0x5261df83cf1729 0x1fea0acc511127d 0x86c1ab425599b6 0x77c22c433184da) (w 0xe3414283b2879f 0xcbc14a8a14871b 0x10e40fb896d14b6 0x10e653d866d01f6))) (q (q (w 0x7fa22cc5df0235 0xdd43bb45d1865e 0x22c43fa8ef31692 0xa942ee8a1f1246) (w 0x384c62c830301ae 0x16d4335826b0762 0x11640fb896d01f6 0x29ec21c85d101ba)) (q (w 0x29d4335894288b3 0x1bc451987830f42 0x1ec403b81810d76 0x6840da8c8d1052) (w 0x200408d806712a6 0x1aec4e446299182 0x384c6b58d771052 0xeac1d88519027a)))) (q (q (q (w 0x291c135894300e6 0x25b407d85b50cd6 0x2304400862903ee 0x11644c08963130a) (w 0x29ec06e84390ba2 0xdd409983548757 0x207428c89268873 0x116640888270fca)) (q (w 0x164a314c7970755 0xc0c50a861b0516 0xc223bbc1f714b6 0x25b46b4861b0c22) (w 0x7dc3bb832f0762 0x29ec06e83ab0c52 0x116622c88288757 0x18a64c285dd1245))) (q (q (w 0x1df6197828b1429 0x9ac14781ad19c9 0x25b41d580fb0b6a 0x29ec0fb8a5b0efa) (w 0x35a430843ab9da6 0x186c3bb83090762 0x296c3be896d0756 0x29ec06e8ed303ee)) (q (w 0x222403389588757 0x230c795897a8c37 0x1ac08d47779006 0x19c0d08e6280d7) (w 0x1ea408d47978236 0x18b4317870a8f53 0x1464062852b0cf2 0x1ddc21c866b128a))))) (q (q (q (q (w 0x1acc3788a330f06 0xdd409981810d76 0x1f7c40188c31056 0x14646d7470b9312) (w 0x1aec3c189230eef 0xa8448888b10fea 0x1c2c2f58e510cd6 0x1ea40d981b500f6)) (q (w 0x37425082ef0f2e 0x398a035c06b0236 0x46c033806b035a 0x28cc5a8892080d7) (w 0x25f44a389990d76 0xa86402866d0cde 0x28cc3c1860d0ca1 0x4cc0c086bb0de2))) (q (q (w 0x20b403d82a1118a 0x6b40d081b5100a 0x262c443806712ae 0x149418c406b80d6) (w 0x1172150c66b0a46 0x266218cc1df065e 0x22d43f6879b00ee 0x117671f8c1680ef)) (q (w 0x29f410f8375027a 0x186c3fd89511272 0x19c0d08193116e 0xdd422e45238236) (w 0x24e453e82dd043e 0x186c40f87fb12a2 0x148c08d8067116e 0x1a5c2088f2488bb)))) (q (q (q (w 0x391c28c86f5182e 0x207410f83750a0e 0x20443f2882f104e 0x28cc5a888b08a0f) (w 0x1fb445f80770d76 0x1b7203bc8c7116a 0xb5415885c50e12 0x19ec33c821d085a)) (q (w 0xd5c0ba8173018a 0x1f6c1ba84390a32 0x1794062c97f0ffe 0x250454187f882e7) (w 0x1e0c71581731292 0x38b435d86b30de2 0x6d403d850700ee 0x17b4177845d0366))) (q (q (w 0x1994291811b0c0a 0x1dc0d6849a80ef 0x19a4333811b00ce 0x2462035c3ab00d6) (w 0x5ce2f080778bc6 0x5ce0b98d751235 0x3034300421d8cda 0xb56148810f0563)) (q (w 0xac66c082fd0561 0x8ae14885ff0456 0x28cc4d883010701 0x29240c186bb0de2) (w 0xc141b380d710f6 0x10a41948d8300e6 0x2f3c2d78c9f04da 0x16e416a822b0cd6)))))))) (q (q (q (q (q (q (q (w 0xa446c683190bfe 0x87406e83ab00d6 0x2f74158838c8457 0xf3a158c291053a) (w 0x1c8464f42d5865e 0x363411582b10b96 0x37410e82d50bfe 0x8ae1d5806b0522)) (q (w 0x2f746c082fd00d1 0x19a422a829d065e 0x96406e822b0cca 0x1a61d5806b0522) (w 0x28541948bcb0bfd 0x7dc1358a5b0efa 0x1ac1488d8d00d2 0x1ae5eb80698756))) (q (q (w 0x2de206ec66300d1 0x86c1a9422b976a 0xa2c0f68754853b 0xbf645988c48563) (w 0xc067238e2b1039 0xac2194ce3100d1 0x36346bd8c9f11ea 0x29ec194829119a2)) (q (w 0x25b206ec06901ba 0x197433180fb05aa 0x1a406e865f00d6 0xac672a806880d7) (w 0xa446bd8dbb193d 0x279414d855f0562 0x1a406e806b0cba 0x1ae15e8df680d3)))) (q (q (q (w 0x3761e583c30291 0x37da0a4c1ed1ad1 0x20c73f429b8582 0xb560848a248563) (w 0x3a92194c1031ab9 0x2f1a197c5111776 0x1c9a1d5c309017e 0x21c0df44558a26)) (q (w 0x126e08189ee88bb 0x12e425e84b3013d 0x5742eb8a268a0f 0x2d424d87be8a47) (w 0x13fc24186d88937 0x267466e45258a02 0x35c08187bb1e8a 0xca619487be8b97))) (q (q (w 0x17ce2fa85f31751 0x75c0ed8119069d 0x128406e83290b62 0xcc634c833081bb) (w 0xd3a306c0891399 0x3040f682e30252 0x11d414d8b550612 0x247a060c1090582)) (q (w 0x17a443b412987ca 0xf4c2478d928537 0x178446c43e588fa 0x178448c448f91ae) (w 0x179c488461b9236 0x179c48d4651927e 0x1dc4b746d98bc2 0x1b760418de480ef))))) (q (q (q (q (w 0x3044304856f12dd 0x1cf4507876109aa 0x188c23085450e76 0x39d44d6878f0a22) (w 0x15be25e8e7489ab 0x144467444d589aa 0x24fa384c9ad0f1e 0x4a44b9429b8536)) (q (w 0x172a094cc0f094e 0xf9461d45cb821e 0x43c777882487cb 0x46c32f8c6512ee) (w 0x1c2e2f488d7117a 0x247c421814501d5 0xca075c5e71162 0x292407780eb1b0e))) (q (q (w 0x3be409480d71452 0x1cfc50789fb1342 0x27c25e8f590e76 0x60a019c5990076) (w 0x1d1459286c106b6 0x3d22075cf591492 0x3ac077c9970bce 0x18341f280d70206)) (q (w 0x8c432f86dd0066 0x150c0348ec902e6 0xce005821d14f6 0xb340e1859f0a7d) (w 0x312c77c83230486 0x1e0c4d083a30cf6 0x220c1b787030d32 0x123c3a2873d0e7e)))) (q (q (q (w 0x12f44d685110a8a 0x17843ed412985de 0xa340a442cd932e 0x1c8633281728293) (w 0x12f427c40338066 0x1df61b7832e89f3 0x1ea64bb87978c46 0x17a446b88bd12e6)) (q (w 0x215428347bd8236 0x1ef42f4871f0212 0xcc32f84f9013e 0x1664034821d0236) (w 0x1ef671486651c52 0x20ec39c87971219 0x15ac3244739907a 0x1cfc50789a11822))) (q (q (w 0x188c28885450e76 0x12f445e88c3118e 0x2ba43be88cc8ad7 0x1e5e2f3877d9246) (w 0x1a404f856b097a 0x1ea446b47d5843a 0x27c2b584bd0faa 0x247a3d4c21d00d2)) (q (w 0x1ea43eac9730bce 0x29da3d4c1730cbe 0x192432685670616 0x1cec39f87611342) (w 0x231c28886230a8a 0x25da2b3c8bd1186 0x1e0c3cb88d7023e 0x4242b385450e7a)))))) (q (q (q (q (q (w 0x1e5e3cb8976823f 0x1a42b3811f0a22 0x1b6208fc7d50212 0x1de32f80770cbe) (w 0xcc06e821d023e 0x47e3d480690a86 0x22fc64e82890d61 0x22f47a285e10656)) (q (w 0x14443118b1e8acf 0xcac53388668d63 0xc2c46686b11ea2 0x235c35889768db3) (w 0xc2c03486d90bce 0xa243c18a868d63 0xcac1d18c990dfa 0x26243ef851106de))) (q (q (w 0x29ec03486b111ba 0x256a358c30b099e 0x197c166832b1c66 0x1d7c2b386b119a2) (w 0x2fc1d58df703da 0x12e42678507096a 0x1ea406e8109023e 0xcc10e854300d2)) (q (w 0x38ba08fca7b0f7a 0x199470d42cd8cca 0x235c2f388cc8acf 0xcbc6c889fc8d63) (w 0x4a478a836f028e 0x1b663028551135a 0x27c12c85e10cca 0xb342b382c10d62)))) (q (q (q (w 0x47c32e821d0066 0xd5a2f0c0690f7a 0x1b6434c81470442 0x151433287450252) (w 0x17844bb851106de 0x27c2b382c10d62 0x1974302825900d2 0xcc3de811f059a)) (q (w 0x30406e4129843a 0x27c25e81288183 0xcc3de811f0182 0xce10e854300d2) (w 0xb1c16f82db0d09 0xa340f6826a8183 0xce0198650823f 0x4a63c789ed1359))) (q (q (w 0x8866328103121d 0xb3645e85e71161 0xce019866b02e5 0x26b4247837b0759) (w 0x1a40aa8cd50252 0x13542de41298066 0xc2c38485bc89ab 0x4a426a80dd00d6)) (q (w 0x1f1a035c54300d2 0x3d443ef825510fe 0x15bc25981030fa2 0x1640aa8baf04e6) (w 0x150c034800f0016 0x133c25c8e290066 0x126c259412980d6 0x12e4019812909aa))))) (q (q (q (q (w 0x4a603584cf097a 0x1e3c4d6887f0759 0x9b4139848f0b7a 0xca4029805902aa) (w 0x133c09480bd08fe 0xcc034806b097a 0x1ae4474406b9c52 0x4a61f285cb0206)) (q (w 0x2132035c06b0ce1 0x59470d42558e72 0x30e41d6416382c6 0x2ebc13989ad091e) (w 0x1640ab8e270236 0x2f420b2c00f0016 0x123c1d68623149e 0x54c3c789ad1c5e))) (q (q (w 0x5960b181651c36 0x389c08d86dd0375 0x150c02c816102ae 0x27c16a8e1b00d2) (w 0x58c0b284b9097a 0xcc53d806900d6 0x55e2308cee80d7 0x25da0b1c66d00d5)) (q (w 0x1df42f388d71106 0x46c13682730ad6 0x166404f865109f2 0xcc035805900a6) (w 0x46a0b2c06902c6 0x1ac005829b0e16 0x6ee0b2806902c6 0x43c08180eb0ca1)))) (q (q (q (w 0x6ec36e83e501ae 0x164005816302ca 0x46a075c03314f6 0x27c00585430442) (w 0x1a40b180eb097a 0x59436e812882cb 0x3ac25e84cf013e 0xcc034800b00b2)) (q (w 0x2382075c16314f6 0x272a094c8dd02ae 0xd541ab83230476 0x1d1438186990746) (w 0x15144f6855b0c5e 0x220c1b78511065e 0x4c42b581290f2e 0xbbc328809f013a))) (q (q (w 0x1a40b180eb04aa 0x2f405a8c3b0066 0x1a40b180eb04aa 0x2f406e409d8066) (w 0x133c04f849b0a0e 0x1a4075809d097a 0xce0b180330a86 0x2763fe85e70fe9)) (q (w 0x1dc035866b0065 0x12840b085228067 0xce390803280d7 0xd5206ec5e71241) (w 0x1c0437a83a3136e 0x37606e897481d7 0x19ac5e38025155d 0x1400186670cde))))))) (q (q (q (q (q (q (w 0x55e10f8c4c8253 0x1cb20b1cab318c5 0x343c2a94165800a 0x6ee0d68d491a7e) (w 0x8861e183bf0961 0x956139826d13b1 0x16c418480fd069d 0x76c0eb81c9039a)) (q (w 0xa6e0848c3c83af 0x1fd445885191885 0xc2216acf0f1222 0x12cc25a861d0aea) (w 0x1fd421c88b08653 0x2e140ff432f9032 0xeb6546867683ff 0x3aaa23fc1250225))) (q (q (w 0x30cc45143e387c6 0xdec3118a8e891f 0x135625c8c008937 0x2a3a27cc37b15e5) (w 0x196c32a830b0c42 0x159e2c38bec8a47 0x22fc46084f9118d 0x83c55444f98fda)) (q (w 0x38dc2c3857b0ad7 0x29142368b968adf 0x127430f446d89b6 0x57c3a1449d8922) (w 0x24041ee45bd82b6 0xa9c16b45cb92c6 0x9c472c40c7818e 0xa9e1778b431a9e)))) (q (q (q (w 0x27ec27f8eb91281 0xa9c12a83a70df6 0x1b7a12ac50b15ea 0x2d0c1948d4f04e2) (w 0xa9e25a86650cba 0xa9c2478a471da5 0x116c25a866504aa 0x12cc248854107b2)) (q (w 0x178c46642558cba 0x199412a89c6854f 0x27ec27f8b5a84ab 0x3bac1cf42d78df6) (w 0x236a16bc2d7137a 0x1fbc46c88e11546 0x46c13c82d71156 0xc2c1948d4f162a))) (q (q (w 0x9545c586590caa 0x5ac001805907e2 0x12d422d84750c26 0x6240c38d0f0966) (w 0x6540cd819f0342 0x19a4332865d0a16 0xdbc60b416b8262 0x1e6c208821f030f)) (q (w 0x1e8c3d787a70f6e 0x9cc136811b04ea 0x9e657a888c84ab 0x22843f58aa31145) (w 0x34cc4a442d79152 0x55a1cfc97f1246 0x243409e811b04aa 0x1d1c62d883d0eb2))))) (q (q (q (q (w 0x43462f883b0396 0x21120abc18b020e 0x11d401483d99dc6 0x55c25984b5031a) (w 0x68433486650cba 0x6540b5850b033e 0xe9c10d8ab282af 0x10bc2ff805d04e6)) (q (w 0x17865278b7d086a 0xa941398a97074d 0x15c43af849d1ad2 0x17842a084910962) (w 0x2d0c6878d710b2a 0x197452786651c72 0x17863328e590ae3 0x22c436cc5e3117d))) (q (q (w 0x19a433285e10dbf 0x95e12b89488bc3 0xbb402e82a50539 0x34c21a842f0e13) (w 0x1c22069c00b0a82 0xf5c24f83c100e2 0x35c4144800d01a6 0x34e21783c080e3)) (q (w 0xa7c128824900b9 0x16e42ff821700e2 0x1bf437787830cf6 0x2a3c1d186210df6) (w 0x34c2858a4f04ae 0x178436f8e391686 0x19741ca8665187e 0x25e2038c3490cd2)))) (q (q (q (w 0x3dac14fcebd0bba 0x293c1d186fd0f06 0x319c46043c18a16 0x22fc3cd88c70fda) (w 0x1c41e0842f916a 0x43c0c589c7187e 0x67c33486650cba 0x2d12038c1a10336)) (q (w 0x1c451483c19ca2 0x2ec40b940718cca 0x158c32e8665086b 0x127e0b5815700e2) (w 0x9b456e82510545 0x190c4a045e180ba 0x13f409e8dec8c87 0x1bf44fd87830c86))) (q (q (w 0x12c422d83a30df6 0x2ad42ba8ef304ae 0xd1c10086390caa 0x86c1138a190422) (w 0x293c0018b150bc2 0x17e02f81748423 0x86c10f805d0ffe 0x20022f0ca4f156a)) (q (w 0x190c09e87ff15e6 0x1acc3c185e104ae 0x2d144ec83a10dfa 0x10bc0cf8a4f0422) (w 0xc543924211833e 0x142c24f848f0422 0x67c33280d30cd2 0x1c40d0819b0cba)))))) (q (q (q (q (q (w 0x172108c16b02ae 0x1cd410d86b700be 0xdd42088d33182e 0x236446688e1027a) (w 0x84445588d10fde 0x34c334865d0a16 0x6840ab816b0cca 0x17c04483c080bf)) (q (w 0x195202fc1570cca 0x12d430983f10652 0x1c402f810f0966 0x343c0ab800302d6) (w 0x13fc321405f8cba 0x1e0c519839f00e3 0x17e0ca805e81a7 0x2c0a0abcd4f0171))) (q (q (w 0x18642a0858116fa 0x197468784b10922 0x199472c416b9c72 0x2c0c5f083d88423) (w 0x11d4248854116fa 0x197468786650966 0x25c6ca43299c72 0xb41088aaf011a)) (q (w 0x19a402f816b0652 0x197471c8b4302ae 0x199471c84350cca 0x28143f140978cba) (w 0x30fc5278a8f1152 0xb542ee880082d7 0x38ac35d87831aee 0x6d479f853b01aa)))) (q (q (q (w 0x9b4139816b138e 0x275432281e1046e 0x187c24e86210d06 0x12cc06b8c0701f2) (w 0x7241f884750aee 0x2abc0f380b91a8a 0x197468786650a16 0x29d404b866900be)) (q (w 0x22c205cc0970cca 0x8240ea416b853e 0xb4c11d855b0e3a 0x19e4241846917f2) (w 0x7141cf81d58746 0x1bec1aa8357015e 0x1bc4519878301a6 0x38ac71686bb0d72))) (q (q (w 0x5ac3028a4f1d6a 0x71632e86650cd2 0x84601480250969 0x7144e381b5011a) (w 0x12840b580b900e6 0x17c33486650a16 0x348c48d40b9812e 0x1bec10f86b91282)) (q (w 0x2ad20b5c3a5189a 0x6c43ee8f33062a 0xb5c0b58af104ee 0x2abc08d84591c56) (w 0x5ae527852302ae 0x9de4bf85e31245 0x2744470416b82d6 0x1fbc46888d9119a))))) (q (q (q (q (w 0x34cc3ff42d591b6 0xd5c1ba87f50ff2 0x35435d86f11466 0x274441442d79c56) (w 0x207440c88270fca 0x35c10d82d68653 0x11d41d884b304da 0x35140ab81c90cb6)) (q (w 0x29d43348665155e 0x6d479f86650652 0x199432e816b05aa 0x2bc0ea41578cd2) (w 0xd5c06983550386 0x1bec3c186f1149e 0x38b4057c6bb0d72 0x3ca20b5c3291c56))) (q (q (w 0x75612b839f1656 0x2340da82d502d6 0x12840ab80730422 0x19a4332865d0c0a) (w 0x1b043f487c482af 0xf063cd87350362 0x230409a84531682 0x22d445888bf0fda)) (q (w 0x2e40ab88111116 0x17c332850b012e 0x86c12a40978cd2 0x1bc437d835717f2) (w 0x3ba205cc6bb0d72 0x46c2b88f110e5e 0x142c05c8e2d00f6 0x38ac33481670cca)))) (q (q (q (w 0x55e32e8a4f1d6a 0x59e10d876f0a81 0x30fc68a8ab50922 0x3ad471581570362) (w 0x2c334865d149e 0x924148823282af 0x15045be876f0bfe 0x2c0d98d150922)) (q (w 0x271c0ab82768493 0x19a4332865d0492 0x1e0c37d84e682af 0x3ad471686bb0d72) (w 0x35a2124c65d149e 0x24425a82911a9e 0xc0d981b50226 0x9240ea40918016))) (q (q (w 0x55c0398091138e 0x38e45a186690a16 0x1962048c6650cba 0xfc430984b508fe) (w 0x199432e8bb116e2 0x24436f41579c72 0x1974687866502ae 0x2c001866900be)) (q (w 0x1e47744091812e 0x34c37e83a31e22 0x35406b84b308b6 0x7565278e2b0172) (w 0xe8c22d80d30df9 0x7540d88c3f1a2a 0x19742508a4f038a 0x19941948e2b0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x34c27f8abc83ab 0x1e0403840d39466 0xd5c37a86ef0e66 0x1fd403c879080e3) (w 0x1aec716807106ea 0x15043b7821b01a6 0x6d468a845b0922 0x142c0ea89c70366)) (q (w 0x38ac00586690cba 0x34520eac6650652 0x1aec0d980d308b6 0x1cc0e28e2d138e) (w 0x12841948e2b03aa 0x2c332865d0a16 0x716332865d04ee 0x116c6a78ac900e1))) (q (q (w 0x46c06b84b3096a 0x38ac05c807b01aa 0x1c205cca4f0652 0x1c622d849102ce) (w 0x148c05c81b11a2a 0x142c2508a4f02d6 0x2c334865d0c0a 0x19941948e2b038a)) (q (w 0x38b46b48ecc8173 0x19546a786bb0762 0x184c25a80d30cb2 0x6d468a811308b6) (w 0x2c001865d0366 0x34e33283291c56 0xb540b580730171 0x181428584a101a6)))) (q (q (q (w 0x2e60e286650cba 0x1edc06f81b10fc5 0x26142088453166e 0x22a44bf89231292) (w 0x197428580b9105e 0x4d41e040b98cca 0x1fb4460845316a2 0x22d445888bf118e)) (q (w 0x24405c88111116 0x19a4332865d012e 0x1d7c184409180be 0x25e25984b50c3a) (w 0x1d644228bc11099 0x2e606b81110e1e 0x1874069cd450611 0x128405c84b31aba))) (q (q (w 0x250205ccb550cca 0x38ac08d821f018a 0x165427081b6818b 0x1e0c06281490dba) (w 0x1aec10d86b30de2 0x40c75a80d505ae 0x1974302809701ae 0x17b405c82ef0cca)) (q (w 0x1e3408181b6818b 0x3430984b5052e 0x134c2c88b7107e2 0x2d0c001846d1762) (w 0x59e332865d1c72 0x25fc4918bc11291 0x25c06280d7105e 0x199471c8b4302ce))))) (q (q (q (q (w 0x24405c865d1a1e 0x12ca062c50b00be 0x2bc06a80d700e2 0x1284527816b00e6) (w 0x19a432e86050a16 0x1c633283291c56 0x170c3c686150375 0x197403882d500d2)) (q (w 0x1c628580b90cca 0x46c30e8a1707e1 0x35c7b184b3096a 0x104439a8b370d82) (w 0x248c4a48257073e 0x314038882f12fe 0x199428580b90006 0x24432e8d0f00be))) (q (q (w 0x204473d809680e3 0x44406940af8cd2 0x59c5b8883b0c3a 0x19745a180af1762) (w 0x19a445d8b550cca 0x19d47018068815f 0x230427c85bb1156 0x27ec3608781015e)) (q (w 0x1fb409a8b410e6a 0x22d445888bf118e 0x142c04880711022 0x343c02f86690cca) (w 0x3af448d40718cba 0x313c2e081728123 0x199432e80af9c72 0xc5437040c580e2)))) (q (q (q (w 0x1e8c46687cd0502 0xa7c4498f0f123a 0x6b40d381ab0a16 0x34e06280710cca) (w 0x3cf20b3c14509fd 0x1e43db416b8356 0x248c0b58984836f 0x197406280d302d7)) (q (w 0x178c45840c580e2 0x199406286de81a7 0x2cac0b340c58cd2 0x344c2e541bb933a) (w 0xc9437041c598a2 0x248446687cd0502 0x756787891d0f46 0x25f44bc836f04fd))) (q (q (w 0x1bec42b895d11b2 0x1ae41dd84110f06 0x26740dd8b370d76 0x1e741b78af2843f) (w 0x1e0439787af0f62 0x59c39a89fb0d82 0x87c06b84b308b6 0x7560ea8b1d028a)) (q (w 0xa04370830b1389 0x24443d188cd06de 0x18c210fcf0f123a 0x23644bc87af0502) (w 0x2cdc35c84110df6 0x101c06b830b133a 0x35c63842498966 0x116c30981bb0caa)))))) (q (q (q (q (q (w 0x2c74332865d0492 0x7141f981d5043e 0x6b40d381ab1952 0x314298852d0a16) (w 0x199402f8071015e 0x1974057816b0cba 0x199436f80710cca 0xb2c711405f8cd2)) (q (w 0x133426382890ed6 0x9cc0e988830236 0x10cc18585ff151e 0x184c29c86590836) (w 0x174c2c88d610922 0xdbc5ed89210a46 0x238c48888cd0f9a 0x18142858913122a))) (q (q (w 0x1c62f6805f0cba 0x1f6c057c36f17b5 0x3164a888d912fa 0x716332816b8bc6) (w 0x178c0e9ccf712a1 0x38e421a81c483ab 0x63c03886650a16 0x197402f853d0326)) (q (w 0x1e045e289d2838b 0x388a10fc36f0df6 0x35f44ac42498bc6 0x14f40e2819104ab) (w 0x2e4a0e2c65d00be 0x87c55a89fb0b4e 0x24440a2891b1e22 0x38e4285843506de)))) (q (q (q (w 0x2c6419c8096843f 0x87c466427f8206 0x9fc0ea821f9032 0x19743328e391686) (w 0x75602f81c5037a 0x6ec5d8845b1ac1 0xb56488850b164a 0x224c309878d00d1)) (q (w 0xb5406b80df0966 0x19a448988190f9a 0x38e45a181c500be 0x207a16ac6650cba) (w 0x25443e98e3f183a 0x51439742d79132 0x1b042f188270f5e 0xb5e16b8f4f0e8a))) (q (q (w 0xb5e16b85e31281 0x184c29c883f0cb1 0x17c5d88d610922 0x199432e8e391686) (w 0xca403482d68653 0x142c0ea81a505aa 0x197402f81c50a7a 0x2bc3dd41d58cca)) (q (w 0xb5640f8813105a 0x95216bc2911cb1 0x75602f865d03aa 0x379408d85e31ae5) (w 0xa5c0018211046e 0x358423a849102ae 0x68c0b58bb10b1e 0x75429e86690a16))))) (q (q (q (q (w 0x2d0c02f81c5043e 0x55e332865d1c72 0x208c0b5c491052d 0x2ec42c884d31ac2) (w 0x2d0c13f850b05aa 0x846332865d1c72 0x251c46880af0fa1 0x31406b8bc11272)) (q (w 0x25e13f8665012e 0x134c6b0816b0019 0x1c404b8bb10b22 0x2d0c13f850b0172) (w 0x844332865d1c72 0x17c0e281d502ae 0x14e4149880a80e3 0x12cc69184910236))) (q (q (w 0x2cdc39a80d70d82 0x248c4a484111726 0x6a4038882f12fe 0x199428581c503aa) (w 0x17e32e805f0a7a 0x242038c73301d5 0x17c3328091853e 0x25e33286de80bf)) (q (w 0x168a02fc66900be 0x1bec37e89fb0f06 0xc947798ab517ee 0xdbc49087cd189e) (w 0x233426d84dd09b2 0x246c49189171222 0x178c057c50b1226 0x2e632e866500be)))) (q (q (q (w 0x25f43ed84331835 0x236426d84dd160a 0x12e4332895112be 0xa7a05cc05f0172) (w 0x199402f80af0cca 0x2542057c0b90cba 0xdd460b40b98bc6 0x2d7a062c411027a)) (q (w 0x55e02f866505ae 0x2be3328091015e 0x248c48888831199 0x5ae139865d0972) (w 0x1d143818bf91255 0x71625c850b0a8a 0x5ac0e285e312fd 0x17c3328b5f04e6))) (q (q (w 0x3daa0b5c65d015e 0x248c466836f1776 0x1994285816b053e 0x1974057805f0972) (w 0x25c332809102ae 0x113c45b405f8cd2 0x2be18d8bcc812f 0x17e3328ead00bd)) (q (w 0x2652038c07102cd 0x24420abce5f01be 0x24e20b5c9410bc6 0x6a467b41c599b2) (w 0x250c2ee891083ab 0x87e05b85d48423 0x261213fc3391b99 0x2e448942978bba))))))) (q (q (q (q (q (q (w 0xa7e149826e8173 0xe9a16ac9c311b5 0x3abc49142d7987e 0xe7e09a87e88653) (w 0x387a042c1f90109 0x25c46043b18bc6 0x7bc76540979162 0xfb40fc85808783)) (q (w 0x124424b8b7087e7 0x10ce1188610885f 0x343221ac6e30ead 0x2b540ce8ac7033a) (w 0x11740c64459833a 0x11a610a887c88bb 0x290a236cac71a19 0x11e4182447f8b8e))) (q (q (w 0x2dc42178d3688f3 0x2ba4490442f80be 0x1ddc55f877e891f 0x313c6e887c0893b) (w 0x1b0421f8180893f 0x136621d85010e6a 0xc2467681090395 0xc2c1528a9889c3)) (q (w 0x139e0fb8c590612 0x10ba27cc0251bdd 0x9b408d442f95f6 0x14c62c88c248a5b) (w 0x14c21f3c33d07cd 0x77c2c883411852 0xf8c40745319066 0x6543f743e39c9a)))) (q (q (q (w 0x14ee15c8f728a73 0x46a23cc4790c3d 0x282c254453d8522 0x1ff41ba88bc8a83) (w 0x15de01382008ae3 0x327a2cac9ff1855 0x9b21a0c341067a 0x39222d1c26b188a)) (q (w 0x60a2ddc17f133a 0x940b245c380f2 0x3bec1728dd882cb 0x14a424f45c79716) (w 0xd1e1728346893f 0x15ae2c3856b1a31 0x172e4e4899317ed 0x17561968d5b0cb1))) (q (q (w 0x13ac62c802d07dd 0xf0660183370782 0x37da275c0fb0b01 0x42453445e1856e) (w 0x185610a83ce8c27 0x1c1230cc2930f65 0x45230ec32d1ab6 0x1c1a321c0030016)) (q (w 0x1c1a056c481015a 0x2cd2240c48b0142 0x5fa129cba304a6 0x28606c811d0142) (w 0x36648f85eb1109 0x2604245c5dd123d 0x1a0e2ec897a8c8b 0xda35bc00b1b39))))) (q (q (q (q (w 0xa2457b40378816 0x1b8e088883c8817 0x37a43118a11161d 0x234c28c85388e0f) (w 0x7dc2c045398a22 0x1c2e684818c8e13 0x1c7608681071079 0x46a390c7291821)) (q (w 0x2cac2814725851a 0x161c4408b8a8e5b 0x340038db08e6b 0x46a39ccc7f000f) (w 0x161c77f475784e2 0x1f1c073888c8ebf 0x91412083568edf 0x9e661f82788efb))) (q (q (w 0x11da3c7c7370235 0x3bfc5c444779a6e 0x3ea3cbc5870f23 0x164451c8b83180a) (w 0x51439689c88f53 0x3542dd88b48f7b 0x140858bc681ab 0x208e1148e209017)) (q (w 0x88a412cf111199 0x13420f84150e2e 0xd540b38503047a 0x1d9c34c873306b2) (w 0x8f60a2860f0ed2 0x29b40f68d690119 0x20fe2ee8f128e2f 0x36aa42ac99f0301)))) (q (q (q (w 0xcf478d486785c2 0x19541a3865a867b 0x9b42bb826a868f 0x195605f82c48aef) (w 0x27aa32dc5130a01 0x82c5e9446788ce 0x169433680c88417 0x9cc2c189a48193)) (q (w 0x33122d2c5ff0bf2 0x309c77d48778636 0x1674280487b8e0a 0x2b1464848858cf6) (w 0xcee19d8a2e910f 0x22261c38385193d 0x58a44dc5e7113d 0x4f432d416386da))) (q (q (w 0x2ddc26d842e8cb7 0x1a5634a84fe885f 0x24244fc1f714f5 0x2e3403448b38cda) (w 0x20c15148d7913e 0xe8a474cd6904e2 0x178c48e490f932a 0x1ffa493c66d12f2)) (q (w 0x22aa49ac97f0a32 0x23024adc8c5062e 0xd4a4afc943028a 0x1a8637887830d42) (w 0x10e24b8ce65073d 0xaac72e84399402 0x21a6146886892eb 0x26462538a071c2d)))))) (q (q (q (q (q (w 0x2cd44c3499581ce 0x12a24cfc317132f 0x7dc45249a581e2 0x3d618b80f4935b) (w 0x8bc136820f1371 0x26de18a8c1e9363 0x24f619a832b1279 0x26f626d87190229)) (q (w 0x105c1e984090d49 0x1a9615a82bf1c1a 0x9ac4e1c2890125 0x386a4e2c2b5023e) (w 0x3c2a4e5c5650cda 0x73417f89cb14b6 0xd8413849cb857a 0xe944fa8ea493a3))) (q (q (w 0x19b4275896e93b3 0xb417f85e90bca 0x46a2f2c9cb057e 0x365c17f85e513a2) (w 0x27122f2c9cb05f6 0x19b471345e9845a 0xafc331887b0236 0xbec53885e9056a)) (q (w 0x129217dc2ff0bca 0x254a17fc5e71496 0x124c23e45e58c6e 0xbee17d88b28927) (w 0x124e5d984930cb1 0x207a2f4c9bd0cb1 0x164470646379a72 0x37ec542487b866e)))) (q (q (q (w 0x24c19b887b060e 0xad617d82b5057e 0x227a15fc7271285 0x21ac125826b1a8e) (w 0x28540fd487b850a 0x6ea44fc8f10522 0x35aa459c4610a22 0x3c5a234c20f08d2)) (q (w 0x11e426948f1865a 0x11e619682b90c72 0x129a269c75f1201 0x1802480c4bf01ce) (w 0x7b46e949bd9a9e 0x272e183830510c6 0xa144e8ca53131d 0x278e48e80690666))) (q (q (w 0x263e48e81f7131d 0x13e40c58deb15a9 0x105c2c08d9f148e 0xb7c42486570812) (w 0xa2c64d853b0baa 0xccc5388647051e 0x1a469f80b711ca 0x24744f1898f13a2)) (q (w 0x2de46b80690666 0x2d2220bcab71035 0x2dc76944398872 0x14ee0d08dea816f) (w 0xc1c15280d70871 0x154a32bc3331a7e 0x18ac19e8d3f0812 0x197c727433d8572))))) (q (q (q (q (w 0x22bc5bc45538236 0xcbc54182a51236 0x1ec78f86bb0de2 0x1fd418c88191916) (w 0xccc0da81ad0342 0x2dc2a9892300d2 0x22c448b88e50236 0x1ec033891280f7)) (q (w 0x181c752407b8236 0x1e0c1aa816782ce 0x51435d86f11466 0xc122a9c5111392) (w 0x86c152826d0316 0x149240dc35706aa 0x3a940308063099a 0x1d043c081751922))) (q (q (w 0x1bd437786b50e66 0x1f343fa8ef31036 0x6740cc81930f46 0x1864888511122a) (w 0x154c0398b4704d9 0x247c48880611032 0x244c2cc86650cd6 0xd9c41989230666)) (q (w 0x186148806910d6 0x1a41998a530c35 0x1ec45880610522 0x17240b94061816e) (w 0x36341748d850bfe 0xccc529886b11ca 0x2dc034807b0522 0x6b418c8d6700c2)))) (q (q (q (w 0x3634034883310d6 0x18405b807b0522 0x83423186a480c3 0x1ee199886b0b66) (w 0x124c08a84071619 0x9943378df10a76 0x360c19e863b0c7a 0x7d40fb8dd706fa)) (q (w 0xbec18181ed1b32 0x6cc43189cb0342 0xc1a0f6c33314e2 0xccc69f820d85f6) (w 0xc66334806085f7 0x170429d81270931 0x26d456b87051846 0x19b4517822b01f6))) (q (q (w 0x10646eb837d1b06 0xad40f883050632 0x29c441982fb1b96 0x1a405b80610666) (w 0x2de2c88d2e80c3 0xc0a0f8c28d1c09 0x15845e5420d841a 0xa6e002829a8457)) (q (w 0x31218cc00f0d6d 0x1d7c39a40c58a32 0x101e2eb8416867b 0x13c220bc22116e1) (w 0x5e404044198ac6 0xa8629382a08103 0x31a094c1f50251 0x79400340c786e2)))))))) (q (q (q (q (q (q (w 0x7960e1853e800f 0x2b2105c5570415 0x156c29240ad8776 0xce323803286e3) (w 0x31a231c75f0ad5 0xcb45fd40c7861e 0x12663af8566861f 0x3312145c28b0e2d)) (q (w 0x2b4440744f1897a 0x14ee1398a908a4b 0x14fe03082911d6d 0x2bfa2b1c5eb00c1) (w 0xccc23445679c56 0x182234c1df00d2 0x18d42e8456b98a6 0x163603483330b1a))) (q (q (w 0x31ac7b985050605 0x16ce03483330c8e 0x20ba234c58d08d1 0x212427541b7836e) (w 0x77c439830f0572 0x1a419983071a7e 0x17460fb8eb689d7 0x23044c288290cae)) (q (w 0x68403480611002 0x1842298a7b035a 0x175c2ee87b08baf 0x8322ebc1b500c2) (w 0x1a419985d70ba2 0xdf42d945d180c2 0xe5e034839710d6 0x175c03481ed00f5)))) (q (q (q (w 0x19a4580407b8ba2 0x8342e8807b06fa 0x1ee03483330bae 0xc3c2d98d650531) (w 0x1a4199887d08d2 0xa66331807a83db 0x13aa187ceb700c1 0x35940fb85b30cbe)) (q (w 0xa64234830f09d7 0x29ec03d80690666 0xe3c2c685b28533 0xa644358d7b0706) (w 0x1a4199807b14f6 0x16cc2c68a7a80f7 0xe0c6bd886b071e 0x13aa14cc0690666))) (q (q (w 0x7b423480690666 0x7b6331830f0532 0x6a46d284390ff5 0xc1c0ce82a501ae) (w 0x25403483331a7e 0xa6603482fb116e 0x256414c856b12a5 0x1ec0f6811b00ce)) (q (w 0x294c147846c80cf 0x1a4199806100ce 0xc3a033ca7b00f6 0x19e53d806703ee) (w 0x31ac1488de1145d 0xccc10680670c8e 0x19a03dc30f00d2 0x46c0348333113e))))) (q (q (q (q (w 0x351c2d941ed8ac6 0xa666a38a2e841b 0xbee03383eb00d1 0xc3e4868c910e8d) (w 0x37dc49b8c910fed 0x60c35c873b061e 0x158c08d8833080e 0x365c03981ed00ce)) (q (w 0x1a4199830501ae 0xbfc69a867a861f 0x1f8c2d0898885ff 0x19ac53e82ff105e) (w 0x13cc1eb87750cca 0x17fc2dc830f0942 0x12e409381b90106 0xc142c7878d01ae))) (q (q (w 0xe64214886705d2 0xd9c529883300c2 0x158c08d8291145e 0x19c034833300f6) (w 0x16ca030c07305f6 0x1840d483890516 0x158c08d8a2f1b2e 0xbec034833300ce)) (q (w 0x26e028809a80c3 0x1d1436080d514c1 0x8dc3358a7d0a8a 0x49c01b81b90136) (w 0xc143c680d70972 0x10a41c4886705d2 0x9b453681f51c42 0x31ac17d806104de)))) (q (q (q (w 0xa4451788330c8e 0x19c03d85630236 0xde0f680690666 0x13cc1eb8b47170d) (w 0xc142c7878d021e 0x3884214886705d2 0x191c635826d15b6 0x64c55c8199145e)) (q (w 0x158c08d8291006e 0x1a4199883300f6 0x10a4106406180ce 0x1840c583050137) (w 0x28bc01b81931572 0x1ec2b1811b0522 0x1a403388330666 0xa4404d8a2e806f))) (q (q (w 0x186034833300ce 0x184182842f0229 0xa2c046800f0016 0x6d47498a530342) (w 0x19c3238c6b0522 0xccc6cb80370366 0x14fc033406180d2 0x26e43d806880f7)) (q (w 0x191c6358dcb0569 0x1a403388330666 0x45417d8398822b 0x21ac41982db035a) (w 0x1a4033803700f6 0x1ec3008066822b 0x2c5a38236824f 0x184174826d0bd2)))))) (q (q (q (q (q (w 0x164438983970b66 0xdc0d08067024e 0xc0c015807b10d6 0x1a41998115060a) (w 0x77404d8b788057 0x1ec08a8b350056 0xae034833300ce 0xde289813509b1)) (q (w 0x1863e880df112d 0x2312033c06d02ed 0xd2034c7c5064a 0x22c201ac12f035e) (w 0x1b640c8911028a 0x2dfa03dc2290aed 0x14c0b6409b841e 0x14005808c822b))) (q (q (w 0x4be292882c824f 0x260a0b6c95b1115 0x6e645188db062e 0x231a0f6c31717ed) (w 0x83652787ed06f6 0x13e027811502ed 0x270a08ac7ab1221 0xdbc623420f851a)) (q (w 0xad61528a168517 0x262216dc65f1309 0x125c61042fb9bbe 0x27c01580c885ff) (w 0xc3e11888e8813f 0x19ec16982430d19 0xb4e1d283a30412 0x124199c23b03c9)))) (q (q (q (w 0x20b21c1c35506a6 0x43c1c7c7bb064a 0xe5e18583051b9a 0x153a1ccc42b0a41) (w 0x3ad441543eb86ea 0x11a6155849c880f 0x17fc2c185b91529 0x118442e446d8c02)) (q (w 0x13ae19c8718892f 0x25f2279c5e70f99 0x148646c88a11586 0x1ffa29fc3171141) (w 0x158e3fa854f8bc6 0x387a2b5c5dd1301 0x177446d42498492 0x4d472387ec8b1b))) (q (q (w 0x1f722c7ce2b116a 0x2f0c0bf45918bba 0x39622d9c4610b43 0x17462e785ff0512) (w 0x175e3fa836d1199 0x1bc470b8b9f15c1 0x17a635e89f30d76 0x1faa30dcf03112d)) (q (w 0x160231ac99916a6 0x10f4253463d9b3e 0x35fa32bc6bd1412 0x2cd2352c193033a) (w 0x18145f846b78a7a 0x1c5e0398c1e8e27 0xd5a38cc3ff0901 0x19b44e347359742))))) (q (q (q (w 0x1eae3118c688f1b 0x140a3d8c29f0235 0x12f425147f7828a 0xc2410c8dd29037) (w 0x2672183c55f060e 0x21765fb88499326 0x2c9a431c0051955 0x5ee3f1882f02f6)) (q (w 0x35a2435cb8f1749 0x8dc300800309da 0xa4455485770496 0x40c62c44ed945e) (w 0x21ee2f187f490e7 0x164e2bd82190b25 0x1fd243ec10110c5 0x27c45fb489f8bba))) (q (w 0x14144b48c82915f 0x23a60c88ce491af 0xb45e383610611 0x367c31e8cc7000a) (w 0x613 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,8412526041763293757582),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(17,14564114486),(21,1581239),(25,1035928528602734689),(26,4381495708741934918596408827347078),(27,436899196935856157),(30,2535548817783202240660741470543901),(39,36558191914900458220800452084559372427),(45,15906463915),(47,133605495619799),(48,8043600154838469697559),(51,66497856833785376934101137),(52,9150422813657874776121),(53,8080642278820653785222),(54,981886983951990811),(56,30409132992828971659703177040223264794),(59,2072806),(61,71032878224385271357874344),(64,10552519497138366046230),(66,1040428282691068039),(72,1966314),(73,1026919683100868776),(75,131956429242426),(77,100617193595030),(78,15436316700),(79,14362820694),(80,86448526675474818955157523),(83,16107618358),(85,282270278373146871828672757766),(86,2028471242300489109506482273075206),(87,571996609764109550677863374870),(91,136905372328105),(92,15705309280),(96,76473487377727441545355410),(98,37782879876059936313393181),(99,126034796605192810220724249),(100,14362787926),(105,12483125306),(106,10552519497145680912406),(108,16241770610),(110,16644882552),(117,129361814882671981649944602),(119,9150621011629736468569),(121,118477903405421912725274630),(122,48060446713487482973331513),(125,16242262243),(138,1135026959375114318),(139,963870386017198219),(141,1425454),(143,1085468127255675049),(147,86871284777103),(148,120408805597319),(151,9150449851754554531870),(156,131954281029696),(164,1085468127255666827),(171,2398346975798534291481),(172,8486484127351483146333),(177,2398342468351354445850),(178,1089990971020664967),(179,517286689366230118061172669833153459150879),(180,3383607),(181,15705260122),(182,9150449853955188408377),(185,1917158),(189,708177872841491411419981119575),(190,3039579),(195,309512818472836928721450778650),(219,9297870661063897899023),(220,9150666030035837517881),(221,3394610782212584628246),(226,131956429504602),(227,194620672491619),(228,873790146729820294),(229,873792345753075846),(230,873796743799586950),(231,124804368777350),(233,1053965467771551823),(234,8633945507542929776719),(235,614076899472173896322188918918),(236,873793445264703622),(237,873797843311214726),(241,9187564032778806100141),(242,262473513392659557448776220682),(244,11437526291494759424041),(245,10847144907794660253719),(246,11806479223652350386231),(248,132506654728361),(253,15436873824),(254,8523413684433464967302),(255,8929264587446643253417),(256,1035927981128999046),(261,277330306866150144393750085666),(262,1135009371148263485),(263,8892357563211104788655),(264,16107913306),(270,1884347),(271,102266997989527),(272,14497276099),(273,10994736874783114616842),(277,130304208887976),(281,1053944579064430763),(282,1053937981860438154),(283,1053944578930204810),(284,1053944579064422538),(286,19109802617489906538005272892369387551),(292,128654941454504),(295,1121528813870096557),(297,136905372786861),(298,138553498665084),(299,9298140883638609731611),(315,16913350780),(316,1116998272919207993),(319,1121514516997619865),(321,2271877479334687806636249575604240),(325,4612172457769041354800),(330,1040455771018895529),(331,138554572243023),(332,8892199939422968733869),(333,1035948325248360595),(334,1414224295265525810),(335,1085463728604979342),(336,72846304054487886520344770),(339,12885778496),(343,15436529718),(344,1058442681200550027),(345,11289920815357093109778),(346,1040432130981806131),(351,4868318081494279149040043335278614),(353,851282596369686674),(354,1089971177462849682),(355,1089973376486105234),(356,1089973376620322962),(358,15436562490),(359,1085463729074946190),(361,7870515857365382719099762832277538),(362,8855301932278463569979),(363,11807033199947460124720),(365,131957166932080),(366,8265123215508995563547),(380,9298167937122211668057),(381,9298249004116675018845),(382,9150593984536695742522),(383,72846340947973834647601346),(384,981871590654828571),(387,8597025012095827361942),(388,8929264580849372061862),(391,594282250333222840224126910603),(396,96768768565387),(398,1441187618846318617),(403,8486322025257252274310),(404,1134992873239355453),(407,94907539740198321588387890),(408,130872714015405558066536474),(409,262473513392673069347169959946),(413,8892199941622327533721),(414,75264635367615354703216865),(416,75264044855604722401665196),(418,1121498023584800846),(419,75264192533143952200892568),(420,1116998273120780440),(422,1116994424628682904),(429,1035907084434268175),(440,57491484122092335728539755907505143818),(448,16913318012),(449,52174349017582079009859655311515041832),(454,869295894897729693),(455,9150296712868308394014),(458,1135012671898730652),(459,74961333740315296645193758),(460,2211030263823540322784191168659484),(463,10551947467966604615705),(468,309521584070553915114385768496),(469,8929174493463661822102),(470,4612208495362153349176),(472,1053941280395296847),(480,75264155680200296123195561),(483,11585046203638290464813),(484,14794739153262386675778),(487,8929061902373466005673),(488,623996742093032377854448730280),(492,128652659474566),(496,123157517303862),(497,963870386419859479),(498,73148498570861897797746822),(499,1121515068766822581),(501,63145348290970494991996903881921765402),(503,117661167575174),(504,126457260597382),(505,1040455773166362759),(515,10604134430),(517,58034970277129341414932497),(518,1585335794821455960),(519,2028466290842674116885172300431366),(522,12175328513094859710474),(523,1035946675981140168),(524,9298280542513307295960),(532,1085473625216540847),(535,75264118800228997047845058),(536,1135039612953886923),(537,71032767692543465094471831),(538,2990435),(540,4611951758295274070038),(554,34760196392146838866862102),(556,131956429299871),(558,554655172496268449266531500182),(561,1121528813870080169),(563,626470506182456906985476997296),(564,37783396492986988307603485),(566,72844274448711835198390328),(568,1094495120471548102),(571,73148498570862451714842824),(572,9187573047676252905653),(573,1089988771796639890),(574,1089990970819895442),(575,1139543212648046767),(576,16617236399593237087901235419493253126),(578,8043618171438351753274),(580,15385670021749374943292),(581,16241279089),(583,1135043461780512846),(585,9187568539678109270162),(586,7859263338288086687922),(587,36574286205931623916429337),(588,9187564043226314383574),(589,37783396492987538466078749),(590,37783396492986988307562525),(591,599232802892935526924194168989),(597,1135037413930541228),(605,122408203798455938494070850),(617,136904701403248),(618,15100256345),(619,8412692696941886718105),(620,414381198799003674),(624,532372856547274895651708911754),(626,819754099772031030),(627,571983612963129057768741756954),(628,9187505488733100589209),(629,1121530462734835865),(630,5050916749138848307882075075559599),(632,4464634536726975143992),(633,10201391128),(634,107214665932886),(636,824254950485975175),(642,1026919682631073959),(643,63475689917244338323857497),(656,96723216208178772049739824),(657,75264192533107112520720444),(658,7084369466306188484638),(661,12765709898993713274909),(662,96768432914478),(663,111838699131638170830815282),(664,1121529364297031849),(666,9335079443521531822237),(667,226511274123320),(668,7084265865370938335296),(669,96218407903247),(670,132504104607790),(671,8633895948155819139129),(672,1292580927314640918),(675,1040450275608092807),(678,1058442130840871051),(679,128653330079772),(680,15705358563),(681,309519770017737200168606097422),(689,15704752156),(691,8043618171432042995739),(693,133057014022223),(695,9187564043226314096814),(696,8486340029207381065789),(699,8486322025807343861928),(702,1040455769877454919),(706,13282160193960348811304),(710,131954280882240),(711,8043618172539943247899),(712,131951596527640),(713,9150666051479267647654),(714,11621863147636018077725),(715,1135039063399415980),(720,3394610782210705539094),(721,8597218666330316988586),(722,8892393559568301957176),(724,13356465085861937627178),(728,7158165463545855164550),(729,34760011924705548257411094),(733,10552375365460568563734),(734,8855279415932480438384),(736,1135039612953878729),(737,1288072926217814033),(738,13429734148749316948012),(739,76171514204273961841918163),(741,37782289463144991978414094),(744,139104396066989),(745,75264524642054433703206971),(746,1121515066753458342),(747,864776895597092923),(752,968375087236817043),(754,8855446079355061403737),(756,710635919714376543991970873366),(761,544997683224911928),(769,8707908143469386661952),(774,7932924206644854997131),(776,1022435325195247754),(777,972895731307700371),(778,8929061901823307538601),(779,134704335896755),(780,8929309596504143314960),(781,8043618185727237677083),(782,9187564043223428407462),(786,13872496542212319518776),(788,16913399932),(789,1121529912375124149),(792,792357796103220073476047437872),(793,8276139231400080858977336694308914),(794,86444911419900391755866126),(795,9298167939323516395550),(799,1135043461982863572),(800,9150688575523980214422),(801,963857191877664907),(802,16242311282),(808,15436824666),(809,131957033476281),(810,1089987120515678387),(811,1292581477406072854),(813,12765583798203610259485),(833,133056611369073),(835,14351864145614343323654),(836,132506721984687),(837,14499438098204019736582),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,117570471175457090184601610),(842,104580053358461655569883162),(843,3514655),(844,3547451),(845,16644915320),(846,3350797),(848,126035128903319903525101618),(850,106113543184412),(852,3449113),(853,3514649),(854,3547417),(855,188030850195478),(856,15436611648),(857,3416349),(858,3514653),(859,1121528813870129198),(860,3383583),(863,1121530462063755417),(864,3547423),(865,14499591230488700059682),(866,14647165183078376472610),(867,14499591248083033849922),(868,262474119626695491017844785186),(869,114857140314784724117061689),(870,1139547611231617208),(871,3186983),(875,3350827),(876,128655343345722),(877,3186995),(878,1085463728873414795),(879,15704997946),(880,37782916774043986778587184),(881,64986847178252377344000064),(882,4464634531777360658488),(884,2066283061724846407694),(886,3547447),(887,3383611),(888,3416379),(891,14020088512500852293692),(892,80273610948675),(897,3547457),(898,1121530463808970936),(899,309521584070549423609117614102),(900,1040455772025577647),(901,6899870504772298784910),(902,14942313105852063088706),(903,711649014735487006),(904,15052993570294320398402),(905,9298280541962477576307),(906,3187019),(907,5276021036899989970969),(908,16617236399591422518548664261655207942),(909,1121523315976298665),(910,7932964730244871307328),(911,1035908187906162790),(912,15827824379233628250182),(913,34758794281953104282992662),(914,132503030800430),(915,34760196396652087829258262),(916,3514711),(918,1292583126337929242),(919,1288072926217846801),(920,4243165518152600313935),(921,3514715),(922,37783211921946417352228890),(923,1044962122311065775),(924,596758131740044746872449204366),(928,3514721),(929,1080944184179867760),(931,702641815480746012),(932,1116972981198831736),(937,3383659),(938,8633913992795529773222),(939,93469629595694),(940,1053922586415644778),(941,14905473674646081077292),(943,136905372786883),(944,3383667),(945,3416435),(946,3449203),(949,297140974714950986839901093940),(950,16108044518),(951,7084369463005371957271),(954,1135037413930401964),(955,114852565094406981922807837),(958,1414190210337841178),(959,11585118278274758623261),(961,3416445),(962,132506721984657),(966,12886433856),(967,1044962122311065646),(968,1044962122311319752),(970,968382784086392978),(971,9187564043226314358984),(976,940939013525403965817992208413),(978,1121523862846480534),(980,9335174030110903435433),(981,916113412467674390415538610231),(984,1085458779393343534),(990,3357676757270472679438),(991,684627416971264024),(992,8929264583050610270409),(999,1441218405574606903),(1002,16242229362),(1011,1441187618846343197),(1012,1288059732078313497),(1017,269902967976462551764787347462),(1019,12765556771658043711519),(1029,8929061901822569209991),(1030,11678236702),(1037,12618117935304398225478),(1041,8670996634326321684648),(1042,1116998272918601785),(1048,106394770402113081545195617),(1049,139104932995265),(1051,819735405792378934),(1053,837749804301860922),(1054,864771402066083904),(1055,1080962878159519823),(1056,3247018808625449869326),(1058,80273610948686),(1059,1139540462862303349),(1060,1445705512124669974),(1062,981864992377716826),(1064,1008886590141939808),(1066,2398328957551734112270),(1068,3394610782210705539086),(1070,37782289463144991978414102),(1072,29319808829440772280672285),(1073,8929061901823173116039),(1075,136904768463029),(1076,1085494515534741673),(1077,554661820739554943554306932761),(1080,76171477310752275358351477),(1081,8523364137141049614489),(1082,16242262130),(1083,36574286124867380446683161),(1084,15033811040),(1085,10469859356),(1086,8929061901823173140615),(1087,37783396492986988710199325),(1088,616566986015765833424005963970),(1089,37782510941183410327478320),(1090,940939006552453628518105317402),(1091,37783396443450692887576605),(1092,68915745429563624255717533),(1098,1693488165703065656),(1101,126456051654710),(1103,10469908508),(1111,1589839392301080632),(1113,309519770017737215012013072406),(1131,75264524642111064458494120),(1140,131956429021341),(1144,9187573055923462529205),(1146,139104396075184),(1152,12618009843414642122777),(1158,1134987379708313724),(1159,2398346976348290105366),(1170,846820508149126327687409426454),(1171,16107659376),(1172,63145348291007673556275872826944610333),(1173,128655745998912),(1178,9298212941231439978587),(1182,8043613682685285965914),(1190,8486484144393913065499),(1199,8855419042361449373723),(1204,124806650757288),(1206,74962256293718160435437736),(1208,37782289539703984942719001),(1210,37783174879836731571675161),(1222,136355549806712),(1224,284752808613717738307371589654),(1225,2629919),(1226,284752808613717738307371589657),(1227,8929309626191024423026),(1229,9150666047626010173529),(1230,1288079525166702614),(1231,599235825317944292723707551799),(1232,3449209),(1233,3088705),(1234,12617964804669589348383),(1235,8264979067335235330075),(1236,1085495065760293007),(1237,3247018815222519611406),(1238,8929264559407821111350),(1239,2892063),(1240,1058448728514699406),(1241,3088695),(1243,2398324455051618361358),(1244,1058448728514674830),(1245,9298280542513239957673),(1246,1085476923818508455),(1247,8855419025868775497821),(1248,10551947485560669921311),(1250,596756014607177867081553363110),(1251,15705047104),(1252,1288079525166702606),(1254,968374535870169230),(1255,11437526296992653131814),(1257,11806479192865622130736),(1258,1135043461982617785),(1259,1288059732078305294),(1260,37783211944481458322112560),(1261,2629947),(1262,1445688469694595114),(1263,4611978784842518511658),(1264,63140865388219903370051416335550316610),(1266,139104396050625),(1267,1121523864993988761),(1268,2398346971950243561486),(1269,9335079445721964413122),(1270,37783396492990289057349692),(1273,3449143),(1275,10588976081698453446681),(1276,3121499),(1277,3383643),(1278,3579082731499056414746),(1279,2842939),(1280,2580767),(1281,11843201539279130247199),(1282,2398324453952576495638),(1283,2810167),(1286,3247018808627060531226),(1287,3383639),(1288,3088727),(1289,10588822942266880737311),(1291,1040432131183337622),(1293,74962256293718160435380270),(1294,14315123807345938333762),(1295,16107421726),(1296,16107700288),(1297,3579082729848245289008),(1300,788217356300238987),(1301,842269348257251467),(1302,14430003350),(1303,1085473625686343855),(1304,2580791),(1305,3416411),(1306,5132048862526765552783929569370306),(1307,12765664863547799822362),(1309,106394770402078996147478615),(1310,139104395829424),(1312,1044962120432017583),(1315,1040432130981970062),(1316,15436333086),(1318,15704768542),(1320,864793938631483456),(1321,1040432681274704047),(1322,9298212941231439749181),(1323,12885426223),(1324,12886327360),(1325,15503745190),(1327,2398328957551734079502),(1330,842269899086880907),(1333,16912449583),(1335,8486340030308973068315),(1340,1040432681274703918),(1341,1966310),(1342,1135030266030686301),(1343,16174678121),(1348,7084382987553988771984),(1349,1080983767000817754),(1351,4612208486566060326968),(1353,37783396497499936803749944),(1357,9298280542513307254996),(1358,1693481561117065272),(1359,13872496542762679066649),(1360,9298275992726473170974),(1362,4612231017211802386520),(1363,9150639008432972570679),(1364,136905372336297),(1365,13651153631026661179442),(1366,4464580488031405129753),(1368,1116976274834137143),(1372,76171218835662161023672476),(1373,6863008486290155315225),(1376,79172421296206),(1381,96216797241383),(1382,1058448728581857422),(1383,18136064262251954405949466),(1385,13651108582383788974135),(1388,37783174906860530037088278),(1390,96218677321870),(1391,8633913992245169840270),(1392,11585073225236054728730),(1394,132506990731465),(1395,16175136817),(1397,139103322202328),(1398,1693481561116835896),(1399,277331515939597768003812868140),(1401,14020088508102268911676),(1403,1080969468987310097),(1404,1666466566462398514),(1405,8412728729038447247554),(1406,7084252354570109820987),(1410,8412728726839155589314),(1411,571997214079711165617330774162),(1412,9187505493132019597506),(1413,1116998273120706712),(1416,113643639274792352479641625),(1417,1103514961828012178),(1419,1026919682966642856),(1421,1855551773201891388),(1424,1022417731398590602),(1425,170978420654128),(1427,1288077324264357913),(1428,1080987068824690863),(1430,1292566082363932698),(1432,1121520016703504534),(1433,1441220604597829661),(1434,136905372786864),(1436,1044962122311000233),(1437,16174096433),(1438,13873036977466138624049),(1439,10589516532345838510105),(1446,12765709902292852490266),(1447,127008760471591),(1449,1288077325875011598),(1451,3209985700644520189978),(1452,2066283061724846440470),(1454,1085494518957400233),(1455,1085489020795371696),(1456,37783211917454912755327005),(1457,4612172457769041363000),(1458,4612172457769041354808),(1459,4612122915974116999197),(1460,118761685926023),(1461,75264524642054433703206972),(1462,15101296729),(1463,69519950035413760782459014),(1465,12987642820769193140312),(1466,1585386374235431003),(1469,1288077325875011610),(1472,972895731106177177),(1474,1040455771153162409),(1477,1121530463808970968),(1480,940909694381531095794845450300),(1481,12765561280205473407007),(1484,127008761258150),(1485,11437373169657520209951),(1486,207262304403512),(1489,136905372827879),(1491,175933739245628),(1493,8892393559566422908984),(1494,981886983818403975),(1499,7158160953350030549130),(1500,9187573055923462873301),(1503,8560329705972183711912),(1507,8929061901822569136274),(1508,8929206035155875692742),(1510,571996609764109550677930729494),(1514,8929264565456209174663),(1516,1085494518957662409),(1517,4464548965583463874585),(1519,1135043461982617789),(1520,1040450275608019079),(1521,1089975025887764626),(1522,226503757856816),(1523,132506923630797),(1524,9187505488733838868674),(1525,3579078226249758760989),(1527,623997044361412295409798979800),(1530,1121523865061171353),(1531,1441220604597854264),(1532,1441220604597854256),(1534,842273746773524627),(1535,1085473625686343726),(1537,1121523315305275561),(1539,873796744135131270),(1540,1044962120431968425),(1541,1121523315305160857),(1545,37783396492985339442855992),(1546,34759975017706601956188174),(1548,53499579748964551306518557),(1551,2066283061724846432270),(1553,1121528813870399686),(1557,12765561280206010277917),(1558,100065222598710),(1559,15704965174),(1560,131953609941046),(1562,1035946125889290383),(1563,131956429209654),(1564,4612122915974116933661),(1565,1035946125889290374),(1567,1116992773347090489),(1568,9297978754048064987190),(1569,14020088505352482938909),(1572,123615100291544634567647238),(1574,4611978784841981575194),(1575,8412728729037172129949),(1578,13651153631026661310546),(1579,1121528813870129327),(1580,1040432681274695830),(1581,7158124910807975280774),(1582,72846045570359781437407376),(1584,819684821075894287),(1586,599232499111764944048062873734),(1590,11437499272096421175334),(1593,1445686270402904102),(1594,1040455773099180175),(1595,13872514559911175979064),(1596,15532721526545035624504),(1600,7158165463547197513866),(1601,1121528813870399654),(1602,131956429291584),(1603,12617969311018801094687),(1604,131956429013022),(1605,837756402579128347),(1607,16107962464),(1608,1585335794821431325),(1609,3209985700644520189966),(1610,139104396075057),(1612,1089970077414260850),(1615,8412526042313250930856),(1616,34760196396652087829258266),(1617,837748702038319162),(1618,102264245854266),(1619,56826413423925238221193362),(1623,864790096045736000),(1624,105560700092433),(1625,7084337941660231131200),(1626,7084265882962184634385),(1627,851283145722814630),(1628,842260551761551502),(1629,7158151948349799022735),(1630,132502963724459),(1631,37783396492986989851140125),(1632,72844938756707060769087634),(1633,123158188392512),(1634,4464634536726975152184),(1635,1040455773099180166),(1637,101716571013289),(1638,123157785739322),(1639,6862977020473640075402),(1641,8264979101974012747834),(1646,9150566928848098377817),(1648,9150648038178524889256),(1649,1139543212648366256),(1650,16107962512),(1651,968370137823658119),(1653,7932924197847889428614),(1654,968374537145409671),(1657,52594139911488624389079174),(1659,1053921484756230223),(1660,83570467807256),(1661,1116971880478941263),(1662,136349106503777),(1667,56826413423925238221193367),(1672,103916131229862),(1674,65289927304997658451706002),(1675,1040455770549117063),(1676,1044962120163614886),(1677,96768768532615),(1678,9298276025712023183453),(1679,8892141388779454971934),(1683,6789226075725338370219),(1684,1053944579802652841),(1685,1121528814205984944),(1686,86871083065374),(1688,9335174027362191507637),(1697,9150548930945954291766),(1701,4612208486566060294173),(1704,5829855740962542395422),(1705,8080547694432385982598),(1706,1117015867252736089),(1707,136354475409528),(1708,963853889651286094),(1710,6752183951195412414550),(1716,96768768655499),(1717,8929061902373466046630),(1718,129203220398110),(1723,8458230325794783856397525666996250),(1724,235851754471512),(1726,138548129792097),(1727,85771571437596),(1728,8744810635517526139046),(1734,16175112368),(1738,8892384588107202551974),(1739,101167351849095),(1741,1094475325906346131),(1743,16242204843),(1744,6973711533059362496566),(1747,12802603403636021887036),(1748,37783396492990288788676637),(1753,1116991675178483832),(1755,846824135148410040490903928854),(1759,6494042135150621548688),(1760,1058442681200779430),(1761,1085473625417834557),(1762,1085463728873529489),(1764,68915893012529460567990440),(1767,8892389116999019921579),(1769,8412557571359201657000),(1774,9150566931049000927325),(1777,9150404784419448447030),(1779,1008893183251431441),(1785,1116958680366063631),(1786,1085495065290563751),(1788,1040432681274720431),(1794,132506654736553),(1795,132506654875817),(1796,8671010152272834715817),(1797,86869069873182),(1798,9298280542513306992820),(1800,9187577554575019221164),(1801,8523364137141049614495),(1802,599233709697931143498830307487),(1803,11437499272096421175318),(1804,1121521114201645228),(1807,1053941280395296874),(1809,98967590600782),(1810,828762948898177171),(1811,15705358383),(1818,70729023428980979902242951),(1820,1974501),(1822,1292596872448065586),(1824,96768767647783),(1825,12765583798204147130397),(1826,963853886832238615),(1827,711654509138894875),(1829,7896044219949998620695),(1832,1916975),(1834,2072750),(1836,1917102),(1839,1441187618913443865),(1840,777516413555760094553181634604),(1841,15033172015),(1844,13282160193960348950568),(1847,5276061572045281157142),(1848,123315045737123898500644930),(1849,6863017558368784269427),(1851,123617129618052973334986786),(1853,157240296464410),(1857,96768164479022),(1858,7158129427602614665262),(1859,96768433111086),(1860,8892366571509669748870),(1861,1425515),(1863,10884029392041627942946),(1864,6369444191570174390306302847287351),(1866,70729650663315482233585806),(1867,11843327642267988451354),(1869,66497856824778177679360139),(1872,13909362977973501091862),(1873,299616552599018869327990562838),(1875,15705071695),(1876,19647258443769736931442730),(1880,131957099675745),(1881,1121528813869735982),(1883,1425487),(1885,1585333595798208599),(1886,1966187),(1888,9187527987483609186358),(1889,133050571571297),(1890,104576695600647841765384221),(1891,1884207),(1892,1884334),(1896,1966127),(1897,1966254),(1899,128653061644312),(1900,15704719384),(1901,37783396443450693089165368),(1905,1053922586415644751),(1906,9335119933581074186256),(1907,1139547611097522223),(1910,86742604520875811462660118),(1911,4612095881731566329887),(1912,12482723887),(1913,981870485908709403),(1917,1121528813870317752),(1918,8043744286519219970071),(1919,15571148995),(1923,1053928080819183644),(1924,12214255663),(1926,6973711525362110013470),(1928,1116992768381034553),(1929,1080962878159519856),(1930,9298212975316300472413),(1932,1139547611097522381),(1934,11437733490063571353655),(1935,1288061931101593614),(1936,8633945489401927565418),(1937,1121523864994062489),(1943,132504104665261),(1954,9150422813660022513722),(1956,1116976276981882958),(1958,9150566947541339070491),(1959,12987624804171660402780),(1960,9298275989428407902297),(1966,106394770402076797124223067),(1967,9298122867041077305433),(1970,72846304000439190413435030),(1971,8486186877131357364311),(1972,131954348646497),(1976,1794095),(1980,8043649714780571410522),(1985,34759975017706603835285526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f5231ecf67129d 0x331c014802d0e16 0xea2014c1f70e12 0x334a1d4c8a7187e) (w 0xebc6e449378336 0x6340c98bac875f 0x93c2d1494f821a 0x35c0c6424f8496)) (q (w 0x49c0298ca692b7 0xb3c0cc8027011a 0x784112837f04d6 0xcec64f40278056) (w 0x5ca029cd8d075e 0x9c029837f9c0e 0x14e2678eda804f 0x268434d8c7710e9))) (q (q (w 0x19a43398f5d0e7e 0x381c1d78a2f0616 0x160c6c680b902e6 0xd02013c0270c02) (w 0xebc2bb8a2f044a 0xac0138aa90b0e 0x2552013c6011b1a 0x1fa433486bd18f2)) (q (w 0x22643e9895705ba 0x178c7a442dd903e 0x14c3ed87b9110e 0xac1a082dd0d36) (w 0x6740d485831b1a 0x18041858027035e 0x161c2d142dd89ee 0xac16e8225069a)))) (q (q (q (w 0x9e3008027035e 0x9c517837f075d 0x84c6b440279b1a 0x168c125823707a2) (w 0x12e406b80348497 0xe7c20685bb0f8a 0x222c45b87ed1022 0x169c41340358056)) (q (w 0x86c13680731392 0x391c05c8357169a 0x1a644fd8741006a 0x1e2c3c087890d82) (w 0x17fc71a85b90cf6 0xb9c2c483671b2a 0xa6464f838914fa 0x18041258e071b1a))) (q (q (w 0x19cc517802b004e 0x122439e403589ee 0x13dc3398a7d1062 0xb9e18d888685bb) (w 0x6740cc82dd0171 0xa6464f8389006a 0x3634015824b1c0e 0x28bc3008367004e)) (q (w 0xc5b740358ce6 0x161c1278577046e 0x28bc30080351552 0x168a01ac0270056) (w 0xac2c38341197a 0x347201ac0351b1a 0x104c111424b8cbe 0x1b141ab85010da6))))) (q (q (q (q (w 0x1bec31786ef13f6 0xdec1928b331a96 0x174c4b9424f827a 0xbec12785e7130e) (w 0x259442f866b128a 0x262446e816f12f6 0x15ac3ef82591186 0x9bc14f8c5c849f)) (q (w 0x9e14880268533 0xb762c38df51905 0x20aa1a6c66d10e9 0xc6c17a437f8b86) (w 0x3c7c21f891e873f 0x86c1ab86f50d2e 0x4cc1ba80d904da 0x230c4c488031056))) (q (q (w 0x1cbc30c89808827 0x1bec35c891f0916 0x4cc1ba80d9074a 0xa44322448984e6) (w 0x364209848911ba 0x230c401882b1312 0x171436b875c8827 0x18c2cf82238446)) (q (w 0x5d433d823f007e 0x122633582fa80c7 0x1942e2869d0eb9 0x18c11f803f085a) (w 0x178c24481750cf6 0x96448f88750bba 0x1bc41ab87830d66 0x26241ba81330d76)))) (q (q (q (w 0x200c41580731e3e 0xfe461841301b2 0x6744c38bdb11b9 0x19ec2dc8ec31746) (w 0x19640189550a3e 0x3b0c2678293132d 0x1943c487411922 0x3644c085e712e6)) (q (w 0x1f7c4018955123e 0x1940cb8ec280cb 0x200c1ba8955089e 0x9f41274065923e) (w 0x8fe46e80d904f6 0x1df457d813d1289 0x18b425c8aef0a92 0x2b944c383251756))) (q (q (w 0xa2c33c85b91746 0x1e0c22684490912 0x1bf44b989810dde 0xe942f385dd0df6) (w 0x1f7c46e87b3047e 0x240c0cd81a1033e 0x166448f890512ce 0x230c1ba803f10ea)) (q (w 0xfc03288031312 0x6b401fc9891186 0x2292032c67306a2 0x26044b98a53133e) (w 0xc2c48f85dd0bce 0xd5c37786fb0746 0x2374626836f04e6 0x2602032c0d900ca)))))) (q (q (q (q (q (w 0xce4182423f8d06 0x195c21f8182849f 0x8bc03288c2860b 0x285a032c0d90436) (w 0x3f462c441385b2 0x11360fb8bfc8893 0x12260fa81f70065 0x3b0a245c66b1289)) (q (w 0x197c01f456b8322 0xd4443a856b0b13 0x167e33688c28ad7 0x167a2b5c8750ad6) (w 0x251428884d9028a 0x247c32f89890cd6 0x15ae43a856b1056 0xc9445288730fbd))) (q (q (w 0x167e18580d9062e 0x167c4c384db1df5 0x167e2b589550616 0x136c19e82e51df5) (w 0x35c087837e867b 0x58a1bfc0d9142e 0x200c72382fb00c6 0xdfc1a481a70336)) (q (w 0x25542f6825905b2 0x1bec35c80d90ad6 0xe9c37e87830d66 0x23741b789450b3e) (w 0x1e42e541639312 0xbec09e8d7686ff 0x25144c48803072a 0xdfc41581951186)))) (q (q (q (w 0x2514461833d02c6 0x197c335866d1312 0x167c1d388750dfa 0x237464c87b3123e) (w 0xa4414682890526 0x15ac4aa80d912ce 0x30220b1c2731266 0x58c3224217842e)) (q (w 0x8fe32f823e82c7 0x25540b184670a91 0x8fc4b389050ad6 0xbec51e8b0485f7) (w 0x25544828967047e 0x8fe0b189330ad6 0x2c142ff85c910e9 0x25540b1890512ce))) (q (q (w 0x25542a489330ad6 0xd3401f42fb8ad6 0xa845af87c1189e 0x2554482896705f6) (w 0x8fc0b189330ad6 0x19b42c4403f8c8a 0x134210822282c7 0x27ec14585010482)) (q (w 0x2fe2026cbf90df6 0x19ac4c489451092 0x237433688c30cbe 0x65441580e1035a) (w 0x58c0d387df007e 0x9aa01fc56b12aa 0x1f7c0328157135a 0xdbc0ca882b034e))))) (q (q (q (q (w 0xfc13988f51312 0x19b446180d90c8a 0x25540b181ad11ba 0x514245403f8ad6) (w 0x58c0ca882b007e 0x15ac4aa866d1186 0x6f201fc7d510ea 0xb8c321804f093e)) (q (w 0x2354465832b1a22 0x32cc6fc8a1703ee 0x32ba027c0830056 0x1e843f7804f0816) (w 0x1aec3788a330f06 0x23844688145030a 0x199401f865f0cd6 0x204c04188cd0f3a))) (q (q (w 0x19b44558cb3107a 0x1cc6fc8ccb01ae 0x285c52381f704d6 0xa4c2c6404f8056) (w 0x2c08288cd011a 0x7dc523826b009e 0xc22027ca170056 0x232c0fb84e10cca)) (q (w 0x13e015804f0462 0x283c25384450305 0x193c3bd87710d82 0x386446688df0986) (w 0x204c3e388cf0b06 0x33b4667857f0b02 0xb408580250202 0x35c185804f0006)))) (q (q (q (w 0x7dc0158a171bf2 0x10f4420404f8cda 0xac149879d00f2 0x20f468d88cd0b1a) (w 0x233c33681f7178e 0x16d466540658056 0xadc6b5834f170a 0x13c33681f70056)) (q (w 0x190c03240d98232 0x7dc0bc80d9178e 0x19632381190cda 0x21c3ce85fd15ed) (w 0x332c46685ad04de 0xd3c5c2809b0432 0x15346038c8105b2 0x191c032881317aa))) (q (q (w 0x19b402781f71196 0x1e72032c1190056 0x26e14388db1962 0x32bc114826b041e) (w 0xadc6b5833701b3 0x19b402781f711aa 0x58e015806511be 0x58c163861d1441)) (q (w 0x13c0fb806511be 0x362032c02b0cda 0x130c46f85d51806 0x7dc46a80650972) (w 0x19601588cf009e 0xadc107809b195d 0x19b430a804f11aa 0x170a06cc02b10da))))))) (q (q (q (q (q (q (w 0x188c30587690d82 0x1e7446f88e10a96 0x187432f88cd198e 0x3f418788130526) (w 0x2f1c0e681e101ae 0x232c30a80d9058e 0xfc02782a503ee 0x19b403287c710fa)) (q (w 0x208a06cc02b10da 0x294c13582d9066a 0x235403287c701b2 0xac436804f03ee) (w 0x194c05f84b280cb 0xa246b582c7043e 0x17dc2db40d983c2 0xadc0ed830f00ae))) (q (q (w 0x1cdc1f980d90126 0x7dc01588d51196 0x19b43328615009e 0x188c71e4057948e) (w 0x197c46f88e10306 0x35c603830f0c3a 0x32ec5e38d971026 0x232c04982b705b2)) (q (w 0x13c15281f711aa 0xac3368665007e 0xa2404d40d980e6 0x291c02b854b01b2) (w 0x19b433286150056 0xadc3718bc680af 0x185402b8231162e 0x19b40fb802b11aa)))) (q (q (q (w 0x180a02bc665009e 0x86446685ad0bba 0xb641148093170a 0x19402b8a5304d6) (w 0x7dc46a804f0cca 0xac4e3802b10da 0x76407b8b0a809f 0x83a02bc02b046e)) (q (w 0x1966fc8a530572 0x1f1a04dc5910f99 0x2fe406cc5eb0a7a 0x1dec381866d0f8a) (w 0x197c3f186230c92 0x1f8425c8665007e 0x2f9c2c187cd09b6 0x2c142e485ff04e6))) (q (q (w 0x1f342c887d70f96 0xfa07bc7cd1dae 0xd9c42341638cce 0x6f60d687b8830b) (w 0x1f620ecc665007d 0x11c402f421989e6 0x87c1508bc8843f 0x87e2a484b10922)) (q (w 0x366139887f01b1 0x32dc3e242238c02 0x1f0c13c8469145e 0x2684325830b14a6) (w 0x19d42f587870236 0x15d406c85ff0b72 0x1f8431182230b06 0x1f4402f803f17de))))) (q (q (q (q (w 0xfa46278afb0f72 0x1f5c2a4850b043e 0x3dc10c87cd0fc6 0xa946fc40d98f96) (w 0x1524293805e843f 0x36202fc0f701b2 0x3dc575422380ee 0x1f5c51a423f81b2)) (q (w 0x88c07b80d90f96 0x1f6a02fc05f047e 0x17c3ee866d0bb2 0x17e02f809a81b3) (w 0x2fda07bc30b14a5 0x3452111c36f0d96 0x14440c3423f88fa 0x14342878a1c830f))) (q (q (w 0xa2e6308798850f 0x228a15bcdf30f69 0x36da163c7dd01ce 0xafa17dc7d301ce) (w 0xafe4a982c7137e 0xfa195c1ad0ffd 0x37c02f43358cd2 0xdfe2e68684869b)) (q (w 0x5fa1cac6170965 0x197401f440b8bd2 0xf2c26d8416887b 0xb641d943c38786) (w 0xd361a68e448797 0x3c4c00a84531c45 0x3a43488632802b 0x119e336869a88a7)))) (q (q (q (w 0x2212238c46911bd 0x22c2245ca330f06 0x17ac49189111dde 0x22c44ba87f48923) (w 0x206449187cd1126 0x149e2308b6089e7 0xd522b5c04f0d61 0xe0a2c4c14506de)) (q (w 0x82610482ab061a 0x33921c1c2891b81 0x454662458d8342 0x28c41ac4591891e) (w 0x168e6a8882c8b3f 0xfa15cc2b9007d 0x187c01f45a78c72 0x16d6302863e8b5b))) (q (q (w 0xb1207dc60501f5 0x181423e42c58c0a 0x11ee302847a88fb 0x19c223ac475007d) (w 0x181416445b78c0a 0xb06160803e8593 0xfa2ddc6051535 0x18145f745fd9772)) (q (w 0x185e3028bd48c07 0x2f1a30cc60518c9 0x181420c461f8c0a 0x18b630288708833) (w 0x3852317c6051b3d 0x18144dd46398c0a 0x190e366803e8c7f 0xf3a320c6050c81)))))) (q (q (q (q (q (w 0x18140b243cf8c0a 0xeae30283aa82cb 0x3021f2c60507c9 0x18140ff40c18c0a) (w 0x19163028be283ff 0x14c2247c605091d 0x18142e345318c0a 0x194e302880a8b8f)) (q (w 0x11da30ac6050c29 0x18ac01f44778c0a 0x195e3028b128c57 0x383232ec8f1007d) (w 0x181424946658c0a 0x11e623c803e8927 0xa2333c60510c5 0x181443e40298c0a))) (q (q (w 0x195630286548cd3 0xfa184c6050611 0x181424f46719b36 0xfe032803e893f) (w 0xbea032c605047d 0x18142c8423f8c0a 0x164616a88c085f7 0x9fc08184e30729)) (q (w 0x1e5213fc3390d7e 0x434002870b005e 0x1254282402f8116 0x9da086c47d07b6) (w 0x25621cac16b004e 0x19bc1ca43db9ea2 0x198c33683958342 0x11f60d0819d19ca)))) (q (q (q (w 0x57c422866d1dc5 0x21120afc15b005e 0x1d6224ac02f0bc6 0x125601784950cda) (w 0x346224dc3170935 0x41c0c680131352 0x20c44a8460582be 0xe8c52a818f032a)) (q (w 0x1dec3bc87030e82 0x119c18b86230c96 0x25fc23e88d9010e 0x24430285830b0e) (w 0xcd4336866302e6 0x41c0c682ef0cde 0x5ca341c15f092a 0x256234ec0910b0e))) (q (q (w 0x1a72362c7b708a2 0x123c32546cb8b32 0x2e2366c8cd1e22 0xca40c781951062) (w 0x1de438187410746 0xc5c2f186cd0ef6 0x21c2c186cb08ce 0xcd43378599031a)) (q (w 0xbbc083878d0cc6 0x5ca365c47d02be 0xbbc2cc80910c0a 0x125624a86830d96) (w 0x30ba302cceb106d 0x113410e46cb8cda 0x125430281070d96 0x281476c421d805e))))) (q (q (q (q (w 0x28ac07f80d7138e 0x2994139847d0cda 0x224116827103ce 0x2bcc451444d843a) (w 0x1bf41d4878316d6 0x22a444c83a50a22 0x113444688a1112e 0x19b419a8a2b01fe)) (q (w 0xbc1168089064e 0x57c306847d0cc6 0x87453282730cde 0x2bcc76083468753) (w 0x1bf4453878309b6 0x1fac1d2887f0a32 0x223445088971152 0x125650289c6889b))) (q (q (w 0xea40ca80d9089a 0x2b7451580ff01ae 0x11f433183350cda 0x159453282730cde) (w 0xbc0af860d064e 0x224116827103ce 0x310444643a9843a 0x35c0ca80d9092a)) (q (w 0x198c3368a2b01fe 0x79c532827308fa 0xea4306808904e2 0x3660af821d045a) (w 0xdec3f581911859 0x11f444688a91132 0x57c30683a90cc6 0x1f7206cc0d9043a)))) (q (q (q (w 0xb5c3ed87050bb2 0x5a437d89c7140a 0x195c16c80d905ee 0xd9c1b28ca7054a) (w 0x9c413981e70752 0xcd43368a65064e 0x28ac30680d701fe 0x874005822d0112)) (q (w 0xbe017847d02be 0x36609e851907d5 0x57e0c680871985 0x65426d84710fdd) (w 0x238425981d902be 0x1dfa0afc02f1156 0x32d43f743278b2a 0x116c23a82ab064e))) (q (q (w 0x21c29c879d02be 0xbc45588e1031a 0x1034469415f919a 0x1bd446f87411662) (w 0x12cc3bf84690972 0x76405e87ef0556 0x19ac468815f0296 0x1c7401788ab11c2)) (q (w 0x4ac04c803882bf 0xc42bf8409042e 0x7e41f6854704de 0x1c740af883d1966) (w 0x1e045c888da8063 0x1bbc46f85dd0616 0xdd43bf8469159e 0x233446887ef0a72)))))))) (q (q (q (q (q (q (q (w 0x28a40988161029a 0xe601788ab0556 0x1dfc04cc66b11a1 0xbc45588e10fde) (w 0x6440ca8cc28257 0xbdc37386f10256 0x2384155803901ae 0x15340f3802f1156)) (q (w 0xc64e381d90062 0x53451440398d62 0x57e0cd805e8257 0x1d1210bc9371161) (w 0x288c2a282730662 0x5b427187c48663 0xdee25c8b67062a 0xc5422d8b810f89))) (q (q (w 0x85a1d4cb6713fa 0x108c1b84217805e 0x5d4579844f0082 0x27ec35987830a02) (w 0x352c46086fb0dfa 0xc542668b6b0746 0xea410b87c51e8a 0x231c3f688b506f6)) (q (w 0xbc01c820d116e 0x153c2eb403994fa 0x1061558acf06da 0x2bc2ee84d31211) (w 0x201210bc3c511ca 0x3ec0bb80af1846 0x24413b843d16be 0x85c62d823100a2)))) (q (q (q (w 0x12e4256811d0186 0x30e136818d19ce 0x12c461183490219 0x10f416480fb137a) (w 0x8c4113809104ee 0xd9c061822118b6 0x9b41d18bf70fce 0x5a413986ab0df6)) (q (w 0x256c17a8a050dd6 0x339c18a8119005e 0x85a061c1ef03ce 0x28b411080d70972) (w 0x30c04481c9077e 0x28a40e440c399ce 0x1692086cce7145a 0x2b6446282178c46))) (q (q (w 0x24413b869d0bee 0xdc62a68d690af6 0x1f141bdc623153d 0x9dc59a8bf7118a) (w 0x65411880b90122 0xe8c139820d04da 0x5a437d8771074e 0x2241b881e705ea)) (q (w 0xbc51480d701fe 0x231419e873886e3 0x178c43f88c1117e 0x22d401c87ed0bba) (w 0x31b445d88b1118e 0xe8c0f386fb02d2 0x8341388add04e6 0x5840a680590632))))) (q (q (q (q (w 0x3c01783710262 0x1b6219ec2ef0112 0x5a463688b10cbe 0x3b621b8c3a70df6) (w 0x3fc33086df0186 0xc641368a290462 0x2c017837104e6 0x79c19e82ef0112)) (q (w 0x1bec0b48e168187 0x35c1d386df067b 0x9c413980591452 0xbc061854d1ad2) (w 0x8345d340c38112 0x26a0a6c14d0632 0x3fc25682791df6 0x339218cc30b05de))) (q (q (w 0x1a6a1b8c09b032e 0x5321d4c65f13ce 0xea410680391d2e 0x1641b886dd037e) (w 0x4ac0af813102c2 0xc5c18a8319031a 0x22406185790616 0xe601782ef073a)) (q (w 0x161c3ee80ff19f1 0x1efc02f80390fa6 0x41c1f9831504f2 0xe6087839d01fe) (w 0x1d6432f8ad91219 0x30c41d88450bc6 0x41c06b83f30072 0xf7201cc02f073a)))) (q (q (q (w 0x14d406882eb06fe 0x34602c8e9a8187 0x35a20a6c1f70611 0xc01582911d12) (w 0x58623b841682bf 0x1dd428483d708f5 0x9342d786610956 0x5ca175c0590016)) (q (w 0xe445043198b5e 0xdc607d8a290c1a 0x273c16580ed08a5 0xa7c0f38b0705ee) (w 0x27cc3b2872f1dca 0xd6437a86f30d2e 0x158415585dd0122 0x23ec18c85650436))) (q (q (w 0x2c47e891b10ae 0x8cc33980550076 0x16bc33188bf049a 0x17dc2ea896c853f) (w 0x9bc30f84ad0456 0x7dc39b870903fe 0x8cc02a800b01f6 0x228202ac5af049a)) (q (w 0x209c0a28055053e 0x8cc02c831906e2 0x16bc33188bf049a 0x22fc0a2829e86e3) (w 0xc641b8814d1142 0x16bc12686630466 0x48c09282ec853f 0xa7c4138a29022e)))))) (q (q (q (q (q (w 0x53466382c9160e 0xc6407d856106e2 0x164005800311fa 0x198c119867d0d02) (w 0x74a091c5af049a 0x3c72092c1a1033a 0x28bc4f98d690616 0xd6404886f30522)) (q (w 0xaac0928827028a 0x48c02788d91142 0x1a0411988bf04b2 0xc64126821b0cc6) (w 0x48e2d789411236 0x16dc092c22d1cb1 0x532091c5af0246 0x9a0e9c1f709c2))) (q (q (w 0x3340bb429f836a 0xc5c5498a55019b 0x874046829f11b2 0x9bc31181cb198e) (w 0x17dc4be822b1a2e 0x15ec64185830b16 0xd8c4a080fb0b72 0x25fc2cb84ab06be)) (q (w 0x22843318775086e 0x8d411b836103a6 0xc6447e8123049a 0x28bc46c421d8b5e) (w 0x2684325830b062e 0x33449a86750f0e 0x8ac4be85830c46 0x7e40e48b350c02)))) (q (q (q (w 0x228410e826503de 0x165c4bf843703a6 0xd7c1b084ab0eea 0x8dc11a866306c6) (w 0x9342dc89410246 0x48e2d788fd0632 0x31b41a9830b1b85 0x2aac3b486ed0d32)) (q (w 0x2cd40f3897d043b 0x25fc10d82911ad2 0x138c2e3429f8556 0x2aac72f869b0fb6) (w 0x1bcc37787650df6 0xa7c46c836f06a6 0x15422d88a10556 0x25fc02c82eb0a12))) (q (q (w 0x8cc45f84ab0b2e 0x48c3378661046e 0x16c12685af0436 0xdbc36f41238632) (w 0x178c412429f9526 0x37d42bd42c9873a 0x188c164829e86e3 0x87214fc2770d36)) (q (w 0x1a6c4e388930556 0xa7c13b86df0bc6 0x160c2fb8d6903ce 0x15422d82dd06e2) (w 0x12ac2cb82eb0a12 0x16c10d85b90b6e 0x164091831901f6 0x1562d7824d0466))))) (q (q (q (q (w 0x1bc41ac85e31de5 0x30bc1558c6d0dce 0x28bc18582e301a2 0x93411981230436) (w 0x19fc34086610b5e 0x2c1c06982a700aa 0x3c091856103ce 0x96418c804f0016)) (q (w 0x16e2d7824d0466 0x8766c085f70af5 0x224c7888ef30081 0x27a020c39d0bc6) (w 0x30c3e68bd9155a 0x224c4908177019e 0x16c06985e30082 0x198402880590246))) (q (q (w 0x79c02a867f0d02 0x3ec10e8b0703ee 0x16bc12682330ac2 0x2cd40058319001e) (w 0xc6407d821d04ca 0x2442d7824d0466 0x180404840418b5e 0x1042c1857b04ca)) (q (w 0x16bc07d824d0466 0x1062d781250632 0x2a4a028c269198d 0x271c31188250652) (w 0x16e413b85e30d36 0xd840e982dd0246 0x345c0e580cd0b06 0x162c11583cd0bee)))) (q (q (q (w 0xc6407d823506e2 0x12ac3ba84370b2e 0x8dc1b1835f0cc6 0x15612685af0082) (w 0x188c3fa851908d9 0x9dc2f1816b0d36 0x48c02a83b30616 0x72c06682dd0cde)) (q (w 0x8ac1e685f71a2e 0x3ec11a83710b16 0x1dd421b85970632 0xd8c1af86630956) (w 0x9342d78041046e 0x233406287ee8083 0x21ec49a405591b2 0x8345b1805b8a32))) (q (q (w 0xb8c06886df00aa 0x34a411582e10956 0x93411b8233087a 0x86c2d78041066a) (w 0x3c1c27e40558b72 0x310c2b140c39856 0x116c06189fb0f02 0x16c6b485730b5a)) (q (w 0x1540af82910d12 0x27542cb85b90dbe 0x34416c877507ae 0x8dc21e84ab05c6) (w 0x8cc694822b05c2 0x10419a85af049a 0x1042d7843d04ee 0x1040b185af02d6))))))) (q (q (q (q (q (q (w 0xf4415c8d2680ab 0x15840a4803f0456 0x165c19a8233046e 0x31612685af087a) (w 0x1040b185af02d5 0xdbc51789c6819f 0x2e4288867b06ce 0x9dc32784b90a92)) (q (w 0x8cc2dc85830dbe 0x10f419a85970956 0x10402a85af049a 0x3463c08771019e) (w 0x178c49189d31199 0xa44069c6df0c62 0x1bec068860104e6 0x10f42cb83350466))) (q (q (w 0x346020824d0b5e 0xdbc37084fb06ad 0x48e1398291138e 0xd9c1b7833b138d) (w 0x1b406f83570f9a 0xbd406b8a29149a 0x3c10d81e7160e 0x49636f80590016)) (q (w 0x360410e81230b51 0x16e42b085e3024a 0x165c11982370436 0xcd436f8163049a) (w 0x16bc020843d04ee 0x25440ca8e0a8247 0xd5c2888935028a 0xa444e3836f0dc2)))) (q (q (q (w 0x8cc10d85b904e6 0xcd436f824d0b2e 0x16bc020843d04ee 0xdbc19d88d8824b) (w 0x37c1ab87db06ce 0x35c5148a4d028a 0x35a40f38b0705ea 0x1b7c13b8123024a)) (q (w 0x5a43778753185e 0x8cc10d856101a2 0x164005800f0b2e 0x10f412685af046e) (w 0x10402a80c5066a 0x1562d78173019e 0x30a02cc92b1049 0x16c22d867b13f2))) (q (q (w 0x1b7c13b83890b5a 0x2f7c6b4822b0ae6 0xa4470386010586 0x164517836702be) (w 0x8cc2dc8c2f062e 0xf5c11b800b0b2e 0x10f42d7824d0eea 0x15418580c5066a)) (q (w 0x1040b1816b0082 0x1562d7869b0b5e 0x16632e855108f1 0x1bbc3a981230249) (w 0xc2c06986fb02d2 0x2cd43828e1104e6 0x30bc2d382dd0b0e 0x8cc05b822b00b2))))) (q (q (q (q (w 0x10f4126859700aa 0x16bc020833502c6 0x58c0b585af02e6 0xd32020c5af0082) (w 0x198c3aa40558366 0x197c04840c38cbe 0x2c9c23089f6818b 0x1bdc1cc8676819f)) (q (w 0x127c2a440d18c46 0x48e011854881a7 0x2244157802301a5 0x350c60a40d3913a) (w 0x14cc2948603112e 0x1f0c06980c90246 0xabc011889d034e 0x177445181ab0516))) (q (q (w 0x34e0ca880f1126 0x34c2f181d91141 0x144c2b141239126 0x197c2e8412582d6) (w 0x57e2f188e48293 0x5de3bd864f0d35 0x3a5a0e9ce970fcd 0x22fc09e87e706da)) (q (w 0x8ce4a087ff11b2 0x192a11ac13d128d 0x93618b8237973a 0xbc211ac2351009) (w 0x23620f5c2f303d6 0xa7e46685e30cbe 0x39ea153c65f0171 0xc2c5fb42b98d82)))) (q (q (q (w 0xb262ee88c08587 0xb8e1ea855f0f21 0x3ea175c5110e61 0x2fac40043199372) (w 0x157417143619182 0x2e425e869a85c7 0xdfe6ac891286e3 0x235a1c4cb3519c9)) (q (w 0xa2477d8b8b05ca 0x151411f42e5851a 0xd1a11fc7290e82 0x34744ab43998f52) (w 0x24414682488753 0xa3615d83d88493 0x2420adc15b07b1 0xf3670f81f183e2))) (q (q (w 0xf342f181f11c45 0xf360ad818c83e3 0xf4614782910b19 0x2b340d08f690171) (w 0x198c1e88acd072a 0x10a40288364872b 0x19b407d8e05193e 0xa446c6808b0312)) (q (w 0x1447038dc880a3 0x242028c2911b1a 0x14404380151c12 0x3ea00ac39506fa) (w 0xf2c1b240518cda 0x9a413385050312 0x1441718cc703de 0x561ca80150116)))))) (q (q (q (q (q (w 0x6260458051198d 0xd921bec6231539 0x22c336815b051a 0x242146c2690112) (w 0xb8617082e90e0a 0x14fa02dc05b04ed 0x13f4366864b0822 0x1e043c389fb1342)) (q (w 0x11842c1805b0dee 0x9dc0b586010c46 0x119c1b389c70122 0x2224337866d05c2) (w 0x3241718505051a 0x6240f781f704ce 0x9b20c4c0150cc6 0x19bc0b5426786be))) (q (q (w 0x1e0c37b805b051b 0x1a6c13b83a50dfa 0x99c139878d0cda 0x1f5a133c367070a) (w 0x18b46d9800710d6 0x92413742e1995e 0xb84171c9b103de 0x99c1cd8195031e)) (q (w 0x19b41d8426786ce 0xa32170c2e31c46 0xb8e304828d88c2 0x1b3432684010415) (w 0x1d8438187710742 0x16fc2cd82e30ed2 0x188c04885ed138e 0x2094421869b04ee)))) (q (q (q (w 0x2b9c1d042e98bc6 0x2a4c3c585830e06 0x2094174835f8cee 0x188c4e380910bc6) (w 0x1a6a174c69b04ee 0xd7e13b809106be 0x19343ed819b06e1 0xe5634d86231622)) (q (w 0x90c0e384350b89 0x1c0c3b083a105c6 0x10ac1ca877b0ee2 0x1a6c31180910bda) (w 0x90c260820a85c7 0x26841d0864d0c96 0x1bdc3c587870e06 0x215c553835f05c6))) (q (q (w 0x17b431182e91142 0x1a6c0488277138e 0x32417082cb0aca 0x33843c842e18cda) (w 0x99402085b507a6 0x2c41a4836505da 0x56c1ec8cb90576 0x77c33680fb079a)) (q (w 0xdc439340b183f2 0x66c53e816b0172 0x45c33780d7031e 0x19b406480b11456) (w 0x12a42be864a8163 0x1bec37f8a0f1342 0x3d413c4117874e 0x3ec146811681eb))))) (q (q (q (q (w 0x29542f18328822f 0x3d406b811682b7 0x188c0ad814f031a 0x9cc34d8277138e) (w 0x2c4138826f045a 0xb840f8866d0192 0x540c482670cda 0x126438940158cc6)) (q (w 0x3ec04880b18f2e 0x5633180150cda 0x540fb83190051 0x238200ac11b0312) (w 0x199a07ac20d15fa 0x17744b141178222 0x193a0a7c9171c72 0x1cb20c4c4a51422))) (q (q (w 0x22dc0efc99d028a 0x83445541f19272 0x77c44540f581ea 0x6940894267912e) (w 0x2112089c02b0006 0x53c1ee428d9d6e 0xb8e0a789ea85c3 0x2c22174c14f09ad)) (q (w 0x53c00842ed829e 0x360a7800c8023 0x13a218cc14f17d1 0x53c4404349829e) (w 0xe560a7853486bf 0x327a049c14f0125 0x53c6e9439b829e 0xec60a78dc88743)))) (q (q (q (w 0x2bea150c14f0541 0x53c00343cd829e 0xd060a78340800f 0x2c5a1e8c14f1111) (w 0x53c21743d3829e 0xf760a7850487ab 0xbfa1f5c14f1389 0x53c10742ff829e)) (q (w 0xfb60a788d6841f 0xfa1d7c14f075d 0x53c172403f829e 0xb96073839e829f) (w 0x109408e87190241 0xeec1de8c54873f 0x10462f188e28813 0x23aa20bc583110d))) (q (q (w 0x19ac4754037806e 0x19b445687bd0847 0x6ac3cf842f80f2 0x104447d83bb0772) (w 0xeec1dc842e886b 0x25c4211442f91f6 0x23d40d8890b0f92 0x1fc4217879f0526)) (q (w 0x104447d83bb086a 0x104433588fa885f 0x10bc4778037086b 0x2fdc45640378fe2) (w 0x69446444378cda 0x1dc454f87c903da 0x10243b487610e06 0x8245fc444d8c46))))))))) (q (q (q (q (q (q (q (q (w 0x315c464836f17ee 0x241c3b487030d32 0x764155844d0c1e 0x9641dd88f3077a) (w 0x23bc33688ad006e 0xde20888fb085e 0x82618b8c95074d 0x23ec01b865f1215)) (q (w 0xef456940378822 0xdc471442f8776 0x11362f588e2806f 0x114e1dd83b90fed) (w 0xdc236c44d10dd 0x10440ec88fa806f 0x14440ca88ee88e3 0x23ac3bf84fd0fe2))) (q (q (w 0x1ccc32f866b1216 0x10bc3b487670d32 0x23ec1dd83b90556 0xdc40a84710822) (w 0xdc33688ac806f 0x232201bc41111f6 0x18041398291074e 0x1c0c3b8864f0b06)) (q (w 0x12f4251872b141e 0x238a217c3bb076e 0x11de47b84758bce 0xedc40d4037806e) (w 0x177c43744798776 0x1774471447b91fe 0x4f40ca87f088fb 0xee42298503102a)))) (q (q (q (w 0x11f447f43b98776 0x176447f4037806e 0x127e20888fa892b 0x241a254cb750445) (w 0x320470c830b085e 0x7dc01483830a9a 0x23fc47b88fb10de 0x17742f385e30bd6)) (q (w 0xdc4478471076a 0x11b21dac8e311ce 0xdc447810f142e 0x11d447b88ef076a) (w 0x316477d847a876b 0x12fc48387c90672 0x128c23c80d70972 0xeec1db88e70d5e))) (q (q (w 0x10da1dbc037111e 0x197c62c890b0616 0x178c2f588fb10de 0x23241db810f11c6) (w 0x11dc01b888f0056 0x1da43b387030e52 0xef41da82a50c1e 0xed647784710776)) (q (w 0xe8445684530845 0xe0c1da88150b16 0x11dc0fb841111f6 0xdc447844d10de) (w 0xa4c2e1879e8847 0x205462c8a5301ae 0x11dc01b888f076a 0x83c671890a885f))))) (q (q (q (q (w 0x10bc18582d9086e 0x232422788ff0846 0x23bc01b888f0056 0x104447d844d10de) (w 0x1c0c360873311c6 0xa9430787690ece 0xeee23883bb077a 0x1b041d3853b0305)) (q (w 0x1cc52f43bd8e06 0x8c46b48a4704e6 0xedc67681090df2 0x35c18583bd0e56) (w 0x20541dd8a171bf2 0x23bc01588c9076a 0x21bc01b888f03ee 0x104447d8477089a))) (q (q (w 0xed6336849e8213 0x1d9c39983b90211 0x23aa084c4710812 0x127a084c109086a) (w 0x22b4084890b0cbe 0x312084c907076a 0x11c432f80fb1906 0x11b401b888f03ee)) (q (w 0x3ec6418494876b 0x11b40fb847111f6 0xad21dbc037111e 0x386433242b581ae) (w 0x320c1c185870c3a 0xed41db847d11fe 0x223c0fb810908e2 0xde23b846d006e)))) (q (q (q (w 0x42603e81430301 0x2302028c0510669 0x189c10543b5924e 0x1c5a1dbc64f0c9a) (w 0xe3413687d10616 0x18fa114c229034a 0xd041d98f790722 0xc042ed893f0452)) (q (w 0xaac205895f028a 0x77403d422986a2 0x514596817e80f7 0xe9c55d87c48603) (w 0x10343a287031106 0xe363c1867486a3 0x2c002819119e5 0x3c521c8c1050296))) (q (q (w 0x18f449643b9887a 0x102621d8b4c8777 0x3392208ce251ce5 0x1a3c3ad44238336) (w 0x6c2108047048e 0x14040ba867b0152 0x1acc3c1817f0a56 0x1bec37e86b913f6)) (q (w 0x46a054c0370a32 0x764048442f942e 0x10de4d78eba886b 0x2b62226c66b0121) (w 0x10ba229c31501be 0x1f9a236ca7b1da2 0x65c211433d867a 0x1ccc21d865a8847)))))) (q (q (q (q (q (w 0x19c2238cae10dea 0x150c474447583ee 0x11dc0ca895288ef 0xaf615e846c88ef) (w 0x1c9c1b082bf01ae 0x67c4a985e5137e 0x10d449884610846 0xd8623b844d1286)) (q (w 0x179415f802b037d 0x6fe211844d1262 0x4f453d84e7011d 0x63415e88c10b22) (w 0x14015810511b6 0x200422689430016 0xcf2047c47706c2 0x68446d42bd862a))) (q (q (w 0xed415ec8a3057a 0xd840df808f058e 0x10d449884771002 0xaf2047c4230fba) (w 0x228a15ec2ef01ce 0x16f446082bd08da 0x6fc04780b50176 0x24c423b880106c2)) (q (w 0x10d421187dd000a 0x200424e8984811f 0x2cc40ca89830cbe 0xed44e6808719ca) (w 0x46c15280bb017e 0x250c768809108da 0x23c0838435089a 0xc5409e81d28177)))) (q (q (q (w 0x65446d88010b22 0x11344a188c10342 0x1a0c21a84230fba 0x228c047800b1d7a) (w 0x2fe768811b0176 0x4f4238837505b5 0x6fe46089431002 0x1a0c05f895311d2)) (q (w 0x3b440488ebd0236 0x10d4226800b123a 0x23e05d88a3011e 0x2d4a05dc3150fcd) (w 0x1c8a05fc7cf1326 0x15220e9c8c112be 0xdc25d42bd89ba 0xb1e01b868e857f))) (q (q (w 0xf221b0c0370d21 0xdc38643b5806e 0x108e01b8a1c8793 0x1b1a236c0370e21) (w 0xdc3434471806e 0x11e601b868a88ef 0x312223dc0370ed5 0xdc577447d806e)) (q (w 0x127e01b8e70892b 0x1a4a01ec0370079 0xdc00044a3806e 0x12ae01b89e08003) (w 0x1202055c0370155 0xdc1434481806e 0x34601b80d0850f 0xb4a01bc037073d))))) (q (q (q (q (w 0x5bc2b342d388ee 0x12b60bc858e873f 0xf52089c00b0225 0xac28343c38786) (w 0x75e01581d687ab 0x13b211fc4a1047d 0x15045bd44b18056 0x147c54744bb81e2)) (q (w 0x13064de8d68897f 0x176113825100b9 0x236445f81ed12f9 0xda113c97f1142) (w 0x11dc21142518636 0xbcc31282ad099b 0x135e0fb861c855b 0x252453e81350b65))) (q (q (w 0x53c59a44dd900e 0x7dc1498d9489d3 0x94336866689db 0x179c645402583b2) (w 0x187c0ec450594de 0x7d401289b9000a 0x7d418482cc800b 0x14a633589468a0f)) (q (w 0x14ae588866b02f5 0x14a4295866b0fa1 0x14a604f80d7133a 0x1eec4168b11105d) (w 0x1b2294c09f0a52 0x175462684b9124a 0x4a4003817b0612 0x283c4d085290c2a)))) (q (q (q (w 0xe9c37d86ff0d72 0x141c10d8003199e 0x4041378273013e 0x1406b810b0222) (w 0x7d401289b904e2 0xdbc4ee8bf88007 0xc0c15283090702 0x141c001830b0436)) (q (w 0x9cc002811104e2 0x7d401289b904de 0x197c12c802b0ad6 0x1241aa400383b2) (w 0x1cc138400586a6 0x9674b83a4800f 0x12618a80df03a5 0x116c0c38b31191d))) (q (q (w 0x110c1b085030c66 0x6c15585e70212 0x5fc07480d70302 0x250c42d823b123a) (w 0x1f3c37987650e66 0xbbc0dc8b7b013e 0x1bec1d1830d073a 0x2b8437a86970dde)) (q (w 0x6e4af88c1004a 0x1a3414180750945 0x97c189830d0036 0x1bec0c0817f0746) (w 0x9437a86ef0d2e 0x230442d896115c2 0x5c000401b92be 0x602181210142))))))) (q (q (q (q (q (q (w 0xffc00b850f0901 0x1d04090811d0a8a 0x2d6402186eb0d56 0x1d606f8c1f05e6) (w 0x151400b8143006d 0x1d04090817f13ae 0x5e06f86ab0d2e 0x50c287860713f9)) (q (w 0x1b6c23b83b50566 0x1234065869f0d46 0x47420180190146 0x2aa050c2d10242) (w 0x7428783fd055a 0x5fc4eb85450286 0x1a9c35686b90e8a 0x193c17a82d10142))) (q (q (w 0x5c3bc86eb153e 0x5e26780df00ea 0x1f3200ec1d91ca1 0x1e8a03ac9210636) (w 0x17743a140a1810e 0x227c40040a3908a 0x32e11781fc8157 0x205a080c1d907b1)) (q (w 0x44606b80f1031a 0x5ee3ac815f0395 0x24343d5866b11d9 0x23f426988f51212) (w 0x1d8c2f185dd0146 0x28ea0c3c8450dce 0x23f4269865f0e82 0x177437a818f10a2)))) (q (q (q (w 0xd640cd81970bc6 0x39c09888170f96 0x61c17b811101e2 0xaac10d81e704ca) (w 0x1602088c1cb108a 0x72c0e78111077e 0x44641d88370202 0x72c088826914b5)) (q (w 0x26cc324411185de 0x88406b84b905ee 0x24244868623145a 0x79c051875f0cbe) (w 0x3bfc2c0817b0b06 0xaac0fe8111013e 0x20ec1df81cf05de 0x35c18041118396))) (q (q (w 0x5ee27a8d5d0e1e 0x61e1ab89ff146d 0x63c0ca886b0f7d 0x24243118cbf0e8e) (w 0x3bbc40b85df09a6 0xdbc0bd84a108c2 0x19ac32f884d121a 0x1c2441e811b0472)) (q (w 0x86c08888910056 0x20ec0e583bf039e 0x1c2414641018202 0x4460e581cf077e) (w 0x73c065815f0eb1 0x44408081cb077e 0x179c47281ca8197 0x193a065c0cb0e3e))))) (q (q (q (q (w 0x1bb43b882e5169e 0xf7c253872b141e 0x39c33580fb015e 0x19bc36f40af8636) (w 0x188c13b41019c2e 0x4040b487710c9a 0x1a92080c6610636 0x68436f80b91b52)) (q (w 0x37c5268277005e 0x2bc06486610202 0x4c06540af8056 0x182a080c4e119da) (w 0x136446641118ad2 0x22c20afc36f028a 0x37c5ac417b8592 0xe042f381588373))) (q (q (w 0xa5c08a4159822a 0x6e20e5c2110a22 0x104c62c41b98636 0x273c5658358839f) (w 0x1cc15b828b0556 0x1ae40b486ef0302 0x74e466882517ca 0xc2c523807310a9)) (q (w 0x18541398e7307a6 0xaac0dc41fd83ee 0x197c0ac84d88373 0x1f3a110c5e7127e) (w 0xa1a11ccae113b6 0x1a5c084844b0946 0x97e288886512d6 0x1bd44e78e4106b1)))) (q (q (q (w 0x167c63642658dd6 0x9bc13681e70436 0x99434b818100e6 0xaac4908825119a) (w 0x132c26642659126 0x151420e804708be 0x1d040c08b931c86 0x11e28986970e66)) (q (w 0x9ac18581e705e1 0xd641b3821b0766 0xaac37586f515c2 0x3d1443b87c484d3) (w 0x128c0c1426d918a 0x1a5c2238423087e 0xe9c105864a8517 0xa3614587010ef2))) (q (q (w 0xab6288865f118d 0x22aa159ca410235 0x3ca15bc8d1028a 0x27244ce807f08f2) (w 0x144437b407f8212 0xb2602f87d281e7 0x182a168c469113d 0xb820f4c1e90d92)) (q (w 0x7408d42e587d2 0x13fc0be8aaa85e3 0x9c410a83d282fb 0x54c284421584de) (w 0x371408d415388e6 0xc0e36e811a8603 0x9e2184c2930235 0xd5a186c325009e)))))) (q (q (q (q (q (w 0x192a189c13d00c6 0x1a745fa439d9cee 0x9c4a043a589c6 0x9e331866f12fe) (w 0x3a433080471281 0x9a4205897f01da 0x22fc1558133007a 0xa440d287ff004e)) (q (w 0x215c72880910236 0xac450854312ba 0xe944be8199104e 0xed602085fe874b) (w 0x246c26c81a50249 0x209c0b18941028a 0xcd445f83a50332 0xee42a243a5874a))) (q (q (w 0x22fc4e086b90e76 0x22841d2892f066a 0x25040cc88270056 0x1aec2f7838c87b3) (w 0xcd445f438d9382 0x18844bc897f071a 0x19641dc8efb0c86 0x12e425e897d0686)) (q (w 0x209c01588a107b2 0x25041d2892f0332 0x25f41a184b0871b 0x6943ff8861097a) (w 0xcd4713876d0236 0x22841d2892f071a 0x25040cc88270056 0xee60d287fe871b)))) (q (q (q (w 0x198c78a85a1026a 0x209c01588a101e2 0x25041c684610332 0xee21ecc3a5125e) (w 0xf6445f81bb0a26 0x3c44a0838d08c2 0xac45083a5125e 0x19841c6c199104e)) (q (w 0xfd400f80ac874b 0x10c0788991190e 0x1bac3948b571926 0xee2021c2ab1736) (w 0x215c0cc8827007a 0x228445f82ab12ba 0x19bc1d2897f0056 0x58c1c643a5871a))) (q (q (w 0x41c259438d874a 0x13a40b9410788e6 0x1f6c267897d0122 0x25ba1d2c4b9071a) (w 0x113c2f3897918ae 0x2bc0b943b99236 0xee44be83a502c6 0xac450838d0fb6)) (q (w 0x14e2c18052874b 0x1a244be858305cd 0x9a421e8b3512fe 0x49409e85450e82) (w 0x1f6c01588a10ffe 0x22fc1488941071a 0x113c4bc8173004e 0x7542a183a51236))))) (q (q (q (q (w 0x8ac2bb41d59236 0xd459a862b0bf6 0x2aa40138f210b6e 0xac2f682911066) (w 0x133c758897d1282 0x75425c838d0fb6 0x9e72c8543074a 0x1bec3b88b3d0a41)) (q (w 0x161201ac647004e 0x22fc63682070ada 0x25fc1e487510cc6 0x189431183fd084a) (w 0x5a44d0864d0c9e 0x17cc4ae86fb0dfe 0xd20eac02711b2 0x30c08d403582d2))) (q (q (w 0x9cc63681e704ba 0x23642f98979006a 0xd60f082ef004e 0xd601a8663117d) (w 0x8ae78a866f044d 0xbbc0ea8521006a 0x8aa01ac0270c8e 0x191c0ea8e1f0292)) (q (w 0x9c46c85f312f2 0x5ca01ac03505de 0xbbc29082731c0a 0x25e401a80270c8e) (w 0x9c46c81d50be6 0x252461c8938806b 0xeea0eac7f911a2 0xa2408d422b8bce)))) (q (q (q (w 0x896112811a84bb 0x5140ef84410975 0xa264a3892108c2 0x1a6a173c3c90e95) (w 0xdbc609438d83b2 0x99c41c8016874b 0x62427d81450aae 0x11843938455019e)) (q (w 0x8fc2128042802f 0x225c45a8e170dd6 0x5e00b884b1276 0x942021c8af0819) (w 0x48417a85450032 0x50435686ed0e76 0x2404506872b141e 0x40b885448033))) (q (q (w 0x1b04356873b023a 0x210400c872b141e 0x618d8901141a 0x6608d849114b1) (w 0x4762f382eb127d 0x20fa0b8c2cf0235 0x1ea0c4ce2307da 0x24e211fc02b050a)) (q (w 0x4d42d04251934e 0x7fe0ff896c826b 0x22c417e82eb118d 0x3e0a133c09f116a) (w 0x3b143f542cf81e2 0x4d217ec123112e 0x229c4028ddd01e2 0xbf422289a48773)))))))) (q (q (q (q (q (q (w 0x1b0439487330c6a 0x188c30487690ece 0x1faa17ec4610772 0x146424282bf059e) (w 0x369c51b42bf8a2e 0x15540e3874b057e 0xee417e84ad01ea 0xa2446242bf88c2)) (q (w 0x48c3f5428981e2 0xbf61b78cbf0472 0x270210ac21518b1 0xce422443b9886e) (w 0x15c1608a168673 0xb0674781ea80af 0x46a1ddca1316a5 0x73c10a43c989ce))) (q (q (w 0x9cc07b421583ee 0x262c1b78ae081ef 0xd321ecc8df114e 0x35c27343e9834e) (w 0x6160c2864a87eb 0xffe25683f501a9 0x24a201c1ab0f4d 0x40431782d916ba)) (q (w 0xa4c1588a5304d6 0x187a209c1f70706 0x104c651441d824e 0x22dc45f865f04ce) (w 0x10de32f84ec84cf 0x33da1eac3ab07a9 0x46c32f80b9086e 0x136221bc5e30bd6)))) (q (q (q (w 0x40c1ea43a98752 0x1624185821e87ab 0x267435d86f110ba 0xedc08082f8843f) (w 0xe9c1ac836b054a 0x9ac185821b0746 0x112c14982b114a6 0x87c4ac88650d8a)) (q (w 0x1ae437889a10df6 0x15944ce86bb0d7a 0xea40fb804f0bda 0x46c1338145086e) (w 0xa0a17cc5e30bd6 0x25ac1018855012a 0x1cc185812710ca 0xdbc1b583690126))) (q (q (w 0x73c10a8c590c3e 0xbe406b84e7142e 0x13c2f681790706 0x46c133814503ee) (w 0x25621b85e30bd6 0x80e05c8f1509b1 0x99c0a28437012a 0x2562f5811b0bc6)) (q (w 0x112c08484c50515 0xab435c87410a8a 0x22e410486fb0e02 0x4262f188bf1072) (w 0x50c26584c50519 0x1364662837706f2 0x231c3118511151e 0x2314445816d0212))))) (q (q (q (q (w 0x22dc45c88391156 0x1362084c5ed0aca 0x50e4ab869b0496 0x128c22d807d0f79) (w 0x132c20782870966 0x3a4076809f0972 0x2d645ab803501ae 0x136415583170a1a)) (q (w 0x2e442b895d185e 0xa7c0a285e30cbe 0x25408481450286 0x31b410282c0806b) (w 0x97c38086eb074e 0x8e45ac836b06d2 0x25ac45482ab062e 0x17ac26c851110ca))) (q (q (w 0xdbc11c407d828a 0x1f44ac88990287 0x144426c407d828a 0x1f446988e1040b) (w 0x4240a280350752 0x297a01ac565012a 0x1e6c20080790416 0x1dec209864b0c9a)) (q (w 0x159438383bd013e 0x188c41c81f70bda 0x49a04ac37906ee 0x392c10a861f0826) (w 0x170a084c1f701ae 0x104c37d879b0d72 0x1c1c04a809f0746 0x5e43e280690212)))) (q (q (q (w 0x3dc6a54069918a 0x69c3f6848510fe 0x197c463862300d2 0x243a034c8c5117e) (w 0x38940604095830a 0x3060fb8df91ce6 0x2561de877b0129 0x331c1b386410d09)) (q (w 0x35c33384e7039e 0xb8c060830b012a 0x1cdc5cc821d0b06 0x296c32f80fb0d36) (w 0xfd410f409583ee 0xd52060c14506de 0x1f8c15281a701ea 0x3de18583251bf2))) (q (q (w 0x35a40a684130119 0x4260fb826f04d6 0x215435d86f101ed 0x9cc14981b71392) (w 0xc060898b0212 0x1a40a280950b6e 0x46c2f18179009e 0x39a2034c0350bd6)) (q (w 0x1b0c325864d0e9e 0xaa413d827d1342 0x170c4db8a5f0d7a 0xd340d5879b00f2) (w 0x22e42f681a70f8a 0x121424d40f79072 0x231c31180f70fda 0x22fc445816d0cbe)))))) (q (q (w 0x178c2b288ab118a 0x1a6a07bc069006a 0x69c3ed41858cbe 0x30bc55381b90466) (w 0x6162f181850cbe 0x27246ee84430a01 0x1f8434b8733034e 0x262c1ec84530dea)) (q (w 0x6de0a288df114e 0x11943c586c100fd 0x1fac15f82fd0eee 0xc5c09188351152) (w 0x1fe0a285e3064a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1349331213576586159108473548230447996327895062),(1,129204898619527),(2,1414163272303001611),(3,96218677297167),(6,98967590600843),(8,98967590600851),(10,69823362131476081516896302),(11,167636614816232281719457502895606133460501026769674262),(12,9298140903433980723231),(13,39881261899389527615290104970033422367),(14,933935),(17,14564114486),(18,34759015660898587941142554),(19,128655813328993),(20,69823804974937088873193587),(21,1581239),(23,118210050777247),(24,623991603198879142425498484791),(25,1035928528602734689),(26,337600155664735257821016112509328072237087),(27,381132868187880378040126409080066522824710),(28,4685796232327512740683547532599351),(30,309515236545769524621889232925),(31,8892371076209278574706),(32,1941675),(33,37782510941183410327478328),(35,39187862002565851698234421603996778570503388545030),(36,4868318102952823195203302232154137),(38,170159794802573447013674270624883453288474),(39,127005874454574),(40,1859771),(41,70424541223559464147681305),(42,1013416022721683479),(43,22655884880270367901895878444776008798472928018546),(44,75264524655616365983866994),(45,1135035759427559515),(46,61057284826165919385501835),(47,123709487775768),(48,8043600154838469697559),(49,517276387849255355810583884236451918069777),(50,4422100148680620480214831994126451),(51,66497856833785376934101137),(52,337600155664720394682305486011256250425375),(53,8080642278820653785222),(54,981886983951990811),(56,30409132992828971659703177040223264794),(58,1116976275706552375),(59,2072806),(61,8671005642625155195053),(62,343041847931886112930014849656462212816927),(63,12656157502500991103093832069082966766497728851712914192015391),(64,10552519497138366046230),(66,1040428282691068039),(71,131952066846832),(72,1966314),(73,98968060395688),(74,23112760260770107925531014901968385233398660325402),(75,131956429242426),(76,129205501902912),(77,16107372568),(78,15436316700),(79,14362820694),(80,788217355561451536),(81,131951194357894),(83,16107618358),(84,436943330585811472800078864689168600219663),(85,16107405340),(86,2028471242300489109506482273075206),(87,38884604655603307153002679172822655001),(88,76171514199764864320847987),(91,136905372328105),(92,15705309280),(93,11806208973589176360985),(95,36573216069578322816000014),(96,571983612963016482072044199967),(97,1139507474493440166),(98,2072816),(99,126034796605192810220724249),(100,14362787926),(101,94018043199622),(102,66497856869814173953056908),(103,36574249204354882658844697),(104,517249969361716922252418954640481151582236),(105,1013409982253522998),(106,10552519497145680912406),(108,940939013525403961419945697309),(110,16644882552),(117,129361814882671981649944602),(119,9150621011629736468569),(121,114852565094406982325723196),(122,1135012671697158205),(123,337600155664720394682305179753286644219935),(125,15705333875),(128,64986515114354248252702858),(131,986407080079646867),(132,4888642616120735084706054972424307),(134,64986219916900675764797586),(136,111829918476949987696984103),(137,869281600038428811),(138,1135026959375114318),(139,7932937721842857205875),(141,1425454),(142,569518309140647909460374380623),(143,1085468127255675049),(145,123707273224246),(146,1053962170041901149),(147,86871284777103),(148,120408805597319),(149,788217356501565579),(151,9150449851754554531870),(154,3394610782210705563670),(156,131954281029696),(161,37783396492972694656442394),(164,16980517037),(166,8523359632991129526387),(167,9187564043225642967215),(169,8117553798961654112403),(171,2398346975798534291481),(172,1135033564565086301),(173,1135035759427330109),(175,58033051441901825365073951),(176,69521278381153046150840435),(177,1794162),(178,981902925864427635),(179,517286689366230118061172669833153459150879),(180,3383607),(181,15705260122),(182,9150449853955188408377),(184,1085462629361762350),(185,1917158),(187,15939103901042480971832),(189,16107651130),(190,309521584070553929409513275418),(194,2821381865111068820529575870003490155718238234),(195,284754017687187867269845041178),(196,1121523312889266344),(219,2810231492511803508957596797651292804218314783),(220,36574249060222102396944409),(221,3394610782212584628246),(222,1013416029231218712),(223,39881606779602412264603846058793623607),(226,131956429504602),(227,194620672491619),(228,873790146729820294),(229,1135039062123225181),(230,873796743799586950),(231,1040432131384664214),(233,337592013149301664140543810773188457259034),(234,623989487689375270816709279792),(235,74960558977053760920043654),(236,1925234),(237,873797843311214726),(239,3357676757270472679446),(241,9187564032778806100141),(242,262473513392659557448776220682),(244,276895188119542529707702894009510433681369394770706466),(245,767611684168065468537604784168),(246,11806479223652350386231),(248,554663030919640546513952956438),(253,15436873824),(254,38385231359616187612063717234527428634),(255,614090803558139171936910303347),(256,1035927981128999046),(257,5111746643766495661070324844453914),(258,4612122917624323760154),(262,1135009371148263485),(263,1085466478256726191),(264,16107913306),(266,1040432130981806222),(267,72846488058000680277254200),(268,15436283928),(270,596758736424482141547269578918),(272,71032878386471420790300698),(273,940931153109909574209830920251),(274,102815948431406),(275,792357796619918106011788296298),(276,22747295640287650622829985403383774917329959510038),(277,8486511197880870182991),(281,4746623647146921537925904060579895),(282,9150566931048664883227),(283,4464634540573453680696),(284,36574249087246450819522586),(286,19109802617489906538005272892369387551),(287,1058472369222705325),(292,1053941280730898604),(294,4464634540573453680695),(295,1121496924475826326),(296,8265123232001669980187),(297,136905372786861),(298,138553498665084),(299,9298140883638609731611),(302,132503030833198),(306,41209962542639666673559263128309719066),(308,1059735010793124028277760385050),(310,614074480144493365903556558903),(315,16913350780),(316,1116998272919207993),(319,1121514517198987417),(324,614084152805446904242982281247),(330,1040455771018895529),(331,138554572243023),(332,72846045561347634380341390),(333,1035948325248360595),(334,1414224295265525810),(336,8892371098751817441474),(339,16980377696),(343,15436529718),(344,1058442681200550027),(345,1044962120432017454),(346,1040432130980995095),(347,8043645209524696244251),(348,238054401105946),(350,123709823836313),(353,1441253593973268539),(354,819754100241612915),(355,1823976541990764550),(356,118207701319704),(358,15436562490),(359,34759975017706603835482143),(360,386275075653531644853609783351),(361,517282369375206677371253632727808938688518),(362,8855301932278463569979),(363,11807033199947460124720),(365,131957166932080),(366,9187564043226314039467),(368,116561924391106),(370,8523364152535621886146),(371,1598832848935682120),(372,977399330331181209),(373,37783175050993312446734415),(374,1121520016837673154),(376,1425522),(381,5111781304270628294481474390442040),(383,8892375600152152965314),(384,1085460979356147758),(385,1085460978416574510),(386,396364601266266134),(387,8597025012095827361942),(388,132503030603822),(390,614088082035865699156912095257),(391,594282250333222840224126910603),(393,4237569029563800524493243868552254913255809041),(396,1121515618656944322),(398,1441187618846318617),(403,37782326473739374294351901),(404,1134992873239355453),(405,1053966020815699996),(407,94907539740198321588387890),(408,3549773284930045095105665733976090),(409,262473513392673069347169959946),(410,1532018),(412,9187518980838338584729),(413,8892199941622327533721),(414,34759015656393339046174742),(416,9187347845152077373612),(418,1121498023584800846),(419,75264192533143952200892568),(420,1121515617918664857),(422,1013393482733314071),(424,3772978842397303845547785587269680),(429,1035907084434268175),(431,75264524660127665011499202),(432,1841990940500246534),(440,1117021365481447511),(445,113643639274792353150722073),(446,13873000950870357991480),(447,1008923974476439630),(448,16913318012),(449,1085496714558021798),(452,1121523315842089104),(454,16643981426),(455,9150296712868308394014),(456,824254399992012947),(458,1139532215182966941),(459,74961333740315296645193758),(460,5132066196709777698117437411999896),(461,810744701695393960),(462,8296436495377361965758123587502114),(463,981886975428763675),(464,842273747646120104),(466,37783396492985339442847800),(469,7785363769252576936051),(470,4612208495362153349176),(471,869298644482121896),(472,7121294495597609738408),(474,16174678187),(476,299610809352798466244438581279),(477,3209985700643714883598),(480,75264155680200296123195561),(481,1121522766153703624),(483,11585046203638290464813),(484,571983612040409045366091399194),(485,869298094323687600),(486,1013431426891710658),(487,6863017558368448749683),(488,6973711529761297465501),(489,98967926169768),(490,4361178633794204558129948974129241),(493,9298276029012705771609),(494,98967590600871),(496,123157517303862),(497,963870386419859479),(498,69521278376613707965841523),(499,1121515068766822581),(500,1013396231512383511),(501,72844680538322124993282214),(502,9187564043223227007144),(503,117661167575174),(504,126457260597382),(505,1040455773166362759),(511,389321413637957754253422272605934794006559),(513,1013429773462618128),(515,10604134430),(516,12765709902292852531226),(517,477898052143236709364611104790),(518,1585335794821455960),(520,6863017558367844589683),(522,12175328513094859710474),(523,70424541223559463946354717),(524,9298280537015010918515),(526,460569009095439515232949624947),(529,1747451636638908488),(532,1085473625216540847),(535,1040432131183132718),(536,1135039612953886923),(537,71032767692543465094471831),(538,1966194),(540,4611951758295274070038),(542,2072690),(550,1966299),(553,37783174906860529969782809),(556,131956429299871),(558,554655172496268449266531500182),(561,1121528813870080169),(563,16644530296),(564,37783396492986988307603485),(566,1837523629186318408),(568,1769969634775760968),(570,8523220017003560591474),(573,36272091640008665385730100),(574,15089702383366206349318),(575,1139543212648046767),(578,8043618171438351753274),(580,824254950284402785),(581,126035128862779262621941786),(583,1135043453391888462),(584,9298140900127324626975),(585,9187460449436949430387),(586,33853944816845430664527916),(587,36574286205931623916429337),(588,9187564043226314383574),(589,37783396492987538466070557),(590,37783396492986988307562525),(591,15053106169082507141192),(596,63145470000320874737957369572219166779),(597,7707625169460437423101979533148232),(598,981886983817388059),(605,3210102802481504575514),(607,37783211944467164335374365),(608,8892226959921221329035),(617,136904701403248),(618,15100256345),(619,9187564043223428407471),(620,414381198799003674),(622,5111721883150033908855731084582934),(626,819754099772031030),(628,1121528813870317743),(629,1121530462734835865),(632,4464634536726975143992),(633,623978001565770236149292228686),(634,107214665932886),(636,824254950485975175),(642,1035930179481075739),(657,75264192533107112520720444),(658,7084369466306188484638),(659,309520072913274905323253260317),(662,96768432914478),(663,111838699131638170830815282),(664,1121528811319795827),(667,226511274123320),(670,132504104607790),(678,1058442130840871051),(681,309519770017737200168606097422),(689,15704752156),(695,9187564043226314096814),(696,8486340029207381065789),(699,8486322025807343861928),(706,13282160193960348811304),(708,94905288935630121780789279),(713,9150666051479267647654),(721,9150296712870456139806),(722,8892393559568301957176),(728,7158165463545855164550),(731,1135035763589070963),(733,9298280537014675341427),(736,1135039612953878729),(738,13429734148749316948012),(739,76171514199764863649734771),(741,37782289463144991978414094),(745,75264524642054433703206971),(747,864776895597092923),(752,968375087236817043),(756,710635919714376543991970873366),(761,544997683224911928),(766,9187564043226247241842),(776,1022435325195247754),(777,972895731307700371),(779,8523233532200489115763),(780,569508639874179046496250413171),(781,8043618185727237677083),(783,6863013045421294633075),(786,13872496542212319518776),(788,16913399932),(791,15235113075),(795,9298167939323516395550),(796,579425761747684947183067717747),(799,9298280536463375671411),(802,851280397144834163),(808,15436824666),(809,6863013045421898522739),(810,950359589014364275),(814,9187564043223428407410),(819,6863013050369096867955),(820,6863013050369298194547),(836,132506721984687),(842,104580053358461655569883162),(843,3514655),(844,3547451),(845,16644915320),(848,126035128903319903525101618),(852,3449113),(853,3514649),(856,15436611648),(857,3416349),(858,3514653),(859,1121528813870129198),(860,3383583),(863,1121530462063755417),(864,3547423),(871,3186983),(879,15704997946),(882,4464634531777360658488),(884,2066283061724846407694),(886,3547447),(887,3383611),(888,3416379),(891,14020088512500852293692),(897,3547457),(898,1121530463808970936),(900,1040455772025577647),(905,9298280541962477576307),(906,3187019),(909,1121523315976298665),(912,15827824379233628250182),(914,132503030800430),(915,34760196396652087829258262),(920,4243165518152600313935),(921,3514715),(922,37783211921946417352228890),(923,1044962122311065775),(928,3514721),(929,1080944184179867760),(932,1116972981198831736),(938,8633913992795529773222),(939,93469629595694),(943,136905372786883),(944,3383667),(945,3416435),(951,7084369463005371957271),(955,114852565094406981922807837),(959,11585118278274758623261),(961,3416445),(962,132506721984657),(967,1044962122311065646),(970,968382784086392978),(976,940939013525403965817992208413),(978,1121523862846480534),(980,9335174030110903435433),(984,1085458779393343534),(999,1441218405574606903),(1011,1441187618846343197),(1017,269902967976462551764787347462),(1030,11678236702),(1048,106394770402113081545195617),(1049,139104932995265),(1058,80273610948686),(1066,2398328957551734112270),(1068,3394610782210705539086),(1070,37782289463144991978414102),(1075,136904768463029),(1076,1085494515534741673),(1077,554661820739554943554306932761),(1084,15033811040),(1087,37783396492986988710199325),(1098,1693488165703065656),(1101,126456051654710),(1113,309519770017737215012013072406),(1140,131956429021341),(1146,139104396075184),(1152,12618009843414642122777),(1172,63145348291007673556275872826944610333),(1182,8043613682685285965914),(1190,8486484144393913065499),(1191,65894390138245978464043143),(1204,124806650757288),(1222,136355549806712),(1224,284752808613717738307371589654),(1226,284752808613717738307371589657),(1229,9150666047626010173529),(1230,1288079525166702614),(1232,3449209),(1233,3088705),(1237,3247018815222519611406),(1248,10551947485560669921311),(1251,15705047104),(1252,1288079525166702606),(1255,11437526296992653131814),(1260,37783211944481458322112560),(1263,4611978784842518511658),(1266,139104396050625),(1267,1121523864993988761),(1268,2398346971950243561486),(1270,37783396492990289057349692),(1273,3449143),(1277,3383643),(1278,3579082731499056414746),(1280,2580767),(1281,11843201539279130247199),(1283,2810167),(1287,3383639),(1293,74962256293718160435380270),(1295,16107421726),(1296,16107700288),(1297,3579082729848245289008),(1302,14430003350),(1303,1085473625686343855),(1305,3416411),(1310,139104395829424),(1315,1040432130981970062),(1316,15436333086),(1318,15704768542),(1320,864793938631483456),(1321,1040432681274704047),(1323,12885426223),(1325,15503745190),(1327,2398328957551734079502),(1333,16912449583),(1340,1040432681274703918),(1341,1966310),(1342,1135030266030686301),(1343,16174678121),(1348,7084382987553988771984),(1349,1080983767000817754),(1351,4612208486566060326968),(1360,9298275992726473170974),(1362,4612231017211802386520),(1363,9150639008432972570679),(1364,136905372336297),(1365,13651153631026661179442),(1368,1116976274834137143),(1372,76171218835662161023672476),(1376,79172421296206),(1388,37783174906860530037088278),(1391,8633913992245169840270),(1398,1693481561116835896),(1404,1666466566462398514),(1413,1116998273120706712),(1416,113643639274792352479641625),(1421,1855551773201891388),(1424,1022417731398590602),(1425,170978420654128),(1428,1080987068824690863),(1434,136905372786864),(1436,1044962122311000233),(1437,16174096433),(1439,10589516532345838510105),(1446,12765709902292852490266),(1449,1288077325875011598),(1452,2066283061724846440470),(1454,1085494518957400233),(1455,1085489020795371696),(1458,4612172457769041354808),(1459,4612122915974116999197),(1460,118761685926023),(1462,15101296729),(1465,12987642820769193140312),(1472,972895731106177177),(1477,1121530463808970968),(1484,127008761258150),(1489,136905372827879),(1499,7158160953350030549130),(1503,8560329705972183711912),(1510,571996609764109550677930729494),(1516,1085494518957662409),(1520,1040450275608019079),(1525,3579078226249758760989),(1531,1441220604597854264),(1532,1441220604597854256),(1535,1085473625686343726),(1541,1121523315305160857),(1545,37783396492985339442855992),(1548,53499579748964551306518557),(1557,12765561280206010277917),(1558,100065222598710),(1559,15704965174),(1560,131953609941046),(1562,1035946125889290383),(1563,131956429209654),(1565,1035946125889290374),(1569,14020088505352482938909),(1579,1121528813870129327),(1580,1040432681274695830),(1581,7158124910807975280774),(1590,11437499272096421175334),(1593,1445686270402904102),(1594,1040455773099180175),(1601,1121528813870399654),(1602,131956429291584),(1604,131956429013022),(1605,837756402579128347),(1607,16107962464),(1609,3209985700644520189966),(1616,34760196396652087829258266),(1618,102264245854266),(1623,864790096045736000),(1631,37783396492986989851140125),(1632,72844938756707060769087634),(1633,123158188392512),(1634,4464634536726975152184),(1635,1040455773099180166),(1637,101716571013289),(1638,123157785739322),(1646,9150566928848098377817),(1650,16107962512),(1661,1116971880478941263),(1662,136349106503777),(1667,56826413423925238221193367),(1676,1044962120163614886),(1679,8892141388779454971934),(1685,1121528814205984944),(1686,86871083065374),(1688,9335174027362191507637),(1701,4612208486566060294173),(1705,8080547694432385982598),(1706,1117015867252736089),(1707,136354475409528),(1716,96768768655499),(1718,129203220398110),(1724,235851754471512),(1726,138548129792097),(1727,85771571437596),(1738,8892384588107202551974),(1744,6973711533059362496566),(1748,37783396492990288788676637),(1759,6494042135150621548688),(1767,8892389116999019921579),(1777,9150404784419448447030),(1779,1008893183251431441),(1788,1040432681274720431),(1801,8523364137141049614495),(1803,11437499272096421175318),(1832,1916975),(1834,2072750),(1840,777516413555760094553181634604),(1841,15033172015),(1847,5276061572045281157142),(1849,6863017558368784269427),(1851,123617129618052973334986786),(1857,96768164479022),(1858,7158129427602614665262),(1859,96768433111086),(1861,1425515),(1864,6369444191570174390306302847287351),(1866,70729650663315482233585806),(1872,13909362977973501091862),(1873,299616552599018869327990562838),(1875,15705071695),(1876,19647258443769736931442730),(1881,1121528813869735982),(1883,1425487),(1886,1966187),(1891,1884207),(1892,1884334),(1896,1966127),(1897,1966254),(1899,128653061644312),(1900,15704719384),(1907,1139547611097522223),(1910,86742604520875811462660118),(1911,4612095881731566329887),(1912,12482723887),(1913,981870485908709403),(1917,1121528813870317752),(1918,8043744286519219970071),(1924,12214255663),(1926,6973711525362110013470),(1932,1139547611097522381),(1937,1121523864994062489),(1943,132504104665261),(1956,1116976276981882958),(1958,9150566947541339070491),(1959,12987624804171660402780),(1967,9298122867041077305433),(1970,72846304000439190413435030),(1976,1794095),(1980,8043649714780571410522),(1985,34759975017706603835285526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a43f580a90b95 0x3d411c83a3106a 0xfa45ac4209828a 0x1fc10481230556) (w 0x6dc0a285e30bda 0x1f1c0d387ee80ff 0x223447081b908d2 0x5140c281b700fe)) (q (w 0xd42b2806901ee 0x1b7c0608276806b 0x46c027843d03b2 0x178c0ec88be80d3) (w 0xd421e407f806a 0x226410288a881ef 0x6de2f18202830b 0x1fc0a280f703b2))) (q (q (w 0x69c3ff407f806a 0x21742e5834d0152 0x10f413b822706de 0x215c6178aa7028a) (w 0x1fc0ec89c70dbe 0x17ac2f185ed00d2 0x15c0654035806a 0x2141358a5b03b2)) (q (w 0xa4c0fb803f1ad2 0x33741928c1280af 0x27a2034c9470fa2 0x9cc06b8231000e) (w 0x294c62c8411039a 0x23b449e86691bf2 0x5bc1ff400783ee 0x132435c878301a2)))) (q (q (q (w 0x1b9437d86fd09a2 0x1f44034832517ee 0x2524311836f000e 0x24ec0fb865f0706) (w 0x342003c947116a 0x1e0c1cf847d093e 0x3b411c8401090e 0x9343728a8f0dfa)) (q (w 0x188c0f68ad906de 0x225c18b865f1292 0x22d449d884b000e 0x23440b581d9128e) (w 0x1e2f5811b006a 0x248444981ed1245 0x3d2201ac8cd1162 0x73a034c92107aa))) (q (q (w 0x17fc3e681fd0206 0x1fe45889c9167e 0x40c4ce8b3f0f99 0x1fc039821501ae) (w 0x244c49088b100d2 0x13e4333407f83ee 0x87403f8cc7029a 0x3ec728811b03ee)) (q (w 0x5e403688cd0cbe 0x25472a407f800e 0x2334458806d00fe 0x74a03fc00702f2) (w 0x46c13282730526 0x22c4036865f1ca2 0xb3a042c00702f2 0x1fc0424095897a))))) (q (q (q (q (w 0x30411c889280ff 0x2484491801906de 0x5e446688b100da 0x2a6060811a810b) (w 0x1fc04240d19dde 0x3de21e807f800e 0x53646680d11245 0x1fd408a81a71225)) (q (w 0x1e0c48d80d90916 0x1f340ec86ef13f6 0xd40ab86fb0dfa 0x248c1b7814d1126) (w 0x5e446688b100da 0x1fe07b807f000e 0x160c5fc89a30c91 0x188c2ff85f904e6))) (q (q (w 0x2fe459d864881ef 0x1e2c3c387031342 0xdbc07b85b90cee 0x1fc48840f78c46) (w 0x10cc5234007800e 0x197c07d407f842a 0x31620a6ceb703fe 0x17cc041830b0c22)) (q (w 0x7dc490806900fe 0xad47c1407f81f6 0x27c23084bd047a 0x7fc2a58ebd00fe) (w 0x3b4c490891d04b2 0x1fe6728c8f029a 0x124408d80c1052d 0x71403f8007010a)))) (q (q (q (w 0x260a03fc007012e 0x1c06240838bba 0x1c2b2808300fa 0x175c0d18ac080fb) (w 0x224c0dc82390f9a 0x51403e891d1242 0x323c003807f012e 0x1f600381c5000e)) (q (w 0xb6a03fc00702f5 0x21606880910bba 0x21406880c51245 0xb5203fc00700fe) (w 0x12411c87dd034e 0x1fc0bd81451146 0x20c2ee800700fa 0x69c3e64049800e))) (q (q (w 0x8e40dc85d7010b 0x51402489211126 0x1f4003807f02f6 0x1c51080070422) (w 0x12400384348093 0x7dc20e8214800f 0x1f633580068093 0x132c2ab8361093d)) (q (w 0x50409f81c301da 0x2b64609824d151e 0xdbc311814313be 0x16c433487cc80ff) (w 0x30618583250822 0x248425e8069013d 0xf3c0f0830e80d3 0x17cc18580c11ce6)))))) (q (q (q (q (q (w 0x248448e81f700d2 0x3160ff811a8183 0x46a041c0831241 0x12bc1d5413f8e12) (w 0x55e74a8a46829b 0x112c28d82430929 0x2fe437b8677088e 0x1dec3b987030f06)) (q (w 0x27a0b7c62306de 0x12f462c87db0206 0x192c324830b064a 0x1cdc2c185e302de) (w 0x1a82081c62301f6 0xc2c3b98df9054a 0x246c03483a50c92 0x9dc1b786230206))) (q (q (w 0x1cdc0fb86610b06 0x17b436f869b01f6 0x1a6728811b0122 0xc5c330807f04ed) (w 0x1b7c0348c2f0556 0x1f4003869b0172 0x16c2034c07d138e 0x46a03fc1f70822)) (q (w 0x58c003405780ae 0xc3411b406980d2 0xdbc31182bd00be 0x9dc6638583079a) (w 0x4a439b8a5b1732 0x394408d81f70cc2 0x1a4003869b0dbe 0x1f44e3807d01f6)))) (q (q (q (w 0x1a02fc00702c6 0x1a843ff41038cc2 0x8e431186fd0266 0x30bc13b82ab0f9e) (w 0x40c07a869b0dbe 0x9da081c05f00fa 0xd3433086df15b2 0x40c06981a704f2)) (q (w 0x17c03e8069000e 0x1f44e3800702c6 0x17e333811a800f 0x108a034c00700ed) (w 0x45c01940778d9e 0xcc44d80348067 0xc5c25e8703013e 0x1bdc54789ed0f16))) (q (q (w 0x3743118ec70236 0xce166838106de 0x7ec019866b02b1 0x1622034c069000e) (w 0x1bbc4fd878302ce 0x40e1b786fb0dfa 0x1a6003806902e5 0x1f62094c00701b9)) (q (w 0xcca0b3c7fd034e 0x197c1c0416f808a 0x5ca0e2c0070387 0xeb20e2c1c5000e) (w 0x1c16641d38b72 0x7fe192821883fb 0x7fc1d284d5151d 0x3da0ffc36f0c46))))) (q (q (q (q (w 0x80e28580f796da 0x2fe437e87830cf2 0x792104c36f0c46 0xd6c022823b122a) (w 0x3b1c282818106ae 0x1e2c360869902f2 0x17fc2dc86770362 0xc7c1b786230b32)) (q (w 0x7fc10482730646 0x1c03481c503fa 0x80c54742098252 0xdbc0ff81a70412) (w 0x1c094862303fa 0x1c0b981c500d2 0x1ac2034c00714f6 0x1fca034c069000e))) (q (q (w 0x2d3433a80ed008a 0x1e040bf818106b2 0x1d8436086990e66 0x11628887690ece) (w 0x4a62a283fb0955 0x19da0e2c3fb0929 0x1fd20fec55b0ab2 0x7640b94085810a)) (q (w 0x1e003806903ff 0x1a62748a891df5 0x2cd45d185c90632 0x2cd2101c75f04a6) (w 0x1a6129849900d2 0x82632f80fb0e6d 0x1c4a105c32d0bc1 0xcdc1e7421f89be)))) (q (q (q (w 0x34ac2e784e4844f 0x3bec0a78347067e 0x8de2c380230f52 0xc2c31081d31a55) (w 0x3bec5c5814f06de 0x1afa0e9c0231152 0x6b406a423b8c42 0x3643fa424380aa)) (q (w 0x11ac17240d99236 0x12ca125c4b3096a 0xd0c27186bf15f2 0x3c406f809f0f9a) (w 0x97e45882ab01ae 0x160c17b86070c91 0x27cc6ca860103ce 0x2d4c4d586bd1342))) (q (q (w 0x3d3a132c4bd01e2 0x6a43558741006e 0xbdc00086eb003e 0x6940f387cd00ea) (w 0x24544218c8b04de 0x12f413285e300e6 0xaac34d8179004e 0x3c4148840b0282)) (q (w 0xac6178e510236 0x6f2000c6df0122 0xde18d801f8366 0x11140a0c1ad1915) (w 0x130c00f41bd9322 0x2e401b8c93037a 0xa4420581330002 0x394415580f10236))))))) (q (q (q (q (q (q (w 0x1a6c04886df185e 0x19ac27b81790056 0xf1c33b4001813e 0x39dc378878306e6) (w 0x7e0c186e90d76 0x1fd201bc2e90495 0x248c6d48133834a 0x248406f87cd0cc2)) (q (w 0x14ba0dec02b1126 0x7c35d874d0ec6 0x46a00fc2ab0306 0x69464541839ee2) (w 0xa44057840b0f9a 0x58c0de81830cd6 0xac449844d02f2 0xec1b040af9242))) (q (q (w 0x106c239846d108a 0x3b401b8be10966 0x239448a80d701d2 0xf409940379086) (w 0xaac42189151246 0x394432f802b1126 0x58c0578f490236 0x694645840a8077)) (q (w 0x131401b803b0522 0x2bc25c8f490996 0x401588931242 0xde226817902c6) (w 0xee2f1866b004d 0xde01d80371161 0x6cc16481410371 0xac44989211226)))) (q (q (q (w 0x5e40b18001006e 0xd3421c832a8003 0x2e413b82ab0366 0x178c330866b185e) (w 0x58c01b802b0002 0x433586de8003 0x1f4418d80168003 0x12b40a284bd034a)) (q (w 0xac148840b1e9a 0x3a8a00bc0f10a86 0x251c3e889490c46 0xdcc37681e8806f) (w 0x27b402283110e8a 0x123c49182fb0a8a 0x24844218915022a 0x202057c2ab1222))) (q (q (w 0x17ac03688b11dda 0x197c057408182f2 0x1b47288e8b0aca 0xaac04080e902f2) (w 0x17ac44980011162 0xd62057c02b0236 0x11c42c86f504c6 0x116c0d287f50a26)) (q (w 0x3b405784b90966 0x1f3404080d701d2 0xaac04a81b9013e 0x224c490891100da) (w 0x17ac48a88b11086 0x40bc802b0236 0x186c32f8184808f 0xac6178893112e))))) (q (q (q (q (w 0x2a94491406d8a86 0x197c0e584d9123a 0x5140488543131a 0xa2204ac0010422) (w 0x44c16840af897a 0x12cc5b480f9108a 0x248c7a4817d08b6 0x72c26c8921123a)) (q (w 0x12e4057809f0cbe 0x5e40a282ab012a 0x4108809100da 0xe2c19d409582f6) (w 0x6e410983dd0f9a 0x178c0a489e50186 0x1a6c01385b7028a 0xda057c29102d6))) (q (q (w 0x10243f1406180c2 0x9a406f87330f9a 0xac03081450816 0x29f46bc826880c3) (w 0x150c03081a5095a 0x51410240618522 0x150c7a48cdd07b6 0x1a5421f89108187)) (q (w 0x35c34b87330302 0x12b453e840b04d2 0x18425c80c3034a 0x5c04f80af0cbe) (w 0xa44000806d0a86 0x12b200bc047012a 0x188c26c826d034a 0x1b7c32f88c70a22)))) (q (q (q (w 0x5c46288b51162 0x14a00bc00100da 0x11e34487cd00ea 0x35c25c8f6504dd) (w 0x6040bf854500e6 0xdd424586bb0e7a 0x27c02381a50fea 0x5142f185110772)) (q (w 0x1a6c36f802704ee 0x10d414881d902d6 0x7408d806d087a 0x18a200bc001002e) (w 0x6b405580550872 0x29c04882ab0cbe 0x5ec00b8c8f0056 0x256423487fa808f))) (q (q (w 0x6e43e9865f034a 0x24e412880b912ae 0x5c000802b1132 0x33c0d987c280a7) (w 0xae425940618056 0x32fc3bb845b0f16 0x18404f865f1152 0x225c30d80d30fd6)) (q (w 0xac6178023114e 0x100a030c0530002 0x10e400f87f900f2 0x197c4a480550c46) (w 0x24444a3816b0bc6 0xaac2b2884b1276 0x1b602a8080803f 0x46c14880550815)))))) (q (q (q (q (q (w 0xaac00f814500da 0x11c000805300c2 0x1d742c1839c803f 0x16e412285c50bf6) (w 0x140433a86790842 0x1af451987831342 0x12b424280d50d76 0x231c3118055035a)) (q (w 0x17ac08d82910cbe 0x222c45b86df0bc6 0x20e446288b51162 0x11c2f6801f1172) (w 0x7e00b80010056 0x362023c1d90171 0x14e3c18a330de2 0x6d41ab80630f5d))) (q (q (w 0x14c2f187ff06ea 0x1aec35986f10f06 0x6b402d8055133a 0x39440a2843d04ee) (w 0x7640b586df185e 0x7c21a85ed008e 0x60158001002e 0x22cc7af81a509b9)) (q (w 0x5e0788a8b059e 0x121c1fb82e7038d 0x6ec25d823d083e 0x252c23082cf03e2) (w 0xa3c00b893904a2 0x5e404f80f10452 0x5e155859904b2 0x1f3402283430475)))) (q (q (q (w 0x51407480df04be 0x8a200fc8430556 0x248c00b801f1652 0x5e464781cb09b2) (w 0x197c01580a71d7a 0x5140488ed10236 0x6b419740178422 0x1aec22086f11246)) (q (w 0x3c44e084bb03be 0xaac0a2817908c2 0x9c40938064803f 0x86c0f383e70366) (w 0xa141ac82f70312 0x17a437889f3051e 0x90c02a86bb0d7a 0x5c00f809f09b6))) (q (q (w 0x15940bc81450556 0xac053844d0422 0x3b4408d865f0c7e 0x5e0bd80010122) (w 0x400b8c570305 0x27c79187cc803f 0xaac04080f101be 0xac2f588b11126)) (q (w 0x5c2c3801f0d6e 0x7e21a80178002 0x5c00f8c5705e1 0x146419340018002) (w 0x7e0138950802f 0x5ca013c00114f5 0x69410c40458002 0x37c00081790a0a))))) (q (q (q (q (w 0x28bc05b8f78808f 0x69423f80370682 0x11c11f8291095a 0x9c33581450002) (w 0xde02281d9008a 0x6940d7803d1afd 0x245442187cd0702 0x37c33582210cbe)) (q (w 0xa4402282ab0816 0x76401b8001004e 0x41574027808a 0x476480270056) (w 0x9c00081fa804f 0xde00082cc804f 0xf60d98027804e 0x179c1c084390ff9))) (q (q (w 0x15401e81ad09e6 0x197c015802702f2 0xabc01b82ab0002 0x60ec80010056) (w 0x9e48880531245 0x2e8a000c0010089 0x91c0e240378b56 0x5d42a28c43085a)) (q (w 0x117c35a87410f02 0x1dfc19386f50dde 0x22f43fe8571129a 0x322201ec93f0a22) (w 0x2e0404f40458002 0x14e0008a48808f 0x253a02ac4bd1b51 0x1d417d406182ca)))) (q (q (q (w 0x2932031c9211e92 0x9c45840658002 0x1fd43bf8922804f 0x11622c804480db) (w 0x34b203ccc571019 0x2062040c0010352 0x20b4234881d0076 0x204404087e51ada)) (q (w 0x1e4000865f105e 0xee022800100a6 0x231428f862304d9 0x27203cc8c70fda) (w 0xe0406e80ef1b52 0xec0c9819900f2 0x1f4203cc1d90cbe 0x25da040c7b90f42))) (q (q (w 0x12e45f54095807a 0x179c25a845b0fea 0xa6401e818b186a 0xb34328811b0556) (w 0xfc41008ec70702 0x19ac10f853100c2 0x166402285ed0056 0x197c01d81930332)) (q (w 0x8ac1bf406180f2 0x1bd43a08b73015f 0xd9c2bb821b06a6 0x8fc1a08a2f1572) (w 0xb3408d82ab0522 0x11401580611d8e 0xec0c9819d0332 0x1860ec80790cbe)))))))) (q (q (q (q (q (q (q (w 0x95c11a837b0101 0x268408d829104d2 0x17ac34c89fb0f06 0x1cec39e873f0e82) (w 0x19ac41880630e8a 0x64c0ce8199199a 0xec02281d90cbe 0x18fc01b8bbe8077)) (q (w 0x197c01d858718ae 0x114015806103b2 0x2932030c1730077 0x5da031c0010076) (w 0x1e663686ed14fe 0x28bc18586df1e92 0x79c0f783dd0716 0x178c74582910eaa))) (q (q (w 0x7c0318199087a 0x20cc0a480610076 0x94c1f64081808a 0x1a6c03a8416816f) (w 0xe2413b8f490d12 0x178c74582910fea 0x18c0cc819d0326 0xec00f80610102)) (q (w 0x444325401f808a 0xee155862318da 0x255c234866b1271 0x21e2030c1d9116e) (w 0xa9c4ac806118ae 0x2e40c987fb03f6 0x4022801f103e 0x2314494898a803f)))) (q (q (q (w 0x14e0d08052808b 0x46a030c2310235 0x7d408d4063845e 0x2060fc811a80eb) (w 0x46a045c08b0235 0x7dc08d40c3845a 0x226044811a819f 0x46a043c0870235)) (q (w 0x153408d40d383de 0x36612c861881ab 0x46a06fcc5b0235 0x332c08d40e99a3e) (w 0x3be660811a81db 0x46a07cc39b0235 0x291c08d41119ad2 0x4ce1d8811a8227))) (q (q (w 0x46a0a0c6390235 0x10a408d41659c26 0x47e08f811a82eb 0x15ba0bec2b10235) (w 0x117408d417f84b2 0x60e38d811a8303 0x46a0c2c3f30235 0xf0408d41018202)) (q (w 0x64e1a0811a8317 0x46a0d2c3d10235 0x2ce408d41a990d2 0x6e66fc811a8367) (w 0x46a0dec3eb0235 0xebc08d41c5841e 0xa6014811a838f 0x46a0efc6690235))))) (q (q (q (q (w 0xe0c08d403f807e 0x7be244811a83d3 0x46a086c10d0235 0xcc408d41f19d22) (w 0x53e0a7811a83eb 0x46a01cc0390235 0x87408d41f78492 0x80616e811a83f3)) (q (w 0x46a018c0310235 0x4ac08d402f805e 0x83e56f811a8257 0x46a109c7550235) (w 0x9641c8407b80f6 0x88623a811a843b 0x46a114c4c10235 0x135c08d422b89d2))) (q (q (w 0x17602e811a845b 0x62117c3390235 0x73c08d401984b2 0xe001811a839f) (w 0x46a050c0a10235 0x12408d42098412 0x89e113811a8093 0x46a084c1090235)) (q (w 0x36fc08d415782ae 0x85610a811a8463 0x46a03fc07f0235 0x45c08d40c18182) (w 0x8d611b811a822f 0x30b208dc1d30235 0x7c4078899033a 0x287a00fc0010056)))) (q (q (q (w 0x68400f419d8002 0x19ac40e419d833a 0x20bc0d687e508d2 0x20b4408801f0cbe) (w 0x403284070002 0x2062032c01f0342 0x14c35b85eb0342 0x7c000819d00ca)) (q (w 0x40d0880e80a7 0x6029802b003e 0x7e00080071491 0x20bc1b78637151d) (w 0x14e0008c848057 0x2b2032c0010d61 0x147426588530042 0xec63680051556))) (q (q (w 0xcc0a183a515b2 0x5a418b80010556 0x268437d87610dde 0x1bf43c181fd0dfe) (w 0x1eb20cec36f03da 0x7620d0c4510322 0x19416681c3033a 0x67606e81fb0cbe)) (q (w 0x7920d6c1e70ead 0xec0ec41c38482 0x31c10381c28077 0x141a983ad049a) (w 0xc5c155862318da 0x7f437d86ef02d2 0x7643e786fd0f06 0x166401d87fd0fb2)))))) (q (q (q (q (q (w 0x1bec3b08169062e 0xe043e786ff1342 0xb340ca820d0336 0x67400f865f00ca) (w 0x182a01dc0dd1d8e 0x92063c55b0aaa 0x1bbc1e3419d8bea 0x28042c441c3892a)) (q (w 0x97403d41d39382 0x1bec3c084a880f7 0x79637a86ef0e82 0x19440ac83810b12) (w 0xaac03281fb1492 0x19ac32f803b059a 0xc540738ad8841b 0x5842378492846f))) (q (q (w 0x3242718b81043e 0x5c0c787f482c3 0x5861a2816108c2 0x794236800506c1) (w 0x131c06d80e3084e 0x10c56c8b6507f6 0x210c0b087cd062a 0xdbc15582ef122a)) (q (w 0x179c0d0803c81b7 0x19440ac838101b6 0xb3415581fb0d62 0x1664000866b0cbe) (w 0x29ec03d85ed0076 0x3b1c0ec82ef041a 0x197c10f83c2807b 0x59c2f3808480f7)))) (q (q (q (w 0x19442308017010b 0x1ec06482370cd6 0xb34155865f0702 0x29ec01d82ef00ca) (w 0x322201dc1d9007a 0xf6000803b00fa 0x247203dc99b191d 0x65c03d85f3037e)) (q (w 0x23a4041831719ca 0xf43358c85191e 0x1f450f403d8002 0x18a203dc03b0002) (w 0x2ac108808308d2 0x19ac32f817b032a 0x28a01ec03d00f6 0x26004800f0026))) (q (q (w 0x3a0c10d82731d51 0x2a84015400f8eae 0x20b4292865f0cd6 0x70a009c81305de) (w 0x1bec24384d10856 0xdbc1d283ad151e 0x197c4178aa103da 0x17b42cc81a70f76)) (q (w 0x3982015c2ab105a 0x1b4436a81eb03a2 0x273c010807b858e 0x4ec09b81690dde) (w 0x1f9c19e82390df6 0x166401587e506da 0xaac404882d0aca 0x149440888130026))))) (q (q (q (q (w 0xec03e82ef105a 0x3292009c03d0002 0x1fb2015c8b70322 0x188c01580f5097e) (w 0x22ac0b6865f118e 0x417788b7118a 0x13c428880988057 0xc447080c90c46)) (q (w 0x9e203ec2ef0cbe 0x237c177807d031e 0x238402a80c880fb 0x1f43f7865f0062) (w 0xec17788df11a6 0x1f6009802b0002 0x7b438087411061 0x20e0c7866b1afa))) (q (q (w 0x10ac00280ad1555 0x134407186ef0ec2 0x2b6437d83ad151e 0x188c1b78143074a) (w 0x213c4a5895903da 0x6440c780830fa6 0x20e32f83170556 0x70401080a500f5)) (q (w 0x1bbc6368e17000a 0x1f3c11c86fb02d2 0x20c32f80f5000b 0xec2b28599062e) (w 0x4c01582ab0002 0xc2467d402180fa 0x1bec0b486ef03e2 0xdbc03dcbf71242)))) (q (q (q (w 0x63c55840839316 0x33f2041c65f0106 0x262c03d8ab1032e 0x20c402836d0cbe) (w 0xac03e802112ae 0x4a010c013007a 0x1212015c021032a 0x197c463849b0cd6)) (q (w 0x2314455802b0fda 0x3a84588402b8002 0x66c13c87c70ede 0xbbc47080310192) (w 0xf418b8004807b 0x15942cc865f01ea 0xac0ca82ab0076 0x1600080130042))) (q (q (w 0x27ec3c1866b0089 0xe8c37d86fd0dde 0x654402865f06da 0x84015800511be) (w 0x2ac2015c0010026 0x1446f802b0336 0x1601080130002 0x12009c0011441)) (q (w 0x273a010c00114ae 0x5a4377835304c2 0xd449186fb06de 0xaac2f582ef0002) (w 0x22c432f8921000a 0x76400285eb0042 0x8650382f4800b 0x57c00d81450339))))))) (q (q (q (q (q (q (w 0x18a45108a1f0396 0x16640008211191e 0x31ca015c65f012e 0xc5400783a303ce) (w 0x33940cb80870136 0xaac018862906de 0x26c0c780aa801f 0x11843148017046e)) (q (w 0x3c0648c850422 0x404b802b0556 0x19ac32f803b05de 0xc64115400f9da2) (w 0x138c1a8402b8ebe 0x2cd42dd82730972 0xae2c3802b07ae 0x22da01ac4b90455))) (q (q (w 0x445588c70056 0x32401a82ea8057 0x231c45a88b10056 0x19ac32f82ef116e) (w 0xae01d8005001e 0x234446682b70409 0x440988d311c2 0x3c7598254806b)) (q (w 0xf6002865f0076 0x138c0648efd0609 0x114c3e8822b0972 0x116177881d1222) (w 0x279a03dc5110ba5 0x1f4c06486fb0586 0x162422981d30dde 0xf4022807b103e)))) (q (q (q (w 0x19ac32f82ef006a 0x1401d800f0b0e 0x34aa01ac02b0556 0xbac2d584b9029e) (w 0x234446680c90162 0xbbc46988e10062 0x1160c882028063 0x29f402280370161)) (q (w 0x138c11540458ba6 0xc4022803c80fb 0xec000802b006a 0x14007866b0cbe) (w 0x302c19f83ec8057 0xc63af83491df6 0x138c07f85c70965 0xac32f8a6a806b))) (q (q (w 0x244c08a85d2807b 0xf452b8ef10bd6 0x197c002803b0002 0x3e015800f0cd6) (w 0x9414081b10f45 0x114c0a285dd0136 0x18a450f836f0036 0x197c2cc817b0422)) (q (w 0x6e3358013001e 0x1bbc28c85f11635 0x3bcc03687f5004a 0x961b782ab0bba) (w 0x1e0406484db0445 0x5c37784610df6 0x9440085190efe 0xbbc1088629032a))))) (q (q (q (q (w 0x4c335817b0556 0x14007865f0036 0x197c20c85488027 0xec2c3875f06be) (w 0x160078013000a 0x762007c0010271 0x2ec3ff4005800a 0x1c55040138fb6)) (q (w 0x1404840178002 0x1400089c68037 0xae00286de804b 0x1400080071499) (w 0xf600281728077 0x178c2eb8ef30471 0x19840c780458466 0x1b618b80050002))) (q (q (w 0x52410981e700f1 0xc5c01580050036 0x1dc0f54079804a 0x151410383fd084a) (w 0x5dc4e780c70c4a 0x5a43b089a10e82 0x1bec37f87010e06 0xdc403c8273074e)) (q (w 0x2e418b85650556 0x14012802b007a 0x33451e806e80ef 0x6441ca81db0296) (w 0x178c2eb406f8256 0xe8c1b3806f0026 0x31b407c81690df6 0x410981e701a6)))) (q (q (q (w 0x6c5ec81850292 0x1407d8039145a 0xe4c44a86848027 0x142c09281f90af6) (w 0x1d044e78f4f03ce 0x1bfc38081691342 0xc240fb82d70df6 0x1b4330801304e6)) (q (w 0xc5c05c80770192 0x9400d814905de 0xac155800501f6 0x1434d803d0076) (w 0x1400080448027 0xec0ca8661062e 0x1a6c012802b0026 0x3942009c43d000a))) (q (q (w 0x1c12009c013000a 0x79c31d8c6d0616 0x3ec0c1857b07da 0x2402022c5870292) (w 0x22dc3e280e70042 0x1bac39087d08043 0x3240108045132a 0xbfc69885cd0632)) (q (w 0x1014185833f0cc2 0x18ec5c587050972 0x6cc0f383df07da 0x3ec2bd817f0af2) (w 0x134c0a4800505de 0x6c00985870bda 0xe62010c03d087a 0x161c78c82ed0062)))))) (q (q (q (q (q (w 0x4010803d09a6 0x6c0a485ed05de 0x9740f140138026 0x1a6c1be857a8043) (w 0x5a44d08c6d03ce 0xf45fb86fb0dfe 0x1a6a018c00501f6 0x9dc0028031062e)) (q (w 0xac01280050026 0x1400982768063 0x167421d8414808b 0x1c5427f84fd0096) (w 0x109c5c0842308b6 0x19ec25c84c50996 0x58c0b58511081a 0x3d22025c36f03fa))) (q (q (w 0x1b634d84cf1dae 0x1be021816302d5 0x1e0c3a0804b00da 0x1bec37e870113f6) (w 0x2e434d831703da 0xdc418b806e8097 0x12c06480b90d36 0x9401580450076)) (q (w 0x12e018800505de 0x178c3ff83130f5d 0x67c0ca802700b6 0x941b780130bda) (w 0x1400d816302d6 0x1bf437787830d66 0x11434d81ed0df6 0xc4015803b004a)))) (q (q (q (w 0x14728804b000a 0x2c403e8ed8804b 0xf401280fb08a6 0x293400982770036) (w 0x1436f8001138e 0x1b7c03d816b02c6 0x413b89c70172 0xf4009801b000a)) (q (w 0x10c40a94027804a 0xe401a8181021a 0x320c05880811aa6 0x5ac285816301f6) (w 0x2e436f807b0ba6 0x40138277138e 0x17b42698013000a 0x6c01e80250b0e))) (q (q (w 0x8aa013c0051ca2 0xae07d80b109b6 0x129c24183f908f5 0x1aa425286770242) (w 0x1bf437f8a0f0f06 0x39c1b78bf90df6 0x16e40648ed9062a 0x12e426d84ef0596)) (q (w 0x53c0fb8ba30836 0x17f430082e104e6 0x271c36f802b04a6 0x9c2e08e5104ee) (w 0x9432384d30b0e 0x6c2f68013007a 0x1600082ef000a 0x1841e9832d00fd))))) (q (q (q (q (w 0x296c11381131d06 0x3ec0624013819e 0x9600280a68037 0x29ec068866b0421) (w 0x14c314817b143e 0x9e048865f004a 0x302018c005186d 0x6c30f808f089e)) (q (w 0x29ec08784f5019e 0x246201ac0010942 0x447280c10bb6 0xe6227800f0062) (w 0xee07d802914f5 0x3543a1861714f5 0xe44c1808f03de 0x9c01880350076))) (q (q (w 0x14618400f801e 0x4c22b80a08063 0x9c53d85dd0c2e 0x432007c031001e) (w 0x4e087829b00d6 0xf92007c00f0121 0x43c30f80cf0026 0x35407d4013822e)) (q (w 0x33c30b80290e86 0x3c047801314f6 0x3b4464780270062 0x2240e6400f886a) (w 0x9e10a842f0116 0x1d0a018c29b0025 0x23c0888e830116 0xe6085805e806b)))) (q (q (q (w 0xee0008007143d 0x66c1a7862f01d9 0x35403f8b21039e 0x432980c50036) (w 0xec0128a7b019e 0x248a00dc435001e 0x197c33589110152 0x2440bd8a1f0bba)) (q (w 0xee53d8025009e 0x19ac4c280a91285 0x230441480910cbe 0x29ec012804f0076) (w 0x3bcc08283c88077 0x3540ca88450bae 0x5ec2ee866b0006 0xec00780010122))) (q (q (w 0x29ec012804f019e 0x1740cf82a2807b 0x22406a820f02ae 0x42c08787430316) (w 0xf40478035004e 0x6c01d8025019e 0x3b4453d800f0002 0x6e0028f08801f)) (q (w 0x20ba004c009001d 0x2c2c1d2821311ea 0xc2453c80cf00ae 0x2044002880f105a) (w 0x40038813071e 0x168c00f85eb0012 0x20640d181ab103e 0x379a007c001000e))))))))) (q (q (q (q (q (q (q (w 0x3c3c98819034e 0x10f2012c001000e 0x9cc41782310092 0x204c40883a717ee) (w 0x1440780cf0002 0x1d3c0e88584806b 0x145c2688471092a 0xe9428a864b075a)) (q (w 0x5c40e836f0dee 0x178c32f866b105e 0x204441685ed149a 0x159440c88131042) (w 0x101c0048001000e 0x1bf437f87831342 0xe3c3dd8035002f 0x7c0078813004a))) (q (q (w 0x20642f58001000e 0x2072007c001000e 0x19ac084882f1832 0x101c52681df0cbe) (w 0x7c409882d0012 0x1c407800f0fca 0x1f9a012c0050002 0x941c787bb002e)) (q (w 0x1f944098811003e 0x17ac0008007001e 0x1e00080071032 0x1c2007c005055d) (w 0xdbc230814501ae 0x19440ac809f1166 0x197c335827f0702 0xb340fd800f03b2)))) (q (q (q (w 0x27a00bc06502e6 0x9fc31086510a4e 0x197c27583810cd6 0x5cc042800f03b2) (w 0x464003801700ca 0x2454190816e802f 0xc745fb8bf906ae 0x51408181e509b2)) (q (w 0xdbc32881590aa6 0x76432f83810cd6 0xb3410c81fb0b32 0x5c003806502e6) (w 0x197c38983c2803f 0x2426d817303b2 0x6ea012c01f000e 0x19442308f8309aa))) (q (q (w 0x8640ec80e10cd6 0x9404f8173059a 0x2924763801f002e 0x7e0f48968802f) (w 0x8b406782270dbe 0x161c002888b0f1e 0x13c44640258012 0x8d201ac0050002)) (q (w 0x161c00280010412 0x7c07d403b8012 0x1e3c11680cf044e 0x9401a803b0236) (w 0x7e0048587000a 0x22012c00114ad 0x1c00b801f1dce 0x394433580188077))))) (q (q (q (q (w 0x1c000801f0076 0x8b41f64019802e 0x9740a787250046 0x2459a8009000a) (w 0x5c0038019003a 0x5c2f5801e8033 0xee00c8819000e 0x17ac32e80e91669)) (q (w 0x6440788190076 0x1c0048005002e 0x1ac401981fa800f 0x57432f801794fa) (w 0x2edc0658191031a 0x1d4180800102fa 0x1c0438e83001e 0x660b980090612))) (q (q (w 0x27201dc00507c1 0x3740fd838100aa 0xc40c7809f059a 0x63c00b403d8076) (w 0x21aa00bc001007a 0xe0410c836f0c46 0x435882cd01ba 0x5e00b803b0062)) (q (w 0x1ac40fd81590065 0x64000865f002e 0x5e7638173000e 0x33c00cc66b185d) (w 0x1400380870f62 0x4b41a740338012 0x5940e78107007b 0x2d74014810f0026)))) (q (q (q (w 0xcc01d866b01f6 0x2400b80070002 0x144c09e81f48067 0x1f0c3f584cf06da) (w 0x222c44c88a7112e 0x65c0c887b1019e 0x1c0048005010e 0x373c5ae4045806a)) (q (w 0x440e2811f0b16 0x75c08281cf085e 0x185c00481e901aa 0xf2024c0cf000e) (w 0x5940a684b3039e 0x2d742c08029021e 0xec067804901f6 0x1c0008033008a))) (q (q (w 0x3dc400bc009002e 0x1cd412d89d88053 0x244477981150bae 0x197c458848f1246) (w 0x40128e510bd6 0x1c0c88029002e 0x2762012c0171cc6 0x24443d1836f04ea)) (q (w 0x197c458848f1246 0x47288a570bd6 0x398c0128029002e 0x67c0034017802e) (w 0x1400c4025802e 0x401a86b08033 0x130c60983808053 0x27c32f836d064a)))))) (q (q (q (q (q (w 0x5cc166809d0432 0x640ca819b0062 0x660148007002e 0xa8413b80f70dbd) (w 0x5c00c866b0cc2 0x1a6a00cc0290012 0x667b880190cd6 0x1a018c1cf069d)) (q (w 0x9e2019c017032a 0x352c22d8461008e 0x22a46f18519197e 0x225c61787eb0cbe) (w 0x14000888b0046 0xe5c04f40238052 0x32fc6a582a508c2 0xe043118519093a))) (q (q (w 0xb34328809d0cbe 0xc2c6a5403b82e6 0x231c03f86230a32 0x22d43f6865f01aa) (w 0x1c30b80290dbe 0xa7408f403d819e 0x1bec00882a50dde 0x4141d181cf085e)) (q (w 0x3d403f81d70616 0x432f81e901aa 0xec01e80cf0c2e 0x1c01181790052) (w 0xf600480190066 0x43c0b2819b0061 0xf407d814116ba 0x5e400080230076)))) (q (q (q (w 0x1c00c8009002e 0x1d22011c0330052 0x33c1e480d5020a 0x251c1b6813d0006) (w 0x2314453869b01ba 0xa40198023100a 0xe00c8007000a 0x248c43f81950fe9)) (q (w 0x24443d1865f04ea 0x394452b85eb1242 0x5c01280190006 0x3a001c0070002) (w 0x84008400f803e 0x30ec105846f0023 0x89c00f810f0026 0xc004800f0072))) (q (q (w 0x1e0c1694017800e 0x2940a380e50e06 0x1d1439e8843122a 0x151439889fd0e4e) (w 0x5c04f80af08c2 0x19440c7836f0432 0x197c33581590702 0x7ec01482cd02e6)) (q (w 0xc0038195003e 0x2da00cc01b002f 0x187c2c381f30f4a 0x874004810f01b2) (w 0x1a401b80fa8037 0x400d8ec70322 0x1c00c80030012 0x185c763401b802e))))) (q (q (q (q (w 0x1c00b80190036 0x24440f28354802f 0x19ac53e89231de6 0x23342eb81730cbe) (w 0x6600088b11226 0x178c32f866b0129 0x642f681730bce 0x8bc07e824f054a)) (q (w 0x5c00780090336 0x8bc0fd80070006 0x1c001800f0336 0x30ec05e81808033) (w 0xe4000810f0026 0x3bcc65089108037 0x5cc32f866b14fa 0x6c04f88b106fe))) (q (q (w 0x25da010c00f0a86 0x179c32f866b023a 0x27c0108173015e 0x5c00785430036) (w 0x7ec00c8003000e 0x82c30980108033 0x89c004801309b6 0x460018007001e)) (q (w 0x14b408280890391 0x1ccc13980eb1d0e 0x61c615821b009a 0x19442308519027a) (w 0x166432f866b0702 0x274166817306da 0xe400485ed0052 0x1c0018017001e)))) (q (q (q (w 0x7c00c8011013e 0x46763800f8006 0x148a009cf71001d 0x1ec28c891306be) (w 0x1fd42eb89231222 0x295c2f5865f1162 0x161c00080131ca2 0xc00b800f0022)) (q (w 0x3e0ff80038012 0x1400181d9185d 0x4e00181628023 0x1b7c07e806d0085) (w 0xc2c0b580b904ee 0x88402781d9004e 0x3c001843d007e 0x4c00380110012))) (q (q (w 0x394400181d8802f 0x17ac01a4017802e 0x660078001119a 0x5e0038195002d) (w 0x268415984c315d9 0x1bfc1f78ed9013e 0xe8c08580fd021e 0x8841858027071a)) (q (w 0x640ec85c1007e 0xc21e801701ea 0x1c0088009001e 0x6001801d0002) (w 0x33c19b80ef0311 0x164007803f0442 0xc00381d90026 0x7400880090002))))))) (q (q (q (q (q (q (w 0x179c47c40018006 0x22441df83c5027e 0x17ac00088e5000a 0x19bc000c00111ca) (w 0x1615d80008007 0x2003c3850001 0x18c00040098cda 0x460aa8000801f)) (q (w 0x2009c3630001 0x198c000401782a2 0x6e1b280008033 0x200ec3350001) (w 0x30c000401f844a 0x8e1ae80008043 0x2012c3870001 0x1e54000402794a2))) (q (q (w 0xc668380008053 0x2019cd190001 0x4cc00040358742 0xe60288000806f) (w 0x201dcf0d0001 0x694000403d88c6 0x10e6d08000807f 0x2022c1bd0001)) (q (w 0xc1c0004047838e 0x12e23380008093 0x2017c02f0001 0xc5c42a4001802a) (w 0x64c01b8bfe802b 0x5ca01bc53d1552 0x5c0ed404d8012 0xf2c16240518022)))) (q (q (q (w 0x1c1ee40538c8a 0x240484055804a 0x15c29e83b480af 0x17650183a280b3) (w 0x5ac13b805b0ded 0x271c3e786fd0f06 0x5ac079827680b7 0x1f3c37e87830172)) (q (w 0x9da02fcc2f138e 0x271c18b8217001e 0x16402b80190082 0x3c6174041801e) (w 0x164020869a80b3 0x56c02d4041801e 0x1d5a030c9c700b3 0x1c0d5800d011a))) (q (q (w 0x30ba006c02500aa 0xd9c02f800d00b6 0x1a6c07d804d030a 0x3602681a9008e) (w 0x9cc3ab8e6f195d 0x15401d800701e2 0xd9c0218025007e 0x9c28c8134800f)) (q (w 0xc47087ef11a2 0x17403981ac804b 0x3c40128317017e 0x1fac6f18526804b) (w 0x9444688a9112e 0x146454740258006 0x20744178aa10fca 0x1a6a013c813025e))))) (q (q (q (q (w 0x3240038027004a 0xc1b38047001a 0x15c0d480190036 0x1e0048041009a) (w 0xecc1a581af024d 0x14c02381750a5a 0x13402b81a90a7a 0x2d7c033400d8082)) (q (w 0x2cc0b884b3011a 0x24c0e280310016 0x1340d482c50caa 0xa406b86e88017) (w 0x96296822900e6 0x19d4262859b0251 0x1d0466280c70c16 0x144431187610f06))) (q (q (w 0x9dc37d86fd0e02 0x9cc1d380b902d6 0xf842f68317004a 0x271a013c3031986) (w 0x9417982731646 0x69c0918279069a 0x940138d56804b 0x140ed8a4d0606)) (q (w 0x8c15280190016 0x1040068003030a 0x2407d8007009a 0x16434d400580ae) (w 0x14005c9c7185e 0x1c00680030032 0xc5c1dd40058012 0x5a429b852c8047)))) (q (q (q (w 0xc5c37482f300e6 0x271c5268c2f01e2 0x3400280c90d36 0x240208007054a) (w 0x1e0098005803a 0x2e41b8831716cd 0x30bc34d89c704ee 0x2d405e84b6801b)) (q (w 0x9604680de8027 0x4c2ba878500c1 0x13474280171d0e 0xf8c6aa8bcc8027) (w 0x6bc0da830b0aea 0x6a40238bff0f0a 0x2932013c04b1d0e 0x32401389c70046))) (q (q (w 0x12c0938c2f0026 0x14b474281e700e6 0x1c002804d1d0e 0xc00480fb00ae) (w 0x5461740138032 0x1d5c4e380730096 0x5c00880250102 0x14f41848a4d0016)) (q (w 0xc00c801304e6 0x4c402680570012 0x1600e8007000a 0x286c2c9829514f1) (w 0x1340028039019e 0xb40808cc6800f 0x15ec09f80350092 0x7c01080fb16ba)))))) (q (q (q (q (w 0x1400380cf001e 0x17dc2d2400b809a 0xe452f857b1542 0x10bc0dc80d70616) (w 0x114039804b04e6 0x13c00581131d0e 0x140038019019e 0x2da002c01d009a)) (q (w 0x1c12003c04d007a 0xca2005c2df05b2 0x2e45118a4d036e 0xac4e381d514fa) (w 0x2c00d813100a2 0xdc139814f0972 0x1c0f088670c02 0xc01982010102))) (q (q (w 0x742c3800901f6 0x134002801900ae 0x3cbc0cc834a800b 0x78400381dd000a) (w 0x63c2b1400b80ae 0x125c76c819b001a 0x30bc13b816b0c46 0x6406480090006)) (q (w 0x1c005802f0096 0xbc026800103c2 0xe00e8057000a 0x44c00480fb18e9) (w 0x140178001003e 0x740268003019e 0x40048e508003 0x23940048ea68003)))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h40 h55 h59 h61 h80 h95 h103 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,(R u34 Z1813 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z320,Z4029,Z320,Z320⟩,Z1202,(R u34 Z2122 34),(R u125 Z3212 125)⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,(R Z1388 u95 95),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4162,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1529,(R (R Z2646 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u34 Z1911 34),Z2965⟩,⟨⟨(R u1 Z411 1),Z4045,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1231,Z2170,Z3415⟩,⟨⟨(R Z590 u16 16),(R Z4112 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1411,Z2351,Z3706⟩,⟨(R u80 Z813 80),(R (R Z1628 u31 31) u64 64),Z2706,Z3905⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3992,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1083 18),(R u55 Z1970 55),Z3015⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,Z1277,Z2231,Z3467⟩,⟨⟨Z632,Z4128,Z632,Z632⟩,Z1438,Z2380,Z3762⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),Z2767,Z3922⟩⟩,⟨⟨⟨Z249,Z4012,Z249,Z249⟩,(R u55 Z1142 55),Z2076,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,(R u82 Z1325 82),Z2258,Z3561⟩,⟨⟨Z659,Z4145,Z659,Z659⟩,(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u82 Z910 82),Z1751,(R u63 (R u55 Z2817 55) 63),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z340,Z4033,Z340,Z340⟩,Z1212,(R u34 Z2131 34),Z3318⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3633⟩,⟨⟨(R u80 Z752 80),Z4166,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1538,Z2679,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R u40 (R u34 Z1918 34) 40),Z2971⟩,⟨⟨(R u1 Z421 1),Z4049,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,(R (R Z2196 u47 47) u59 59),Z3434⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,Z1421,Z2359,Z3722⟩,⟨(R u80 Z817 80),(R (R Z1632 u16 16) u64 64),(R Z2725 u61 61),Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u40 Z2015 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4065,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1287,Z2239,Z3493⟩,⟨⟨Z643,Z4132,Z643,Z643⟩,Z1443,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3769⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z2782,Z3926⟩⟩,⟨⟨⟨Z277,Z4017,Z277,Z277⟩,Z1167,Z2088,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z524,Z4082,Z524,Z524⟩,(R u82 Z1332 82),Z2265,Z3575⟩,⟨⟨Z668,Z4150,Z668,Z668⟩,Z1501,Z2598,Z3841⟩,⟨Z922,Z1780,(R u63 (R u55 Z2824 55) 63),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),Z1866,(R u125 Z2943 125)⟩,⟨⟨(R Z350 u103 103),Z4037,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1217,(R u98 Z2148 98),Z3327⟩,⟨⟨Z558,(R Z4104 u103 103),Z558,Z558⟩,Z1398,Z2332,Z3641⟩,⟨(R u80 Z805 80),Z1542,Z2691,Z3896⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,Z1065,(R u98 Z1937 98),Z2989⟩,⟨⟨(R u65 Z434 65),(R Z4053 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1426,Z2370,Z3737⟩,⟨(R u80 Z821 80),(R u80 Z1649 80),Z2736,Z3914⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),(R u40 Z2020 40),Z3111⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,(R u18 Z1297 18),Z2243,Z3505⟩,⟨⟨Z650,Z4136,Z650,Z650⟩,Z1447,Z2537,Z3799⟩,⟨(R u18 Z890 18),(R u98 Z1735 98),Z2795,Z3930⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4021,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2102,(R u125 Z3175 125)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3591⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1506,Z2623,Z3858⟩,⟨Z951,(R Z1795 u103 103),(R u55 Z2863 55),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3969 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R Z1901 u103 103),(R u125 Z2955 125)⟩,⟨⟨(R u80 Z396 80),Z4041,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1225,(R u98 Z2157 98),Z3339⟩,⟨⟨Z565,(R Z4108 u103 103),Z565,Z565⟩,Z1403,Z2339,Z3691⟩,⟨(R u80 Z809 80),Z1551,Z2700,Z3901⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3985,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1075,(R Z1955 u104 104),Z2995⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2223,Z3460⟩,⟨⟨Z625,Z4124,Z625,Z625⟩,Z1430,Z2376,Z3756⟩,⟨(R u80 Z825 80),(R u34 (R u1 Z1666 1) 34),Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4008,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1129,(R u40 Z2034 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z513,Z4074,Z513,Z513⟩,(R u82 Z1316 82),Z2254,Z3546⟩,⟨⟨Z654,Z4140,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3814⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),(R u63 (R u55 Z2808 55) 63),Z3934⟩⟩,⟨⟨⟨Z309,Z4025,Z309,Z309⟩,Z1192,Z2112,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z542,Z4092,Z542,Z542⟩,Z1369,Z2283,Z3613⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,Z1515,(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨Z962,(R u34 Z1803 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u34 Z1815 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z329,Z4030,Z329,Z329⟩,Z1205,(R u34 Z2125 34),Z3222⟩,⟨⟨Z548,Z4097,Z548,Z548⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4163,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1530,Z2647,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R u34 Z1912 34),Z2966⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1234,(R (R Z2191 u47 47) u59 59),Z3417⟩,⟨⟨(R u80 Z592 80),(R Z4113 u103 103),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1412,Z2356,Z3716⟩,⟨(R u80 Z814 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2710,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3993 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u55 Z1974 55),Z3016⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,Z1282,Z2233,Z3488⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1439,Z2435,Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),Z2768,Z3923⟩⟩,⟨⟨⟨Z262,Z4014,Z262,Z262⟩,(R u55 Z1145 55),Z2080,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z520,(R Z4079 u103 103),Z520,Z520⟩,(R u82 Z1328 82),Z2259,Z3564⟩,⟨⟨Z663,Z4146,Z663,Z663⟩,(R u125 Z1493 125),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z912 82),Z1754,(R u63 (R u55 Z2820 55) 63),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z343,Z4034,Z343,Z343⟩,Z1213,(R u34 Z2135 34),Z3319⟩,⟨⟨Z555,Z4101,Z555,Z555⟩,Z1394,Z2329,Z3635⟩,⟨⟨(R u80 Z755 80),Z4167,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1539,Z2680,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,(R u34 Z1922 34),Z2972⟩,⟨⟨(R u1 Z423 1),Z4050,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2200,Z3437⟩,⟨⟨(R u80 Z609 80),Z4117,(R u80 Z609 80),(R u80 Z609 80)⟩,Z1423,Z2367,Z3724⟩,⟨(R u80 Z818 80),Z1643,(R u125 Z2731 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3997,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u40 Z2016 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4066,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2240,Z3495⟩,⟨⟨Z645,Z4133,Z645,Z645⟩,Z1444,Z2488,Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),Z2783,Z3927⟩⟩,⟨⟨⟨Z281,Z4018,Z281,Z281⟩,(R (R Z1177 u95 95) u119 119),Z2091,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R u82 Z1334 82),Z2266,Z3578⟩,⟨⟨Z669,Z4151,Z669,Z669⟩,Z1502,(R u55 Z2600 55),Z3848⟩,⟨Z940,Z1781,(R u63 (R u55 Z2826 55) 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),Z1867,(R u125 Z2944 125)⟩,⟨⟨(R Z351 u103 103),(R Z4038 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1218,(R u98 Z2151 98),Z3328⟩,⟨⟨Z559,(R Z4105 u103 103),Z559,Z559⟩,Z1399,Z2333,Z3651⟩,⟨(R u80 Z806 80),Z1545,Z2696,Z3897⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,Z1071,(R u98 Z1948 98),Z2991⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨⟨Z621,Z4121,Z621,Z621⟩,Z1427,Z2371,Z3739⟩,⟨(R u80 Z822 80),(R (R Z1654 u95 95) u128 128),(R u125 Z2743 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4005,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),(R u40 Z2021 40),Z3117⟩,⟨⟨(R Z507 u66 66),Z4070,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),Z2250,Z3521⟩,⟨⟨Z651,Z4137,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),Z2539,Z3801⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2799,Z3931⟩⟩,⟨⟨⟨Z300,(R Z4022 u103 103),Z300,Z300⟩,Z1182,Z2103,Z3177⟩,⟨⟨Z536,Z4087,Z536,Z536⟩,(R (R Z1364 u31 31) u59 59),Z2271,Z3593⟩,⟨⟨(R Z694 u16 16),Z4155,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1509,Z2624,Z3859⟩,⟨Z952,Z1799,(R u55 (R u40 Z2865 40) 55),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3970,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z1905,(R u125 Z2956 125)⟩,⟨⟨(R Z402 u104 104),Z4042,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1226,(R u98 Z2158 98),Z3375⟩,⟨⟨Z575,(R Z4109 u103 103),Z575,Z575⟩,Z1404,Z2341,Z3697⟩,⟨(R u80 Z810 80),Z1552,(R u55 Z2701 55),Z3902⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,(R u18 Z1077 18),(R u55 (R u40 Z1961 40) 55),Z3004⟩,⟨⟨(R u65 Z449 65),Z4058,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2226,Z3462⟩,⟨⟨Z626,Z4125,Z626,Z626⟩,Z1432,Z2377,Z3758⟩,⟨(R u80 Z827 80),(R u34 (R u1 Z1668 1) 34),Z2755,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u55 Z1133 55),Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z515,Z4075,Z515,Z515⟩,(R u82 Z1319 82),Z2255,Z3553⟩,⟨⟨Z656,Z4142,Z656,Z656⟩,Z1478,(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),(R u63 (R u55 Z2811 55) 63),Z3935⟩⟩,⟨⟨⟨Z310,Z4026,Z310,Z310⟩,Z1196,Z2114,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,Z1370,Z2285,Z3614⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,Z1516,(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z963,(R u40 (R u34 Z1810 34) 40),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u98 Z1827 98),Z2912⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,Z1210,(R u34 Z2126 34),(R Z3229 u128 128)⟩,⟨⟨Z550,Z4098,Z550,Z550⟩,(R (R Z1390 u95 95) u123 123),(R u125 Z2308 125),Z3620⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4164,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1532,Z2670,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,(R u40 (R u34 Z1916 34) 40),Z2968⟩,⟨⟨(R u1 Z417 1),Z4047,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3424⟩,⟨⟨(R u80 Z597 80),Z4114,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1413,Z2357,Z3718⟩,⟨(R u80 Z815 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2713 55),Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3994 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u55 Z1977 55),Z3017⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,Z1285,Z2235,Z3489⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1440,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),Z2776,Z3924⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4015,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1156,Z2083,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z521,(R Z4080 u103 103),Z521,Z521⟩,(R u82 Z1329 82),Z2261,Z3572⟩,⟨⟨Z664,Z4147,Z664,Z664⟩,(R Z1494 u95 95),Z2594,Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R u63 (R u55 Z2821 55) 63),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z348 u103 103),Z4035,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1215,(R u34 Z2137 34),Z3321⟩,⟨⟨Z556,Z4102,Z556,Z556⟩,Z1395,Z2330,Z3637⟩,⟨(R (R Z776 u95 95) u111 111),Z1540,Z2682,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R u34 Z1924 34),Z2977⟩,⟨⟨(R u1 Z424 1),Z4051,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,Z2205,Z3439⟩,⟨⟨(R u80 Z610 80),Z4118,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1424,Z2368,Z3733⟩,⟨(R u80 Z819 80),(R u80 Z1644 80),Z2733,Z3912⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3998,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u40 Z2018 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4067 u103 103),Z491,Z491⟩,(R u18 Z1290 18),Z2241,Z3496⟩,⟨⟨Z646,Z4134,Z646,Z646⟩,Z1445,Z2511,Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),Z2793,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z287,Z4019,Z287,Z287⟩,(R (R Z1179 u95 95) u119 119),Z2093,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1337,Z2267,Z3579⟩,⟨⟨Z670,Z4152,Z670,Z670⟩,Z1503,(R u55 Z2601 55),Z3849⟩,⟨Z948,Z1792,Z2859,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3967,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1007 82),Z1875,(R u125 Z2945 125)⟩,⟨⟨Z353,Z4039,Z353,Z353⟩,Z1223,(R u98 Z2152 98),Z3333⟩,⟨⟨Z560,(R Z4106 u103 103),Z560,Z560⟩,Z1400,Z2335,Z3661⟩,⟨(R u80 Z807 80),Z1549,Z2697,Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,(R u98 Z1949 98),Z2992⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3456⟩,⟨⟨Z622,Z4122,Z622,Z622⟩,Z1428,Z2374,Z3741⟩,⟨(R u80 Z823 80),Z1659,(R u125 Z2744 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1120 82),(R u40 Z2029 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4072,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1308 18),Z2252,Z3524⟩,⟨⟨Z652,Z4138,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2801,Z3932⟩⟩,⟨⟨⟨Z302,Z4023,Z302,Z302⟩,Z1190,Z2106,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z539,Z4090,Z539,Z539⟩,(R (R Z1366 u31 31) u59 59),Z2275,Z3595⟩,⟨⟨(R Z695 u16 16),Z4156,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1510,Z2630,Z3860⟩,⟨Z960,(R u40 (R u34 Z1800 34) 40),(R u55 (R u40 Z2869 40) 55),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3971,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1025,(R u40 (R u34 Z1906 34) 40),(R u125 Z2957 125)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1228,(R u98 Z2160 98),Z3380⟩,⟨⟨(R Z588 u16 16),(R Z4110 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1406,Z2343,Z3703⟩,⟨(R u80 Z811 80),Z1606,(R u55 Z2703 55),Z3903⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3988,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u55 (R u40 Z1964 40) 55),Z3007⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2229,Z3463⟩,⟨⟨Z628,Z4126,Z628,Z628⟩,Z1433,Z2378,Z3759⟩,⟨(R u80 Z828 80),(R u34 (R u1 Z1669 1) 34),Z2761,Z3920⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R u55 Z1136 55),Z2065,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z517,Z4076,Z517,Z517⟩,(R u82 Z1322 82),Z2256,Z3559⟩,⟨⟨Z657,Z4143,Z657,Z657⟩,(R u125 Z1480 125),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2814 55) 63),Z3936⟩⟩,⟨⟨⟨Z315,Z4027,Z315,Z315⟩,Z1199,Z2115,(R u125 Z3208 125)⟩,⟨⟨Z544,Z4094,Z544,Z544⟩,Z1375,(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4160,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1527,(R Z2643 u119 119),Z3866⟩,⟨Z964,(R u40 (R u34 Z1811 34) 40),(R (R Z2908 u104 104) u119 119),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u98 Z1828 98),Z2922⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,Z1211,(R u34 Z2128 34),Z3317⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3632⟩,⟨⟨(R u80 Z751 80),Z4165,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1534,Z2678,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R u40 (R u34 Z1917 34) 40),Z2969⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,(R (R Z2195 u47 47) u59 59),Z3432⟩,⟨⟨(R u80 Z598 80),Z4115,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1414,Z2358,Z3719⟩,⟨(R u80 Z816 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2716 55),Z3908⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R u40 Z2013 40),Z3071⟩,⟨⟨Z471,Z4064,Z471,Z471⟩,Z1286,Z2236,Z3491⟩,⟨⟨Z638,Z4131,Z638,Z638⟩,Z1441,(R u80 Z2474 80),Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z2781,Z3925⟩⟩,⟨⟨⟨Z276,Z4016,Z276,Z276⟩,Z1161,Z2086,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,(R u82 Z1331 82),Z2262,Z3574⟩,⟨⟨Z667,Z4148,Z667,Z667⟩,Z1500,(R u55 Z2595 55),Z3840⟩,⟨Z917,Z1769,(R u63 (R u55 Z2823 55) 63),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3964,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),Z1854,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z349 u103 103),Z4036,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1216,(R u98 Z2145 98),Z3325⟩,⟨⟨Z557,(R Z4103 u103 103),Z557,Z557⟩,Z1397,Z2331,Z3639⟩,⟨(R u80 Z804 80),Z1541,Z2690,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,(R u98 Z1936 98),Z2978⟩,⟨⟨(R u1 Z426 1),Z4052,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1256,Z2211,Z3445⟩,⟨⟨Z615,Z4119,Z615,Z615⟩,Z1425,Z2369,Z3735⟩,⟨(R u80 Z820 80),(R u80 Z1646 80),(R u125 Z2735 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3999,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R u40 Z2019 40),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R u18 Z1293 18),Z2242,Z3498⟩,⟨⟨Z647,Z4135,Z647,Z647⟩,Z1446,Z2525,Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),Z2794,Z3929⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4020,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2094,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,Z1341,Z2268,Z3589⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1504,(R u55 Z2606 55),Z3854⟩,⟨Z950,(R Z1794 u103 103),(R u55 (R u40 Z2862 40) 55),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3968,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R Z1899 u103 103),Z2948⟩,⟨⟨(R u80 Z387 80),Z4040,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1224,(R u98 Z2154 98),Z3337⟩,⟨⟨Z562,(R Z4107 u103 103),Z562,Z562⟩,Z1401,Z2337,Z3670⟩,⟨(R u80 Z808 80),Z1550,Z2699,Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R u98 Z1950 98),Z2994⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨⟨Z624,Z4123,Z624,Z624⟩,Z1429,Z2375,Z3745⟩,⟨(R u80 Z824 80),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4007,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,(R u40 Z2031 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1311,Z2253,Z3525⟩,⟨⟨Z653,Z4139,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2804,Z3933⟩⟩,⟨⟨⟨Z308,Z4024,Z308,Z308⟩,Z1191,Z2111,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z541,Z4091,Z541,Z541⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3596⟩,⟨⟨Z722,Z4157,Z722,Z722⟩,Z1513,Z2636,Z3861⟩,⟨Z961,(R u34 Z1801 34),Z2898,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3972,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R u34 Z1910 34),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1229,(R u98 Z2161 98),Z3412⟩,⟨⟨Z589,(R Z4111 u103 103),Z589,Z589⟩,Z1407,Z2345,Z3704⟩,⟨(R u80 Z812 80),(R (R Z1627 u16 16) u31 31),(R u55 Z2704 55),Z3904⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3991,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u55 (R u40 Z1968 40) 55),Z3012⟩,⟨⟨(R u65 Z452 65),Z4060,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2230,Z3465⟩,⟨⟨Z630,Z4127,Z630,Z630⟩,Z1436,Z2379,Z3760⟩,⟨(R u80 Z829 80),(R u98 (R u65 Z1689 65) 98),Z2762,Z3921⟩⟩,⟨⟨⟨Z247,Z4011,Z247,Z247⟩,(R u55 Z1139 55),Z2070,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z518,Z4077,Z518,Z518⟩,(R u82 Z1323 82),Z2257,Z3560⟩,⟨⟨Z658,Z4144,Z658,Z658⟩,(R u125 Z1482 125),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u82 Z907 82),Z1746,(R u63 (R u55 Z2815 55) 63),Z3937⟩⟩,⟨⟨⟨Z318,Z4028,Z318,Z318⟩,Z1200,Z2116,(R u125 Z3211 125)⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4161,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1528,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z966,(R u40 (R u34 Z1812 34) 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
