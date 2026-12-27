import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1968144 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136355548954736) (lf 155659) (lf 155659)) (lf 129204361732267) (lf 16309182611) (lf 3277145)) (node (lf 918828892453732493) (lf 132503030849681) (lf 1053967672365564066) (lf 10201186328)) (node (lf 819738705199775878) (lf 94300641405253634983526424) (lf 134156727894226) (lf 16241279011)) (node (lf 53328528777241) (lf 1630403) (lf 3547567) (lf 1597530))) (node (node (lf 9597689991) (lf 4094042157) (lf 9003002018649834406036) (lf 3539307)) (node (lf 95667109314694) (lf 102816619602099) (lf 1080992018976014504) (lf 10469531676)) (node (lf 17044376608787) (lf 35738222026797) (lf 139104933028053) (lf 133052584837166)) (node (lf 352291) (lf 13490512007) (lf 3440927) (lf 737358))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 16711885013) (lf 3391869)) (node (lf 10403094675) (lf 7852171315) (lf 68726792478797) (lf 12885426206)) (node (lf 102264984453258) (lf 103916399665309) (lf 8121131065) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 128656552321218) (lf 3506479) (lf 16241279066))) (node (node (lf 11476885643) (lf 35737416622121) (lf 53332555816989) (lf 9664462864)) (node (lf 954862087250813074) (lf 3825655831) (lf 1974385) (lf 12483584058)) (node (lf 1288047087694594070) (lf 9298010295745849426076) (lf 139104664395965) (lf 12885450816)) (node (lf 3825541159) (lf 7583948873) (lf 3506497) (lf 16241279077)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 5704933397) (lf 3490139)) (node (lf 43432789811215) (lf 106114751733905) (lf 1876195) (lf 10201382936)) (node (lf 48932092846101) (lf 1414163272303001642) (lf 133605831098546) (lf 16912449571)) (node (lf 53328528744465) (lf 696397) (lf 3293453) (lf 835651))) (node (node (lf 11208351879) (lf 11879686315) (lf 1777815) (lf 3285391)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 1630362445917470794) (lf 10469769244)) (node (lf 50031738724379) (lf 68723570860077) (lf 9298276040563618513076) (lf 105565330604086)) (node (lf 1466531) (lf 15638143177) (lf 3178789) (lf 835662))) (node (node (lf 2885787659) (lf 1360113478899384334) (lf 16711884953) (lf 3383707)) (node (lf 14161207443) (lf 4094074901) (lf 139104396091627) (lf 786462)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 16712106216) (lf 13087752250)) (node (lf 30239724199943) (lf 893005) (lf 3326259) (lf 1876064))) (node (node (lf 15944059559947) (lf 62125695688721) (lf 68725987057741) (lf 131951059927056)) (node (lf 17044108140551) (lf 12282380454) (lf 132506990739632) (lf 639011)) (node (lf 1318945) (lf 1441187618913452064) (lf 139104597278908) (lf 12885688384)) (node (lf 15637749927) (lf 7584096333) (lf 3195205) (lf 16912449637)))) (node (node (node (lf 1597579) (lf 6862972516324592599178) (lf 14564368595) (lf 3408225)) (node (lf 25840603750407) (lf 7084346957107568115856) (lf 6913024039) (lf 136349643374616)) (node (lf 119307817394325) (lf 103916399648939) (lf 68727597867061) (lf 105564793733166)) (node (lf 106113677893785) (lf 1745091) (lf 3244315) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 118761350283414) (lf 3482023)) (node (lf 792721505079378056) (lf 133602945163411) (lf 130307900334251) (lf 128653330300956)) (node (lf 50029859659787) (lf 35738221912093) (lf 991347) (lf 12214550582)) (node (lf 1417379) (lf 1663051) (lf 3309861) (lf 16643981390))) (node (node (lf 80396297311661228071944203) (lf 96218744414351) (lf 1558296054712647754) (lf 10939924496)) (node (lf 1220629) (lf 16443154611) (lf 139104127639725) (lf 16107044894)) (node (lf 121508719763613) (lf 139101174472877) (lf 68726792364093) (lf 12483076154)) (node (lf 100617059377319) (lf 15906480331) (lf 3473723) (lf 16241279072))) (node (node (lf 95117487743115) (lf 106114751783085) (lf 139103053652125) (lf 85772107743256)) (node (lf 10256632912558071889926) (lf 35737953558553) (lf 1990771) (lf 786467)) (node (lf 53328528793629) (lf 106115489988768) (lf 3195139) (lf 128655746220096)) (node (lf 1400875) (lf 7584096273) (lf 3162443) (lf 16241279078)))) (node (node (node (lf 1105927) (lf 1417261) (lf 16443449557) (lf 3359083)) (node (lf 96216999387271) (lf 32439284441139) (lf 136905372803273) (lf 10940022812)) (node (lf 972861642219094152) (lf 103366643761306) (lf 136905641320629) (lf 11677728814)) (node (lf 105563922071704) (lf 1876173) (lf 3490077) (lf 16643981379))) (node (node (lf 110511187435657) (lf 15906349229) (lf 66526963769417) (lf 3449251)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 1062978719843958954) (lf 138548935098396)) (node (lf 102814874558603) (lf 106115557187765) (lf 942135) (lf 12214648886)) (node (lf 1876137) (lf 58829174300683) (lf 3309867) (lf 1876058))) (node (node (lf 13624254603) (lf 96768768655502) (lf 1810525) (lf 105562780467216)) (node (lf 86321931657363) (lf 1098981675319574676) (lf 132507057627309) (lf 11678277678)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 1711436585126035516) (lf 131953878499386)) (node (lf 819750800968704162) (lf 15906480269) (lf 3350935) (lf 1876070))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 138553297830044) (lf 100065759117336)) (node (lf 10268893319) (lf 66524816023605) (lf 7718199347) (lf 15704342563)) (node (lf 35736342749201) (lf 12953452704) (lf 3326211) (lf 138551351017536)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3490127) (lf 133056611369066))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 1089987672217763986) (lf 3359067)) (node (lf 1171471) (lf 106114751766673) (lf 1089996469384528034) (lf 10201284632)) (node (lf 1253401) (lf 1531963) (lf 134156727894194) (lf 16241680498)) (node (lf 53328528777233) (lf 1663171) (lf 3383707) (lf 786499))) (node (node (lf 11208302727) (lf 7315267629) (lf 1777875) (lf 3244397)) (node (lf 1187857) (lf 100617462112403) (lf 1117020815994978472) (lf 13087506460)) (node (lf 17044376608779) (lf 35738222026781) (lf 139104933028021) (lf 136351119769646)) (node (lf 417827) (lf 109964519030918) (lf 3473695) (lf 786510))) (node (node (lf 900812294652559497) (lf 11142049619144025096206) (lf 14564368537) (lf 3416479)) (node (lf 12013707411) (lf 4094107701) (lf 68726792478765) (lf 1597470)) (node (lf 51131384569883) (lf 139100906021045) (lf 8120901689) (lf 138550679928886)) (node (lf 1368103) (lf 112163810721930) (lf 3522863) (lf 16643981402))) (node (node (lf 13624369291) (lf 26941189333009) (lf 68725718605853) (lf 15369109520)) (node (lf 954862087519248530) (lf 3691307031) (lf 1657386792527921200) (lf 12885426211)) (node (lf 1288047087694594062) (lf 9298023808193998979228) (lf 139104127525053) (lf 13087801408)) (node (lf 3825606697) (lf 7584096335) (lf 3522881) (lf 16242221170)))) (node (node (node (lf 1597575) (lf 129205167055019) (lf 7852466261) (lf 3539291)) (node (lf 43433863553039) (lf 132504104607913) (lf 1908965) (lf 128653061865496)) (node (lf 84628054252200188107210772) (lf 1414163272303001626) (lf 2007157) (lf 16912769148)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 3178773) (lf 1597542))) (node (node (lf 13355835527) (lf 12684992683) (lf 1728711) (lf 3375473)) (node (lf 720655664502898824) (lf 133602810945683) (lf 1630362445917470762) (lf 10469810204)) (node (lf 32437673615379) (lf 68723570860061) (lf 9150688575524852891828) (lf 12214362166)) (node (lf 1859747) (lf 14564270217) (lf 3195173) (lf 15704342606))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 136903762026649) (lf 83572547584016)) (node (lf 12013756563) (lf 7852236853) (lf 132507057873101) (lf 1875998)) (node (lf 85837127663781805736230924) (lf 106115557138589) (lf 16712106200) (lf 12482887738)) (node (lf 56628540203047) (lf 630797) (lf 3211577) (lf 835680))) (node (node (lf 24740957921293) (lf 62126769446957) (lf 53332555702301) (lf 133050571571216)) (node (lf 30238650343447) (lf 12282380438) (lf 16175169712) (lf 1335374)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 139104060407996) (lf 12885729344)) (node (lf 11879653513) (lf 6510190609) (lf 3260741) (lf 16913309820)))) (node (node (node (lf 1335443) (lf 8633913991695816810658) (lf 14832804051) (lf 3490145)) (node (lf 43432789794823) (lf 8855301943827497320616) (lf 6912794663) (lf 138548666662936)) (node (lf 720660063086346376) (lf 103916399648923) (lf 112434528969722038816768052) (lf 13087653934)) (node (lf 106113677893777) (lf 1679561) (lf 3277083) (lf 16107724912))) (node (node (lf 84122371432583) (lf 11879686285) (lf 1777753) (lf 3309941)) (node (lf 792721505079361672) (lf 133603213598867) (lf 129758144512202) (lf 131951865233436)) (node (lf 50031738740763) (lf 68723839311917) (lf 991335) (lf 12214599734)) (node (lf 1482915) (lf 50033081294923) (lf 3326245) (lf 16912449614))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 1558296054712647706) (lf 95667175669776)) (node (lf 29139004497941) (lf 12685058197) (lf 130307900154029) (lf 16241279006)) (node (lf 121506572181645) (lf 139101174472861) (lf 1711436585663037532) (lf 15369453626)) (node (lf 96218610196615) (lf 13758980237) (lf 3506491) (lf 16643981408))) (node (node (lf 95118293049483) (lf 97318524526737) (lf 138553297895628) (lf 10200793112)) (node (lf 100615582834835) (lf 66524816023607) (lf 7852679267) (lf 1335392)) (node (lf 18144022437905) (lf 12953551024) (lf 3227907) (lf 131954281152576)) (node (lf 32438747504683) (lf 12396716463577138528272) (lf 3342667) (lf 16643981414)))) (node (node (node (lf 1543626759) (lf 3288703019) (lf 16443482325) (lf 3391851)) (node (lf 79174434898054) (lf 32439284424723) (lf 136905372803241) (lf 100066027552796)) (node (lf 972865490711134344) (lf 102816283967642) (lf 139104664576213) (lf 15369355310)) (node (lf 105563922071696) (lf 1876181) (lf 3522845) (lf 16644595832))) (node (node (lf 110512261177481) (lf 15906218125) (lf 53332287234073) (lf 3187075)) (node (lf 5570224147) (lf 1482805) (lf 129207784521898) (lf 1335326)) (node (lf 85772310036618) (lf 106115557187757) (lf 843831) (lf 128655075131446)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 3359023) (lf 835674))) (node (node (lf 10403045515) (lf 96218677297294) (lf 53332555817045) (lf 13087408144)) (node (lf 99516339658901) (lf 1499191) (lf 8855504637150434525356) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 14020088509751603462204) (lf 133053390143546)) (node (lf 783718705347707014) (lf 1504245711217672206) (lf 3375425) (lf 15705350250))) (node (node (lf 112711552966797) (lf 132503030849705) (lf 6510321753) (lf 102264782405656)) (node (lf 12282175639) (lf 35737953443865) (lf 134706483716307) (lf 15704809578)) (node (lf 53328528793617) (lf 581699) (lf 3350935) (lf 639043)) (node (lf 90068884478223274941366282) (lf 12470512450370236071954) (lf 3211601) (lf 136355146301546))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 5973385299) (lf 3391835)) (node (lf 17043571204107) (lf 132504104607917) (lf 893029) (lf 10201333784)) (node (lf 31337759301653) (lf 33539064422427) (lf 134156727763122) (lf 16643981347)) (node (lf 53330676293661) (lf 1728707) (lf 3457291) (lf 1597536))) (node (node (lf 13355786375) (lf 7315365933) (lf 14564352151) (lf 3309933)) (node (lf 88520417992841) (lf 133602945179827) (lf 1925227) (lf 10469621788)) (node (lf 32437673631771) (lf 68723839311931) (lf 136905641074869) (lf 138550143057966)) (node (lf 1368227) (lf 729161) (lf 3490079) (lf 827470))) (node (node (lf 1138699) (lf 1360113478899417126) (lf 16711885001) (lf 3506557)) (node (lf 10403111059) (lf 3825639445) (lf 110016382146554406048989228) (lf 639006)) (node (lf 85837127537679366701088780) (lf 103916399599773) (lf 136905641238745) (lf 105565599039546)) (node (lf 30239724216359) (lf 1679437) (lf 3162419) (lf 16912449626))) (node (node (lf 13624500363) (lf 35737416622097) (lf 68725987057749) (lf 9664512016)) (node (lf 1237015) (lf 100617327796375) (lf 132507057856689) (lf 12886237248)) (node (lf 1288047087694561294) (lf 1581121) (lf 139104597410012) (lf 12885540928)) (node (lf 11879653543) (lf 6510206993) (lf 3547567) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 129204361715851) (lf 5973385237) (lf 3318163)) (node (lf 25840603750411) (lf 132503030800529) (lf 1941733) (lf 131951596797976)) (node (lf 88520954929289) (lf 1414163272302936090) (lf 68727597867123) (lf 100067235512366)) (node (lf 53330676293649) (lf 1646787) (lf 3211543) (lf 15704342595))) (node (node (lf 11208417415) (lf 11611234445) (lf 1728663) (lf 3408241)) (node (lf 792713258540826760) (lf 102816619585683) (lf 1630362445917274154) (lf 15369207836)) (node (lf 50029859659795) (lf 35738221977629) (lf 9298262528114529304756) (lf 13087719478)) (node (lf 434221) (lf 15638012041) (lf 3227941) (lf 16107044942))) (node (node (lf 2885902347) (lf 97318524510375) (lf 136903761928345) (lf 85771570872336)) (node (lf 14161240211) (lf 12685058227) (lf 132507057873069) (lf 835614)) (node (lf 88521223397525) (lf 139101174472885) (lf 16712007896) (lf 12482986042)) (node (lf 56628003266567) (lf 7315496973) (lf 3359035) (lf 15704342624))) (node (node (lf 9887797121270329483274) (lf 62126769446953) (lf 68725987057693) (lf 136349106503696)) (node (lf 30238650327059) (lf 12282282134) (lf 16175136944) (lf 737315)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 3162371) (lf 15369502784)) (node (lf 15637815465) (lf 7584096329) (lf 3293509) (lf 15704342630)))) (node (node (node (lf 1597587) (lf 8633859947400709554314) (lf 16443416787) (lf 3514795)) (node (lf 43433863667727) (lf 8855234388183685070992) (lf 1908841) (lf 10469228572)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 139104933028083) (lf 11677581358)) (node (lf 106113677861009) (lf 1745097) (lf 3375389) (lf 16241279043))) (node (node (lf 110512261111943) (lf 15906250925) (lf 66526963769429) (lf 3342709)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 129758144512170) (lf 133051376877596)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 991287) (lf 12214640694)) (node (lf 1417385) (lf 58829979639883) (lf 3162407) (lf 786522))) (node (node (lf 10403029131) (lf 96768768688294) (lf 1558296054712582170) (lf 100065222246416)) (node (lf 46731190542357) (lf 16443220149) (lf 139104396091597) (lf 16643981342)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 1711436585663037500) (lf 12483084346)) (node (lf 100616656707719) (lf 15906611405) (lf 3522875) (lf 16912449632))) (node (node (lf 112710479093899) (lf 132503030849709) (lf 121510263619740) (lf 10939990040)) (node (lf 10268893331) (lf 66524279136281) (lf 7852679251) (lf 835619)) (node (lf 35736342749209) (lf 12953551008) (lf 3260675) (lf 133053792796736)) (node (lf 32438747488267) (lf 1728595) (lf 3359055) (lf 16912449638)))) (node (node (node (lf 2617434119) (lf 4094009387) (lf 14832803989) (lf 3457387)) (node (lf 95667176464522) (lf 63225878470707) (lf 132506789159081) (lf 102265050841116)) (node (lf 972865490711117960) (lf 1548349) (lf 139104664576181) (lf 11677777966)) (node (lf 105563922038928) (lf 1026937276964864194) (lf 3359007) (lf 16912449603))) (node (node (lf 756688309946753158) (lf 8707709976289488486540) (lf 66526963769369) (lf 3219847)) (node (lf 3422773267) (lf 3825639475) (lf 1941613) (lf 12214255646)) (node (lf 102265051635858) (lf 106115557187741) (lf 2039929) (lf 131953610063926)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 3408175) (lf 15704342618))) (node (node (lf 11476787339) (lf 1450033) (lf 53332555817037) (lf 9664315408)) (node (lf 117108525703317) (lf 3825655859) (lf 9298226494919463764140) (lf 12215148598)) (node (lf 8117414155484147122316) (lf 9298023808194401697948) (lf 139104664527069) (lf 136351925076026)) (node (lf 819747502366670982) (lf 6510207053) (lf 3408193) (lf 16107044965))) (node (node (lf 918828891648401546) (lf 106114751783057) (lf 1585320401323098144) (lf 105563317338136)) (node (lf 12282159251) (lf 66524816023593) (lf 134706483716275) (lf 16107044899)) (node (lf 53330676293663) (lf 614467) (lf 3482023) (lf 1597518)) (node (lf 102816082665643) (lf 16309199059) (lf 3162451) (lf 138554169589866))))) (node (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 7852433491) (lf 3473755)) (node (lf 25840603766799) (lf 132503030833297) (lf 958565) (lf 15369175064)) (node (lf 48932092846103) (lf 11584825526706189451290) (lf 1099011914909499570) (lf 16644333688)) (node (lf 35736342700049) (lf 1859779) (lf 3244301) (lf 1876163))) (node (node (lf 10134610055) (lf 7315234829) (lf 1777863) (lf 3342701)) (node (lf 97317584773257) (lf 102816485367955) (lf 59930564976683) (lf 10469720092)) (node (lf 50029859676187) (lf 33539064504349) (lf 139104664330421) (lf 102266795671606)) (node (lf 1400995) (lf 15638012103) (lf 3522847) (lf 1876046))) (node (node (lf 1006739467) (lf 1360113478899417102) (lf 14564270233) (lf 3539325)) (node (lf 12013723795) (lf 7852204085) (lf 110016824881924623227781164) (lf 737310)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 136905574121688) (lf 12482797626)) (node (lf 56628003282983) (lf 761933) (lf 3309875) (lf 827488))) (node (node (lf 7453250302387237781643) (lf 62126769446959) (lf 53332555767837) (lf 128652524994576)) (node (lf 17044108140563) (lf 100617260679318) (lf 16175169768) (lf 1597603)) (node (lf 1288046537603203086) (lf 35738222010417) (lf 139104597409980) (lf 12885639232)) (node (lf 11342766217) (lf 7583948817) (lf 3178821) (lf 16644874360)))) (node (node (node (lf 1335435) (lf 129205167022219) (lf 7852433429) (lf 3375457)) (node (lf 43432789794827) (lf 132504104607889) (lf 2007269) (lf 133051108442136)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 68727597867093) (lf 102266258800686)) (node (lf 88521223381137) (lf 1679555) (lf 3424537) (lf 15705071722))) (node (node (lf 13356032135) (lf 15906218155) (lf 1630359) (lf 3457393)) (node (lf 792721505079378060) (lf 133603213631667) (lf 1630361895557480490) (lf 10469818396)) (node (lf 32437673615371) (lf 68723839311925) (lf 9298276040562678857908) (lf 12214452278)) (node (lf 10773348927599370633250) (lf 1044953874296258696) (lf 3260709) (lf 16241279054))) (node (node (lf 5033385995) (lf 97318524477583) (lf 1117012018828214424) (lf 9663922192)) (node (lf 14161436819) (lf 12148170901) (lf 139104127639757) (lf 15704342558)) (node (lf 121506840682651) (lf 106115557073053) (lf 2072701) (lf 12483035194)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 3391803) (lf 16107044960))) (node (node (lf 86321394720907) (lf 62126769446929) (lf 139103053717661) (lf 138548129792016)) (node (lf 30238650327047) (lf 100617260679318) (lf 132506990739632) (lf 1335386)) (node (lf 35736342749213) (lf 106115557105825) (lf 3187075) (lf 12885737536)) (node (lf 15637749897) (lf 6510157841) (lf 3342661) (lf 16107044966)))) (node (node (node (lf 873787397950750854) (lf 8633913990596238000266) (lf 14832836821) (lf 3539297)) (node (lf 96216999387275) (lf 1466419) (lf 66528037642343) (lf 10469269532)) (node (lf 972865490711134356) (lf 103366643826842) (lf 136905641320661) (lf 11677679662)) (node (lf 88521156264080) (lf 1745101) (lf 3391773) (lf 16241942642))) (node (node (lf 92919001391241) (lf 12684992653) (lf 53332287332377) (lf 3252619)) (node (lf 1812127763) (lf 8929043885775664726162) (lf 129758144315562) (lf 136349911810076)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 942183) (lf 15369420854)) (node (lf 1482921) (lf 50033081278475) (lf 3244331) (lf 827482))) (node (node (lf 11476770955) (lf 96768768688270) (lf 1558295504352788506) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 16443154581) (lf 139104396091565) (lf 16912449566)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 1711436585662906428) (lf 128655343566906)) (node (lf 100617059360903) (lf 14832738445) (lf 3277117) (lf 835685))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 138553297895580) (lf 95667712540696)) (node (lf 100615582834823) (lf 35737953542169) (lf 64329148424243) (lf 1335398)) (node (lf 53328528793625) (lf 106115489988768) (lf 3293443) (lf 136352327729216)) (node (lf 58827831894059) (lf 63228026200147) (lf 3457359) (lf 131957099724906)))) (node (node (node (lf 4764917767) (lf 7315234859) (lf 16443416725) (lf 3506539)) (node (lf 95667176464518) (lf 92487031301390908245950482) (lf 136904835670185) (lf 105563585773596)) (node (lf 1269787) (lf 35738222026805) (lf 134706483601589) (lf 131953073193006)) (node (lf 319523) (lf 1630279) (lf 3408159) (lf 16913031292))) (node (node (lf 900812294115631238) (lf 1433647) (lf 12691900403601361141784) (lf 3375485)) (node (lf 5570453523) (lf 3557187605) (lf 68727060930667) (lf 12482723870)) (node (lf 102265051635850) (lf 139101174472891) (lf 8121131097) (lf 133053121708086)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 3457327) (lf 16107044954))) (node (node (lf 13624270987) (lf 35737416622125) (lf 68725987057755) (lf 9664413712)) (node (lf 810733705035423890) (lf 3825655847) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 139104664527037) (lf 138550948364346)) (node (lf 1384489) (lf 6510207049) (lf 3473729) (lf 16108003440))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 1859683) (lf 13087473688)) (node (lf 12282159239) (lf 66524816023577) (lf 134706483585203) (lf 16107462768)) (node (lf 35736342732825) (lf 680003) (lf 3514795) (lf 737347)) (node (lf 96218878664843) (lf 14295916691) (lf 3277139) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9a6134826f0e21 0x9a432982670cb1 0x1f4c1f187b084d3 0x19242ce480b9002) (w 0x584407c5db101b 0x1f2c24b87d29023 0x204e21e8688892f 0xdaa40ac6490bb5)) (q (w 0x10f43464817901e 0x58240cc8010f9e 0x16042f1481b8266 0x1fcc40987ca8bc7) (w 0xdb42bf85e09027 0x47c18b481d8b4a 0x2086223839c903f 0x183a411c6490b75))) (q (q (w 0x19242e64825901a 0x1fbc1f886648b9b 0x17b430685b0904f 0x16ea414c38b035e) (w 0xe1c2594815902a 0x16042d3482b8706 0x20b6105825a8b4f 0x91c08f81f10631)) (q (w 0x160c2ce85bb02c6 0x20c61f8866c905f 0x3de07b81d705d9 0x1aca419c26706d9) (w 0x168a41ac7bf08c2 0xbaa41bc5bf0c62 0x4cc0b1483981ca 0x1ce241ec17d1077)))) (q (q (q (w 0x1fca41fc5330a6a 0x210641f87410a76 0x1982421c1f7048d 0x1eea422c17d02f2) (w 0x18ec2e248478a66 0x17160d7829f0b52 0x76a424c0230081 0x17c25b484b805e)) (q (w 0x20dc0b1484d84ae 0x58c18e881e909f 0x15f42ed85a306d2 0x16ee2dd85bf0b06) (w 0x21460bb80eb02c9 0x1da2429c5cd0bb5 0x132427348558322 0x2166224854c90af))) (q (q (w 0x12ca42dc5150a09 0x203c0b2485d8992 0x190c308485f86d6 0x160c31f48618c82) (w 0x184e30a861290c7 0x18c42fb48658bc2 0x219e14583788bef 0x16722fcc6150bf1)) (q (w 0x190c2ee459d90c6 0x192430148638c82 0x174a435c60f10d3 0x190c2e7486d8afe) (w 0x1822438c59f10df 0x1bbc00b486d90da 0x21a431f46ef8f02 0x1c2c3cf801690e7))))) (q (q (q (q (w 0x1d8c372801690eb 0x1bcc3c280168dcb 0x1d2437080168de7 0x110e22188208dc3) (w 0x9242dfc57d0b7d 0x3409e45df8bbe 0xa5c185413d827e 0x12342478564827f)) (q (w 0x21de29a872e9043 0x1b7400b48798f62 0x16042e146dd8e5a 0x1cb60ff82568b87) (w 0x190243dc27106ed 0x15fc2d246418c86 0x1696224854a8aff 0x16aa43ec1e90381))) (q (q (w 0x21fe0d785cb0c7a 0x159a440c5e70715 0x702441c48d091e 0x1b52385c7eb0e16) (w 0x16ca442c6bd0a6a 0x152a2bdc1af0af6 0x8a418a45b38a2a 0x21f2443c33b06e6)) (q (w 0x152c2a6848f0a32 0x18418a487d834a 0x21941b54889862e 0x223610584b69117) (w 0x223e3bb85310ee9 0x224639485350eed 0x224e39985350fa5 0x140a44ac27f06e5)))) (q (q (q (w 0x177c1b548978a2a 0x17d632485f48bbf 0x190c30248998c1e 0x1c9413f88029137) (w 0x17de2fb85a2913b 0x1ae244fc28506ed 0x1aba450c3250646 0x1d6a451c7550646)) (q (w 0x592452c6b50646 0x21fc180481d903a 0x5a453c7e510ff 0x5a454c6d90e26) (w 0x38a375c77d0dd6 0x49c3da48ab859e 0x123c28048ad8d52 0x20dc0b248af8912))) (q (q (w 0x6940ed48b18492 0x22ce0f484ec83b7 0x22d60e8827704b1 0x22de19c82a10629) (w 0x22e6245848f0a91 0x22ee07982ad05d5 0x18ba45ec3a909d9 0x118c3da457d8afa)) (q (w 0x12da317c6a90faa 0x186245fc22b0472 0x7dc18646198c92 0xdb2460c32b0c93) (w 0x12f427548c384ca 0x231e4318368918b 0xc2a464c48d09b9 0x18ec2b648cb90a6)))))) (q (q (q (q (q (w 0x6bc00185a9119b 0x234612e84ea919f 0xdaa469c3ab007d 0xa40ac247102a) (w 0x18b22b6c56f0ada 0x8a410b456f8c82 0x173c32185bc8c5b 0xbc417986908b9f)) (q (w 0x214e429830c91ab 0xdca0ecc1a503b1 0x16042ea48d786c2 0x175619585568b03) (w 0x120e0d584890905 0x12ea46cc5cd0c7d 0x12ea46dc06100c6 0x197202fc05d00be))) (q (q (w 0xbcc1b648dd87e2 0x23861f887ac91bf 0x11d2471c4c90969 0x13242b248e58836) (w 0x1e8c46e87ac91cf 0x23ae20c852a91d3 0x95a476c6310c39 0x15a2477c22b0462)) (q (w 0xa7418548f1869a 0x23ce0fb84ac853b 0x15aa30dc6430c35 0x18ec2fe48f58836) (w 0x17c247bc5e70bfb 0xeec2f385f18c76 0xcfc2b443bb8716 0x23ee276877291f3)))) (q (q (q (w 0x23f638f82650cd1 0x23f247fc23f04ce 0x12fc2ac48fd84d2 0xbd617a87769203) (w 0x128a481c4170739 0x241627384eb03da 0x1532483c4950a99 0x19d400b490983da)) (q (w 0x18fc2ac46758cfe 0x23342f345838b06 0x233a2f3c38b0006 0x14ba33fc2990536) (w 0xc6a466c56105aa 0xcec18c490b855e 0xde41188374921b 0x244620c8564921f))) (q (q (w 0x1202489c5810615 0xec1ce44818912 0x222c23e403b8372 0x11dc1cb84789117) (w 0x11e615782ee88ef 0xdaa48ac41b0a01 0x11142a348cb9196 0x9f412b449f893e)) (q (w 0xf341138828922f 0x156417c82fd081e 0xda40a381490aae 0x24662ed85950c7e) (w 0x20960b0882508f9 0x167a48dc2af0a11 0xedc2f3491d8c86 0x49c48c43b78766))))) (q (q (q (q (w 0x159248cc16f066a 0xcd41b4491f8472 0xb4427f852a9243 0x13761ea84dc9247) (w 0x160e22885830c05 0x12a2301c28b09d1 0x6441ba4925897e 0x24a61928742924f)) (q (w 0x206c302c91d0c09 0x115248ec13308aa 0x1372495c3b5024e 0x24b627684e7046a) (w 0x187630e86310c0d 0x22f427484d90739 0xb4416a8314925f 0x24ce09281609263))) (q (q (w 0x2cc05780210081 0x24de22f8454926b 0x114c49cc86b08f9 0x24f615785029277) (w 0x194a49fc3e30e31 0x11042a5494187ca 0xf8c38f49438a2e 0x1c8c299871c928b)) (q (w 0x252621e847c928f 0x76a4a5c28906f1 0xd4c1ba494d83ca 0x1c8e2998722929f) (w 0x249a4a8c61108f9 0x17bc1c54953867a 0x44a4aac3dd0bdf 0xd4c49349578066)))) (q (q (q (w 0x1c744a1872292b3 0xda443185588e47 0x24824a1c3250316 0x1c524adc6170bc6) (w 0x24fc38a495d87c6 0x257e195830a927f 0x1c7a4b0c28b06e5 0x1c8c1ce84cb12ba)) (q (w 0x76a391c71b0e26 0xba4175895d805a 0xbac0db895c92c7 0x1c8c38c495d85d2) (w 0x259606482ea8e47 0x259e28c82a50a05 0x18a42f583e90715 0x25ae16a831692d3))) (q (q (w 0xc3a4b6c5150ac9 0xbc218496f8266 0x24fe49f871e92e3 0x155a4b9c1e90941) (w 0xa9428249758a16 0x4cc22a49778a32 0x17b62f6838a92f3 0x140428482d10a5d)) (q (w 0x704143894092f7 0x1b6427384eb0936 0x14ec38689770e36 0x1c54391893f0e3a) (w 0x1c6c39189050e32 0x8a427546d9927e 0x23de47b838a927f 0x11f2304c6150c11))))))) (q (q (q (q (q (q (w 0x1941e1494192b6 0x8424adc4b50966 0x155a4bec3110456 0x2240b148d991b2) (w 0xbac01682e892ff 0x120e1c384829303 0x22aa424c1e71091 0x6ac24048ab8186)) (q (w 0xae60d482b88903 0x14b2295c48f0a55 0x6a415b452d891e 0x100e1c28402856f) (w 0x84a108c1a70421 0x69c10b4213834e 0x8560d38214842f 0x7721e1c3830785))) (q (q (w 0xe041d141dd834a 0x14a624785288747 0x14ba15ac1a90569 0x123426d452f891e) (w 0xf061c183c089b7 0x137a250c48b0941 0x122c25144df891a 0x23f61b288fc8947)) (q (w 0x18b2475c48f11d5 0x123c491462d834e 0x233620d88cc9247 0x7ea4bec1a912f9) (w 0x69442541fb8342 0xefe1be83be9097 0x144a1dec37d0779 0x68c14f4513890e)))) (q (q (q (w 0x131e24284c6853f 0xfea262c4850989 0x6840fc43fb86fe 0x73e0cf81ce83f3) (w 0x229a0d1c1a30b89 0xdf41db45c58e0a 0x15de2bb8002876f 0xa2bcc5790005)) (q (w 0x15cc00145718ae2 0xe2ba80028ae7 0x6ba028c58500a1 0x16ac0d745758b52) (w 0x16a62d681ae8b0b 0x6ba2d5c5af035d 0x17a41c541af8b62 0xe2e2f5838a8b5b))) (q (q (w 0x163a2cbc6430b2d 0x18c4028458f8c72 0x166630a859880a3 0x16d22cdc5e50b35) (w 0x18f42b845af8c76 0x161631e85848ae3 0x15ca2d6c63d0b59 0x18dc2d445738c6e)) (q (w 0xe31480028b53 0xe2a2d5c6290b55 0x18342c4438b8c52 0x15de30685768b13) (w 0x17222d8c60d0bd9 0x17642bc45b58bb2 0x6960d280168af3 0x5a0d9c1b3002d))))) (q (q (q (q (w 0x69c00b41ab8356 0x6a60d48016834f 0x5a0d8c1b1002d 0x1bdc00b45c98d76) (w 0x179638180168bb3 0x5a2f4c6ff002d 0x1c1c00b45eb8d32 0x183637d80168bdb)) (q (w 0x70200bc651002d 0x3c0e040098012 0x4e00981c0801f 0x12020e0c6e70381) (w 0x10544914615870e 0x18c624788cc8c53 0x7020d5c3870355 0x1b0c2e441c18f0e))) (q (q (w 0x17663c585d88b93 0x17a22f2c7970bc9 0x1a8c2f545e98f26 0x17b63cd85ec8bd7) (w 0x5a306c78f0c19 0x21bc18540178cb6 0x6d425184ec8c6f 0x18e648288c9046a)) (q (w 0x76a31dc12912bd 0x240d4463d8046 0xf542754643801e 0x196e03082148ca3) (w 0xc6c18b822b0429 0x12b210ac00d019a 0x129c2ad4699860a 0x226c320830d08aa)))) (q (q (q (w 0x18140b144a790de 0x1a8e0e182ec8ab7 0x241231bc6370b3d 0x104c48a46bb89aa) (w 0x140c20a85088dcf 0xf6c2fb81628def 0x13b411a88c88bef 0x181422b46fb89ce)) (q (w 0x1bfe199857a88af 0x4a42ac887308a9 0x24aa381c32b08c6 0x11fc284470788c6) (w 0x15be2b785548f0f 0x3c00980091151 0x229e1fa85048f27 0x7c449848a9852e))) (q (q (w 0xa5c1fa87869193 0x233614b82ea8f0f 0xeda48ac6410aad 0x16742a943f987f2) (w 0x245648a859e8b3b 0x160e25f83b50b05 0x1c72491c8c50ab1 0xda24afc7210a6e)) (q (w 0x13342754983901e 0x261e01481a4930b 0x18924c4c2971071 0x894312c4c50b62) (w 0xdd411882949317 0xcec1bb498d86f2 0x236431d498f850a 0x236623184f909ea)))))) (q (q (q (q (q (w 0x114a4c8c50b0a95 0x25924c9c12708c6 0xb542b54995819e 0x1e4e38d8792932f) (w 0xfea4ccc1851115 0xed422848f791ee 0x11bc238839c9337 0x189e2bd8626933b)) (q (w 0xda2488c4171221 0x188c262499f8316 0x47c1fa8452898b 0x268614783768c47) (w 0xbaa4d1c3a709cd 0xff428049a5854a 0x1474281451b8a36 0x26a617e81ae934f))) (q (q (w 0x3a4d5c19306ed 0xa3c1bc49ad8696 0x11f24d8c193135f 0x26d62ab89b390c2) (w 0x21961b4886508f9 0x140a4dbc8ab0231 0x257429749b98a16 0x266619189989377)) (q (w 0x159a4dec3a910ad 0x4e418c44fb89f6 0x13ee27d895a937f 0x85248cc4631231) (w 0x81426f4215819e 0xc624adc4bb0966 0xba24e0c33b040a 0x11fc4dc49c3855e)))) (q (q (q (w 0x27162bd86349373 0x16de2d485b703f5 0x15924e3c28f09d5 0xa3432949c989aa) (w 0x2736219854a9397 0xe724e7c4990739 0xe724e8c4450882 0x152a225c44d0896)) (q (w 0x22fc2b549d38a5a 0xc941b449d589a2 0x2766192836a93af 0x15a24edc5230a91) (w 0xada4eec5230686 0xc5a4efc3190196 0x15aa4f0c3410542 0x46a4f1c4d106ae))) (q (q (w 0xfdc1fc49e5806e 0xfe6192888a87ef 0x251c22284230db1 0x14642a546d992be) (w 0x13ac143865293cf 0x126c3c9865387ca 0x27a64f383e30e3e 0x27a439184991289)) (q (w 0x1c8e4a3895f0db2 0x1532463c8c70aad 0x1c6436c89470e46 0x194e26c86528db3) (w 0x1402391c42505d5 0x251638984810846 0x27a64a3854512be 0x974388818b07f1))))) (q (q (q (q (w 0x1c6c389892f050a 0x272c27647118866 0x1c3c388879307ca 0x257c21189771236) (w 0x1c7c29d870d0882 0x112433b871d07c6 0x1c4c240845f128e 0x1c6436c872513d2)) (q (w 0x251c28a89448cef 0x19de36c867712be 0xe7236cc54b128d 0x1e4c36c85170ca6) (w 0x1c7c24d849913ce 0x257c38d871307c6 0x15344a34653928e 0x194e38c86770ca6))) (q (q (w 0xc5a33bc0eb02c1 0x194c38b46d9855e 0x146415485048ca7 0x1c3e03b80a88e1b) (w 0xdca388c4d70acd 0xabc4b147138676 0x1c660f684a08e2f 0xef238dc22f0421)) (q (w 0x76a1dec8810be2 0x13442b345f18936 0x1c7e14384ea8e3b 0xb444b54725899a) (w 0x25162868556925f 0x15ea4a3c39508e9 0x68a135c26b04da 0x974271426d857a)))) (q (q (q (w 0x257e2a48373092a 0x18ce2d886330a25 0xdd2481c3cf1205 0x2714289496b867e) (w 0xb2c2058632938b 0x15642a983e90597 0x145c28049cb87da 0xb2c2a949e987fa)) (q (w 0xabc17542cb8ab2 0x26f4488839c93d7 0xaac28249118992 0x27b614b8502937b) (w 0xc324f7c4110805 0xa5c174486d90da 0x194e329871493e3 0x15a238ac5230a95))) (q (q (w 0x3ac48e49f38a46 0x156e2ad892a93eb 0x14b24fbc25d06e5 0x114a4fcc5490832) (w 0x3240d249fb8252 0x117c1fc40c9805a 0x2506236894087f3 0x27f619a846d1115)) (q (w 0x1d024ffc3e50ca9 0x162c06b4a0185fe 0xbfc43240d78ada 0x10d4414458b887a) (w 0x4ac09785789053 0xda416385569407 0x9842ba4a05865e 0x214c4ec457584be)))))))) (q (q (q (q (q (q (q (w 0x4c42bb4853864a 0x11844cc4a07825a 0xc7c17b83689333 0x97c13081ae9413) (w 0x4c00786dc9417 0xbf42bd4a0d8e6e 0x2846230893a941f 0x1402506c0091419)) (q (w 0x962208c4190822 0x9d412b4a138132 0x285e1668568942b 0x18b612c862d04b5) (w 0x21ae23e886b08a1 0x12ec25a83d10785 0x1cde39b8a0c9433 0x1cda506c34b06e9))) (q (q (w 0x57a50dc34f0696 0x24d250ec15b0182 0x287e05981ef075a 0xe72510c1e903b9) (w 0x14642814a238752 0x32c18a4a258552 0x8c42754a278632 0x28ae1ea89049453)) (q (w 0x55c0ac823700f9 0x230609488c0945b 0x13aa517c12702c5 0x60c34a4a3184fe) (w 0x28d613a84ea9467 0xd8a51bc5c3048d 0x6a251cc231059a 0xb4415a4a3b818e)))) (q (q (q (w 0x198251ec5090a02 0x8744674a3f87ce 0x69c0d2825a9483 0x12ec38d84b29487) (w 0x6dc15c82ea8e37 0x233a522c2ed03b6 0x11d20e3c1cd038e 0x15a42b38a4787aa)) (q (w 0x142c2b784e29493 0x15be2a6854b092a 0x1c4a525c8b90fcd 0x161c0364a4d850a) (w 0x8e426f4a4f8ae6 0x291401482ec94a3 0x295613289d894a7 0xc244f8c1c313e1))) (q (q (w 0x295e2e18581048a 0x233a52cc1cb0f95 0x1522034c06900d6 0xc4415a406b9446) (w 0x159c1e782cd0972 0x1aa25cc4cf0aca 0x140406784b9070a 0x292c20885150a06)) (q (w 0x1ae28a854b0a7a 0xf4625a83d10975 0x12e63b483e30ec9 0x1eb43e783e50cd1) (w 0x22c04a864e899f 0x1b14043865c919f 0xf8c3b44a23919e 0x1cbc29d87a894b7))))) (q (q (q (q (w 0x1ccc29d87ca94bb 0xfc41f1865c94bf 0x298e51f87a294c3 0x299639e853b0fdd) (w 0x297453283e314bd 0x29a61f1877294cf 0x1dbc535c53b0e51 0x296652c873294db)) (q (w 0x2994530ca61147d 0x12e43b94a6f94ba 0x1b040bd86588973 0xf8c3644a718ed2) (w 0x1cba53ac6c514e7 0xf8c3f74a778a76 0x1a9253dc7cb14f3 0x1d2c53ec6c5024a))) (q (q (w 0x1b4409286b294ff 0x11b423e4a818eb2 0x2a16075881c9507 0x29c253aca750da1) (w 0x2a1e0b480b3108a 0x2a2635e853b0d99 0x2a2e36883e30d89 0x138c1f182670ec9)) (q (w 0x12d45288318951b 0x2543604a5187a2 0x15dc2dc4a8f8eca 0x242f241f983f2) (w 0x22548c7e3001e 0x190a549c27704e2 0x1b8254ac27704e2 0x2a5e3a9800f0012)))) (q (q (q (w 0x240d381a504a9 0x17a254cc1c1001e 0x2a763758a9b87c6 0x1e9c54fc3e30fbd) (w 0x29ce53986d09543 0x95c12a805b130d 0x2a8e1f28656930f 0x4c54b4aa58e96)) (q (w 0x2a9e5138986952f 0xc6254cc0131531 0x2aa60fe8aa7954e 0x1b2c004800f0b91) (w 0x1b92555c6cb0026 0x1db4004800f0026 0x1da41f28764955b 0x8ac18b4aaf8cb2))) (q (q (w 0x23d42954ab18636 0x1d3c1f2874a91eb 0x135c51a4ab38cae 0x14a647a8528956b) (w 0x1ae2470c3e511c1 0x1baa47ac45f08c2 0x195a55bc01707ca 0x1a9255cc75907e2)) (q (w 0xf8c3df4abb87c6 0x19c255fc7a1157b 0x1a0a560c6b7087a 0x1a72561c7c3087a) (w 0x13a2562c74f08c2 0xf8c3344ac78992 0x2b2e0eb82ee9593 0x197a566c3e50ccd)))))) (q (q (q (q (q (w 0x19b2567c7a107ca 0x11b43e24ad187ca 0x1e82569c8f50d4e 0x20c44004ad587ca) (w 0x2b5e28a85669063 0x286256cc33906e9 0x142c4534adb8416 0x2b7651f87ce914f)) (q (w 0x2b543da4adf8f46 0x2b2432e4ae18cbe 0x2b22571c6611593 0x2b2656f88e191c2) (w 0x284a317cad30c5d 0x25c2e441d383a6 0xb412c4a138132 0xbb41748a3b004e))) (q (q (w 0x152c1d4897295a7 0x25cc2a64ae58a92 0x2b942968419072a 0x24c403083168833) (w 0x9524b9c2d105aa 0x85a573c22f046a 0x2aaa574c25900ba 0x120a575c287051a)) (q (w 0xe408a4aed89fa 0x2bc619f837295df 0x265e264899711cd 0x159a579c4a309dd) (w 0x1b4a57ac5230686 0x12045128af78a6e 0x2bd426486c30d9a 0x2bd61f2864e8903)))) (q (q (q (w 0x126c2764af98d8a 0x2bf624d854895f7 0x1b3257fc42905d9 0x2c0e3698b018a6e) (w 0x2bf65558afd0a2a 0x126c2a644818902 0x2c1438a8aaa960b 0x2bde4b68af6960f)) (q (w 0x1b2c57b84d513a1 0x266257bc6cd0d86 0x159c1a686c111a2 0x1b1c34a839d09aa) (w 0x1b2457b899d082e 0x126c24c85451556 0x120435f86cb0d86 0x2bf2240cb070866))) (q (q (w 0x1152240c48113b6 0xd542b44999876a 0x91c025830c95ef 0x12e0fb88230b9a) (w 0x1b1a57ec1f70955 0x18c0a04b0788be 0xd740dd835e9613 0xd7e11c8a2886bb)) (q (w 0xde2514c23909d5 0x33c15c4b0b84ee 0x133a586c2d109fe 0xb4417444cf87c6) (w 0x2c461d680ac961f 0xdca589c6150a11 0x95258ac27106a2 0xf8c368405d80ba))))) (q (q (q (q (w 0x2c665148360962f 0xbb417480c70571 0xfd430489fa9637 0x2c7e1f286c4963b) (w 0x2c861a7834b1555 0x962426c20d1099 0xf6403e405d80ba 0x5640af856b00aa)) (q (w 0xa2c1428aaa80fb 0x2c9629986cc9647 0x2c9e0f681e904b1 0xdd233bc16b0ced) (w 0x6343644b29867a 0x1cda422c8450c9e 0xe72595c28b050a 0xa2439b4b2d8a4a))) (q (q (w 0x36c08e4b2f8506 0xa5c28582d89663 0x51c185855701a2 0xcac2cb886f0c82) (w 0xb662258b3081a3 0x1372064c3850191 0x211453844dd891a 0x29c60c88a0c908b)) (q (w 0x240a599c1951295 0x4c32149038706 0x2b2e07f8aca8c87 0x23da4bdc8af12f5) (w 0x121c31948f786fe 0xef61be83bc8c67 0x2b920fcc1a103f1 0x6144fe4ae59172)))) (q (q (q (w 0x2cd60f482ec93fb 0x71a16cc1bf05b1 0x1404f41c7833e 0x1941e1409d813a) (w 0x190a04fc4b3096a 0xcac46c46438382 0x162e0c5858a91b3 0x2a5a27dc38509f5)) (q (w 0x14bc2814a978ea6 0xcd44634b378dee 0x2cee309847c9673 0x19ba59ec34d06e5) (w 0x2d063d98b3f87ca 0x2d0e32683e50d49 0x95402e822f042d 0x2d1e1da8702968b))) (q (q (w 0x2d2600880150dc9 0xbaa5a5c3e50cc9 0x123404f4b4d859a 0x12245a8c399169f) (w 0xae400381da96a7 0x122c24684e896ab 0x2d665a284ea96af 0x6c25adc02705d9)) (q (w 0xa941588aad03fe 0x2b941764b499692 0x95c11680ae96bb 0x12cc032821096bf) (w 0x75c0d24065896a 0x152416882ea96c3 0x12d41e884de96c7 0x3c0098a4296cb))))))) (q (q (q (q (q (q (w 0x9c413b81c11526 0x3c00985ec9527 0x2d9e3f385ed8012 0x13aa5b4c3b5095d) (w 0x31409d4b6b89ae 0x137626e84ea96db 0x1fa5b7c3ad0081 0x31418b407f87b2)) (q (w 0x196e32d8316818b 0x2dc619c81bb116e 0x2c7e3278b1f0d91 0x12ba5b9c0fb05d5) (w 0x135c2b5461d8c3a 0x2dde24e84ec96eb 0x1c4626b85290e21 0x270a5bcc22f0629))) (q (q (w 0x6aa5bdc71703ca 0x1224004800f0026 0x2dfe150864296fb 0x1c4a5c0c0130349) (w 0x16ac2eb4b8384e2 0x2e1613b83728baf 0x289c18c80630275 0xe0c1c7895a970f)) (q (w 0x4842bc495b870e 0x3a42bc4b898246 0x2e365bf8b709717 0x2dfa5c7c28104ad) (w 0x2e4618d8319068a 0x2e4e141828916fd 0xbaa5cac2af0629 0x2e5e15789c3005a)))) (q (q (q (w 0x7545cccb7f05d5 0x9ac2f74b9b805a 0x14a42b3426b87c2 0x2e7620b854a87c3) (w 0x12d25adc02916b5 0xbaa5cfcb65046a 0x10a42a64ba181fa 0x229c2ab4ba383d2)) (q (w 0x26d436448a788a6 0x15240b484330a16 0x2c9436a83790a9a 0x1a5418e86c708c6) (w 0x79419f86d7067a 0xcec19c8aab03d2 0x11f44308944974b 0x2e965d282e890c3))) (q (q (w 0x126c4fcc9f90a99 0x2ea607f82ec974f 0x2e94581c2af1605 0x14440d74ba59512) (w 0x2eb61a183169757 0x1a1c00780130ce9 0x15a2343c6870012 0x24306491f923e)) (q (w 0x1f6e3ed8013001e 0x289a5d7c1d105d9 0x240d34bb183fa 0x2df459b4bb38026) (w 0x3c00486ea976b 0x15225dbc7a70026 0x1ce25dcc56709ca 0x2ef639f8bbb8a6e))))) (q (q (q (q (w 0x1a9a5dfc5370f75 0x58c41d8bc1824a 0x2ee65dc83729787 0x69429c82e91655) (w 0x2454882850382 0x148c3218013001e 0x25845dc848f0a2a 0x2a425dcc373050a)) (q (w 0x2df432188970a72 0xd4429e8a4b0026 0x1cda5e2cbb9069a 0x240d28bc505d2) (w 0x292c00786430026 0xd341a881c10a7a 0x12342734bc59772 0x157c2774bc78916))) (q (q (w 0xa2c5dc849b0a92 0x14542a44bb9978a 0x1e8c1da87b4978b 0x2f060998bc09793) (w 0x1cda5e5c3b51239 0x14ec3f84bcd8a76 0x4c00486f2979f 0x6043254bd1801e)) (q (w 0x4cc34a41838306 0x49c34e4bd38252 0x5cc0bb866097ab 0x91c41b883a82e7) (w 0x2f66007801697af 0x17625e8c7c917a1 0x2f6e00780130012 0x14c43e84bdd8fb2)))) (q (q (q (w 0xdd25f0c7d317bf 0x4c5484be3869a 0x2f5e0438bd69523 0x1f0a5f2c5310d69) (w 0x2f5a5f3c7c10a62 0x1b4c5f4c1f702f6 0x5025f5c7f90cd6 0xf6a5f6c011002a)) (q (w 0x99c1b54bef812a 0xbc40ba836897e3 0x14ec07f873297e7 0xc2c02681fa97eb) (w 0xf6426f41fb8612 0x3d407c81a697ef 0x25cc06281a497f3 0xba4175802d05aa))) (q (q (w 0x2543d1402d85a2 0x2ff604a88b097f7 0x1f4a4aec2d112b9 0x14e429a87d10a32) (w 0x3006302899297ff 0x5640aa807908e5 0x25745ff87329807 0x994043881c92bb)) (q (w 0x144c2da863497ff 0x2732289c2c1053e 0x16d62ab847d0a16 0x151e247848b0a8d) (w 0x9a647f82690ee5 0x2bc05581eb0525 0xa4e13e83768157 0xe1c1c2839112f5)))))) (q (q (q (q (q (w 0x23fe15785048c6b 0x1152602c28306ed 0x21c0b1486d90da 0x7dc5eb4c078266) (w 0x302617f899e97af 0x17ba37fc32f0dfd 0x18ca605c46908ca 0x142c4f64c0d8816)) (q (w 0x303e21a85b093db 0x11a423283e30775 0x190448083ed08be 0x5821ddc36b0bba) (w 0x83412b43ed81ca 0xac44b2850888cb 0x19142a18b3a88d3 0x2192322c557118e))) (q (q (w 0x150632285410a7e 0x1282322c12f0ad9 0x132c275486589d6 0x13162d484c492cb) (w 0xe722d4c4cd1469 0xe9447b4a358072 0x245e0f889169677 0x229e320889b114d)) (q (w 0x3046186887102cd 0x179a609c0ef0ad9 0x2d400d8c15874a 0x155c1e58047081e) (w 0x51c0b1816108fa 0x15fc309863f0292 0xc2c2e985cd0b32 0x6e195812508da)))) (q (q (q (w 0x2252207c27d1355 0xeb427649ab859a 0x306621a85ee982f 0x45c089802311a5) (w 0x181449548d385a6 0x152c1d484a09837 0x28860148a20983b 0x307e12a802903b9)) (q (w 0x27ea5bbcb770739 0x112c2a64c2188c2 0xc2a611c4d50936 0x244c30b4c25824a) (w 0x309e2bd89549227 0xc2a614c5150ad1 0x2052615c36905ba 0xf541ce4c2d812a))) (q (q (w 0x13ba617c4eb117a 0x26e42aa4a1f943e 0x4ac32249b995fa 0x304e0768c128c8b) (w 0x7d40e481c50cfd 0x117c2ab41c583e6 0x30c626484ea83e7 0x30ba619c0cf0569)) (q (w 0x20dc1234c2f882e 0x117c09988a6986b 0x173461bc133027e 0x25e261cc5db0bba) (w 0xa042754c3b876a 0x30fe4348978987b 0x31061148235096d 0x12fc02583bb0959))))) (q (q (q (q (w 0xdac2ed861903ee 0x273a025c32504ce 0xeee27584ed09b2 0xc2226cc6a30491) (w 0xb0431289cf83ee 0xf242058633035a 0x173432085590aae 0xfe42ed85dd074a)) (q (w 0x6b622f832506d6 0xb062ee86411245 0x9b2621c2a512c5 0x2f61868309017a) (w 0x155c1ef83dd1819 0x2b92136c47d140a 0x39440d497592ea 0x311603b80ae981b))) (q (q (w 0x106657282d10831 0x173440d89890615 0x4cc1b585db101a 0x26a64d4836c9313) (w 0x1c62569c05d15a5 0x1c662d98bc50752 0x2f1461483a91339 0x148c60e4c478b66)) (q (w 0x7b442b49db93b6 0x269e15289a6983b 0x11f2263c627098d 0x10cc2d946278a86) (w 0x312e12e8c309893 0x20ea626c2cd05d1 0xed44794c4f812a 0x31460e88b1a91e7)))) (q (q (q (w 0x5940e180e505d9 0x210c2e7830c98a7 0x234c17345cf83ee 0x293a173c2cd036e) (w 0x3a41e68049044e 0x524186855901ce 0x166c2c086411266 0xcac30b86110b4e)) (q (w 0x9fc4b14049824a 0x1ad428686b8844f 0x1d0c1798368879b 0x117c3e148d38ef2) (w 0x8c08c4a4f9012 0x237e13288de98ab 0xbb40f881c30485 0xc7408f80e50632))) (q (q (w 0x169c1b5816302ca 0x994121c5e30b86 0x2c0eb8ad298af 0x26fe10489be98b3) (w 0xd8a62dc1391721 0x317618b831b0456 0x16462b985910269 0x20de0b288370495)) (q (w 0xc6c0e180e503e2 0x282a62fc2e905d6 0x8bc18c4c618aee 0x14dc3f94c638472) (w 0x143c02380d68fe7 0x231c0a481470a22 0x24842ee8597066a 0x1cdc24d873c808f))))))))) (q (q (q (q (q (q (q (q (w 0x167c32085b481af 0xcda287c80d0c1e 0x21c42f43378bae 0x46428b88aa8a23) (w 0x134c25b45b58a96 0x175e1f187f689a7 0x92a632c28d15f5 0xeea633c1c3009a)) (q (w 0x8142694c69850e 0x1446132851098d7 0x2bea636c2d10a95 0x8a44864c6f8516) (w 0x25cc007490d8e26 0x1ebc1f2866a98e3 0x2096093882498e7 0x2b5263ac3eb0bcd))) (q (q (w 0x128256ac47d08be 0x31e61148c778776 0x31ee0fe827304ad 0x31f640183e30f65) (w 0x19e263fc09704ad 0x19f2500c8d51402 0x59217ac8d505ea 0x74412c48d5812a)) (q (w 0x3c5d94c8184f2 0x31c08c4bb38382 0x16cc29082b71156 0x190c38a80370a96) (w 0x462641c5470e2a 0x3c09d4c85806e 0xa1c5b54c878026 0xd1c1a18bd09913)))) (q (q (q (w 0x323616f82489917 0x15c42c648c39186 0xa3432140f181e2 0x13243fd4571850e) (w 0x1324333458d9002 0xd1c5bc46698cd2 0xd0c016856696f3 0x20962308824991f)) (q (w 0x31d2648c2670f9d 0x11f409884350872 0x3b4406861302c6 0x2ffc2ed85e101de) (w 0x15025ffc08711be 0xfa42f34c75866a 0x6ec11789de9927 0x196e32d831493bf))) (q (q (w 0x325624d828d09d1 0x12d2548c7e31521 0x2c5a64bcb7d1766 0x13ac4704c998902) (w 0x99404588149937 0x327e24d84e6993b 0x3252650c34716e9 0xf8c4004c239846)) (q (w 0x329629b85e49947 0x3c653c1a505d1 0x11d44104ca98012 0x317a655c3990736) (w 0x14dc3e54c5f812a 0xc52657c7d1195b 0x105429684ff18f2 0xfc00580250862))))) (q (q (q (q (w 0x6d40dd8119075a 0x11242a58859037a 0x3e455b86f2804b 0x4e409b814d004a) (w 0x31da012c19b068a 0x145c0088039014e 0x289c15b813b0b6a 0x6f40da81bb062a)) (q (w 0xe8a0a6c54b031e 0x85405084311622 0x8a4116813b000e 0x11240c7814d00c2) (w 0x99c2b7414d90b2 0x1d9435287ad066a 0xed42fb42158f66 0x1cbc29c87ae8a5b))) (q (q (w 0x46406080e28adf 0x38a2dac3950072 0x85255bc0c1083e 0x1ecc3d587ad097e) (w 0x8e42da8864842b 0x21640da814d0462 0x5360dd818f0892 0x2543b9833510bd)) (q (w 0xf8c40186d10d66 0x128410a8b1104ba 0x194c15b851718d2 0x152c0de81b50376) (w 0x222411880ac842b 0x44038805b042a 0x39407a810d0276 0x11240c78169029a)))) (q (q (q (w 0xb840b0410d90b2 0x1a9419a88c70a1e 0x1ecc362872f0eca 0xadc27e84ba829b) (w 0x85618a8a27170e 0x16d408c80a710c9 0x3d40c781b50376 0x22fc11c80630276)) (q (w 0x63c55b8205042a 0x2542ad45b58376 0x1ed43d186a90f9a 0x152c2da810d0d92) (w 0x5a4317844910b2 0x194c012818f023e 0x19bc22f865e804b 0x8bc64d8a5e821b))) (q (q (w 0x941a283190452 0x49c0a6455b8336 0x5363d086c50d4a 0x200c2dac3350a1d) (w 0x1b443598095145e 0x22aa55bc3e30f7e 0x2adc53448ab883e 0x5a40a6871f156f)) (q (w 0x11242a5850b0ca6 0x2454517471f831e 0x1e8c3548095066a 0x1f5436487690f6a) (w 0x11242a5850b0e3e 0x63c32981690c5e 0x96012855b18c6 0x4322adcb070dad)))))) (q (q (q (q (q (w 0xb8c124471f87ca 0x200a171c5db1046 0x1efa48ac6b3066a 0x1992583c6b3024e) (w 0xf94588c6550a76 0x297c63bca5d18d3 0x152c285814c98f3 0xe8c218414d8892)) (q (w 0x1c07a80cd1963 0x190c62e4cb38276 0x12646388cb3125e 0x21642a58ab70936) (w 0x18bc0a684490a8e 0x9463c818f14be 0x2ffa012c65302d2 0x1e9432e845f05e6))) (q (q (w 0x1d943d8877b0dd2 0x1e843d986c50e5e 0x24be29a866c829b 0x53455bc9ff07ca) (w 0x179a0a6c1691126 0x48409180ef07ba 0x10e4406816302ca 0x24844a085db086a)) (q (w 0x24407680468243 0x176c406816302c2 0x1a9417981271242 0x1d943d8877b0dd2) (w 0x1e843d986c50e5e 0x1a9c1798120808f 0x1f0c3db86ed0efe 0x176c307826c8243)))) (q (q (q (w 0x14e42cf880d0c82 0x1e6435b8335145e 0x2540908535012a 0x1a6c63a87408243) (w 0xf7441441218242 0x97c1308439865a 0xdb446983df08fa 0x28bc40685db0c1e)) (q (w 0x1f143a186b905e6 0x1e743f487091012 0x1a52090c0950242 0x179e36b86d518ea) (w 0x18bc02388910242 0x5340c78893008f 0x194c0b48103004a 0x48641785da804b))) (q (q (w 0x53622485b30add 0x134410282150acd 0x3d40608c84842b 0xc5418b813b1766) (w 0x112438a8c831112 0x58c2308c1a8183 0x2c1c3df87f7012a 0x28ba2b7c6b30da2)) (q (w 0x1fa6230879d9836 0x32242b7c3e30add 0x1c5465580c1042a 0x14e43ff42158892) (w 0x321c18d48298e7a 0xf8c414482f9766 0x20bc42c849b1053 0x8541a38c830b66))))) (q (q (q (q (w 0x11246558715029a 0x20ca0a6c18f02d2 0x32243e78267191a 0x16fc39987c90182) (w 0x58c40685db0b46 0x3242060c6c9115a 0xc74645836b1846 0x176c3c287c90182)) (q (w 0x1b244568163101a 0x1da43d186c9012a 0x3060c78169029a 0x3062090c12106d9) (w 0x11f45c4814d87ba 0x2034309816307be 0x17ba10ac5db0bc2 0x11f2233c46b08ce))) (q (q (w 0x10e423e414d829a 0x97c130836907be 0x203409085db0c1e 0x20040b1846105e6) (w 0x2c1c3df86fd0fba 0x254359873d0f22 0x11ae29a86b68873 0xa3412388c916cd)) (q (w 0x1634618856704ba 0x226c2df892b0ff6 0x1184517859f0b46 0x234e64480950f86) (w 0x234a490c3df08cd 0x234e329846b0a6a 0x159c146851d0e6d 0x24ac39d84c91862)))) (q (q (q (w 0x14c42cf873f1136 0x1a6c3a08461145e 0x10e464488d30e62 0x2214329809507c6) (w 0xbcc4c144399122 0x1cf4583880102c6 0x97c1ef8c2685e7 0xdac23e82c5081a)) (q (w 0x176c307814706d2 0x77c2cf880d0b2e 0xb162308127145e 0x1c1435b87c316ce) (w 0x234e04a87990fca 0x1cc434d82c50e6d 0x14d439a86db0e56 0x2244442809511a6))) (q (q (w 0x10e418e83470686 0x30443c88930ca6 0x194c0128c79031e 0x31540ed402582d2) (w 0xbb40f4844901ba 0x10c2060c85901f6 0x30420180dd9096 0x66c15782ed03d2)) (q (w 0x2dcc22480fb10b2 0x76a060c0251176 0x7a445581190066 0x3ec42c854b05da) (w 0x3040c78b730892 0xf7c0a640c1804a 0xbf4121857b0c2e 0xc7419683310242))))))) (q (q (q (q (q (q (w 0x74124414d812a 0x217c2ed82151046 0x53604a814d06d6 0x48417e857b1241) (w 0x25418e832d0662 0x742bc8466842b 0x9241ef80b70246 0x176c406882302c6)) (q (w 0x25410a836b10be 0xc742a18120842b 0x315c30b8ad50a82 0x1b143d9826508be) (w 0x288c3d8865d0f42 0x90c30b8626858b 0xc742a08b408487 0x10e651182430242))) (q (q (w 0x7c42a1c1c30495 0xabc5ca84790b76 0x189e298866a8b77 0x150418e83670b76) (w 0x3ec21c82650cde 0x2bd438f86531446 0xb1632982c515a2 0x1f4c21cc5330f95)) (q (w 0x2dca162c2c50b77 0x14c43d7871f855e 0x2b443e9484b8f62 0x90e121812091a7) (w 0x1c7c12182650c4d 0xe8a121c6531446 0x14ac2188395005e 0xbb4150862911d6)))) (q (q (q (w 0x11642b480fb16e6 0x2bd41a4871f0486 0x1c7c5ef42439096 0xb1442588d30486) (w 0x66c060802502d2 0x169c5174243955e 0x1a9463a87b2858b 0x18bc3d187b10a57)) (q (w 0x155c27a826c8c4f 0x19042ed860f1326 0x28bc2cf880d1136 0x20243e186b7066a) (w 0x9b631787990fa6 0x18a62a0833517c9 0x2f7c3148531100d 0x18bc04a826d0e3e))) (q (q (w 0x9b42f386c884db 0x2d9a136c62f0c4e 0x13ac6478287051a 0x24ac1f188010b1a) (w 0x1184517859f1136 0x1e6c3e987c30d6e 0xbb22f3c653012a 0xbac5bf86279166)) (q (w 0x1efc6558c890c53 0x1a9c0a6825d04ce 0x22ce3db86ed0efe 0x1ffc3fc8c4b0299) (w 0xf8c38087950fc2 0x167c44d85311256 0x22cc04a8be5145e 0x1efc6508628829b))))) (q (q (q (q (w 0x1a9c10a825d04ce 0x11643db86ed0efe 0x3ec655871f029a 0x8542308be4842b) (w 0x2f7c38f80fb029a 0x53632985e70e3e 0x1c4210ac28d0c4d 0x8545cc81bb068e)) (q (w 0x1b2438f83e30da2 0x9b4655884b029a 0x3ec060865302d2 0x536121818f004a) (w 0x1ddc29889eb0ee9 0x9406080fb029a 0x306618873a804b 0xcb419881e110fd))) (q (q (w 0x17841b5836d0492 0x20e4499414d8b82 0x1fd210ac50f052e 0xd5c5ba42438a1e) (w 0xcb6225871484db 0xc2a148c1ed0521 0xcc61b485c5057a 0x260408785f10a99)) (q (w 0x230a087c2eb05d2 0x168c40685bf0bb6 0x1e8432e883d04ca 0x17166348a230e5e) (w 0xbb458681e901b9 0x3ec5b988590a96 0x37632984490b8a 0x197446f880f1079)))) (q (q (q (w 0x288c39787b10f42 0x179e49786548b8b 0x13622e2cab70b89 0x994314c5a30b7e) (w 0x288c3d0865d107a 0x21bc1928c368e23 0x12f447986689097 0x23f4425866f09d6)) (q (w 0x19ac26c825d04ce 0x168c30d85bf0a62 0x197c3368c4f0b3e 0x171407d871107ca) (w 0x288c0b48aa501ba 0xbb206ec0250ca6 0x70c52c85c581f6 0x9942d185bf0492))) (q (q (w 0x1e8c3da8661189e 0x5a451180dd0e9e 0x1d5206ec0250ca6 0x30c43af46698a76) (w 0x19a40a6825d0b6a 0x1d4436f81030a7a 0x283a2daca2f0afe 0xdb41b5821d0586)) (q (w 0x1d7c618825d048e 0x1d7421a89190bde 0xf741ef87590b6a 0x24ac23e83e30eae) (w 0x226c2df85db0c1e 0x28bc2cf85a3101a 0x1d3434e8095158a 0x1b7c3a387510e96)))))) (q (q (q (q (q (w 0xdac120830c886b 0x3052120c5e10ba6 0x11f420680b50796 0x184c0a381491036) (w 0x118412085990afe 0x1e8453e86a50646 0x2343bd86e90f4a 0x2cea05ac091012a)) (q (w 0x101405f83cb09f2 0x30840a4830b08fa 0x29f4352832308c2 0x462120c7a50f42) (w 0x103645585f10066 0x1cc407d8b7305da 0x21642a587bb0a76 0x112412083e30f7e))) (q (q (w 0x21bc44d880d0c1e 0x2d45e1859f0b2e 0x1a6c29d86ae8b33 0xb7439a81a28b6b) (w 0x97c13082bf09f2 0xda41858147017e 0xc8c2308c2106d6 0x226c43785970b6a)) (q (w 0x68e40685db0b3e 0x10c401c80330745 0x152c4558b0d0232 0x4cc0d180fb16e6) (w 0x2d45e184490b32 0xf7403641a38ca6 0x119c183814903ea 0x282c2bd82970b12)))) (q (q (q (w 0x97c13082f916e6 0x14d41b583690e62 0x1a9c1ef8323024a 0x1e843db86ed0efe) (w 0x167c43785970f86 0x2d45e1880d0bb6 0x21bc2cb82408293 0x2034307859f1136)) (q (w 0x1a6a0fac0b51786 0xb74060424188d6 0xc2c49582f304ba 0x11841f1836b06d2) (w 0x21bc02382410646 0x20342ed859f1136 0x303a023cbc30266 0xf7c4bc847d0766))) (q (q (w 0x117422d85b08183 0xda2060c3df0182 0x30450582f9063e 0x1a8435586970d6e) (w 0xc2c14b8b72857f 0x136415f832305e7 0x4cc0fa804701f6 0x176c30781a30292)) (q (w 0x2034437889b0b7e 0x2d45e1859f0b46 0x194c0b48103086a 0x3740c780a3004a) (w 0xb745b98732808f 0x176c185829706d2 0xc8c2cf880d10de 0x1ed435488ad189e))))) (q (q (q (q (w 0x63c023874f0f46 0x94329816901ba 0x1b4205acb1f008f 0x152c5b982ed081a) (w 0x2a2407d83e310b2 0x1b5206ec6c50892 0x63c06e8149964a 0x11e02386c9016a)) (q (w 0x10fc05ac5330edd 0xf7c202838b0c02 0x11843b0876b08fa 0x118461089790766) (w 0x183c557818f0d3e 0x20ec2cf880d1136 0x1b043b28a8f0ece 0x194c02387690e8a))) (q (q (w 0x960818169004a 0x28ba023c73510fd 0x1b6c34d814d0afe 0x262a06ec17d0e6a) (w 0x5362a985570792 0x68e18a8b791765 0x220c0d189df0c85 0x31120d1c56b1852)) (q (w 0xaa432d41f5850e 0xbe65bf8962857f 0x4ea183ca0b1351 0x24521c5c005000e) (w 0x12d21d9c3691066 0x2eb21e4cc63040a 0x20ba206c00f16fe 0x80c5db44358c86)))) (q (q (q (w 0x11ae4f087a71722 0x55200bc3e5002d 0x13661a28319045a 0x2f620d1c9dd0345) (w 0x190a27cc0090026 0x1c0a0459785a2 0x2cb42a54599800a 0xb6422580390be3)) (q (w 0x55460180790722 0x112c57742d981b6 0x36450e8471133a 0x112e03b8357037a) (w 0xa46275829109cd 0x15342d981e91635 0x1aae3218ca88d2f 0x15da388c1a9194d))) (q (q (w 0x11aa3a8c2ed18ce 0x8c45586eb0272 0x22ec42c854b03d2 0xbb4175811b022e) (w 0x11240128a5d01f6 0xb7c1708bfc88d7 0xdb4171881c85bf 0xb7e04a817d05be)) (q (w 0x12f408f893f0631 0x36c2a981630e6e 0x1cf408b86410afe 0xf8c07285bd0b82) (w 0x77c5fe82490a16 0x48402381e10a96 0x40c18e832f0666 0x25416f86db02fa)))))))) (q (q (q (q (q (q (q (w 0xf7c1db83da8243 0x124c0e6812d0816 0x1ce40b182490aae 0x203441185f50c82) (w 0xdac44585db0bba 0x1cc406e845f0242 0x40c16f87350db6 0x376329809502fa)) (q (w 0x1d0c090c5b31779 0x37422482df039b 0x1eea06ec6530892 0x3182171c7310a76) (w 0x1312199c7d70f12 0x17bc16584051336 0x183c23e83dd07be 0x167c406889b0c82))) (q (q (w 0x4c460943b788be 0x15d41db816502c6 0x1f7437e87910dfe 0x97c133809502fa) (w 0xb2a262c32f04c2 0x13ac25e87d70f12 0x183c23e83dd07be 0x20be2cf880d0c82)) (q (w 0x3bc09886f50665 0x20bc0b2816301da 0x5f429d8539098a 0xcbc04a845f04ba) (w 0x1cd45dd83b681db 0x35a077c72b0db6 0xed439d84ed040a 0x92c2e085f907b6)))) (q (q (q (w 0xb6400e801f03e2 0x58c08f8a070632 0x1bfc50580ef02ca 0x1cac34d873d0caa) (w 0xcbc07687350db6 0x9740be831d066a 0x984132825f04ce 0x231a00fc0950a9e)) (q (w 0x90c0b282e11322 0x153c04a817d0a76 0xe141c0843081db 0x145c0b283bb01ca) (w 0x143c15d873f01ae 0x11c29b88590a96 0x1cf416083690e72 0x117c00f80ed0db6))) (q (q (w 0x11242a3817d0206 0x97c133825d012a 0x1c545ed401f84c2 0x13b4631849b0fea) (w 0x1fd2076c54709d6 0x11541da87ed1862 0x68a077c59f1136 0x68e27687f50936)) (q (w 0x1164077811f01d9 0x112429d87ef0346 0x1fba0d1c449039a 0x3b6224853b01da) (w 0x542258c2317b5 0x145439f82b70a6e 0x195434d87150a96 0xc5c07687430e7a))))) (q (q (q (q (w 0x58c51780e5023e 0x11242a381a302ca 0x1fc2076c653012a 0x14ec29c87f50b66) (w 0x1d0c1a380d68347 0x21642a582d50346 0xb8c00f80ed0892 0x994133825d02fa)) (q (w 0x194c012846b01ba 0x46c0f4863c803f 0x3ec06bc2ed10b2 0x94224801f01bb) (w 0x2012076c841003f 0x73638f81a38fe6 0x3b2078c01d01e1 0x1eba00fc01f039a))) (q (q (w 0x14cc3d440ed8a62 0x90e29a8730839b 0x3c215bc83f003d 0x58c1248131025a) (w 0x217c2ed880d1046 0x14cc3f840f186d6 0xb6638f82c18a62 0x67e0d0819f0495)) (q (w 0x7e00f82d9056d 0x1f0c22480dd05c5 0x21bc2ed8c2a81bb 0x1fd215bc59f101a) (w 0xb6629d8755064a 0xb6616c89290e4d 0x30a422c80ef0fdd 0x4cc62787f10a9e)))) (q (q (q (w 0x14e412e82670eaa 0x5f432982df0a76 0xb6409082d9063a 0x7c06e8a5d0892) (w 0x313a077c841004a 0x14ec3aa8133056e 0x11a090c17d0ca6 0x176c1858369057a)) (q (w 0x9842cf880d10de 0x3c40998c4f04be 0x25436d872b0e4e 0x5f408180ef0242) (w 0x9400f80dd14ba 0xd5c56b40478ca6 0x112406b40ef89a2 0xa945b940d781f6))) (q (q (w 0x17b406d81168243 0x1aea15bc7e713ca 0x2dac15b8443088e 0xc8c19286b71012) (w 0xcc43cd87e701f6 0x99413088010cda 0x176c12e826704be 0x167c406862910de)) (q (w 0x1ec40998c4f012a 0xb6c07d80d70eba 0x9408180dd008e 0x11e00f817d0ca6) (w 0xc1a06ec5350e4d 0x1cd436d872b0182 0x226c2ed860f0a6a 0xc8418f859f101a)))))) (q (q (q (q (q (w 0x5f443b80dd189e 0xaf450540dd8486 0x183c18583690182 0x2034437889b0bb6) (w 0x3c40998c4f0b3e 0x1cd436d872b0e4e 0x37443b80950a6a 0x194c081817d0486)) (q (w 0x3c61ef8c0a81bb 0x282a15bc5330ea9 0x183c2cf889b0182 0x3060be8c4f101a) (w 0xaf61bd837d0bed 0x1f5c15e819f0181 0x168c31485bf0a66 0xc7c0e68095189e))) (q (q (w 0x3ec0be82b70266 0x7c02380dd108e 0x21bc17940c18ca6 0x4cc0e68c4f0b3e) (w 0x194c42380c1056e 0x7c02380dd02fa 0x22244c081a6803f 0xb1c2aa4047862a)) (q (w 0xc244f8824a8183 0x67e00f8a5e81bb 0x940cf80d70b75 0xf8c3ac401f803e) (w 0x11541fb8452833f 0xaf622f87f4856f 0xb1e00880150bb1 0xb663d584bf0f59)))) (q (q (q (w 0x17aa16fc3e30d65 0xb8600780090026 0x2cc058805300fd 0x67c3a5405389d6) (w 0x2400985e880ff 0x614352419f801e 0x79e0f3863c85e7 0xc1e3fe845f0f79)) (q (w 0xcbe1ad823702ad 0xcc625a822b00c9 0xcce2808c330a05 0x1eba1bdc6150a01) (w 0x1454572437d87c6 0x2a2406b8148876f 0x15aa00fc01f004a 0xcc404f84b3079e))) (q (q (w 0x112e11c84b487ef 0xf9427582870cb1 0x29b2262c4d708d7 0x14642a445e9803e) (w 0x17e629987768bdb 0x18a63b785370ee9 0x17e42f4802501ad 0x1dda00fc01f0ede)) (q (w 0x5c434f4025816a 0x35e0fb896e816b 0x20922f4c4610d3d 0x296c3b945f982e2) (w 0xf8c26287728c7b 0x1aee230892a898b 0x18760fb861d12f1 0x1b9236dc8730aa5))))) (q (q (q (q (w 0xa24470471f8272 0xa7614e866a8e57 0x2eca39ac19511c1 0x1fce0f687398452) (w 0x2eea417c5390bc9 0x2f3c39f483f8a72 0x4940b14877907e 0x1eaa455c17110ff)) (q (w 0xb1430548b3959a 0x22ee35d8171058b 0x113419981b70941 0x2ee42d98515178a) (w 0x7c43b86151082 0x1b14603865c889b 0x1ac404a88aa9187 0x22ae3ab87ab0d9e))) (q (q (w 0x1a9c04a81711785 0x231e3a687a10d8e 0x234e1a8834d16f9 0x2d9a46fc28311c1) (w 0xa2c46948eb8a6a 0x1f0a47ec37506f2 0x5ec32642438486 0xd345b3491582e2)) (q (w 0x190c32d491986a2 0xafc490c28b050a 0x220c57882bf850a 0x6544708929867e) (w 0x7c226887712d6 0x14641668502889b 0x24fe29d8bda925f 0xa14145892f1656)))) (q (q (q (w 0x22e41bc83750c2a 0xb3416a8502925f 0x1adc46087c292d7 0x1d743fd88c19012) (w 0x10b4211811692df 0x21dc49788409307 0x23043ae492f803e 0xd8430a896a9183)) (q (w 0xa2c49f873692d7 0x25ac1b985a50a32 0xdca4b5c8b90322 0x25ac4c5c2851452) (w 0x7c497844d10ee 0x264e51788c692d7 0x14d429f85d50e4d 0x1904307896f08fa))) (q (q (w 0x264c2cf880d10de 0x2d045a1888508da 0x6440ca8a2312d6 0x194c00f892f02d2) (w 0x3c54d45d5889a 0x1cac5db80130012 0xde453882311172 0x24be00f85d506ea)) (q (w 0xd844b5c5190b49 0xde41188877125e 0x24be226801f06ea 0x25be53f83e31501) (w 0x1cac1a788eb1435 0x23ae1bc8a7106ea 0x266e16989830a09 0xdd41b082cd05aa))))))) (q (q (q (q (q (q (w 0x23ac47083790506 0x175443b801f125e 0x20ec36b48eb889a 0x1cd4475492f8ebe) (w 0x1bea2eac01f0baa 0x2484475c3990916 0x6fc19c82be9353 0x3c00b8bb6857f)) (q (w 0xa3c15f80130012 0x263c45c83790516 0xafc1bc4017803e 0x277e3218bb493bb) (w 0x2df459b88eb0c85 0x277400b83790516 0xdca00bc01f131e 0x10d215fc339057e))) (q (q (w 0x27765ab8afb0e26 0x27c63a185351011 0x27760c889dd1081 0xafc4ee836f1351) (w 0x113443b801f002e 0x2a7c5db40178baa 0x21640f68434857f 0x22e44a983750676)) (q (w 0x277a4d4c37915b2 0x2b643958bb7153e 0x175400b89a906f2 0x237c00f8877089a) (w 0x1cd400b801f06f2 0x1b2200bc01f002e 0xc742e7844d824a 0x29c404583750d52)))) (q (q (q (w 0xa141478bd10cc2 0x1d3c1bc825d0516 0x19fc1dc80508bab 0xa6c13181c900d2) (w 0x91c1258221064e 0x21bc2df830d061e 0x4940b1859f0b46 0x1aa433086c91446)) (q (w 0x1f1c0b48191032a 0x7dc3d187830de2 0xdd4166899a80a3 0x2f42034c01f12ba) (w 0x1a4531894b0506 0x1442ea87cf06f2 0x21dc329801f0e9e 0x5c39987cd0f46))) (q (q (w 0x263c4338bd080a3 0x252c531406995b2 0x28fa110c01f0393 0x2f4419d83770506) (w 0x2b6403487cf0442 0x14400b87a3003e 0x21dc4948ade80d3 0x1a40ca801700a2)) (q (w 0xb143834051803e 0x288c02887d50f6a 0x6440ca86a90d92 0x1e8c3e6806902d2) (w 0x5e329801f002e 0x2dcc028ccab0c85 0xd445f189590516 0x1ab2034c37906ea))))) (q (q (q (q (w 0x3cc55586ab024a 0xc34184829705d6 0x25455540f38382 0x3cc2e885bf048e) (w 0x2edc3ed8a9703ee 0xd4418e8be312b2 0x3ce1bc825d06ea 0x3cc110c94b11c1)) (q (w 0x4c355406980d2 0x26dc5b942638382 0x3ec313429b81f6 0xdcc1a8834d04c6) (w 0xb1600b801f16ae 0x105c20989710365 0xf0423a80670722 0x15a42b383d50102))) (q (q (w 0x4f417682a305a2 0x2dcc02880fb16e6 0xdbc142828b0426 0x65404e8959058a) (w 0x7c329801700d2 0x5c034819511c2 0xa52028c01f0ca6 0x26ba033c1b70376)) (q (w 0xb3458c4069832a 0xdcc0c8805116e6 0x20600f801706f2 0x6ce48a8a330c9d) (w 0x288c0d988b115f1 0x313417381c301ca 0x29c412e865306de 0x14403488eb04c6)))) (q (q (q (w 0x5c040828b050a 0xb442d24213803e 0x2fac3ad410f821e 0x16f443788c10a62) (w 0xbb45f381c30492 0x22cc08780fb0242 0x84c1ba86531446 0xa2c475826314e2)) (q (w 0x1a4040825d050a 0x206028801f002e 0x29c4087c2bf04c5 0xde41ba82311296) (w 0x5c45fe4213832a 0xafe3d586cf0d62 0xb163a580950d7d 0x16f4437896f0619))) (q (q (w 0x91616281f7048a 0x25bc2e781670d7d 0x91412485c10afe 0x70c5a680e5057e) (w 0x9741098361189a 0xdd41bc831d0462 0x7c00b8653032a 0xbb2028c08100a2)) (q (w 0x7dc06e416783ca 0x168c2df859f10de 0x20402888e081bb 0x2484150865a80a3) (w 0xcfc5788883050a 0x84e0f485c48103 0xdcc276833904c6 0x98a122c8eb0e26)))))) (q (q (q (q (q (w 0xa141458b7f16e2 0x5c04088eb048a 0x43a040c051003e 0x252c56c83750676) (w 0x14dc3f6410f832a 0x20408788e0848b 0x14600f801700a2 0x16fc18e89f71085)) (q (w 0x25fa040c5a301ba 0x64435486c9024a 0x1134354410f82d2 0xa2c2e78bd114e2) (w 0xde418e823104ba 0x22c040810f06ea 0x2f42045c0690cc2 0xdcc27683390426))) (q (q (w 0x2e345e842138e26 0x1d3c10982850516 0x1f2400f86530116 0x374087408b8f9a) (w 0x65418e86611446 0x3763d1837906e6 0x26e42aa84f30fa1 0x12fc310864715fa)) (q (w 0xc7416687d514ae 0xa0c1ba8bd101e6 0x9740fb81951296 0x298c3e6874f01ba) (w 0x1e8c04587cf003e 0x3760288653002e 0x7c1bc819514c5 0xa0c56c8bd081e7)))) (q (q (q (w 0x3cc51f81951296 0x1e8c04587cf01ba 0x5e00f801700a2 0xfda028c48d0661) (w 0x24fa045c4c911fa 0x286c5be8331091a 0x376145823114e2 0x21bc32b829d0ca9)) (q (w 0x264c093859f07ca 0x141457a82410486 0x6cc18e85a51306 0xd8416982cd05aa) (w 0x194c0348a2301ba 0x5c04583790462 0x22e52e801f06ea 0xc3418581c50491))) (q (q (w 0x167c2d1886f0b7e 0x1aa40b6812512fe 0x2f4433086c914e2 0x1e0c3d187330e9e) (w 0x288c04587c70de2 0xc7432980690516 0xde412e83750462 0xccc4174069803e)) (q (w 0x157c0048013001e 0x2cbc4698331091a 0xd341bc82311296 0x5c470801f06ea) (w 0x7243e7408b80d2 0x8c41a6808b17a2 0x7c034837906ea 0x2d942468bb28117))))) (q (q (q (q (w 0x3761108b7d0662 0xb4c4c185051051 0x3741ba82d5059a 0xde41ba8231002e) (w 0x1a60458069003e 0x2972045c1711265 0x120a034ca5f00d2 0xa142b38b7d0a3a)) (q (w 0xfdc618836f0516 0x143c2f340dd8992 0x2d0c5a083e50656 0x18bc5448aa31786) (w 0x194c511816914ba 0x1a40c8819501ba 0x1a7206ec01f002e 0x43e5e180f39326))) (q (q (w 0x1a40ca80dd11c1 0x19ba034ca5f003e 0x3763d9880307ce 0x7162b383cf11c9) (w 0xddc5ab833d0869 0xa3c4a58ad9131e 0x6441bb41c9832a 0x31bc4204213867a)) (q (w 0xdcc19c84350443 0x84e5ab87130426 0x25cc24c8cb3062d 0x2164224833905a2) (w 0x22e44a984350b4a 0xa76109828b050a 0x10cc51b861708f9 0xe4c062803f0232)))) (q (q (q (w 0xc5c1c584750276 0xb5c168816903e2 0x257449889730a4e 0xdd44418c9708b2) (w 0xcfc264856b0ace 0xa2c1428a2304ba 0x1a44a981c90426 0x31600f80170ca6)) (q (w 0xafe5be8b510869 0x17f41fd42d38672 0x53444080010a1a 0x114c23e8405077a) (w 0x226c320860f126e 0xfac1f7859f101a 0x19743d08a2f024e 0x1e943d887b30d4a))) (q (q (w 0x288c57c8ab70ef6 0xdd40b4862f1126 0x254c14e80c505a6 0xa2c14284e1094a) (w 0x5c03481c90426 0x2eca000c01f0ca6 0x3165be8a1916a2 0x2f445b28a9f1765)) (q (w 0xce419d8bb716fa 0x2e1c62041c9867e 0x65414a8213840a 0x254c0e4837506e6) (w 0x4034801f002e 0x1a45998ac880d3 0x98a000c01f0002 0x190a034cb57130a)))))))))) (q (q (w 0x8c4028cb7d00a2 0x1aa2034c2cd00d2 0x1a44b1416d82da 0x258a034c0170002) (w 0xb3402841c9859a 0x400b823116e6 0x65403488e080a3 0x2b7c00f805106f2)) (q (w 0x1441bc819500d2 0x165c2b34051803e 0x1afa034c4c91956 0x24bc5a189930c76) (w 0x1704437857f118e 0x288c1248a230b7a 0x53b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12215238809),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,15704899737),(13,20771215915279992755492794126762762269),(15,12886327449),(18,16644571200),(22,1103488573884522677),(29,7822338328240803946633),(35,7158183480145871257746),(36,480499473145944359174848778923432426545168),(37,20771479611373918284407259527203119136),(40,851282595832725657),(41,72844274660402460846334088),(46,96768768655499),(47,129207784038539),(50,8707921672960638042284),(51,1080963428250927248),(52,626470506329850690298002604188),(53,9335174031210683580598),(62,626464157735231702525732356240),(63,131953878376506),(64,86747548824779654812786702),(69,10551974491763392094230),(78,11678122127),(79,129758144512204),(85,594269253716565678909459382412),(90,7084252339176946802719),(94,52174511276858908223245567086349860904),(96,14020088505350335438901),(98,1058444880022667402),(100,116009685147786),(104,8458230324886023307713366859161626),(107,94904624852840169098043423),(110,138554572406908),(118,16241336398),(119,9335174031210683146397),(120,123315045737123898500702274),(121,5801229707490677797266632867045390),(123,100617059246215),(134,1134986277444886544),(135,708157923277670623500828925966),(144,133602945179801),(158,12483526811),(159,1414228693312036890),(164,2031646),(166,63140865388219903370051416335550316610),(179,100617193595030),(182,702614320642777105),(185,79167052046361),(193,684626314707345437),(207,8855464075063215849584),(209,16644980856),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,11419319741546961422224856298497859665496098856992),(215,14905419600110310195234),(216,873793445264703622),(217,85771571437601),(224,107214464712872),(226,9335115472318752063644),(227,2089335797133173826439968242941962),(228,851280947035095208),(230,991310),(231,10847144912192706764806),(233,792729753027223687),(236,100067236446375),(237,95668787273862),(238,100066833784966),(243,11678310537),(249,14020088509750865256508),(250,8892109854235006476430),(252,163425616307353245215308726278),(253,777516413555760094553181634604),(264,837765199746654346),(265,8670816494189651796124),(266,338951646079199678191701676521015765884957),(267,1053944578930204810),(272,132504104648873),(275,8892199938873347154088),(288,136351656935452),(289,16644489306),(290,15704416362),(305,1026921332435419304),(308,8855301942176215605295),(309,18777373889420107560892317077718048802),(310,1139543211641249949),(328,8892393598604857933968),(329,869298093920878737),(333,7969948303579313021064),(334,41874454781691946372607105678841266208),(335,11289920813158069854226),(346,837769598330101906),(347,57491443542417847953778846112267059206),(348,1089973376486105234),(350,1134963187700703323),(351,8670811986741398143132),(352,1982585),(354,102258474082319),(355,13087326310),(357,517249969341432039186687935647780430217282),(364,1080992561818869838),(367,1080949678986092572),(368,8412526040113757782044),(369,1491034),(377,702614873418768417),(378,1116998270905163831),(380,8412557571358866112680),(387,1135035756072149085),(406,76473745596106880903979161),(407,41875144472763757057525538908229812372),(408,8707921672960839467182),(409,9003105606937009897652),(411,2515266397298923014271456770277404),(430,1135012671898730652),(431,16174784685),(445,134156727959762),(446,133048558297185),(453,10470252679),(465,13423403142),(473,792357796324418850233786949664),(475,1139547611231813799),(477,75264524628591470422917293),(479,12175328519691929477130),(481,13691871370),(484,1058470169796780186),(486,9298248970029465772060),(488,129207784546474),(496,9335169527061367193780),(502,1288112508703596570),(507,9335115480016876945582),(508,309514329630174497402702397472),(509,1522279351851835410),(513,133055135768722),(518,626466575550026989830371754123),(519,869298093920854161),(520,133605831155925),(524,76171514204273411884474535),(538,8412557569709464420508),(540,991328),(545,1026940025743884441),(549,1058470169930997930),(555,1292583126337929242),(562,1058442681200525451),(563,123314123386407213708361757),(564,133605830877331),(565,72846488359770441405554752),(571,16913244316),(572,1094477526070509718),(576,1139547611097038878),(577,1982691),(587,136347026006112),(591,136905573867689),(592,131957033337000),(593,136355079848104),(595,8458074324795364698291946002014234),(604,16107700288),(610,9334917287539754262592),(611,2515296122368525333366585419956258),(615,131951059804239),(617,1058458625931321514),(620,6899861494274374975636),(621,1080994218401956012),(622,9298244509317503254700),(623,1135039063399170220),(636,8412526040113757683728),(637,76473524271223836979593404),(647,86749614598901636551639072),(648,19647258389713345988182033),(649,36272091640008663909163026),(653,139104530219221),(660,9150688575525389566132),(661,623968932371345594671308480544),(662,264946674384368444856428871694),(663,1135043461982617780),(672,37783396411922745173442592),(673,1360178899841269774),(675,16711983320),(685,138544975421470),(694,14351864145614343323654),(695,72544182955719120038256672),(696,8892357563211104788625),(697,14647012050793696149510),(698,117269494144196338226946082),(699,14942159955973048975366),(700,15089733908562725388294),(701,15089887040847405711394),(702,3481969),(703,3514655),(704,3547451),(705,309519165923766794971811274812),(706,14499591230488700059682),(708,3318029),(709,4464548965583463874585),(710,9335169524304802873450),(711,3449113),(712,1825580289944514897476308764278790),(716,12483518599),(717,3547421),(718,1292601820317581404),(722,16712106137),(723,3547423),(724,132506923163821),(725,14794739135668052885538),(726,14499591248083033849922),(727,3186983),(728,14942313105852063088706),(729,139104933011672),(730,12215091228),(731,2150183021712667094620374800023562),(733,2031712),(735,3481903),(737,3547439),(740,80273610948638),(742,3383611),(743,32340979549718945017839630),(747,1080992560543703119),(748,80273610948710),(751,19647258394225192422604814),(753,3547457),(754,1089951383434608754),(756,7084252339178893434944),(757,702641815480746012),(758,136905507012789),(759,15052993570294320398402),(760,75264044959197960802418869),(762,3383631),(763,23879015370781403396653070),(764,3579078226246335963158),(769,1085497268139204777),(770,2842911),(772,3514715),(774,1053922586415644778),(777,3514721),(778,1917155),(780,3383659),(781,3416427),(782,264948790484262715057731133471),(785,1558361479949549659),(786,2271899778577775247328590166507564),(787,1085468127322775702),(788,16241918016),(790,8633913992245169733770),(791,16912711773),(792,136355885326525),(793,297140974714950986839901093940),(794,138555110088899),(795,1292566082363998234),(796,76171477306278366303322312),(797,11585118278274758623261),(798,131954280882240),(800,3416445),(801,1026919683100868776),(802,117570471193471488694116358),(804,11585037196439035699226),(808,132505983885488),(809,1425454),(820,12482723895),(826,684627416971264024),(827,10551785325185745502233),(835,810742502202212376),(843,76473745542053789032677545),(844,109411771653769707727052827),(849,12282150951),(861,104576031436796394391986205),(876,1094478076094898330),(877,1562817797959811164),(878,819735405792378934),(880,837749804301860922),(882,864771402066083904),(883,133605831188693),(885,80273610948686),(887,80273610948698),(889,80273610948704),(891,133605831123122),(893,1135039612953886924),(895,123617277192009961460531234),(897,4612172457219889520669),(901,1135006073687965820),(902,1121529911972421813),(903,53199119357155448965939336),(904,873798942822842502),(905,106115422879917),(906,139104932790453),(907,1094477526070575272),(908,1139547611231813809),(909,8670987639222433071242),(910,1139544861915447469),(911,58035339130936131205513280),(913,119311173083314),(914,132506923147409),(918,792729753295634571),(923,819754099772031030),(924,1026919682966642856),(936,551307616480813550813920455142348834324486),(963,133597307232307),(969,810743601982406702),(974,264946977058585738679398146062),(1005,1053941280395296874),(1012,264948488215860256965866528782),(1017,1049464069583937707),(1029,16644964472),(1030,3383583),(1031,2629919),(1032,1445673074652561430),(1033,136349643227225),(1034,19647258394225192691040270),(1035,1292568831210160160),(1036,1117024659184681049),(1037,10551947470165694996502),(1038,19647110820264355939139598),(1039,103366643826715),(1040,16980418780),(1041,3383599),(1042,29319808829410534100279318),(1043,131951059845217),(1045,15839617219),(1046,1058448728514674830),(1048,1117024658647875681),(1049,11806425149669892284448),(1050,1080949679992873053),(1051,14206428078128464511811598),(1052,12282380311),(1053,10551947470165694996494),(1054,86441775180659589822799886),(1055,1491059),(1056,2031798),(1057,11142315338119512449038),(1058,12886081569),(1059,991322),(1060,109962371203209),(1061,1032515439619671655611617468447),(1062,1062978716488294539),(1063,1364608281359892494),(1064,10551974489564368805902),(1065,37781330205425513064038426),(1066,725165861937872960),(1067,139104396075240),(1068,16712007833),(1069,1139547611231568050),(1070,1139543212648317130),(1071,19647258394216945615552526),(1072,309521584070576447957808676896),(1073,3121473),(1074,1062977618587287720),(1075,132504104542368),(1076,3383643),(1077,29319845736440270149992480),(1078,27808651491857247890653210),(1079,3416379),(1080,2580767),(1081,3121499),(1082,1134987379708313724),(1083,1982646),(1084,16644489294),(1085,869298093920985248),(1086,1121529912374952103),(1087,10551803340134145040398),(1088,14315123807345938333762),(1089,16980418748),(1090,16644489246),(1091,106115422896301),(1092,103366643826827),(1093,29319845722916825407553568),(1094,1062978718233223343),(1095,136355683762240),(1096,136352328237120),(1097,16644489312),(1098,132504104698031),(1099,1139547611231699122),(1100,2892111),(1101,3416411),(1102,9298028305192797995054),(1103,1085473625686253728),(1104,1134992872366907451),(1105,837755299443515453),(1106,8929061886975671803965),(1107,1032515441575152628765896966170),(1108,134156726722611),(1109,86446830016427781773860911),(1110,85768349671451),(1111,16309330130),(1114,869295345141883022),(1115,869297544702107818),(1116,2040037),(1117,32342344752912628957028366),(1118,132505715417264),(1119,129206173802669),(1121,86443509174609665346363424),(1122,16174678125),(1123,10552375365460971700271),(1124,134702725242923),(1125,19647258443766438262210586),(1126,12282150963),(1127,79170139185167),(1128,16175169585),(1130,10551893420373096783894),(1131,76169447916702588443394204),(1132,4612203982417885093917),(1133,129207784136843),(1134,79172421296206),(1136,16107307105),(1137,1139543212648317098),(1139,1139544862318485724),(1140,16107307086),(1142,3481963),(1143,103915594293390),(1144,1139544860908855477),(1145,109411771653779054783848495),(1146,1134992874514653275),(1147,34458075586179676921987090),(1148,1139544860908855483),(1149,1044940678478299200),(1151,1099011913835569335),(1152,14020088508102268911676),(1153,1026942225639629000),(1154,1117025214578589896),(1155,16711876713),(1156,136903694622889),(1157,1094477526070542490),(1158,106115422855322),(1159,12953428128),(1160,76473450479740094625972418),(1161,1589803657770450970),(1162,702640713216827423),(1163,869290945081884715),(1164,9335169500120178032760),(1165,1094498968359362743),(1166,27808651491856696322809878),(1167,139104597278893),(1168,4888640139334331138165801559138478),(1169,14020610960294868123708),(1170,13356005721448725102666),(1171,106115489833113),(1173,104576031414278396255133725),(1174,9298244509318241878237),(1175,86447494099196842124509198),(1177,10551803340134145040406),(1178,60452784991338113027678348),(1180,1562802403186245664),(1181,29319845736440270149648410),(1182,1099011914909311159),(1184,37782510927659966457446429),(1185,309517654397557380915957006361),(1186,14020088512500852293692),(1187,121509726724252),(1188,12987052816778924392473),(1189,106114214789265),(1190,97318457368710),(1191,139101174235293),(1192,1873550777474809888),(1193,106115422724249),(1194,123314123386402266375848002),(1195,5903647236803349586055),(1197,1135039063264878779),(1198,134702322532448),(1199,111230362982079015997546604),(1200,132504104698025),(1201,100617260744872),(1202,132506923409584),(1203,1121529913046130869),(1204,121198982830940527811690562),(1205,136905506594969),(1206,1139547611231781084),(1210,114857140422894207132991548),(1211,1121529911972389045),(1212,12765561280205473407007),(1213,9298276039463033012434),(1214,851278747542053002),(1215,10551893412126692425745),(1216,12282380423),(1217,116009215402132),(1218,132506923172013),(1219,7158129430352400441490),(1220,453113559839192391425502478367),(1221,16174817453),(1222,8855306445777454497936),(1224,16711876725),(1226,14161469587),(1227,1139543212648267957),(1228,12765628834750780792858),(1230,9335079443521531822237),(1231,11806353092076122865689),(1232,1085473625686147217),(1233,132506990485703),(1234,133602945179798),(1235,1139544311555612853),(1237,1085473625216540847),(1238,68915893012521213693763723),(1239,132504104468625),(1240,132504104444049),(1241,1715924790516842528),(1242,37783211944482009621430304),(1245,76171477324280667164786862),(1246,1099011913835520147),(1247,846779546028187787),(1248,1058452027854921882),(1249,133603213631654),(1250,2434178864865468816020628893401122),(1251,132506990420113),(1252,1139544862318362829),(1253,517249969341432040698140394104442390782018),(1254,16712106073),(1255,11585037196439035723823),(1256,1121521666105114818),(1257,9298280542512233480372),(1258,1139539913106604205),(1259,11806479192865622130720),(1260,11806479192865622065184),(1261,1139547611030003880),(1263,76171477315282263801692328),(1264,842273747780214938),(1265,1139539913106366621),(1266,7969754636150751019153),(1267,136905506881717),(1268,136905506963669),(1269,133603213631638),(1270,133605830336563),(1271,133055471313042),(1272,138555109589116),(1273,1139547609687883957),(1274,227808473021290068920909422617),(1276,1135044011537268916),(1277,12765561280206010277917),(1278,4612122915974116933661),(1279,819734303528837174),(1280,1116992773347090489),(1281,123615100291544634567647238),(1282,114859759342597481028821024),(1283,122407096840658888262115334),(1284,11806208973589042167833),(1285,122105197422654854925770786),(1286,106115020095645),(1288,29319808829438021958082586),(1289,788210208870621214),(1290,1085463729074946190),(1291,1139544860908757171),(1292,129207784259722),(1293,7121294492848293650486),(1294,8117414157133615882380),(1295,72846488287705704233574540),(1296,128105319817359),(1297,9664061455),(1298,1121529913046163637),(1299,103366643761299),(1300,132503836164269),(1301,9150670553429292196040),(1302,544755278406032920444406988938),(1303,10551947455322220896270),(1304,132506990420143),(1306,68916594056362102688456841),(1307,1950085030084952078),(1308,9298023808193931911324),(1309,873796744135131270),(1310,8966135548799832473746),(1312,16616688737389691836617105506075492358),(1313,7158124910807975280774),(1314,73146875099734884410867846),(1315,130306960687260),(1316,1139544860371943580),(1317,1876088),(1318,132504104689837),(1319,1135043453593067613),(1320,76171182131347188388020378),(1321,73146875099734884410867855),(1322,96718677547955175890878481),(1326,1491022),(1327,1491040),(1328,9664602191),(1330,16107618416),(1331,1966262),(1332,1080969470195392576),(1333,105565330923584),(1334,12886392896),(1335,16107618448),(1336,106115020071065),(1337,16106774558),(1338,1966110),(1339,12214657102),(1340,131948241231951),(1341,16106963023),(1342,85767141941275),(1343,102265051004955),(1344,1080966175620202523),(1345,12987070831177165439005),(1346,160949132097932079029763121166),(1347,7084342434813826048031),(1348,1490974),(1349,16106922014),(1350,111228259463236327041671215),(1351,105557411618831),(1352,1089970077414260850),(1353,8412584591307564245134),(1354,564559297937638673671957897362),(1355,837768498281513018),(1356,8412526042313250930856),(1358,1080944184179867745),(1360,16108003425),(1361,837748702038319162),(1362,102264245854266),(1363,7158183480145401471146),(1364,7158183480145401471149),(1365,98967590600734),(1366,864790096045736000),(1368,102816283992218),(1369,12483428410),(1370,139104395583661),(1372,1080966174814773306),(1373,85769491062812),(1374,131947905630287),(1375,16106922074),(1376,9150287705671201398812),(1377,1116976276981891161),(1378,837755298839748666),(1379,1139543212648366256),(1380,1966224),(1381,100617260753031),(1383,9664471130),(1384,1116971880478941263),(1385,873798944836411558),(1386,12987070831177165438993),(1387,1139547611231781052),(1388,106115422920864),(1389,1058470169796796554),(1390,131951059796047),(1391,16107307104),(1392,1179738),(1393,16107307024),(1394,136905574187175),(1395,130303873360038),(1396,70729023428980979902275750),(1397,1085466478122246174),(1398,16443531443),(1399,65289410570967669760229521),(1400,139101174456496),(1401,9150670557825929183400),(1402,79171347406878),(1403,1139544860908757149),(1404,9664471070),(1405,136905372336297),(1407,14564122790),(1408,942110),(1409,102816619585566),(1410,136905372663977),(1412,111612913737874),(1413,106114617516192),(1414,134704335896755),(1415,134702456807590),(1416,12214992912),(1417,133606367969458),(1418,139101174358189),(1419,131947905540126),(1421,1089973376687440038),(1422,15828256725347812728861),(1423,1179678),(1424,869298643206905886),(1425,1085473625149415454),(1427,128104850071694),(1428,106115422748829),(1432,7969808679346547925128),(1433,106114214731921),(1434,128105386942614),(1435,9298276039463032750258),(1436,37783211921949165929889821),(1438,139101174407344),(1439,1134986279256858703),(1440,138548129792097),(1442,8744810635517526139046),(1443,37782916841612276182507549),(1444,4929100957977402469016370397888576),(1445,79171683098703),(1447,129207986045132),(1449,1925349),(1450,73146875086226835918618791),(1451,16175112368),(1452,8892384588107202551974),(1453,12282093703),(1454,1121530463741468822),(1455,6494042138999046414478),(1456,7158160955549590634634),(1457,1121523862846480534),(1458,9298240006267967209642),(1459,1116991675178483832),(1460,13355924648408021327914),(1461,139104395591853),(1462,85772310077578),(1463,1049431082355728518),(1464,70729281732942006387622062),(1465,12282380441),(1467,72846193301954303540723881),(1468,1139541010403442861),(1469,1094477526070599854),(1470,124806650757288),(1471,8412557571359201657000),(1472,564559297457987292910505246854),(1473,106115422871725),(1474,106115489980585),(1475,914334090999971996),(1477,1012654900665982928595003260938),(1479,1085463728873414798),(1480,68915671624569631903293594),(1481,68915893003520062491336849),(1482,1094478076094898346),(1483,133603213631623),(1485,8412557571358731853959),(1486,136905574031573),(1487,9298240006267967250602),(1488,12282380435),(1489,136900540424343),(1490,106115557187614),(1491,9298280542513910939817),(1492,12282282119),(1493,1000293335139089261252850286626),(1495,100617059377302),(1496,846779546028318867),(1497,1026919682631098536),(1499,98967590600782),(1500,139104932995265),(1503,942170),(1504,85765866643483),(1505,10552240204141474078734),(1506,139104933011688),(1507,1974501),(1508,7181434955),(1509,264946977058585753522872246294),(1510,819754099772031079),(1512,98967590600800),(1513,85768014356507),(1514,6862891406993494630427),(1515,264946673646399610962649014289),(1518,98967590600806),(1520,16644980832),(1521,139101174407328),(1524,264948488215770193770485899281),(1526,13087752347),(1527,12322780866295170981919),(1528,11806425149670160719904),(1529,11806208974138932191257),(1530,83022188437600),(1531,1135039063398908045),(1532,873792346222944394),(1533,52779712503823),(1536,10588994098295986184221),(1538,869298093786661009),(1539,86441553675605619815735313),(1540,11806461196059701379097),(1541,123315045737123898500644930),(1542,10552217703737335218207),(1544,18136064199188363872485390),(1547,132504641470601),(1550,1139543212647915689),(1551,6715407572583371309199),(1554,11584825526706189361181),(1556,1139547611231649980),(1558,195614173465484308626752667679),(1559,8892357585753643434160),(1560,139104396075184),(1562,1292559484488859662),(1563,8458542304514273450104985848602655),(1564,794830952076878642830650073119),(1565,104576031414278396255363103),(1566,132506990272657),(1567,15237424986082553323551),(1568,129206173704365),(1569,1094475326913101992),(1571,76473745663674069454127261),(1572,139104933011545),(1574,103916131229862),(1575,86441553765684210439553055),(1576,8929061901823508865193),(1577,10552361790336296804366),(1580,100617126535303),(1581,68915671624569631903293579),(1583,463044889616714080114094374943),(1585,130304678666394),(1586,136905372278929),(1588,100065222598735),(1589,1058458625931436205),(1590,136903694655667),(1591,136905372475561),(1593,133050571571297),(1594,37783396411922745173213213),(1595,12214992993),(1596,1491088),(1597,842269349196734606),(1598,138554572243041),(1599,792729753094332555),(1600,824254950418817166),(1609,18777373921608059592012752877174996998),(1610,1121528814205477009),(1611,8707921674059747000488),(1612,9335173992168758566942),(1613,129754184417377),(1614,23878683284360327426474001),(1615,136905372827817),(1617,1117024657037074511),(1618,1089951383434608743),(1619,7158160957197448724614),(1621,16980418716),(1622,942176),(1623,1982560),(1624,972892981655945350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968144,get4 s1968144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa419586371785 0x1d3c36488ad0faa 0x1a214eca23053a 0x7142b54069850a) (w 0x1a414a82351882 0xbb414b81c3053a 0x5c32980fb16e6 0xdd40ca8169124e)) (q (w 0x4028837304ba 0xc444b14051803e 0x98c5be848d096a 0xafa034c3390676) (w 0xdcc5b982a10426 0x5c028895300d2 0x2b22028c01f0002 0x6441bc80698516))) (q (q (w 0x30c456441c59666 0x5c0e283611666 0x1440db81b5003e 0x7c0288b3300d2) (w 0x7140348372838b 0x1a600f80511666 0xdcc18884ed16c9 0x7940f4848315e2)) (q (w 0x3ec5b982ed055e 0x40288069036a 0x3012000c01f002e 0xd3413140178676) (w 0x222409d401f86a2 0xcac10a4051862e 0x1acc3ac80698036 0x200c37e87dd0f22)))) (q (q (q (w 0x1bb43bf8068838b 0x1d3435387c50f6e 0x84e4378c3680d3 0x856346818b0ee5) (w 0xa760be81770cf9 0xafe0be818b0ce5 0x1a0c33d8c4f0ce5 0x14d440042d38d02)) (q (w 0x2437742e78e7a 0xdd2193c013001e 0x209435b436f82d2 0x1b40a243b98f86) (w 0x17fc1fd83890812 0x2342b980030b0e 0x22245b682ea828b 0xdd40cb8b93062e))) (q (q (w 0x5c4338438986e6 0x60434a43bd82ee 0x65a1dec3bd0ce6 0xf061ba8373051e) (w 0x67a1f5c88304c5 0xa145b5419f8fbe 0x1a0421e87b087df 0x113640c83e30813)) (q (w 0x166c5178c070289 0x11f449d86170b4e 0x118429880e701d2 0x2edc3d08219104a) (w 0x1dec35287b114fe 0x20d20a2c74b0dd2 0x2034307847d07c6 0x1a02279c095021e))))) (q (q (q (q (w 0x51611f8001028a 0x20943d780e51349 0x1a943d887a10a62 0xa24131844d09e6) (w 0xdcc1c481970506 0x8fc00083c106ea 0x7343d844f39956 0x18542168500839b)) (q (w 0x157c0f482ed1636 0xa2c27584ed1862 0x183c23e83e3106a 0x73404a810f101a) (w 0x13cc00f834d067e 0x10f4345410f9956 0xa2c2758c310b1a 0x2543f483e31032))) (q (q (w 0x43c56084091586 0x8fc00084f3003e 0x1104523410f9956 0x148c2a585690ace) (w 0x65c141828904c6 0x13ce655837506e6 0x14363d485370f5d 0x157c57683f70ade)) (q (w 0xbb40f48ae5178a 0x7c34b842905d6 0x2ee4279833f069a 0x8fc0008cab021e) (w 0x2c5a087c149003f 0x7c362810f1772 0x7e11f8001077a 0xc9a087c19311c1)))) (q (q (q (w 0x10f43ae43278f72 0x10241698c4f07ef 0xfbc47044f39586 0x149e0a7856a87df) (w 0x170c2d38c530491 0xfae1a983ea8aab 0x15a42b7c2d112c5 0x19b421e864a8ae7)) (q (w 0x161e23e840907ca 0xfac2c384590ae5 0x8fc00082951772 0xdd40c9861707de) (w 0x23821f5c35306e6 0x15541f583ef8516 0xdcc0c9825d1446 0xdbc00f835306ea))) (q (q (w 0x2bd21f5c01f06a6 0x7c1a983750326 0x23ea00fc3eb0d8a 0x20ec3a243eb87c6) (w 0x7c26287648ae7 0x27842b987668b1b 0x223a2b9c163023e 0x11642b485230a3a)) (q (w 0x1c543bb459788fa 0x165c2e2c433087a 0xd542b9880d0c1e 0x1b0414e8a8f0cfa) (w 0x174611f8001003e 0xa341f5849b0049 0xf8c1f287730cb2 0x16342e88aad0eca)))))) (q (q (q (q (q (w 0x28bc3b3458d803e 0x1dc409286488ba3 0xd0c3b989970e8a 0x165c1f18459063a) (w 0x183c2cf886f08fa 0x163434f85d1101a 0x8fc0008a8f053a 0x171400f86c10eca)) (q (w 0x8fc000801f0cfa 0xfac0f780528b2f 0xf943b98659051a 0x13142cb8aad07c6) (w 0x7c3b2858d0332 0x13e200fc23f0002 0x62432640538cc6 0xb820c1c1830ce2))) (q (q (w 0x2022170c6870302 0x5221f5c693087a 0x131630b85a7189e 0x3ce35f82c501e5) (w 0x3cc26281450d89 0x18bc23e86170b4e 0x13142d380f2828b 0x13cc0a444c58c2e)) (q (w 0xcac2ac86470b4e 0xfdc33d44f39582 0x12f44e3881887ef 0x1314279858707c6) (w 0x8fc00083f70812 0x18bc11f800107d6 0x185c2d388c689e7 0x4561862f08fa)))) (q (q (q (w 0x1c94401458d847e 0x15540a445978ffa 0x1d2a2e2c617119e 0x185c2d385c51186) (w 0x11f422f8b408b8b 0x161a2eac5c50ba3 0x17541f585c508be 0x2be22e2c23f0002)) (q (w 0x185c12e8a230aaa 0x89c16882628bab 0x23842a588b9050a 0x1754113c5d10866) (w 0x2b3a2eac25d0b8a 0x64c2ea83750326 0x17561b9837502d2 0x1d640cf80d10d65))) (q (q (w 0xf8c2cf88031502 0x179e31788c70f42 0x98a034c62f00d1 0x13cc2a3854b0ade) (w 0x23d411f847d0866 0x1ecc37480488bfb 0x185c2d38c4f0d4a 0x1a540688aaa8093)) (q (w 0x114c1bf80490dae 0x23d416980f317a6 0x21a430b85a70c22 0xa0c2f385fd0c1e) (w 0x17541e081970146 0x41ba837302d2 0xa241f74049847e 0x12602480a386e6))))) (q (q (q (q (w 0xdd40c9862f08f9 0x2b0c2a383888783 0x2b3c0c983c10866 0xdd4024823f0002) (w 0x161c22f83ea8783 0x42e8822707df 0x2a841c44227847e 0xf041138193051e)) (q (w 0xdd4024823f0002 0xfbc2e8422786e6 0x64c00083888783 0x2542aa438986ea) (w 0x8fc1c486cb0f4e 0x28da1c4c37304ba 0x2c8a1f7c8b703e2 0x6a22e8c25d0aaa))) (q (q (w 0x4e436181c31752 0x24342aa8249055a 0xfbc2e88295110e 0x41c48a23032e) (w 0x9741ba85c3047e 0x3b43d8438986e6 0x58c04a87a081db 0x89c1c4861687df)) (q (w 0x1261b780a30092 0x1a4051c4eb1515 0x12411c8231069e 0x24405c857880d3) (w 0x6c04585ef011a 0x1a9428784371076 0x1a04374877b0e96 0xf8c1f487b30f4a)))) (q (q (q (w 0xe942758a8b038a 0x23d411f800108fa 0xec445f88aa811b 0x2f4c186845503ee) (w 0x169c2c0886901e6 0x23d404686170c1e 0xd3c118823900d2 0x8fc45c81c904c6)) (q (w 0x11f2034c049063a 0x2362c688f509e6 0x3cc40d84c50d89 0x23430b858d0b4e) (w 0xd2c16682eb01ca 0x20ec193408d8092 0x25419887db0102 0x2df454b8bb7091a))) (q (q (w 0x24611f82631556 0xd3c2c684f30289 0x124034808d0122 0x10f443087e280d3) (w 0x1ab4525893d08da 0x1c2c3438b7d091e 0xce419e833b04c6 0xc7411f800100d2)) (q (w 0x14c454840698092 0xd3c0bb8686811b 0x1a41de834b1642 0x1a6024823f0002) (w 0x246144819306f1 0x1a40488c6f11c1 0x15242148b3481e7 0x7cc49741458a96))))))) (q (q (q (q (q (q (w 0x185c30885a70c82 0x1a40488ace838b 0x1d745038baa8393 0x20ec07486df0e8e) (w 0x2be4243816502c6 0xb4c22f85590446 0x7142d38641125e 0x17141e086170c22)) (q (w 0x40798a230392 0xcf40ef831d047e 0x3ce03480910092 0x7940f689c313f1) (w 0x31bc55e41c5836e 0x1ff20e4c0690f42 0x226c35c87b30d76 0x89e47a859f0a1e))) (q (q (w 0x58404a81270d49 0x2bb4528822702ca 0xba407283110626 0x153463781e905da) (w 0x2e9418e847d0866 0x1240da81b706c2 0x7240a280f311ea 0x254517422780d2)) (q (w 0xc4e35c87b305a7 0x18442d386410aae 0x51428582270c2e 0x2e9418e81c911ea) (w 0x6d40db80f306c2 0xfaa0a2c04900d2 0x1904307847d1246 0x317a0e4c59f101a)))) (q (q (q (w 0x251408f87c1055e 0x1f0c3d087c507de 0xee441283cc844f 0x7a417689c301ca) (w 0x155c2ac84bd0c06 0x18bc23e86110c82 0x184432082270626 0x6dc1b08ba508fa)) (q (w 0x1a414581c9036a 0xc740a280f30c5e 0xcc611f80010092 0x2b0c20482d31581) (w 0x414581c90662 0xd845d2831d047e 0x12403481b5036e 0x726079862f028a))) (q (q (w 0x11f2169c3e31031 0xabc4534331889a 0x3b635280ed024e 0x1adc17582af0799) (w 0x2540b28a2f01ca 0x89c189855701da 0x185c30885a70c82 0x431781c90662)) (q (w 0xd845d2831d047e 0x1a40da81b701e6 0x19ca024c1450092 0x192a076c17b0312) (w 0x3b6076864f02ee 0x1a402483bd0122 0x1ab2024c23f0002 0x1a617086870302))))) (q (q (q (q (w 0x1562079cc4d1635 0x1d9a0a2c7b305b2 0x183c23e818988be 0x1de45478573101a) (w 0x7c02486c1053a 0x152a0e4c23f0002 0x10cc21e87770ade 0x7c024867d0392)) (q (w 0xfb20e4c23f0002 0x49406882eb0b3e 0x1a7c236801b052e 0x1d8437187790392) (w 0x1b0414e87450ed6 0x8fc000801f0092 0x1dcc3928658844f 0x26641f1877107ca))) (q (q (w 0x117c627859f1136 0x1d143b387650266 0x4360829d0ef2 0xd7411342e1847e) (w 0x1241708aad0392 0x28bc34f41c9803e 0x152c3bb42278ae6 0x183c23e8433087a)) (q (w 0x1d9c5478227101a 0x19f43bc802d0312 0x124360829d0ec6 0xb611f8001003e) (w 0x26620c4c1890ef1 0xb860b182278c0a 0x1c946318771023e 0xf943b9865908d6)))) (q (q (q (w 0x1d9c3b28a8f07c6 0xa740168aad0312 0x12411f80010d82 0x382016c1c9003e) (w 0x6260aa815b083a 0x1dcc3bb8c650cb1 0x7261f1843d07ca 0x313c406860f08fa)) (q (w 0xa743b3876508be 0x433e87790d82 0x1243a2823f005a 0xabc3144313803e) (w 0x169c0b280e505d6 0x1d9c22f847d0c2e 0x1d9454781c90ef2 0x12433e86c1053a))) (q (q (w 0xb411f8001003e 0x292c321401f8626 0x1260c9890e805b 0x26820e4c3f10219) (w 0x24446b43138326 0xe2629987d886bb 0x2b521dcc64316ce 0xf0408687c51586)) (q (w 0x24bc3e2410d8b0e 0x1d7c09987c48783 0x1d54299875c879b 0x3f407f81aa87db) (w 0x10761b2801e87df 0x26b2235c34b06e5 0x230c3d044c5869e 0x6c35b44f38e96)))))) (q (q (q (q (q (w 0x1e6438287e51012 0x7dc3fe45558eba 0xb040d1456f8ebe 0x22e452682f88347) (w 0x15ce1508b7085f3 0x12841ca83a913a5 0xea64b182a113f2 0x1fba2c3c1b7174d)) (q (w 0x17163ff858d8a6e 0x2e02122c2450ff1 0x174600781c10012 0x25416281330f41) (w 0x14022eac16502c2 0x109628a85b3084a 0xdca2f3c3510e39 0x17f6174896303ca))) (q (q (w 0x2dfa301cac50e99 0x2bc417582ed03ca 0x329a314c33f1106 0x29c427c46378026) (w 0x13e60bd89150cc6 0x198a14ac2350529 0x49c3a6464987e2 0x58c5e1869d0c9b)) (q (w 0x1a4429986888cb7 0x1adc0b885548cc7 0x258c5aa8b1a8cff 0x1ab629b86888d57) (w 0x1b7e499881b0d4d 0x1c42371c84f048d 0x14cc3fa46e9841e 0x14cc3e147059012)))) (q (q (q (w 0x23cc35247078f76 0x227a38ec6a70d62 0x7bc5b7472b869e 0x1cd611d8bf683df) (w 0x161a134c23f04d1 0x121431245879772 0x5e60bc85108c4b 0x6a242c485098d)) (q (w 0x6f41dd401b82e2 0x106645c84188777 0x30ba263c1b70d2d 0xa1c1dd451196ae) (w 0x1d1e0c289408d2f 0x1fba374c95b0dd1 0x2eca3c8c8010a66 0x4a45084799845e))) (q (q (w 0x19e03383728f4f 0x14023ecc4bf0f99 0x7dc37147df870a 0xcec19c8a908fd3) (w 0x20661a58b669003 0xb4004800f0c6d 0x14f419c81c50382 0x2f720e0c2311172)) (q (w 0x305c01f41c58a66 0x19840b686c8807f 0x9fc1bc416d8366 0x117c23e46378ca6) (w 0x9dc1388818904b 0x21ea40cc37906ea 0x5ac3544829869e 0x18542b98b36905f))))) (q (q (q (q (w 0x3344c34573855e 0x213e1a78bd0906b 0x95a2aac5550fa5 0x22a44fd487b8402) (w 0x22262e688690616 0xdca447c1b718a1 0x2f7244fc34f04e2 0x3442cf48ab9052)) (q (w 0x22ce1958c249163 0x303245bc5310eb5 0x21c51748c18b4e 0x230e3a6869d0cae) (w 0x35a463c79909d5 0x10742dd40d7852e 0x19263248bd0919f 0x2a8a469cae904a9))) (q (q (w 0x2c5432148d7832a 0x230e46186be91bf 0xc52472c2ad1741 0x9365bf82e9049a) (w 0x2e82475c1d100b9 0x25c23248f38562 0x23d603b80b288cb 0x23ee14e82bf0d81)) (q (w 0x2c4056806f0331 0x243e299881291fb 0x245622f89b303e5 0x248e18c83470819) (w 0x103649182030819 0x5c434f81370e3d 0xc7440a471f8d82 0x248e18d831703e2)))) (q (q (q (w 0x24a606c818f0225 0x141205ac0b50d81 0x63c0aa492f87fa 0x17a62f487669263) (w 0x2d40c2817d0d29 0x1d940be86c4816b 0x1dbc0be86cc926f 0x17224a0c533127f)) (q (w 0x1c7c09b894582fa 0x2514372471f816a 0x3060608368928b 0x2e3a4a9c275064d) (w 0xc942a04959812e 0x23aa4b8c45f12df 0x74412a48eb84f6 0x29124c7c27b12e7))) (q (q (w 0xb4450b4993932a 0x1dbc4b787f4932f 0xeba4b7c3ed0a66 0x1eea01dc49d0076) (w 0x266e299896f057a 0x269606580cd0a11 0x6360c6818b0c95 0x192e36789990d89)) (q (w 0x2bac4d4c17d1559 0x4e438f49ad908a 0x1b9c239471f816a 0x1b2c0be876c9367) (w 0x12dc1d885f68d97 0x91c12481f10926 0x233418545f7812a 0xcd434e476d8ba6)))))))) (q (q (q (q (q (q (q (w 0x2a4c396800e936f 0x26e6070815c8e5b 0x18e24e3c4010a11 0xe8a245c6fb0916) (w 0x99c27143a7874e 0x1a94459874a8c73 0x3ac34546fb8d8a 0xebc0f5803c93a7)) (q (w 0x5451e403d89da 0x27a0f5c387070a 0xcac4f849dd8992 0xbd439449f78482) (w 0x1ecc4cc87c485eb 0x19a439349fb8ffa 0x17fc0f185aa940f 0x2764502821b090e))) (q (q (w 0xda42ab840707f6 0x1ef462787aa8437 0x214c2ed81f7101a 0x12fc5a343fb86d6) (w 0x1d9c3b887650ef2 0x1bba2d5c7730d3e 0x172430686eb1796 0x114a2ffc0e501fe)) (q (w 0x206c30288538266 0x1cac14784dc941f 0x2f244fa86c889bb 0x27d639987cd0d0a) (w 0x1eac3d08be90cb9 0x1b22508c7a30d8a 0x3b6076868502e6 0x5ce39d853b0fd9)))) (q (q (q (w 0x224249bc9370f45 0x1dc250bc89302fa 0x1d9a519c7cd02fa 0x285c5444a3782fa) (w 0x1da40ba8684942f 0x13760c984dc947f 0xc944bc88731201 0x1ed43e68bc90d92)) (q (w 0x1db2522c7690f9e 0x5f458b4a478c12 0x28dc3634a5794d2 0x29661f18802946f) (w 0x194a52dcc7d0fa9 0x313c2568083122e 0x169c47686611076 0x25e4305860707ce))) (q (q (w 0x1f345e486c9097e 0x21b21f3c7cf0f6a 0x1b02303c3b517a6 0x23b634f867d02d6) (w 0x21b248bc1750ce1 0xed4531c1290656 0x2024224869294ff 0x12b424282fd05f6)) (q (w 0x18641b689fb060a 0xc8418f85e310d2 0x11f444586170c1e 0xc8638487fd0866) (w 0x27121fcc3f914d1 0x1bf43ee84070986 0x24040f9855903c6 0x12161928a0513ae))))) (q (q (q (q (w 0x1dcc48084bf0d31 0xed422883f9090a 0x21a430b85e31332 0x1844320860f0c32) (w 0xf8c10a43f988fa 0x25e44b886c0842b 0x183c43483b507f2 0x2ec10d448588fa)) (q (w 0x206c4298325061a 0x1b3c37c87710266 0x16044348641090a 0x183c30885e30b4e) (w 0x2af452b847d0c2e 0x86e18e83748177 0x11f43088641028a 0x11dc2198459021e))) (q (q (w 0xdc14480b2890b 0x1a040248a71176e 0x5a40bd81770cba 0xf5c23b86c5090a) (w 0x1b420bdc41708e6 0x21421ebc7bf1876 0xf8c3a744858112 0x1be629a86dc8d33)) (q (w 0x1c263fd85330fd9 0x3272534c1f714fd 0x1d9c32f81f7064a 0x7dc3034a818f7a) (w 0x3274099864e8c0f 0x7dc1da832510da 0x20ec3028978951f 0x18161da8a8f0d82)))) (q (q (q (w 0x4cc192826507f5 0x181436787710cce 0x20421fdca811446 0x2d3a302cbf301d6) (w 0x4fc45348118912 0x2a3e4b881ac9503 0x2a6e1c9839508e5 0x273c257878708a1)) (q (w 0x21a42e683b503ee 0x1e3454744af8c32 0x155c24384af0f9a 0x27642ed85dd0c82) (w 0x1982257c32509e2 0x61e0c68685030e 0x6363a1853b0fe9 0x1d9432e82651421))) (q (q (w 0x17721fdc84507f6 0x27645558bd11096 0x9740f6827513ce 0x11cc1ea84eb120a) (w 0x24b454d86150dce 0xfec3298845178e 0x89c4bf43fb88b2 0x1b043b886590266)) (q (w 0x211422c83fb0eca 0x25c436a422795c2 0x12bc5db43fb8d92 0xa0414389e70ca6) (w 0x13ac482825d051a 0x1b9c239839907aa 0x2a6c27084590c2a 0x7dc61644af844e)))))) (q (q (q (q (q (w 0x13ac12e82810ca6 0x1854373847307aa 0x12bc36387bd0f42 0xb2a257c227064a) (w 0x13ac25e85530a7e 0x194c1ee83df0502 0x183c31f8c4f08fa 0x266430588690b4e)) (q (w 0x1da436087710266 0x1dac3b387650ec2 0x89c2788459095e 0x26415881a68597) (w 0x156414088c4895f 0x21a40fb863f0ca6 0x4cc1da899910da 0x23b0c4591466))) (q (q (w 0x11cc1ea84eb0502 0x1b2447d86150dce 0xb2c49b82270ec2 0x26b42754761864a) (w 0x1a5c07d89e513ce 0x11cc3bb872907aa 0x1dbc37385330a76 0x1da447d81690c2a)) (q (w 0x89e16582270ec2 0xb2c1138a370f69 0x160409f8504844f 0x11cc32384130836) (w 0x116425e83d50ab2 0x17742e68a80827f 0x9744ec82cb8bb6 0x2c7c099813f09d6)))) (q (q (q (w 0x152a3b0c32508b2 0x1e1e239876b8836 0x2aaa3c6c28112ca 0x13b4275849b099a) (w 0x1d841fd89e715d6 0x176c4068c4e87f7 0x97414089d90ca6 0x25960e684eb118b)) (q (w 0x1e8c3d2877b0359 0x97414088c50ca6 0x259429e84eb09c2 0x1d841fd8133027e) (w 0x4fe192822709e2 0x5240d6c78d0001 0x211411386c911f6 0x6b43e943fb827e))) (q (q (w 0x5d43e586850a66 0x4fc42283fb02fa 0x7c329413f844e 0x14ec3bb87290f1a) (w 0x1d941f286590a66 0x4fc113876f0ed2 0xc9a0d6cae1027f 0x1e1a113c28d050e)) (q (w 0x6b44f382270ca2 0x28dc19285410f86 0x116409f87b50ece 0x19444f38b22827f) (w 0x52430a86e708e6 0xc4c32a41ad827e 0x107431b42279436 0x11cc1cc8a2a8627))))) (q (q (q (q (w 0xfee54d86150dce 0x169c4bf84dd0cc1 0x1e8c3e689990c16 0x194a26ec13308b2) (w 0x974147827f1422 0x1fa23b0c6510cb3 0x9fc3338653012a 0xf94328825d051e)) (q (w 0x4cc23b84dd0ec2 0x219c4f3884e89bb 0x13e4076476186ea 0x19441458285051e) (w 0x1d8430a86e708e6 0x1b9c23984dd02d2 0x11dc0d683fb0c2a 0x54444a41ad827e))) (q (q (w 0x11dc20e86530c6e 0x137609f85bb1082 0x1d861e78c410ca1 0x106c24d847317a2) (w 0x6b42a589e70a9a 0x227c5db41ad89ba 0x279c2a686530936 0x1e363d48a77083a)) (q (w 0x195420e88950ca5 0x5440c986650a76 0x14ec4d786648fd3 0x89e4338313044e) (w 0x6b43c683e50fd2 0x6b609f847709ba 0xa2c14289e716f9 0xc4e1ea86510966)))) (q (q (q (w 0x31e00380c71961 0xc9a3c6c53b0e61 0x1534329889f0936 0x13743c6841d13ce) (w 0x4fc0d687b50f76 0x18544d9413f88ee 0x194c14081ad8ca2 0x27ec30585a7189e)) (q (w 0x1de40be83e50cde 0x1ecc36b87c50266 0x1c2a26ec4590faa 0x20244f38597160a) (w 0x137425287f50a66 0x1f5427083e50cde 0x2d0226ec13f0f66 0x4fc3ea84dd1362))) (q (q (w 0x27b42ab413f88ee 0xf8c17344dd8616 0x1ed23c6c89305cf 0x14cc53d47e9957e) (w 0x328c3e9484f839a 0x266a427c1cd109e 0xc0c29987cb127e 0x2d2a405c13f1016)) (q (w 0x2c2c45548678326 0x10743298867141a 0x64c56848938f96 0x2c2c41489de9157) (w 0x107432988ab141a 0x224c29987d30fce 0x202c23b8841039a 0x18f6192863c9017))))))) (q (q (q (q (q (q (w 0x1144455c3df11ed 0x2712462c5db10d2 0x275c4ec8a0503c6 0xed41fc840b118a) (w 0x15642ab84c10986 0x10141ee88aa8817 0x102c31f886908a2 0xc2a1fcc3b507f2)) (q (w 0x206c1fc85810172 0x212c0be860b0b3e 0x1f7436883d70266 0xf8c3b984f10dfa) (w 0x1b6c4cc40b98bae 0x54c05743d7897e 0x1974340818f022e 0x97404180e5020e))) (q (q (w 0x20f440d847d07e2 0x167c30889d713b2 0xc94099884b0596 0x1eb43b286c5126e) (w 0x2912165c4590f46 0x29ca05cc53d0172 0x12dc0f8830d0266 0x191c1ea83cf0b02)) (q (w 0x142c20d855708e6 0x202c23b82cb0172 0x202c2a58459027e 0x240443989988173) (w 0xb2c31e80b887f3 0x167a05cc13f08ee 0x35c28142cb8426 0x1874305847f0b02)))) (q (q (q (w 0x35e09983b51332 0x1eb45db804911b9 0x23841f3440b8f46 0x23a225fc1690326) (w 0xde2205c40b0122 0x12842a644c19212 0x102e20584bf0982 0xdda087c10f0f45)) (q (w 0x2edc261c34f1882 0x21f2087c10f0982 0x175e17485fd113e 0x219c1f2853b0ca9) (w 0x5442eb819314be 0x13042618c9682a3 0x12cc27e810f02a2 0x14641ea83cf0816))) (q (q (w 0x2a6c2a5876b073a 0x151c09f845908ee 0x4fc3f4880b0172 0x43e0c98b3e8173) (w 0x2e609f80b914b5 0x1f9a09fc16f122d 0x2ec52241518712 0x212c0be89508177)) (q (w 0xe263bb87d30daa 0x1ed2205c7d90f9d 0x212c4a844c1957a 0x25ba261c6c5126e) (w 0xe2421c89410606 0x1e8426187648713 0xb7405e44398f46 0x7c425b40bd8612))))) (q (q (q (q (w 0x15640f18223017a 0x178c2c0864113ae 0x26d430b8611090e 0xf54192847d1116) (w 0x2f622c8433079e 0x5ea111cbcd17b9 0x30dc18e83730cb2 0x11f430b86110b02)) (q (w 0x116434086c502ee 0xf8c532417b8866 0x20a45858b7c8613 0x1c1a243c19114e2) (w 0x25ec00084870712 0x11dc2198459089e 0x2e420b8a9b0846 0x18542a285008713))) (q (q (w 0x2ec21c448789ce 0x5ec3d040bb89e2 0x86c1fc417b8f46 0x1f3c1f3813302d2) (w 0x249210dc7cd0d92 0x2a541bc43e7876a 0x259c00f8653097e 0x185418482eb08d2)) (q (w 0x11dc21484c10436 0x121c05d817b06ca 0x22bc20b847307aa 0x112422c84330846) (w 0x1b0205dc0b90712 0x276418787670266 0x11f430b85e30b02 0xa5c1528a5f11f6)))) (q (q (q (w 0x151424d8505192e 0x1444273825d1882 0x7c4457843308b2 0x2bb45ae417b896e) (w 0x1814399821b85d6 0x1b2419281750266 0xfe63da87690d0a 0x14ec18788cd0e51)) (q (w 0x1b043b785810266 0x11f405e86170ece 0x11640bd83f911f6 0x1124214843309e2) (w 0x12dc0f884b30712 0x108c45789030176 0x105c23983d51536 0x313c36440bd8172))) (q (q (w 0x13cc23e817b8f6a 0x91c2e0857f0c26 0x97413f86531446 0x11644d8851101da) (w 0x29721fcc4330606 0x86c53344398612 0x12dc0f880bd07f2 0xe2422480bb0966)) (q (w 0x2a6c239890307aa 0x108c21488af08ee 0x25e205dc0b9082e 0x1c1205ec17d1272) (w 0x151427743898176 0xc8430a825d0a02 0xed422883f509c2 0x21a43e287b30ffa)))))) (q (q (q (q (q (w 0x1a4c0c5847d0c1e 0x296422c84330892 0x80464b43218f66 0x1b5c6278653175e) (w 0x108c21484b712ee 0xc843fa853b0e86 0x62c23e86170b4e 0x1de41c484490d26)) (q (w 0x1f143d9843308b2 0x1fac54d89030faa 0x11cc1ea83c50176 0x24e20c5c0b9082e) (w 0x116436b897902ee 0x1ecc3e287fd076a 0xc8622486930866 0x14ec113821b0e85))) (q (q (w 0x12cc3fa810f07ca 0x62c1c483210852 0x1f54239890307aa 0x1fac3d984771536) (w 0x2e605c84170176 0x228c19185330d6d 0x2104181876d0177 0x26645e5860901ca)) (q (w 0x62e191886c821f 0x1da4354816f0d91 0x5f42dd421b816a 0x732113c149004a) (w 0x5240128709021e 0x10c2087c45917a6 0x11f41fa86171182 0x290a190c1331276)))) (q (q (q (w 0x2f1c55a800f0012 0x194c0418baf0f22 0xf8c2d38c4f1076 0x2f2c4cc80e50c16) (w 0x1c244d384690266 0x16ec30a88410292 0xe2605c8459039a 0xfe606c80f50229)) (q (w 0x89e38382270711 0x251a05dc3030175 0x132448243898726 0x29e2243c38908a3) (w 0x121c25fcca30a66 0x121e05c8cab039a 0x12dc2fb820d0ca5 0x204c2d183b10b7e))) (q (q (w 0x3ec1f7881b123a 0x130e099884101ca 0x13ec429831d148d 0xc84261843107ea) (w 0x30c44d1809f04ba 0x130e09988410992 0x10bc07d82d30641 0xc8628e8b7c85a7)) (q (w 0x27c25b85670402 0x14141528b7c885f 0x10bc268855d0a02 0x52426184be885f) (w 0x11bc1ce8459039a 0x16ec24384711022 0x12fe38380b9044e 0x30f2261c0971289))))) (q (q (q (q (w 0x23ec0008a570992 0x12fc49b88450b76 0x1b2225fc0b9044e 0x1f343da87a301ae) (w 0x13ce1f18a5c81af 0x12fe05c85b3097d 0x21e227dc0eb106d 0xa4c07645d78f1a)) (q (w 0xc82149c33102d2 0x27c2b3828b050a 0x21e2190c4c91862 0xc842eb42e785ce) (w 0xc8605c847106a6 0x194423a86150dcd 0x157448245f784fe 0x107406b45fd8712))) (q (q (w 0x11642fb86530bfa 0xc2a06bc0b91956 0x114406b45f797a6 0x35e1c480b91956) (w 0x4845d788df05d5 0xa9454a445181f6 0x1c0178acb04b2 0x20c1fa84310746)) (q (w 0x169c4348bc308a6 0x52416986170c1e 0x16ec1de8331039a 0xe24655845908a2) (w 0x2e425f884101ae 0x7c2dd42d397a6 0x21041b282d30ca6 0x12fc06b87e9097e)))) (q (q (q (w 0x2dac54c40d79082 0x258413f8b3d16ae 0x233c32942d386a6 0x35c42082d30bfb) (w 0x224a169c0b9097e 0x18763e987a30a66 0x2e41a9840f11c2 0x194c00f861c8c7b)) (q (w 0x210406b83650c7a 0x2e42d982d3097e 0xb4e179876481af 0x1db2179c8111221) (w 0x16ea25fc47d0c26 0x86c0878487890e 0xc74217410f8e0e 0xec43b68653175e))) (q (q (w 0x210405e8133189e 0x89c01281cd0292 0x11f430b86130b4e 0x10cc22c85bb11f6) (w 0x43c23884430852 0x35c21188af0172 0x9742888abc844f 0xbfc30b85e306da)) (q (w 0x1ed451b868308fa 0x89c3d087c30ece 0x22bc08784710886 0x10cc05c84590846) (w 0x9fc000410f81ae 0xe2423a844f0ca2 0x89e08780d7082e 0x89c00084510bad))))))))) (q (q (q (q (q (q (q (q (w 0xe2423a844f0732 0x43c06b84170172 0x10be4d080ec844f 0x9fc329801f1081) (w 0x26742dd8365117a 0x2e408783531106 0x30fa227c0d7044e 0x7340a4860f076a)) (q (w 0x7c32982930e12 0x220c221844f05ce 0x1164113847106a6 0x2e4087836501ae) (w 0x113e24382278b76 0xc8400f863d0ca5 0x89c227847105e6 0xd9406b80b90b76))) (q (q (w 0xb4a087c707021e 0x114a10ac47d042a 0x16045e985f71152 0x89e30788690c2e) (w 0x1454169c42306f5 0xbce05c80d7021e 0x1442190c1291111 0x1a9c0c0888b04ba)) (q (w 0xc743da84590866 0x2e428a84171492 0x35c08784490d06 0x2ee455e41818ece) (w 0x141458e85d2889f 0x2f440f882cd061a 0x215c24d84b7117e 0x1146094831d0a2a)))) (q (q (q (w 0x11443e7826b06d5 0x16540a380d301aa 0x4a40bf88890bb6 0x1e8c34286a90ed2) (w 0x14543e387830de2 0x1412069c31d0892 0x22fc5be82cd0846 0x145442b849b0966)) (q (w 0x29f444486a481ab 0x354113821484d7 0x112428a843301a6 0x22a442940d3863a) (w 0x167c437889b0bee 0x194c364816b02f6 0x304206ac6a90f46 0x1ccc0f8808301d6))) (q (q (w 0x2b4c25b8b270d92 0x2f1438c83b701aa 0x1a143548bd10252 0x35628a85e71772) (w 0x9ae135832105bd 0x5a40c1894b00d1 0x354135860f08fa 0x34c5dc85e7069a)) (q (w 0xc7422485150866 0x1cc4626835880d3 0x267c17888bf076e 0x60410a86170bc6) (w 0xc7421983030ece 0x1a43da84490d06 0x11d41e283d5079e 0xbcc28a84171492))))) (q (q (q (q (w 0x35c08784590172 0x1a43d087b5089e 0x29241e283d5079e 0x145420b845908ea) (w 0xbcc06b810f0172 0x11c4408899c80d3 0x43c22282f300d2 0x11d2034c0b901ae)) (q (w 0x11ca05cc38f0722 0x2f2069c38f0722 0x25142ff84310866 0xe041c2800b0ec6) (w 0x1e1436180150022 0x1df43c0878f076a 0x194c518829281ab 0x354307841d124e))) (q (q (w 0x12cc3c7899910d2 0x15742b085150f0a 0x1b0c09980b901a6 0x1e043be81eb0a02) (w 0x1a41c383850706 0x1a52034c4590606 0x23b409f867302fe 0x35603483ec8173)) (q (w 0x1b5a06bc5731081 0x1ecc35c87fd1256 0x5fe0938676821f 0x1a7435f8c011185) (w 0x154a0c0c74d0ebe 0xa3454b418385b2 0x3fc23c4215850e 0x18409b81a684d7)))) (q (q (q (w 0x2a8a149cb950db2 0x11cc3a786510502 0x185437380690e96 0x3c04d8a4285bf) (w 0x9d414080090026 0x11cc1cc865104f6 0x185437382df144a 0x85432842df87f6)) (q (w 0x2acc334872712ce 0x1854373806908e6 0x67426c421587f6 0xacc2b8864301c2) (w 0x254170811f1246 0x97452e81731512 0x13ac496849b14da 0xe6451284590002))) (q (q (w 0xfec10a847307aa 0x194c30a86e708ee 0x5f4535417385be 0x5cc52f893f1512) (w 0x1c8c582871682e7 0x5cc179c2af1236 0x18541fd82df042a 0x194424d895282e7)) (q (w 0x1cc210ac3d509ce 0x11cc10a853b05e6 0x1d343dd8707144a 0x1a430a86e702e6) (w 0x6b613f81ac82e7 0x5cc0d680d701a9 0x1d3c4d88aa481af 0xe644908650842b)))))) (q (q (q (q (q (w 0x85419e8a2508e6 0x6b406b86150dce 0x35e0b9847700d2 0x11e20b9c1370355) (w 0x1a643ac41ad885a 0xb6425542158e96 0x5ca16fc7b30f56 0x102c3ea41738272)) (q (w 0x1a3407588d485e7 0xc0e1f1873d0da2 0x299a190c93d1081 0x10b44f5433d81ae) (w 0xcf41c7c91b0707 0x185403480d7042a 0xf541e7888c81af 0x106c47f8840867b))) (q (q (w 0x35c19e84730826 0x288c12343fb81aa 0xe641cd84728817 0x83c1f789ea8733) (w 0x106c47f439b896e 0xe0c47f44138826 0x210415784131376 0x281a1c1c0d507f6)) (q (w 0x27443b543fb80d2 0x106e1cc833d08e6 0x1b8c1a082a9103d 0x2a2424d809516fa) (w 0x31ac12e81f109ce 0xf3c32884b3096e 0x23ec3b5847307aa 0x2eca1a0ca5d14be)))) (q (q (q (w 0x1c3414884b7192a 0x27442118c6b07aa 0x432983411206 0xe6454d84770836) (w 0x1a406b8383140e 0xf3c189429194ce 0x27040a7872a8627 0xc4e1898786829f)) (q (w 0xf54386828b192d 0xc4c4e884230a22 0xfec5338399029e 0x35c1c184770522) (w 0x2a5c3b08786829f 0xa4603489e7160a 0x25dc259849b16f9 0x108c1ea876109ce))) (q (q (w 0xe0c148890313a2 0x53c1cc80d71536 0xa46034874f00fe 0xc4e19e8b7b0ca1) (w 0x12dc5cb88e50dd1 0x11cc1ea83cf0626 0x53c06b82910826 0x1a7c3ce877081af)) (q (w 0x1f4c0be86d4829f 0x1ccc0be86bc8523 0xcf62d386208627 0x11d41e783d50965) (w 0xb4c2a543418a36 0xe0e06b88410a2a 0x152c1ccc42310b5 0x158c1e784b70622))))) (q (q (q (q (w 0x2e7428a8a4908ea 0x210428a83fb0706 0x27442d9438381ae 0xd244418c468837) (w 0x35c1fd88410706 0x1b640308b948707 0x24f431886d90276 0xe0c06a861508d2)) (q (w 0xd245cb82928277 0x35c06a813b0527 0xf3c1cd413b8706 0x104c1a0847507aa) (w 0x35414980d70706 0x3561c180d70276 0x14041fa8c4910d5 0x116434e81850c2a))) (q (q (w 0x1d5c1da87450a2a 0x3543a7874b0e9a 0x106a09dc06901ae 0x35c06a813b08e2) (w 0x2a5a09dc0690ea6 0x26744e8849f13ce 0x1d4c28a847101de 0x22fc4bb835881df)) (q (w 0x105c48184231492 0x4ec07783890a96 0x14541c180690ea6 0x16ca077c0d701aa) (w 0x145415788ff0e46 0xfbc42686148277 0x2a5c5ae8277084a 0x10741a683510ca6)))) (q (q (q (w 0x27443a783d515ae 0x1d4c0778bb90a96 0xe0c06a85150276 0x1be206ac06901ae) (w 0x2c00880151236 0x14543cd8387070a 0xe143a480d30a02 0x1a603480d5070e)) (q (w 0xbbc56580fd034d 0x3562aa86d481a7 0x1eec36688bb0f51 0x35e04187cb0d5e) (w 0x22ec2cf86410289 0xc6a077c4a5145e 0x4ee157891b106a 0x1b4c3e884eb01dd))) (q (q (w 0x35c29b87c10d6a 0xc7412b80830c5e 0x129430a813b0472 0x2a9c1a2821b068e) (w 0xe1c3ef40d786ca 0x145426a839d01df 0xb209dc82112da 0x118c5314145854a)) (q (w 0xa1614283ba830b 0x108428380c301bd 0x1b3c30386be81bf 0x1a72149c6c50d8e) (w 0x1d343a587570f3a 0x258c16686aa8637 0x288412b434185f2 0x206c5ea435984aa))))))) (q (q (q (q (q (q (w 0xb6c43b438382c2 0xe6e23087c08713 0x1ad21e7c3350aad 0x10ec2f743fb82ba) (w 0x203c4eb4413886e 0x2c3c2a544179076 0x10862bf876c8837 0x2e82212c9d10be1)) (q (w 0x99c3ba42a38546 0x1f441c4873f083a 0x2b403b8198889f 0x11d620288f688a3) (w 0x40c21f89690c01 0x14f43e887950fc2 0x11e604a87ae887f 0x241c27144878da6))) (q (q (w 0xbdc17d81af044a 0xfa44198bf10b62 0x1e543f085db0c56 0x1cfc20e87750e02) (w 0x324a112c7d10712 0x91c07380e9009a 0x208c243816502c6 0x10fc3478225101a)) (q (w 0x10cc38087950fc2 0x1cfc20e877502fa 0x68c3e886d30712 0x148c10c8a90844b) (w 0x1bfc2a5857b100e 0xdb41b582f705f6 0x2e421f4c7010fc2 0x1ad43ad811f03e2)))) (q (q (q (w 0x28bc41e8163048e 0x5f43f1880d1046 0xe2439f841d0eea 0xfa44aa443f8fa2) (w 0x1f0404a843f0bb6 0x2c14000868f0f5e 0x5f411287ff0346 0x1f8411f841d0eea)) (q (w 0x1f441c4873f0f2a 0x2a42112c6d30866 0xdf43e843e99452 0x152c21482ea887f) (w 0x8ac54882d51356 0x1ffc13f83730b0e 0x1f4420e8653087e 0xe2439f87750346))) (q (q (w 0x65c4ac81a4890f 0xd2c4d58b731742 0xfa40eb827f06f2 0xdcc40080f3090e) (w 0x1ffc13f81a30b0e 0x1dd420e8653087e 0x1f441c4873f0f2e 0xe5422080c687d3)) (q (w 0x344ca809b0d2e 0x35c3fc448785d6 0xe2439f87970792 0x121c4c382b907d2) (w 0x2a440eb848305d6 0xe2439f825703a2 0x256463940d78f2e 0x35c07e82b9834a))))) (q (q (q (q (w 0x1cfc0eb87970fa2 0xae43e840d78712 0xe2439f81d70f2e 0xe2439f80d70546) (w 0xe6c09284be81af 0x19440ae86b5114a 0xb3c2a5843313a2 0x1f8c17282cd05a2)) (q (w 0x1d6c1c4873f0f2e 0xae63e883e902fa 0x26d4328839b07f5 0x1494403839d064a) (w 0x142c16a852305ae 0x10a42a6854b0932 0x5f43ad87970fc6 0x22a1e4c7d107d2))) (q (q (w 0x1ad41cd81251162 0x201c1ce865102ba 0xb5429182d70a4a 0x10cc2a6854b0932) (w 0xae417580e50792 0x1843ad86d302fa 0xa8c0d2820900ae 0x1e5c1f487d10fc6)) (q (w 0x35c1c4873f03ae 0x1f8c0e880d7118e 0x1792045c3890e7e 0xbb45ad80d781fa) (w 0x1cfc045825900ba 0x10fc3ff408b8712 0x35a045c08b0547 0xa0463940d781fe)))) (q (q (q (w 0x1f44045843f0ffe 0x1b4c47d881c8117 0xe2439f80e501f6 0xae61f483650fa2) (w 0x592045c08b0345 0x1b4c043839b986a 0x7c404587210cd6 0x10a420d43c984ba)) (q (w 0xe2439f8a910346 0xa3415143fb8452 0xa8e07283c907f6 0x106c3fc84cb13a1) (w 0x1f8c25e87990956 0x7c41c4873f0f2e 0x68c2488afb09d6 0x91c22787ff0fe2))) (q (q (w 0x167c2d1861b0b7e 0x22c3908165106e 0xa8e15181f101ca 0x1b4c04584790e41) (w 0xa8e36982a30793 0x70c36983c9106d 0x39404587210546 0x5f436942a383e2)) (q (w 0x10fe1f487d107f7 0x10dc11242a38546 0x22c39087d10876 0x11e618c875a844b) (w 0x42e08582c91415 0x11f4164c45b0f81 0xf240b2880d0c1e 0x10fc3e886d301ca)))))) (q (q (q (q (q (w 0x217c10e839a890f 0xbdc17d8a0b035e 0xae408583688923 0xfa438087e10922) (w 0x3ec347808b0e42 0x16842c783890e7e 0xf240b2880d0bb6 0x42e369843f01ca)) (q (w 0x42c2d883df0f5d 0x1f8423e83c7090e 0x203430787d10f2a 0x10fc07283c902ca) (w 0x302c2ab410b8da6 0xf141ce8521100e 0x15ec2d884990a16 0x12441b3854d0a96))) (q (q (w 0x1f843cb87e305ee 0x167c32087010f2a 0x10fc07283c902ca 0x1f4421b843b0866) (w 0x1ffc1f4825f04c2 0x1a3c0858225089e 0x1b4c1c4873f01f6 0xae60d1808b0e42)) (q (w 0xd9e3e883dd0f5d 0x2a4426b80710479 0x15ec37f82bb100e 0xda418e83670826) (w 0x97c3ff8b050572 0x89412e844f04c2 0x176c0d1810b0866 0x1a3c1e48165101a)))) (q (q (q (w 0x1e543f080d701f6 0x1f441c4873f0e02 0x394045872107d2 0x35e36982a3087e) (w 0x35e06b8c730fa1 0x13400e81e11481 0x58c1248247016e 0xb0c2d385c302ca)) (q (w 0x78624188e28217 0x1a8c12542a38ff2 0xc7c3ad831903e2 0x25406b83890e7e) (w 0x1c842e1811f07d2 0xf6a15cc31d0116 0x302c249847d1132 0x13c1258337039e))) (q (q (w 0x19142bb804d0246 0x235405b85c3012a 0x13e2d7857b0b4e 0x92c0f8830508f1) (w 0x282c2ba804f003a 0x1f841b4831d0572 0x2541c487010f2a 0x97c13087d107be)) (q (w 0x23542e1811f07d2 0x1ebc04587210b4e 0xc040748750809f 0x282c2c285cb0582) (w 0x1cfc38087950fc2 0x97c13080d70712 0xfa405b808b0e42 0x73e000868e8247))))) (q (q (q (q (w 0x13c091824b85ee 0xfa42e185a711aa 0x1ebc0458721012a 0x22c12583e8809f) (w 0xe24176873e8247 0x1dc5cd424b81ae 0x1914233875b0d6a 0x2b409185750af6)) (q (w 0x76c01180190052 0x1e543f087e30496 0x1f441c4873f0e02 0x22c390825f04c2) (w 0x6624d825d07d2 0x1e4091c4251521 0x8c01480ad00ee 0x22c3cb87e303b6))) (q (q (w 0xda40a186b50496 0xfa424c849b0032 0x68c12e84ed04ba 0x31cc027861708fa) (w 0x663e887af07be 0x11f4027c45f0f81 0x274458241438fa2 0x135c26a81228497)) (q (w 0x126424d84eb0247 0x68c0a1880709da 0x1f8c00c85e10c26 0x48a00cc25d0f2e) (w 0x126c24c87970fc6 0x15ec37f80c08247 0x48c40380c19816 0x1c043ca87e1097a)))) (q (q (q (w 0x98427583e90fa2 0xfa4045872104be 0x50e12e87d108fa 0x135c26a824b1521) (w 0x12f45b180c1100e 0x11f40d1814309de 0x203432085db0c1e 0x97c00c81630b3e)) (q (w 0x1e5c3f1825d04c2 0x1cfc38087950fc2 0x25406b83e90712 0x1ebc1ef808b0e42) (w 0xb242f740198fa2 0xdac16187d10af6 0x1e5438083e906da 0xcb440240c18fc2))) (q (q (w 0xbec17e8a910d1e 0xfa43cb87e303be 0x12b41da87c08287 0x18840a180c1043a) (w 0x1f841b6836b0216 0x2541f487010f2a 0x4d2060c08b0e42 0x164c2f7846708b6)) (q (w 0x7402680030af2 0x9241238843016e 0x203441188d502c6 0x13543fc80c10bb6) (w 0x1e543f084c909ae 0x1c8404a87d10e02 0x15e2001c4bd0116 0x91c05b801d009a)))))))) (q (q (q (q (q (q (w 0x208c46a81630492 0x201a060c095101a 0xf741ef8003009e 0xe00c87d10f5e) (w 0x76c5bf802903e9 0x1a3c17682eb031e 0x1ad43ad81df05f6 0x1f8c4fe89d90dfe)) (q (w 0xe2439f87010fc2 0xdac06b808b0fa2 0x201c60583e906da 0x1f841b5831d0ad6) (w 0x11641f487d10f2a 0x164442182a2809f 0x7c4026845b100e 0x119c60580b7003a))) (q (q (w 0x58c12482470bde 0x203441180c111aa 0x1f84001804f0bb6 0x25463987010f2a) (w 0xf741ef808b0e42 0xe00c87d10f5e 0x185c2f1810b06d9 0x64001847d1116)) (q (w 0x1e543f087af012a 0x1c841f487d10e02 0x2c2001c6d30116 0x16c631401988a2) (w 0x2a444c985e50032 0xbac20d8431019e 0x1cfc0ed83a303de 0x35c1f483650712)))) (q (q (q (w 0x7604580010346 0x1c9408f82e10ff1 0x294c1778b7f18c6 0x25406b87e30052) (w 0x201c22f86d30f5e 0x1c3e887c10246 0x13ac2768499003a 0x22c39082650cd6)) (q (w 0x1cfc582825d07d2 0xc21981a30712 0x6442482ec803b 0xfa41b283890e7e) (w 0x136045800101ae 0x1345488c6d05d5 0x19ac2768499003a 0x1c841f4825d04ca))) (q (q (w 0x68c58280d70116 0xc21983890e7e 0x7411281ce803b 0x1ffa001c0030116) (w 0xfec3e8800306fa 0x102001c7d107d2 0x8dc059401d8756 0x13e04b8c7a809b)) (q (w 0x153200fc01f0ed1 0x8c4026408b93a2 0x139c0f684ea809b 0x1f345eb86c8816f) (w 0x280417a40c18cc2 0x4cc22b883a81af 0x1b7c1c1874c8217 0x1a1445686048247))))) (q (q (q (q (w 0x2aa209ac7690e66 0x5d4302414384ea 0x77e0e88ad2839f 0x14120faca9304b1) (w 0x112a10ec2d5059a 0x9341b942258402 0x26a125cb83170a 0x93645a81d100ba)) (q (w 0x97e0df83390495 0x98604c80330161 0xc6a132c0270229 0xcf41f342a38c06) (w 0xaee60f82568573 0xb0e094846108a9 0x1a5435389790d39 0x1efc09987588593))) (q (q (w 0xa7614e876885eb 0x7061ba81c106f1 0xa17ec8711165 0x63c57743018a6e) (w 0xc7e60e8c30860b 0x20b2196c2f11509 0x82e105825703ca 0x29608c80a5022d)) (q (w 0x25fa09bc13702a9 0x2b20aac26f102e 0x1074657426f83de 0x95413a8642866f) (w 0xb1a19ec2a1131e 0xab40d482af194a 0xab62c382f88353 0x65a0d4c0ff0351)))) (q (q (q (w 0x2bc44c682950a4e 0xa561a38bb9121a 0xa72163c2690815 0x1a14364829d82ea) (w 0x7ca1b3c8fb05f3 0x14321b5c36b10c6 0x1eec0b7808705c2 0x914357876f0cca)) (q (w 0x194c11e82870602 0x47c02a813908b2 0x80c206856b0286 0x440da84d7068e) (w 0x2c1209ccbb91172 0xabc09c86430852 0x2c0c45c81a90542 0x5be104833c8273))) (q (q (w 0xabc09c820f03c1 0x162403641398352 0x166c0a581af0796 0x191c08482fb05ee) (w 0x155c4da8b3902f2 0x1f2c357846d066a 0x1fd437a87d70d12 0x86c07d83010ede)) (q (w 0xab4329821901ca 0x10a462d854b0a16 0x190c1018b03008a 0xa8409c89f90936) (w 0x6a445c816f055e 0xcd40bc406d85ca 0x1dbc3fa86af0cca 0x1f3c17986388213)))))) (q (q (q (q (w 0x105420141398ed2 0x1fdc17087be8297 0xb843da416f8da2 0x5bc1f186c90f9a) (w 0x5bc04a8a7282df 0x32bc1f185c482df 0x1b6157806d0a1a 0x10742d1857d1519)) (q (w 0x1ecc3d1816105b2 0x152a0d4c6c50f5a 0x1b220a5c9ef0296 0x99c1b541e18ab6) (w 0x1b0436b86c70407 0x1e82104c6d10d92 0x1ecc3d187650406 0x1b2c3e442038f5a))) (q (q (w 0x83c46d8a50848b 0xab603880ae841f 0xbb217bc06d05d9 0xabc3218ba70832) (w 0xea217dc06d0542 0x2e0c0da82af149a 0xdb620e8be0867b 0xa541f0437d8ca6)) (q (w 0xabc38982351726 0xcec0de81b50542 0x2f8214acb830002 0xabc329841d067a) (w 0x68a14ac2951706 0xa54157862900da 0xcf6157836c80db 0x1e42029c3f100a5)))) (q (w 0x92c13e82770c92 0xa54150833d0ca6 0x10743c9424b86e6 0x92c4b0827f17a2) (w 0x92e14a82a106e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,869297544030847121),(12,58034933374622454298820744),(13,2535548817783202240660741470543901),(14,977373488317800582),(15,105565397712943),(18,16644571200),(22,810746350761476216),(29,4888595568657619472939853511205009),(30,596757224602989713222991478918),(31,8892123369431062618246),(35,7158183480145871257746),(36,106114483200145),(37,20771479611373918284407259527203119136),(38,851275448067432584),(39,842269349196734603),(40,846779546229506194),(41,6641602578039987642465),(46,96768768655499),(47,129207784038539),(50,8707921672960638042284),(51,8855306453474908422288),(52,1990877),(53,9335174031210683580598),(54,1139516821147672755),(62,626464157735231702525732356240),(63,131953878376506),(64,86747548824779654812786702),(69,1121523865866567874),(70,1089970077414260857),(72,106114214764689),(78,11678122127),(79,129758144512204),(81,129754184032286),(82,7969682573058819367055),(85,594269253716565678909459382412),(90,105563586043937),(91,16175169705),(92,105563586494497),(93,1116978473857425467),(94,240188176272918688670088126495),(96,579399463257248817460218814496),(98,1058444880022667402),(99,972892981656182931),(100,116009685147786),(104,8458230324886023307713366859161626),(105,58639654561377445085495434),(106,76171477058537498595442720),(107,1116998272919207993),(110,138554572406908),(111,40546383056589018126502645403584004248),(118,10201727009),(119,16376553667),(120,123315045737123898500702274),(121,1089975026156232870),(123,100617059246215),(132,623979813995205886171513348118),(133,27506087995559712257204238),(134,106394770402076797124223008),(135,104581381609606656260014171),(144,133602945179801),(145,10552375365456609140758),(154,475423986966447242110038179871),(155,56826413324833400558870668),(156,911200040096166707217247764527),(157,76473745663681218024734920),(158,12483526811),(159,702645109115854879),(161,8892204445222357557421),(162,8965941876972485673080),(164,2031646),(165,136905439731858),(166,63140865388219903370051416335550316610),(167,38883813485617791311710777597212483598),(168,2031845),(170,279798327561780294207553093649),(179,100617193595030),(182,10470162465),(183,72544182667478846134288410),(185,1022419930287661190),(188,2398346971400487747601),(189,10551969999160760197152),(191,10551947467966604615705),(192,623978000606476453233373339680),(193,114856808354456192248676430),(194,4612095886679368613917),(195,83572547919905),(196,465519862336850895076083253388),(197,227808473021317092718367973402),(198,16912924796),(207,1080962878159519856),(209,2031858),(210,873790146729820294),(211,873792345753075846),(212,41875550224940976976451081619865026582),(213,124804368777350),(214,1094490720478617766),(215,14905419600110310195234),(216,873793445264703622),(217,85771571437601),(224,9298280515572252205216),(226,98967590600825),(227,2089335797133173826439968242941962),(228,1134986278518661213),(230,2031694),(231,2398346975798534291481),(233,792729753027223687),(236,100067236446375),(237,95668787273862),(238,100066833784966),(239,873798944836411561),(240,16912195614),(243,11678310537),(245,133603750527158),(247,128103306305670),(249,14020088509750865256508),(250,8412584591307429953678),(252,163425616307353245215308726278),(253,777516413555760094553181634604),(257,623994322433080721045864177696),(260,623994322433080711149386989598),(261,1058448728514699406),(263,9298240006267967332491),(264,837765199746654346),(265,1032515439619671655611281924127),(266,16107651130),(267,1053944578930204810),(269,12886179873),(270,133604757184693),(272,132504104648873),(273,100067639132328),(274,1058470169931014317),(275,874059421176295198406792937531),(288,136351656935452),(289,16644489306),(290,15369502753),(293,9150454358654663975091),(294,58337423097466588402679942),(303,869297544702107823),(304,6494042131851751071879),(305,1026921332435419304),(306,65287897906425678936473735),(308,1080969473349263407),(309,1094477526070509703),(310,1139543211641249949),(311,70426422931092962672738438),(322,9187564032778806239405),(328,136347495440417),(329,70729023338863350105104414),(330,869297544702091437),(333,7969948303579313021064),(334,864774693553692697),(335,11289920813158069854226),(337,70729023338844656528252942),(342,6494033124651959435403),(346,837769598330101906),(347,57491443542417847953778846112267059206),(348,86745039752333659015438415),(349,819751900950118568),(350,1134963187700703323),(351,83569393803297),(352,1982585),(353,12765583798203610259485),(354,102258474082319),(355,11142914389993918423082),(356,12765984654305782218780),(357,710651029405472784137509625887),(361,134156727959769),(364,1080992561818869838),(367,109417084915129649931599914),(368,264946977058585738679398121486),(369,1491034),(371,136355549462625),(377,1135039063197065312),(378,1080966172666748955),(379,1121499123834839206),(380,105563317600289),(381,76171514141193877023252652),(382,10588994080701652656157),(384,1982567),(385,708174244735713838298034462752),(386,65289410557456870878118033),(387,1135035756072149085),(388,131953609941071),(393,100059920646177),(397,579412159191968562960497106958),(399,139104396075177),(400,1117026864315777211),(403,98967590600794),(406,19647073926776208520060942),(407,41875144472763757057525538908229812372),(408,106394622792095407274688544),(409,9003105606937009897652),(411,133053860470831),(416,616567288468406004137051144360),(428,1049438780548047018),(430,623980117333627604528285425809),(431,16174784685),(435,12886147105),(437,309520072249192106574746091552),(439,12953550881),(445,134156727959762),(446,1117025761448353966),(453,10470252679),(455,133605830910135),(460,1139547611231625394),(461,14508844018487257410486286),(465,13423403142),(467,15637995654),(473,792357796324418850233786949664),(475,1139547611231813799),(476,1116991675648278696),(477,9187564032778806100141),(478,85772108308513),(479,12175328519691929477130),(480,10552672619530864033806),(481,13691871370),(486,1135009369000501275),(487,14020088509750529499165),(488,129207784546474),(491,309520072839559989372977274906),(500,16241279040),(501,9298275989428407902297),(502,16644522042),(503,124806851911818),(507,9150422813660022513722),(508,7969714102104837218440),(516,1116976276981882958),(519,869298093920854161),(520,133605831155925),(521,123314123386405014953541657),(523,309512515282083774287235506190),(524,9298280542513843822759),(526,106115153797167),(528,10589255339508490526746),(535,8892199941620918059041),(538,8412557569709464420508),(540,16107618401),(545,1026940025743884441),(550,1117024659184558169),(562,1058442681200550027),(564,133605830877331),(565,106115020226717),(570,34458075608697675058839570),(571,16913244316),(576,1139547611097038878),(577,1982691),(578,86441775126610894857117713),(581,9298276038364058190024),(587,136347026006112),(591,136905573867689),(592,131957033337000),(593,136355079848104),(595,8458074324795364698291946002014234),(599,4929105909737559610537468450955402),(604,16107700288),(608,16106864719),(609,475421870977296535680889659425),(610,8412584596254762442891),(611,9335174016363987919017),(615,131951059804239),(617,1058458625931321514),(621,1080994218401956012),(622,7708093149182888012823166202634266),(623,1135039063399170220),(633,12214739041),(636,477896845173195353846318374943),(637,136187610749469958703415500814),(646,1982542),(647,86749614598901636551639072),(648,1085489020795371696),(649,36272091640008663909163026),(653,139104530219221),(660,9150688575525389566132),(661,623968932371345594671308480544),(662,264946674384368444856428871694),(663,1135043461982617780),(672,37783396411922745173442592),(673,1360178899841269774),(675,16711983320),(694,14351864145614343323654),(695,9298212957725321977899),(698,117269494144196338226946082),(699,14942159955973048975366),(701,15089887040847405711394),(702,3481969),(703,3514655),(705,309519165923766794971811274812),(709,4464548965583463874585),(710,16107069552),(715,9297938215608064540778),(716,12483518599),(717,3547421),(718,1292601820317581404),(722,16712106137),(723,3547423),(724,132506923163821),(725,76171182126824894981734459),(726,14499591248083033849922),(729,139104933011672),(730,12215091228),(731,2150183021712667094620374800023562),(733,2031712),(735,3481903),(737,3547439),(740,80273610948638),(742,3383611),(743,32340979549718945017839630),(744,1026919682631073959),(746,10552375305533225426966),(747,16644964534),(748,80273610948710),(751,19647258394225192422604814),(753,3547457),(756,864776896872423488),(757,702641815480746012),(758,136905507012789),(762,3383631),(764,3579078226246335963158),(766,136352395354286),(772,3514715),(774,1053922586415644778),(777,3514721),(778,1917155),(780,3383659),(781,3416427),(785,1558361479949549659),(786,277331515939597768003812868140),(787,1085468127322775702),(790,8633913992245169733770),(791,16912711773),(793,297140974714950986839901093940),(794,138555110088899),(795,132504104468526),(797,11585118278274758623261),(800,3416445),(801,1026919683100868776),(805,12766200791903456444442),(806,837701418608730139),(808,132505983885488),(809,1425454),(813,10552375365456609140750),(817,16644243480),(826,684627416971264024),(831,623996740063539188497021026335),(835,810742502202212376),(843,9187564032778806075537),(853,8929061901823508857000),(854,10201489432),(861,104576031436796394391986205),(869,125906967076897),(878,819735405792378934),(880,837749804301860922),(881,14508844018487257410519054),(882,864771402066083904),(885,80273610948686),(887,80273610948698),(889,80273610948704),(891,133605831123122),(893,11585393033590585540658),(897,4612172457219889520669),(899,2031706),(900,16644915306),(901,1135006073687965820),(902,1121529911972421813),(903,53199119357155448965939336),(904,873798942822842502),(906,139104932790453),(908,1139547611231813809),(909,8670987639222433071242),(910,109416420453971355838570524),(911,7084391982655930638369),(914,132506923147409),(918,68915892971990466314748043),(922,138554573168781),(923,819754099772031030),(924,1026919682966642856),(931,4612122915974116999197),(950,15791237168294584082458),(968,16644964464),(972,1067478468093370536),(979,29319808829438023770046493),(1005,1053941280395296874),(1012,1966170),(1017,1049464069583937707),(1030,3383583),(1033,136349643227225),(1034,19647258394225192691040270),(1036,9150454351506026242168),(1037,10551947470165694996502),(1038,19647110820264355939139598),(1041,3383599),(1042,12987070831177367224352),(1043,131951059845217),(1044,869290946961080477),(1045,15839617219),(1047,702614320642777113),(1048,1117024658647875681),(1052,12282380311),(1053,10551947470165694996494),(1054,86441775180659589822799886),(1055,1491059),(1056,2031798),(1058,12886081569),(1059,991322),(1061,1032515439619671655611617468447),(1063,2031856),(1064,10551974489564368805902),(1065,12765561280206010277919),(1066,725165861937872960),(1068,16712007833),(1070,1139543212648317130),(1071,19647258394216945615552526),(1072,309521584070576447957808676896),(1074,1062977618587287720),(1076,3383643),(1077,29319845736440270149992480),(1079,3416379),(1081,3121499),(1082,1134987379708313724),(1084,16644489294),(1085,1058442681200779406),(1086,1121529912374952103),(1087,10551803340134145040398),(1088,14315123807345938333762),(1089,16980418748),(1090,16644489246),(1091,106115422896301),(1095,1089973376687399081),(1096,136352328237120),(1098,132504104698031),(1099,1139547611231699122),(1101,3416411),(1102,9298028305192797995054),(1103,106114617548957),(1104,1134992872366907451),(1107,1032515441575152628765896966170),(1110,85768349671451),(1111,16309330130),(1115,133053390200890),(1116,2040037),(1119,129206173802669),(1124,134702725242923),(1125,19647258443766438262210586),(1127,136352395354159),(1128,16175169585),(1129,8633913992795529773222),(1130,10551893420373096783894),(1131,58337533710364936789155898),(1132,4612203982417885093917),(1133,129207784136843),(1136,16107307105),(1138,12550856851),(1139,1139544862318485724),(1141,1085468127255666827),(1143,103915594293390),(1144,1139544860908855477),(1145,16308953235),(1146,6494033124652764766344),(1148,1139544860908855483),(1149,105563317608481),(1150,58034933280043013631991944),(1151,1099011913835569335),(1157,1094477526070542490),(1159,136349643382873),(1161,1589803657770450970),(1162,37783211944481459865616416),(1164,9335169500120178032760),(1165,1094498968359362743),(1167,139104597278893),(1172,5792966772361025167496),(1173,104576031414278396255133725),(1175,134156727787698),(1176,56825306493165181198278796),(1177,10551803340134145040406),(1178,60452784991338113027678348),(1179,12885540897),(1182,1099011914909311159),(1185,309517654397557380915957006361),(1186,7084207325725359611937),(1188,12987052816778924392473),(1189,106114214789265),(1190,97318457368710),(1191,139101174235293),(1195,5903647236803349586055),(1197,1135039063264878779),(1198,134702322532448),(1199,111230362982079015997546604),(1201,100617260744872),(1205,136905506594969),(1206,1139547611231781084),(1209,824255500577489065),(1210,114857140422894207132991548),(1211,1121529911972389045),(1212,12765561280205473407007),(1213,9298276039463033012434),(1214,851278747542053002),(1215,10551893412126692425745),(1216,12282380423),(1217,116009215402132),(1218,132506923172013),(1219,7158129430352400441490),(1220,453113559839192391425502478367),(1221,16174817453),(1224,16711876725),(1226,14161469587),(1227,139102986346675),(1228,12765628834750780792858),(1230,9335079443521531822237),(1234,133605830647955),(1236,58035080944080237218766879),(1237,1085473625216540847),(1239,132504104468625),(1242,37783211944482009621430304),(1243,6862891425685662310458),(1244,4462655056206179551408873255616652),(1245,76171477324280667164786862),(1246,1099011913835520147),(1247,846779546028187787),(1249,133603213631654),(1251,133605830836371),(1252,1139544862318362829),(1253,517249969341432040698140394104442390782018),(1254,16712106073),(1256,1121521666105114818),(1257,8633760831917237985303),(1258,1139539913106604205),(1259,11806479192865622130720),(1260,11806479192865622065184),(1261,1139547611030003880),(1262,1139543212648317132),(1264,842273747780214938),(1265,1139539913106366621),(1267,136905506881717),(1268,136905506963669),(1269,133603213631638),(1272,138555109589116),(1273,1139547609687883957),(1274,579410950118593028835812794400),(1275,9298276005923229507643),(1276,1135044011537268916),(1277,12766281934764289785882),(1279,819734303528837174),(1281,123615100291544634567647238),(1283,12483739706),(1284,11806208973589042167833),(1286,106115020095645),(1287,27808651527885493341773846),(1289,788210208870621214),(1290,1085463729074946190),(1291,136352328237089),(1292,129207784259722),(1294,8117414157133615882380),(1295,72846488287705704233574540),(1297,9664061455),(1299,103366643761299),(1300,132503836164269),(1302,544755278406032920444406988938),(1303,10551947455322220896270),(1306,68916594056362102688456841),(1308,9298023808193931911324),(1309,873796744135131270),(1310,8966135548799832473746),(1311,864774697781567519),(1317,1876088),(1319,1135043453593067613),(1322,96718677547955175890878481),(1323,1080969470195392545),(1325,16913399932),(1326,1491022),(1327,1491040),(1328,9664602191),(1330,16107618416),(1331,1966262),(1332,309517351981630540618521763869),(1334,12886392896),(1335,16107618448),(1336,106115020071065),(1338,1966110),(1343,309517351981630540618521722909),(1345,12987070831177165439005),(1347,7084342434813826048031),(1348,1490974),(1349,16106922014),(1352,1089970077414260850),(1354,564559297937638673671957897362),(1355,837768498281513018),(1356,8412526042313250930856),(1358,1080944184179867745),(1361,837748702038319162),(1364,7158183480145401471149),(1365,98967590600734),(1366,864790096045736000),(1368,102816283992218),(1372,1080966174814773306),(1373,85769491062812),(1374,131947905630287),(1375,16106922074),(1376,9150287705671201398812),(1377,1116976276981891161),(1379,1139543212648366256),(1380,1966224),(1381,100617260753031),(1383,9664471130),(1385,873798944836411558),(1388,106115422920864),(1389,1058470169796796554),(1390,131951059796047),(1391,16107307104),(1393,16107307024),(1394,136905574187175),(1395,130303873360038),(1397,1085466478122246174),(1401,9150670557825929183400),(1402,79171347406878),(1403,1139544860908757149),(1405,136905372336297),(1407,14564122790),(1408,942110),(1410,136905372663977),(1412,111612913737874),(1413,106114617516192),(1414,134704335896755),(1416,12214992912),(1417,133606367969458),(1418,139101174358189),(1421,1089973376687440038),(1423,1179678),(1425,1085473625149415454),(1428,106115422748829),(1432,7969808679346547925128),(1433,106114214731921),(1436,37783211921949165929889821),(1438,139101174407344),(1440,138548129792097),(1442,8744810635517526139046),(1444,4929100957977402469016370397888576),(1449,1925349),(1452,8892384588107202551974),(1454,1121530463741468822),(1455,6494042138999046414478),(1456,7158160955549590634634),(1458,9298240006267967209642),(1459,1116991675178483832),(1460,13355924648408021327914),(1461,139104395591853),(1462,85772310077578),(1465,12282380441),(1467,72846193301954303540723881),(1468,1139541010403442861),(1469,1094477526070599854),(1470,124806650757288),(1474,106115489980585),(1475,914334090999971996),(1477,1012654900665982928595003260938),(1480,68915671624569631903293594),(1482,1094478076094898346),(1487,9298240006267967250602),(1489,136900540424343),(1492,12282282119),(1495,100617059377302),(1496,846779546028318867),(1497,1026919682631098536),(1499,98967590600782),(1500,139104932995265),(1503,942170),(1504,85765866643483),(1505,10552240204141474078734),(1508,7181434955),(1509,264946977058585753522872246294),(1512,98967590600800),(1513,85768014356507),(1518,98967590600806),(1520,16644980832),(1521,139101174407328),(1526,13087752347),(1527,12322780866295170981919),(1529,11806208974138932191257),(1530,83022188437600),(1532,873792346222944394),(1533,52779712503823),(1539,86441553675605619815735313),(1540,11806461196059701379097),(1556,1139547611231649980),(1564,794830952076878642830650073119),(1566,132506990272657),(1568,129206173704365),(1569,1094475326913101992),(1574,103916131229862),(1575,86441553765684210439553055),(1580,100617126535303),(1585,130304678666394),(1586,136905372278929),(1588,100065222598735),(1589,1058458625931436205),(1591,136905372475561),(1594,37783396411922745173213213),(1595,12214992993),(1596,1491088),(1597,842269349196734606),(1598,138554572243041),(1599,792729753094332555),(1600,824254950418817166),(1612,9335173992168758566942),(1613,129754184417377),(1615,136905372827817),(1617,1117024657037074511),(1621,16980418716),(1622,942176),(1623,1982560),(1624,972892981655945350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb654885310059 0xabc016827712e5 0x92c188837d0542 0xbea016c295055e) (w 0x1b4016853d1496 0x744131402d852a 0x292c0ed806d84be 0xbac4c08ba30a7a)) (q (w 0x92e01682e9110e 0x221c125806d0bf9 0x232036c02d05d2 0x6fc2478489127a) (w 0x1b444387e70372 0xb02016c24b005a 0x14a2036c5670a3a 0x159c2b5806d00d2))) (q (q (w 0x23613b81de80db 0x954569882b042d 0x17613b81d100ba 0xd3402e8cab04c5) (w 0xb4036835106a6 0x223c0778ad280db 0xd34131827703a2 0x85e24683510abe)) (q (w 0x9fc13e8053033d 0x9f447040539532 0x14c44a8b3d0497 0xb410b848d170a) (w 0x135c470405380da 0x185423482c084bf 0x95c12f8097153a 0x135c268822f03ae)))) (q (q (q (w 0x1b4029827115ce 0x225413e883080a7 0x14c5c28b67167a 0x85c02e406d962a) (w 0xb458a806d1232 0xf943d8405380a6 0x1b640c81930cda 0x2fc20384f70a25)) (q (w 0xcac22f87a7136a 0x23641ee847484bf 0x283a05fc7e5017e 0x2fc3d842959072) (w 0xa545b986910876 0x117c36a80d5052e 0xb43ae86b71012 0x2a0c12f8912817f))) (q (q (w 0x202419582db017e 0xb43ae86b70252 0x2fc0b886d4817f 0x14c3e1806d0d6e) (w 0xde413e81b280db 0x20a40e240bf82d2 0x2c2c05f81c5941a 0x71212fc65302d2)) (q (w 0x2b4a0e2c6531616 0x9dc0e8888f0c6a 0xa540a88262852b 0x14c409083e88543) (w 0xb34125837285f7 0xbea125cb731356 0xb0217dc06d06ca 0x206c07282eb054a))))) (q (q (q (q (w 0x52423e86170b4e 0xa8417d806d121e 0x194c029806d04be 0x72444e42c1805a) (w 0x7141a5819306e6 0xa84160845f0c5e 0xb4329805300da 0x64c44a8ab88393)) (q (w 0x72415081c50696 0xb4329805300da 0xbac0728122838b 0x71445b802d054a) (w 0x11f430b85a70542 0x97c0e4875f08be 0xb4329805300da 0x71601681c90d7e))) (q (q (w 0x7240e2824b07ed 0xb432980530542 0x1d2c46b8378838b 0x726016827107ee) (w 0x80425b84cd00fd 0x1aec22a87570762 0x124551407f824e 0x1d2c35f807f0d3a)) (q (w 0x72423e860f10d2 0x1b412f875f08be 0xb432981c500a6 0x9c4477837280ff) (w 0x12f42a987f48393 0x183c23e853f09d6 0x20ec2cf880d0c82 0x92e29982710292)))) (q (q (q (w 0x10f441381950d11 0x20ec406860f08fa 0x724041824b0a66 0x92c545805300da) (w 0x724041805300da 0x2034307810c8497 0x18bc1e080490322 0x14c016824b08be)) (q (w 0x1fc1bc81c90106 0x1b412f81c504e2 0x20a405f407f8ca6 0x211c03640bf82d2) (w 0x72611c8c9a838b 0x71611f807f0389 0x18bc125c55718f9 0x19045148ae50a16))) (q (q (w 0x2c5418e889f0b3e 0x9c41b9822b04aa 0x21fc051425f838a 0x23bc041823904e2) (w 0x1afc517874c8543 0xa8647780830542 0xa8434e8bc30d29 0x2fc44f88ef0106)) (q (w 0x97c138802d06e6 0x13ac3178974817f 0x20c43f859f0c82 0x1f5435481690d92) (w 0x2b4c18e823911de 0xdcc58a889f06f2 0x2fc3a7878504e2 0x2fe05f85bb005a)))))) (q (q (q (q (q (w 0x9fc475846b17a1 0x65c3798adf017e 0x3f607e80fb01fe 0x25c064821d195d) (w 0x21bc18681f104ae 0xc7409289330b3e 0x64c1b98ad30d52 0x5a436480fd04fa)) (q (w 0x2345e8802d0e9e 0x32607280bf0f0a 0x313416a8ae50b75 0x2f4411f863706ea) (w 0x3f605f8785011a 0x32417582a5195d 0x1e140468bd101fa 0x2d740d1408d817e))) (q (q (w 0xbac4d582d1054a 0x3f60e2808c8193 0x3f421689770601 0x9fc13e88270192) (w 0x2b0c4304125811a 0x1b403f87c50f82 0x3ec317821d0a96 0xd2c16a842d0852)) (q (w 0x49459e8373063a 0x5a4064808d047e 0xb5457280fc80db 0x1b431b8375189a) (w 0x22e4131406d847e 0x3164048824c8193 0x9dc02e821706c2 0x14f45258263170a)))) (q (q (q (w 0x1fc14a832680bb 0x8fc016805d00a6 0x14e036808d017e 0x31bc02ec41d15bd) (w 0x292c13180910ca6 0x14c01683610a7a 0xa2c02e406d86e6 0x14c329806d0512)) (q (w 0x17629e8a4b04c6 0x2c6a036c1e515fd 0x131a03fc1e50e32 0x14f4525826315fe) (w 0xcda046c05d005a 0x1745dc808d076e 0x1e8a02ec0530ca6 0xa0c1bc408d989e))) (q (q (w 0x15fc046816901da 0x1b24099830b0ba6 0x194c3a780010f6a 0x257a048c02d00a6) (w 0x2c6c3ea84fd0aa2 0x11640e1856b05d2 0x15f42df89790492 0x167c2d183b11136)) (q (w 0x3040468c41096a 0x8a411a825d02d2 0x1f3c1ba86c9010e 0xb402986530e9e) (w 0xc741b982830cc2 0x258a043c7b500ba 0x24414b8053036a 0x1744c5805d010e))))) (q (q (q (q (w 0x1760298653083a 0x233a043c41d0d91 0x246029865300ba 0x1ed205fc41d0ca5) (w 0xa3c05f874f0182 0x2f8c59e816904ba 0x14c05f40c18ca6 0x2340b48a0c817f)) (q (w 0x2540c280810d52 0x1f543d181f71792 0x1d3c36487b50f9a 0x14c0168653017e) (w 0x29a435440818122 0x1ed43e687d50f46 0x202046c62f0e9e 0x244029802d0182))) (q (q (w 0x3060db8c428103 0xd0403284e506e5 0x6dc06085490906 0x2fc4ae8be10376) (w 0x20401680530122 0x2440db80531886 0x2fe20e895c8103 0xde2060c2730ca5)) (q (w 0xcfc0e040fd84fa 0x744469412586ea 0x8c40a241859532 0x252c1ba837901e6) (w 0x24ca079c2e90a7a 0x31341ba419785fa 0xb2419587c48383 0x21bc44d830b08aa)))) (q (q (q (w 0x7165e08bc30b3e 0xd2c506819300cd 0x194c20e87a280cf 0xbdc174421780a6) (w 0x6ac1c2891a849b 0xafc364425f834e 0x932104c6c10412 0xe841d7427783aa)) (q (w 0xa2e24687988513 0xa7214ac5150a01 0x118c53f41038206 0x5d60ba832c853b) (w 0xa6a079c12501e5 0x6842db41258892 0x31e06780c68343 0x1ed201dc3950075))) (q (q (w 0x9cc5af40cf93ea 0xd1c1a18b7c8537 0x2fc2b442a18ad2 0x244029834d0ca6) (w 0x229c2cf8bc2817f 0x2f8404a816b054a 0x1ed4094832b010e 0x1aa434287d50e9e)) (q (w 0x19c000841d0c5e 0xb404880530ca6 0x21e05f82170102 0x168c2be849709c5) (w 0x12f4364809510fe 0x2cf42b3816904ba 0x1aa410b834d17c6 0x2444ae87cf00ce))))))) (q (q (q (q (q (q (w 0x14c329841d0e9e 0x14c0338477005a 0x19e04080870122 0x20c04a887b0ca5) (w 0x1f8c0348564810f 0x287a048c48f091a 0x3a05fc2370472 0x1932007c0c516a6)) (q (w 0x1fc03340c59782 0x324033407f836e 0x1fd40cb86cc8193 0x2c5435541298d5e) (w 0x1c6403f89db0192 0x2cf402e407f80ce 0x1fe016807f00ce 0x5ae03381bb00b9))) (q (q (w 0x14f44b181450831 0x1720a2c07f00ce 0x19c0b58145036e 0xbb45fa8a3a80bb) (w 0x1e143e5805d05d2 0x14e0298653083a 0x9bc2a6801d0159 0x74416a80c900e2)) (q (w 0x14c04b800515ca 0x9f41bc819506e6 0xd8200ecac900ce 0x74626825303fe) (w 0x25c1b983790326 0x2b24029807f04fa 0x65c354401d805a 0xa5c07281930d92)))) (q (q (q (w 0x19c17482ed01e6 0x6d41ae405d8e9e 0x1740ed894d036e 0x74329841d0faa) (w 0x1403f8ac9005a 0xb54396401d80a6 0x2b944a6824f03ca 0xb6002853d1496)) (q (w 0x2a54329841d15b9 0xb417480f30382 0x740b4837506f2 0x19c29e8a4b042e) (w 0x204029800d0022 0x175452a864e803b 0x17342bf85db0782 0xb6511830b0ba6))) (q (q (w 0xb432b81790d7d 0x16640ed82ed01ca 0xa5c0ce8157023e 0x7c000818712c6) (w 0xab2016c653003a 0xf741df405380b6 0x137418387cc80bb 0x1904186856f03ee)) (q (w 0x19e0b1859f10de 0x1db2038c31b0d7d 0x2f0c033857f07de 0x1c445082931782) (w 0x1fe00e801f0c5e 0xa4c5e0861500cd 0x86c31780711142 0x19e00e8653003e))))) (q (q (q (q (w 0x16cc3fd82ff0d15 0xc341b4842903ee 0x20600e801f0eda 0xc8c2b584bd0e39) (w 0x186c2ed8081063a 0x167c406857f10de 0x1a41518bc11786 0x20600e801f0436)) (q (w 0x7dc1da84610315 0x1b3c34a86bf17a6 0x32636286c70d92 0x7c064808100cd) (w 0x1aa2033c01d0ca6 0x20619186b31576 0x1db414b842d1625 0x53a040c0810616))) (q (q (w 0x1d9c3b487650bd2 0x15fc43780810193 0xa8c5e08bc30b3e 0x20600e821b14ea) (w 0x19044fd861509b9 0x2f0c2cf886f1136 0x4fc03888a11782 0xa64319855681e7)) (q (w 0x10f421b801b0656 0x1a0c353873107ba 0x1bb43bf87b70f42 0xb84352401b874a) (w 0x6c109832b0d62 0x190430789fb08fa 0x167c40680cf1136 0x13c40648bc3003a)))) (q (q (q (w 0x1a1200dcbc10c5e 0x1c2067c3bd105e 0x3cc00dc0cf0036 0x30f432740718c5e) (w 0xa4c1f284bd0ca6 0x1afc1da832b0e06 0x1b2436786d70d2a 0x18bc03886c50d8e)) (q (w 0x1b244a486d480e3 0x25b426b848081e7 0x21a430780f3027f 0x1b3c1da82c314ea) (w 0x1b2434a84610d8a 0x4fc36841458d8e 0x3ce36483e301e6 0x25b461482391931))) (q (q (w 0x22140f8890a827f 0x1af20a7c4ad023e 0x302429a86c1003a 0x1afa0abc56b063a) (w 0x51432583b5029e 0x12f453a84c90d9e 0x186409f86d502ae 0x185c30785e310d2)) (q (w 0x1a5423086c501e6 0x1b02079c6c70d92 0x1b54442801d18ea 0x23fc35f413f88c2) (w 0x142c2a582270846 0x1b242308825122a 0x7436083350d8e 0x26441e741458d2a)))))) (q (q (q (q (q (w 0x37a0a7c6110c82 0x1a5c30a83fd0a2e 0x2c143278aab0e4a 0x279c1f186d107ca) (w 0x1b1436181450866 0x1a407986d7027e 0x1b1c3648695077a 0x1cea06fca890ce6)) (q (w 0x3ce49585f913a6 0x11f4307886905c6 0x1d9c169814e827f 0x1d1c0828146828b) (w 0x17e43458771066a 0x740a2892b024e 0x21a430b859b027e 0x37c067847d0c1e))) (q (q (w 0x8e410e87da820b 0x30a43298c8107ea 0x224333845312da 0x49c0878083012a) (w 0x185c2d38a2f1256 0x2af2087c60f10d2 0x1f142a589d11392 0x33c034810f0f72)) (q (w 0x1d9a087c0ef01be 0xc740918bf311f2 0x1a0c3988c2901d6 0x41408780f30f8a) (w 0x185c2d385e300d2 0x33c23e860f10d2 0x24c0fc40f381be 0x12a4428821f012a)))) (q (q (q (w 0x23fc23f869b16d2 0x4b409883f50a02 0x2664164897910d6 0x1ac433886a7076a) (w 0x185c2d380f30d42 0x11f4307861910d2 0xdea079c0df019e 0x1a94093845307ea)) (q (w 0x183c43480f30f42 0x3ce06f80cf08fa 0x41656d805f0415 0x43e1928c3913b1) (w 0x4b619282cb1079 0x27a09fc20f15b5 0x2e7c12b414589be 0x139a0a7c05f028f))) (q (q (w 0xf4426584eb0fe6 0x354299810882af 0x37c0208a870032 0x4329801d01ca) (w 0x95c0ae82b50862 0x17c46d820f0746 0x8e41178a19000a 0x137c39a81b5046a)) (q (w 0x146c4f4829700d2 0x27c1fe8501083e 0xe5437b80c7072e 0x4a41f640198822) (w 0x35421880e50a66 0x14020c15d0746 0x12ec50c80591612 0x236c02b804081ab))))) (q (q (q (q (w 0x8fc06a8211000a 0x1afc17f89428083 0x1b2436b81e10daa 0x5f451f40578ce6) (w 0x7c00080570082 0x77a020c01d047e 0xd6c020865304f6 0xe44034801d055e)) (q (w 0x107c14b89e90a36 0x31c25e83fd0a02 0x3c20883950dee 0xe5c04f8019099a) (w 0x5a40ac80b88033 0x27a400c88408083 0x2e624583308033 0x2f2063c9e91081))) (q (q (w 0x204c3fa845f076a 0x184206ac533108e 0x4cc19280b9094e 0x3543e1880908be) (w 0x940e6870907da 0x18b205cc8fb0292 0xe8c015802f000a 0x2e400080fb0862)) (q (w 0x31c00e82af0b76 0x27a42088397072a 0xff4280850b0dee 0x26da00cc51b0032) (w 0xae4f885411142 0xbe36b83cd13f5 0x50409e805502bd 0x194c04a80668173)))) (q (q (q (w 0xcbc0ac40c781be 0x19ec17f875c81ab 0xd9400d80de8213 0x4a60c888288037) (w 0xef209eca1511c1 0x5ae0b488fb1652 0x5e628085450861 0x40a0c3c3e30405)) (q (w 0x235435480ed0092 0x1b2434280eb02fe 0x114c43981828207 0x5fe3d087b308be) (w 0x60e1a38b790ad5 0x1b143d081330e95 0x60451181c48317 0x37c295867e8303))) (q (q (w 0x18bc04680c70436 0x74329801f0002 0x1e8c087874a811b 0x117c2c541978f42) (w 0x3b402980d48377 0x11842c5405382d2 0x1e8c3d886a50d02 0x194c063801f0f42)) (q (w 0xf5a0e0c01d0002 0x1d5c3ac869d024e 0x7963a5874d0ebe 0x7e60b4837911f5) (w 0x5a40fc837905f1 0x1e439a809e83f3 0x3c10082ba8407 0xc9409981548417)))))))) (q (q (q (q (q (q (q (w 0x1f3c42a874f0cc2 0x1b243da87a30faa 0x1dca0aac18f02d2 0x200c3df8759025a) (w 0x5564708154831f 0x85e1ec83d30965 0x297a10fc09514b9 0x9dc5d9422789e6)) (q (w 0x28640d389bb040a 0x83c4ad82af127a 0x154c1e6423796a6 0x9a42de86e30c82) (w 0x6640558a23058e 0x1040ae862f01be 0x85c25e88db00be 0x514032821106b6))) (q (q (w 0x38400e865300d2 0x299c23482370002 0xb22032c1f10032 0x16f4371889b018a) (w 0x24d451182c704d2 0x18bc06f81990726 0x57404f83b10082 0x8b4117871b0282)) (q (w 0x6d4114822b040e 0x194c03481f100ca 0x8dc00080e1003a 0x19600c8a6708d2) (w 0x22b417a83e30315 0x58c2ce80dc818b 0x6640578a23018a 0x1040ae862f01be)))) (q (q (q (w 0x17c02c84bd0472 0x12ec25a8b9f11b6 0x8dc0328b651432 0x1a4000865301c2) (w 0x299c00e84690032 0x19042a98a5a80b3 0x7445d440658b3e 0x804106800f034e)) (q (w 0x19425e84b51056 0x3c1008146818b 0x196c0728083175e 0x11a406f80c50246) (w 0x31602c813f14ce 0x31206ec8db0281 0x8941ad40c58c5e 0x674101815c828f))) (q (q (w 0x10406241a781aa 0x6403480e1034e 0x4fc0a3846901ba 0x316533801d00b2) (w 0x3c100814f1431 0x31407d80dd975e 0xcca02cca6700b2 0x4062c13f01ba)) (q (w 0x140421680c481bb 0x2102062c0590a16 0x51e108813f855e 0x2ac30b85c3058d) (w 0x10431781990662 0x741ad85bb034e 0x83c46d805f0666 0x7c42a58217028e))))) (q (q (q (q (w 0x108c2818b65028a 0x6421680dd01c2 0x31432985010802 0x17e03480590a16) (w 0x83c0ed82ed0665 0x314280842d000a 0x17c0da80590a16 0x66449a81808157)) (q (w 0x1041c9862f01be 0x7404f815d0762 0x8a411685990e36 0x6c41028a67045e) (w 0x6d40558a1912fa 0x384062865300be 0xfd4216840101ba 0x3bc2818501052e))) (q (q (w 0x6403480590a16 0x97c13b852e80b3 0xa2202fc469127a 0x2c1ce89d1006a) (w 0x1334007849b0032 0x1645a98157013e 0x2540bb84fa8157 0x1bac2e486750396)) (q (w 0x31636e86f30bb2 0x37620082b30a11 0x185c01885c30a85 0x5ac086809d1446) (w 0x108c2168a5f0076 0xe744bd80350742 0x374062800b0156 0x286410881f100be)))) (q (q (q (w 0x27c266800f0032 0x194c0008b5302ae 0xec01e403580b2 0x127400084230856) (w 0x3c00c8011073a 0x2d4c0ab809f099a 0xee01a800500b2 0x127401d808b12f5)) (q (w 0x6401a8011073a 0x55c04f84cd001e 0x14ba01ac05916a6 0x9ec00c833315f6) (w 0x13340078035020a 0x1645a98157013e 0xd413d81df0077 0x55c04f84cd001e))) (q (q (w 0x1d8a01ec05916a6 0x1b0c3c2879f025a 0x20c01e87490f02 0xec00e81d104b2) (w 0x3c01a827b020a 0x1640ab809f099a 0x1b4582400f96a6 0x59c313403595f6)) (q (w 0xd601a897b085a 0x63a01dc18b0351 0xec04a803d87c6 0x17542d1857d0272) (w 0x15340fc849514ea 0x10a4216865312f6 0xbb40c280e501f6 0x6e40da801d1386)))))) (q (q (q (q (q (w 0x16600c800f006a 0x1ecc49b804b0f59 0x1dec3d287a30f56 0x672025c095058a) (w 0x5640ae86e100de 0x58c1e0811f13b2 0x1704411857f0bb6 0x63c3e7405f8492)) (q (w 0x5a405c804080db 0x1b4133805e8083 0x10453a804b00ce 0x7c000806906b6) (w 0x3841c7801d0ca6 0x70c0ea81d10002 0x3c01a81b508d2 0x6b448d40358032))) (q (q (w 0x15340f6805880bf 0x64214842d12f6 0xd601a82ed006a 0x67451180d500fd) (w 0x16600e8069108a 0x674511815f00cd 0x8cc11882870ca6 0x1fe00e806904ea)) (q (w 0x2aac55686cb021d 0x1c2c54b832717a2 0x38403f409f8c86 0x50203fc2750002) (w 0x23842dd405b80b6 0x15bc2a884e28157 0x217c1cd816f0afa 0x1b42ea82670b46)))) (q (q (q (w 0xec00f8a75012a 0x67412d86970ca6 0x2fb40a0806100b6 0x1040ae815f023e) (w 0x504516403b803a 0x1dc039807b033a 0x217c133806c80c3 0x7c10480530106)) (q (w 0x194c0168a3b11fa 0x8ac2508255071a 0xec18e835f0462 0x74007806900c2) (w 0x11a407080e500be 0x142c01a88af0c86 0x15340f784950a02 0x10b44bd84290a12))) (q (q (w 0xbb407f80fb0032 0xee0388080805b 0x14e31681ff04b5 0x1bec063803b0106) (w 0x167c437889b005e 0x18bc06f821b0246 0x14243218297005a 0x39407d842d115e)) (q (w 0x74007805f05da 0x10b4284402d806a 0xb4175805f85ca 0xa6c0ff813c80e7) (w 0x2340eb87110772 0x108c586854b0b76 0x20c00e8199070a 0x232a046c2970076))))) (q (q (q (q (w 0x9742d58bc11142 0x31650a825703ca 0x1bac306829d0dc1 0x7fc2f588750dde) (w 0x740eb80c503e2 0x1df434b804a818b 0x194c063801f1446 0x25ec321850b018a)) (q (w 0xa5c04688af0a02 0x37c01d808300e6 0xd4234800f0032 0x7410d862f005a) (w 0xeb427f8cb08077 0x4945b9844910b2 0x75c02f80190a5e 0x160a039c02d0002))) (q (q (w 0x2a5c1938bb71142 0x2d240cf87db0e16 0x13b463f801d03fe 0x66c05380390946) (w 0x108c08b81190b4a 0x140c28081a507ea 0x40eb807301de 0x6431780e30076)) (q (w 0xd4234801d001e 0xee201dc02d00be 0x9cc09e407383fe 0x16ec12b825d013e) (w 0x1ff41da810a811b 0x1ecc36b87c50ebe 0xed40858148813f 0x29e56781cd07da)))) (q (q (q (w 0x1ef43ab812d0ee1 0x211404f80a70d9e 0x1cc0468083012e 0x6941fa85a50b76) (w 0x3c07785030a02 0x75c01a801d08d2 0x10c2039c02d0002 0x112442c84ff074e)) (q (w 0x75c039852f16e6 0xb402f80190002 0x35402d88ee80e7 0x7fc0a0408d82be) (w 0x27e477825702ba 0x1724372812d0dc1 0x25c37988750dde 0x9cc04f40978106))) (q (q (w 0x108c457409f80c2 0x25c04f40a78a8e 0x1840eb808d033a 0x99c2ef408d803a) (w 0x27e53a804b00da 0x57406a831d02d2 0x2c2cc80590d2e 0x194c0ed801f000a)) (q (w 0x29c2e88061011a 0xd400e800f00d2 0x38401d802d0386 0x16234801900e6) (w 0x8c411c84eb013d 0x7c2cc815d063a 0x184046865303b6 0x6ea02cc1c3003a))))))) (q (q (q (q (q (q (w 0xc9c5568b67064a 0x1643858687152e 0x38400285bb11f6 0x64034803b00e6) (w 0xd400e8469001e 0xb402f89eb005a 0x31ec0a18ac8800b 0x2b4537402d91de)) (q (w 0xa40ec82bb045a 0x6d400281dd0046 0xd41398a6e806b 0xd60da800503b2) (w 0x14bc01a82750775 0x2c014802d0666 0x1400c81d903ba 0x14c329402d836a))) (q (q (w 0xee0418a23006b 0xbca02cc9a500b5 0x167c03286410496 0x20c025803480b7) (w 0x16ac450805b0cb6 0x86c3178a7503ca 0x413a8b58806b 0xd434b803b00e2)) (q (w 0x142c0f5802d001e 0x6400283330a5e 0x9541158372806b 0x194a01dc00104e2) (w 0x6c04181f5043e 0x18bc01a803b01be 0x1401681bd001e 0x7ac1428a668037)))) (q (q (q (w 0x6400283330a5e 0x1c006809a806b 0x67406a80e10077 0x57406185088097) (w 0x95404b822b0802 0x1a413980770132 0x5540ad405b80b2 0x12c119823104ea)) (q (w 0xb4029805900b6 0x6400d8035001e 0x2d640aa406180d2 0x954115822d02b6) (w 0x16402d804b00c2 0xb4007806900a6 0xb601a801b0032 0x12e07080c3138d))) (q (q (w 0x269405c82310391 0x1a40ce8a5f01aa 0x12c01a801b000a 0x14e00c802d0002) (w 0x297c53283e302fd 0x47c4d28a3d07ea 0x14bc34b850b001e 0x140f580190666)) (q (w 0x61c532400f80a6 0x5740b4831d14be 0x1a5c03b800f01aa 0x4329804b00a6) (w 0x14bc00d8035005a 0x1a40f583330a16 0x5e2007c0050032 0xe141c084ed0202))))) (q (q (q (q (w 0x2c4434b82870016 0xf941f18a651082 0x6452e8a5f01ba 0x2b2200dc00f000a) (w 0x7f415d827304ea 0x6d4007801b0002 0x3194532400f800a 0x88c4208a5d07c6)) (q (w 0x1463b8005001e 0x3b2002c00514be 0x1454420400f8002 0xb6002801b8666) (w 0x6426b807f09d5 0x1c1a01ac469000a 0x14cc3cd40538266 0x13541318b770f16))) (q (q (w 0x14048801909d6 0x16e016803509e2 0x1f418e885f0291 0x288c025801f00ce) (w 0x3ec32980ed033a 0x59c13d828d01ca 0x74002801900d2 0x16c131825d006a)) (q (w 0xd427880050122 0x127c321405b805a 0x16c44b85150276 0x64034802d006a) (w 0xb627880050122 0x173c47d81330f69 0x99c0fb8095102a 0xfb40e687090292)))) (q (q (q (w 0xd600e801f0f22 0xfb40a489890e0d 0x9e412e80ed004a 0x7401a8653030a) (w 0x3ec5d7405b836a 0x47c37140618002 0x2ec0fb809502ba 0x734384814904ce)) (q (w 0x7c18e879107da 0x2ec1f64065803a 0x9e40ce807d004a 0xf640328653030a) (w 0xc742b5804109b6 0x14048806900b6 0x74234802d09e2 0x64030804b036a))) (q (q (w 0x1ce21184c680b7 0x16e002805b052a 0x30a44b682390c85 0x2f04210407d912e) (w 0x20c02f82a30cb6 0x70453a825704aa 0xd5c118822b0436 0x1db203fc01d063a)) (q (w 0x20ec3f4405380a6 0x86a029c0530afe 0x14c046c16902b6 0x20c02c8a75042a) (w 0xd43294053803a 0x14e02982570002 0x19c0cc80a91445 0x79c025859902ba)))))) (q (q (q (q (q (w 0x95c000865303b6 0x8ec145801d0032 0xb403f856b046a 0x16c034807d04c6) (w 0x19e27880050122 0x64025815d0101 0xb403f856b0476 0x16c034807d04c6)) (q (w 0x20c27880050122 0x14b4384408180b2 0xe7c3f48133039a 0x4445b984ff0862) (w 0x23453a815d02b6 0x32204dc069003a 0x234040809b0176 0x20c02c8a75042a))) (q (q (w 0x8d40298569003a 0x1fc2b5828b0476 0x24402d807d04c6 0x1a4002802d09e2) (w 0x14c03382ec80a7 0x194c032803480a7 0x17c0258b450082 0x8ec11a805301f6)) (q (w 0x1f4131807f0ad6 0x1a400e846900b6 0x13c400280910032 0xa443bb4019805a) (w 0x1400c801a805b 0x213c0ab89dc8033 0x1427880910032 0x1ac039807c8037)))) (q (q (q (w 0x1a400c801b052a 0x6627880050122 0x145414a84230a95 0xc8400c4005800a) (w 0x14420401b800a 0x10b400d84ff05d6 0x6448d88408037 0x57a002c01b000a)) (q (w 0x2b2200cc0e1033a 0x2aa40a18b7d04e6 0x6e0028b7d070e 0xf4c5c387250031) (w 0x110422284d30942 0x662a5854913a2 0x15425b83d30785 0x109c01840358476))) (q (q (w 0x152c04e80430852 0x2e1c0d583930092 0x418c80630786 0x31ac4e8854a8063) (w 0xe1c0ec80190062 0xabc1598b7d0912 0x13f400d8001027e 0x40a00cc069000a)) (q (w 0x1ccc3e687cf0572 0x6e3da87a30faa 0x6600280190c29 0x1fda018c57f0605) (w 0x187c1f187bf16d2 0x272c41240318062 0x187c30c86130c7e 0x1eb416c82df08be))))) (q (q (q (q (w 0x1dec3d087a50f66 0xc629e84f10062 0x5a447d801701d9 0x13ac2eb801b0062) (w 0x8bc39c80010ca6 0x640f8820503fa 0xabc5be848908fe 0x1a400284fd0542)) (q (w 0xb9c4e680f28033 0x86c31780df026a 0x6ac0278ac88037 0x447782550052) (w 0xc7415782b30036 0x13f41508a390622 0x6419d834500d2 0x28e4275800516fa))) (q (q (w 0x1a427e82a10472 0x2df400c833b068a 0x178c1d9401b800a 0x35c19884b90c2e) (w 0x1114432402989d6 0x4d4014854b0a92 0x82c000865301be 0x8e4317821b0036)) (q (w 0xc7419d83451472 0x13f415782a10032 0x660028b7d00d2 0x37c09a893511c1) (w 0x10c422482eb0332 0xe5c28283a30a5e 0x2db420084eb0726 0xe2c03181ab0786)))) (q (q (q (w 0x8c411c88bf0436 0xd418e833b068a 0x1a40c18205062a 0x145be80191562) (w 0x185200cc0050c2a 0x2df4138801b8416 0x16d2014c01d000a 0x229c588832b0092)) (q (w 0x4cc00e845f07ca 0x281c41d859f031a 0x254171801d14be 0x12457a4031803a) (w 0x297401886c901be 0x2df401480010ca6 0xc600e8019000a 0x5a40248829001d))) (q (q (w 0xd615d8000801f 0xa0c1bb822b003a 0xc40b4800f02da 0x37a020c00516fa) (w 0x3c0208043819e 0xc60028b7d0062 0xddc11580350085 0x5a4007816d0506)) (q (w 0x3e00e800516fa 0x7c425b84cd0871 0x167c1d8886f061e 0x2f04317865b038a) (w 0x185452f8a07043e 0x145be80290ca6 0x7400c8031052e 0x1824325400f801e))))))))) (q (q (q (q (q (q (q (q (w 0x18ec138820b0ba6 0x37c34a8bd30002 0x3c36386d70d7e 0x640028b7d0c5e) (w 0x3e0188297003a 0x1ec1e184b70c29 0xd3c0ae822d0476 0x3406580c3001e)) (q (w 0x2df40348031056a 0x3e00e8019000a 0xd442b584d10c29 0x145be8069001e) (w 0x30a411c896c801f 0x1ecc0cb87648053 0x212c3b240318d8a 0x13ac56f40358e96))) (q (q (w 0x156401740419936 0x22842cf889b0c82 0x18bc064865b0546 0x10e30a8004805f) (w 0x126530806d0da1 0x124571808914e9 0x8c4422856b0062 0x16a412e8273046a)) (q (w 0x1a400080430416 0x3c00c800516fa 0xbc4c381888087 0x8ec12b80830076) (w 0x2c7c25e82390516 0x297a017c20b0082 0x3b400c803118d2 0x24ba01dc00f0086)))) (q (q (q (w 0x2874070841f056a 0x10411c823b02be 0x145be806900e2 0x974021819d0032) (w 0x3c01d82691446 0x145be8269130a 0x10601d825d001e 0x974020802f0ca5)) (q (w 0xe1c076819d0076 0x3c00c800516fa 0xbc44a1402f8086 0x78435f86c10ce6) (w 0xee36486bd0dae 0x73a020c1750d09 0x1d2c3b28681064a 0x6a024c72f0316))) (q (q (w 0x140178b7d04e6 0x281c0968a6c8037 0x634024809505c6 0x2bac051404994be) (w 0xec1f184bd0da2 0x194c52f80490d8a 0x10c00c802f0036 0xa4420401b801e)) (q (w 0x6c0028b7d00d2 0xbe01485ba8037 0xec435784610179 0xa44ea89e3004a) (w 0xbc21e85330c2a 0x2dac226402580d2 0x15ac2308231017a 0x278c26883b10d6e))))) (q (q (q (q (w 0x943bb861513aa 0xfb4034802f0052 0xa438380690052 0x9b4545402580d2) (w 0x1a4017802501be 0x9603480290cc6 0x4b4087825d010d 0x19f4341867b0d26)) (q (w 0x165a014c6850d02 0x9740878b4107c6 0x194c1398660805f 0x176c406817b12fe) (w 0x4cc01787d513b2 0x9cc267402f84ba 0x7c3b486530b52 0xf2017c4a5005e))) (q (q (w 0x7c3b486530b52 0xf8c4c2806c8077 0x8fc0d0403d810e 0xfbc14b804512c6) (w 0xc34185804383c6 0xc944ec84170eda 0x282401e87c70faa 0x15fc43785db0076)) (q (w 0x21c41d859f101a 0xa42528219005e 0x4cc1b380250c2a 0xda408381608077) (w 0x17742cf861108fa 0x1d9401a845f064a 0x4cc01d87a30f66 0xd9c01286150052)))) (q (q (q (w 0x1d643928656806b 0x1d3c3a583e307ca 0x197a01ac615006a 0x25401dc0870182) (w 0x276201ec16312fe 0xc2c4eb8a090086 0x21bc2ed876d061a 0xf42cf880d0afe)) (q (w 0x1edc30a84a50432 0x3c201ec3250f42 0x27640f1850f0af6 0x20342ed89d71412) (w 0x3a40b24043864a 0x9740d780870aee 0x8644eb89d903c6 0x171c14f81fa808b))) (q (q (w 0x15b42bb85750b72 0x974043816501d2 0x177a024c4a50432 0x171c14f81fb038e) (w 0x59407485770b72 0x254044803a8097 0x1734024804a8077 0x129410c80450bb6)) (q (w 0x1745f74045864a 0x194c46885df0926 0x17d455f85a9099a 0x17cc0228a090bb6) (w 0xec0b280e91406 0xf4095812f0086 0x211c3dd83250f86 0x1e843e2874d0ece)))))) (q (q (q (q (q (w 0x1ed4376877f0f6e 0xb6c10c84f1006a 0x9430a8029094a 0x1c94327402586ce) (w 0x1b143648a8b07ca 0x2dca012c615004a 0x3c00d80250562 0xa60028b7d0032)) (q (w 0x2dcc27e85a50155 0x95c0eb8029012e 0x185410085a904aa 0x3c00d80250002) (w 0xd600c800516fa 0x974018802f0981 0x430a85a9006a 0x64007801b004a))) (q (q (w 0x2d72017c00516fa 0xc607d8b7309fa 0x16a4018802f07d9 0x3c01280010c2a) (w 0x1400d8b7d0032 0xd61398464805f 0x430a85a911c1 0x64007801b004a)) (q (w 0x95201dc00516fa 0xec139803516c2 0x8041c382b10b76 0x430a85a90062) (w 0x6c5be800f004a 0x1b22018c019000a 0xd4422803b005e 0xc456580290356)))) (q (q (q (w 0x6c01286150002 0x145be8019001e 0x247c27e82ea8053 0x6c01280fb0052) (w 0x1a45be8019001e 0x12bc12a400f800a 0x74464083ef05de 0x3c13c8005070e)) (q (w 0x6e13c81d28033 0x89a012c0f51251 0x3c13c84650032 0x9e4232801914ca) (w 0x12c41ac4029801e 0xfe2017c4eb09da 0xbc01440318886 0x9e423280050032))) (q (q (w 0x77a00ccac9001e 0x9ec017827b070e 0x66002800f0032 0xba41ad84fd11cd) (w 0xa60da81e91386 0x242c0b981d504d5 0x13a41b1835b0962 0x140348029158e)) (q (w 0xfaa014c00f036a 0x22a01acac3025a 0xee24d8c9f0996 0x217c5a083250211) (w 0x3942dd8057103a 0xa340b38b7b1446 0x1fd201ec00104ba 0x293c2998847025a))))) (q (q (q (q (w 0xfb404a803508fa 0x1754406860f039a 0xbb42dd805701ca 0x13b401481e9172a) (w 0xd9c25e84b1007a 0x194c00f831f0002 0x1224007803b0032 0x210200fc005070e)) (q (w 0x3c05b801f0936 0x13b41468c788053 0x3c05b801f0052 0x99c0208732803f) (w 0xc2436487690f9e 0x2fec364402994ba 0xd410f8a8a806b 0x6400086530052))) (q (q (w 0x2b9457f4019803e 0x10a443e40298a96 0xa427e82eb05d2 0x213c00781b5000a) (w 0x1430a801f0032 0x74110800e800b 0x1400e8439000a 0x16002801d14be)) (q (w 0x1a44cb83990e29 0x108c4f3400f800a 0x1428c85050033 0x297a014c5bb003f) (w 0xa60028029054a 0x17e433781930d71 0x1a4c1ba80eb07ca 0x10cc2118449043a)))) (q (q (q (w 0x1b5c3e287430f66 0xa4002800f13ce 0xd447889f0806b 0x27c201ac00500d2) (w 0x1401a85190a3a 0x91c464865a806b 0xcc430b85c30b4e 0xa3c329862f012a)) (q (w 0xdd40b4827d0326 0xee16a837304ba 0xec01ec53513fd 0x146443c85190a9e) (w 0x65444a8ac88083 0xa402080438002 0x1416a8375006a 0x1060028519110a))) (q (q (w 0x1212021c04306e9 0x43433686170b4e 0x10c348803b008b 0x10436a87410f62) (w 0x146416a837502d2 0xd42a78029000a 0x5dc02287b08077 0xa3c65140418d22)) (q (w 0x48c165875c8087 0xdcc18e83390696 0x5dc07580410086 0x1f0c3a087b10d22) (w 0x14d4020c54f0daa 0xce410987268087 0x103c3294045863a 0x153c1098c4f13ee))))))) (q (q (q (q (q (q (w 0xc5c31185048093 0x11402487270552 0x183c30885a710d2 0x5dc21e88250c2e) (w 0x10c398867908be 0x21e4020803d0082 0x301c329403d910a 0xa3c13f8b11140e)) (q (w 0x209430b85a70942 0x17b42228433036e 0xdcc1ba81690e1a 0xf44f38423043a) (w 0x1401480350076 0x210201ac2e31512 0xec01a803d8b4a 0x44c214811c806b))) (q (q (w 0x108c216811a8077 0xec16b82cf0a0a 0xcd41b5403b800a 0x27c412188910482) (w 0xf428585190a3a 0x97410d8029000a 0xcd44da4041806a 0x10e4f888910482)) (q (w 0x86011802104b1 0xec010803f1591 0x1040008005036e 0x26f2010c0350336) (w 0x2ce2011c0050802 0x1d0435b867f05ba 0x224444289f10056 0x14430a80dc8057)))) (q (q (q (w 0x18bc16a82d10056 0xf428e850b0a32 0xa401a821b000a 0xcc0ee82588057) (w 0xaec5fc8119014a 0x10c219802b08ca 0xb5c28e86350c5e 0x8401e850b0a32)) (q (w 0x140db80010082 0x8601a821b0052 0x281a00fc01f1081 0x18440c682e30426) (w 0xaa42a5843308fa 0xd410d8029003e 0x1428c802101be 0x7e420800f0c5e))) (q (q (w 0x228434e83350ebd 0xac15480508057 0x8c007801f063a 0x3e00288410a32) (w 0x1a7c07589cd0bf1 0x146439487670cfa 0x8406f8841001e 0x3e01a8029000a)) (q (w 0x184200fc51d15ed 0x29b44128a071096 0x21042a58433031a 0x7c01a802905c6) (w 0xaa41688069001e 0x2e40ac4021800a 0x8c0b480208047 0xaa416782cd0556))))) (q (q (q (q (w 0x2a24034800f000a 0x210400c870c8043 0xa040174019800a 0xbe4298a068057) (w 0x1854588802b14c9 0xf945038c4f0ca6 0xbc30585a707c6 0xac2a588788057)) (q (w 0x140c28283f50846 0x6401480211512 0x6428c88408033 0x63200cc2e3000a) (w 0xa400c82e308be 0x1a4002800f003e 0xae4b580048033 0x147c03c8a350075))) (q (q (w 0x6fc10e850502be 0x36c42281690042 0x641b3802b0c6a 0x14007801f006a) (w 0xd9c06d898300d2 0xd4007801902d2 0xaf4423400f800a 0xbaa00cca4f0a66)) (q (w 0x3c00282a5085a 0x185c2d38122803f 0xd9c0ce810d0046 0xfac09380d08043) (w 0x11f45608ac307ee 0x48c2cf880d0c1e 0xca4312402b8c5e 0x2f2c2a9837f080a)))) (q (q (q (w 0x138422981f307ba 0x2b0c1fb840907d6 0x226c23e8331074a 0x2034307859f0c82) (w 0x57408f801902c2 0x524010802b00de 0xbac02380e507de 0xb5c28e863511e6)) (q (w 0x14144bb85090a16 0x4841b3801f043a 0xa4007801d054a 0x5b2002c069000a) (w 0x2aaa007c0ed14e2 0x1c3a00cc27304f2 0x1b9200fc0990066 0x1fba010c0f501f2))) (q (q (w 0x14001402989d6 0x68a015c5390007 0x11744404005800a 0x274438a402f88b6) (w 0x9e44d48018806b 0x13c4241401984e6 0xf627881a28077 0x27e201fc4f10a19)) (q (w 0x13c40a5404189e2 0x10c41d384ec8087 0x28740a0815a808b 0x1ccc0bb86bc808f) (w 0x5c439940498cf2 0x253c394404b8d7a 0x5a4025869b0626 0x12e025869a809f)))))) (q (q (q (q (q (w 0x2ccc00b8ad90869 0x20a45858736802f 0x12e025816914e2 0x402583130e51) (w 0xe457940498092 0x8c40da80bf009a 0x3e0078844809b 0x2c00889450f09)) (q (w 0x4600a80308017 0x544ce84710072 0xd9c422824502d2 0x14614388f48063) (w 0xc400e802b009d 0x5a44d7816c8057 0xae01580318436 0x13e018835306dd))) (q (q (w 0x5a40188353085d 0x9c223830480a7 0x2c40a9806f128a 0xc40158169150e) (w 0x15642283670072 0x2cc402bc44706cd 0x5f402a828d155a 0x21141b3803900a2)) (q (w 0x2f4202ac1690062 0xe4028828d1662 0x1bca028c1690062 0x54c0378115004e) (w 0x5a40288a870162 0x211402a83670072 0x11c4015800b073a 0x111c027803108de)))) (q (q (q (w 0x13c1b3800b073a 0xc4238846f0056 0x11c402b839c804f 0x9c018846f0d86) (w 0x284c13280a0809f 0x2cc058815300de 0x1445988aea80a3 0x21141b38039009e)) (q (w 0x1b0c1ce802b02d2 0xc42378471004e 0xdc45388b228057 0x9c015835300a6) (w 0x220a013c03102d2 0x9c3e486cb06a6 0x2c2c55540278062 0xc645c81508057))) (q (q (w 0xc4221404f898a 0x4e018801280a3 0x2742004c0310011 0xc454c40538062) (w 0x15e0188b9080ab 0x1ce202cc0311765 0xc401a405b8062 0x5e0188016806b)) (q (w 0xaa008c0310021 0xae0c8812914e2 0xc600185370f11 0x176047813102c5) (w 0x17e01880e71715 0x2a022c5110089 0xf8c014400b802a 0x2f7402b805b18c6))))) (q (q (q (q (w 0x26e2014c9e10f96 0x1104238834900ea 0x7a42a6804100a6 0x9dc12688e50bb2) (w 0xa44f0878b00c2 0x4cc09387550d5e 0xf441f86cd0f76 0x16340014029823e)) (q (w 0x58402e805e8083 0x15e01885ac80a7 0x53202dc0310ad9 0xc4209405d8062) (w 0xbe018802e80bf 0xfca018c5390091 0x16c2fd8085011e 0x116c22e802f00ae))) (q (q (w 0x15e04c84c2805f 0x2512016c5310059 0x5a4057826100de 0x211402b80b511f6) (w 0x7400580d280af 0x2c04001400b8092 0x27cc23880348093 0xfc001403586aa)) (q (w 0x319401a8bdc807f 0xf43c586af04da 0x14dc3fa80030a6e 0x118402086650006) (w 0x14dc23e882508b2 0xbc15b40358006 0x58c0b0809301ce 0xf7c29b86f50052)))) (q (q (q (w 0x185c30785a710d2 0xfc0248003006a 0xfc1f2803f07c6 0x1fd442e87ec805f) (w 0xec402e803b0fde 0x114c4cc845509ea 0x14c2cf889b0c82 0x1241f185370052)) (q (w 0x10ec21b847b0006 0xbc01f83dd00be 0xa600185370dea 0x2efa017c83f0005) (w 0x1f5a014c0030052 0xa600180290a6e 0xe9c21889950085 0x3ec07b88590892))) (q (q (w 0xa400186ad0002 0xa002c02f000a 0x160028029995a 0x2112017c01d0061) (w 0xc5a018c27304e2 0x5a456c82a70e3e 0x1e40084035800e 0x211401b80d9026e)) (q (w 0xd41ba80590436 0x140b48a271762 0x2201ac0010052 0x251400c801b003e) (w 0x40b4821b108a 0x6e0b483750013 0x251406d80f912ad 0x6c0078ad90436)))))))) (q (q (q (q (q (w 0xd4014800502d2 0x86c00b816c801f 0x140b4800f137e 0x13e4015400f8002) (w 0xddc13e80310366 0x46a00bc1691616 0x295a00dc0f90066 0x5c42289370502)) (q (w 0x7e00280290002 0x1e4015c051022d 0x21140078169008e 0x843b1821b01b6) (w 0x140148001002e 0x36c0b481168063 0x400b80210436 0x86002802902fa))) (q (q (w 0xc4010851114ad 0x5c49b817d0ec6 0x7c00280290002 0xffc07a80448043) (w 0x194400d84730b92 0x21140b480270a22 0x5c01086c3003e 0x295c00280290002)) (q (w 0x140148017126e 0x3d4015401b8002 0x6c023802300f2 0x5a406d80210d86) (w 0x5c422821b001e 0x6e00280290002 0x1e402a80370021 0x211410d816900ee)))) (q (q (q (w 0x5c00d8009003e 0x4600280290002 0x33400380511961 0x3d405980391262) (w 0x4442280d9003e 0x6c004801502d2 0xa400080170436 0x14e40054007800a)) (q (w 0xf5411e80af04a2 0x32c01b8013000e 0x4449880470166 0xc00d800901b2) (w 0x5c422821b02d2 0x1400780290002 0x3402b4007803e 0x1400b801f000e))) (q (q (w 0x13a003c0010052 0xa0402b400b9616 0xa4006800114ae 0x360028845126e) (w 0x3400580fd02d9 0x1c000800502d2 0x7429c804a8017 0x1694016400d8002)) (q (w 0x2114000801905aa 0xc0148007001a 0x169450b400f800a 0x3416682d516e6) (w 0x460028003000e 0x15411c804d14ad 0x9408b80370892 0x4400480f501b2))))) (w 0x24dc005800102d2 0x1c00688450436 0x3c00280030052 0x3))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153),(1,114),(2,32),(23,12952952865),(435,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (w 0x141b3802f0005 0x2 0x0 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h40 h59 h92 h95 h107 h111 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968144 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4163,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1053,(R u107 Z2106 107),Z3729⟩,⟨(R Z299 u66 66),Z1218,(R Z2537 u115 115),(R Z3928 u103 103)⟩,⟨(R Z559 u79 79),Z1418,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨Z790,(R u98 (R u65 Z1689 65) 98),Z3339,(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1087 18),Z2166,Z3809⟩,⟨(R (R Z352 u79 79) u103 103),Z1262,(R Z2696 u115 115),Z3947⟩,⟨Z619,Z1502,Z3003,Z4031⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1781 107),Z3463,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R u107 Z2252 107),Z3874⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),Z2761,(R Z3966 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z1532,(R u59 Z3075 59),Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1899 u103 103) u109 109),Z3542,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1187,Z2333,(R Z3909 u112 112)⟩,⟨(R Z509 u66 66),(R u59 Z1351 59),Z2859,Z3986⟩,⟨(R (R Z747 u31 31) u47 47),Z1551,Z3222,Z4065⟩,⟨(R u18 Z972 18),(R u40 Z2017 40),Z3618,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R u34 Z2126 34),Z3739⟩,⟨Z309,Z1225,(R u98 (R u82 Z2577 82) 98),(R Z3934 u115 115)⟩,⟨Z581,(R (R Z1469 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),Z4015⟩,⟨Z795,(R u34 Z1723 34),Z3378,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u111 (R u107 Z2203 107) 111),Z3823⟩,⟨Z400,Z1268,(R (R Z2721 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨Z628,Z1509,Z3013,Z4035⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3488,(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1154 u31 31) u55 55),(R u107 Z2259 107),Z3881⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2781,(R (R Z3972 u79 79) u112 112)⟩,⟨Z695,Z1536,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4052⟩,⟨Z934,(R u40 (R u34 Z1917 34) 40),Z3561,(R Z4134 u112 112)⟩⟩,⟨⟨Z249,Z1192,Z2343,Z3914⟩,⟨Z517,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2907 u119 119) u128 128),(R Z3993 u103 103)⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),(R (R Z3226 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨(R u82 Z1000 82),(R u40 Z2025 40),Z3633,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1070,(R u98 Z2145 98),Z3759⟩,⟨Z317,Z1229,(R u59 Z2609 59),Z3938⟩,⟨Z604,Z1478,Z2978,Z4019⟩,⟨Z815,(R u98 Z1732 98),Z3445,Z4095⟩⟩,⟨⟨Z139,(R u82 Z1113 82),(R (R u107 Z2220 107) u123 123),Z3830⟩,⟨(R Z404 u104 104),Z1277,Z2733,Z3956⟩,⟨Z633,Z1514,(R u63 (R u59 Z3019 59) 63),(R Z4040 u109 109)⟩,⟨(R u82 Z902 82),Z1852,Z3495,(R Z4112 u103 103)⟩⟩,⟨⟨Z218,Z1167,(R (R Z2297 u47 47) u61 61),Z3899⟩,⟨Z459,(R u82 Z1323 82),Z2788,(R Z3977 u79 79)⟩,⟨Z713,Z1541,Z3197,Z4057⟩,⟨Z948,(R u98 Z1937 98),Z3594,(R Z4138 u112 112)⟩⟩,⟨⟨Z276,Z1210,Z2375,Z3918⟩,⟨(R Z536 u43 43),Z1400,Z2912,(R Z3999 u112 112)⟩,⟨Z781,(R (R Z1653 u92 92) u95 95),Z3319,Z4074⟩,⟨Z1023,(R u40 Z2031 40),Z3661,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨Z88,Z1076,(R u98 Z2157 98),Z3801⟩,⟨Z332,Z1236,Z2690,Z3942⟩,⟨(R Z615 u92 92),(R (R Z1497 u95 95) u125 125),Z2995,(R Z4025 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1740 98),Z3456,Z4099⟩⟩,⟨⟨Z185,(R u82 Z1120 82),Z2240,Z3861⟩,⟨(R u1 Z420 1),Z1286,(R Z2751 u125 125),Z3960⟩,⟨Z652,Z1527,(R u63 (R u59 Z3031 59) 63),(R Z4044 u115 115)⟩,⟨(R u82 Z909 82),Z1868,Z3524,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1180 u95 95) u119 119),Z2329,Z3903⟩,⟨Z486,(R Z1337 u92 92),Z2795,Z3982⟩,⟨Z720,Z1547,(R (R Z3201 u61 61) u64 64),Z4061⟩,⟨(R Z965 u115 115),(R u98 Z1950 98),Z3613,(R Z4142 u115 115)⟩⟩,⟨⟨Z288,Z1214,(R (R Z2379 u109 109) u112 112),Z3923⟩,⟨(R u107 Z547 107),Z1407,(R u59 Z2928 59),Z4007⟩,⟨Z785,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3327,Z4078⟩,⟨Z1044,Z2083,Z3686,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,(R Z2115 u109 109),Z3733⟩,⟨Z300,Z1222,(R Z2538 u115 115),(R Z3930 u109 109)⟩,⟨Z565,Z1447,(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨Z792,(R u98 (R u65 Z1692 65) 98),Z3341,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1089 18),(R u111 (R u107 Z2197 107) 111),Z3813⟩,⟨Z353,Z1264,(R Z2697 u115 115),Z3948⟩,⟨Z620,Z1503,Z3004,Z4032⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u103 103) u115 115),Z3464,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1150 u31 31),(R u107 Z2253 107),Z3875⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2762,(R Z3968 u79 79)⟩,⟨Z681,Z1533,(R u59 Z3081 59),Z4049⟩,⟨Z917,(R (R Z1900 u103 103) u109 109),Z3543,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1188,Z2339,Z3911⟩,⟨(R Z510 u66 66),(R u59 Z1361 59),(R (R Z2881 u55 55) u64 64),Z3987⟩,⟨(R (R Z748 u31 31) u47 47),Z1552,Z3223,Z4066⟩,⟨(R u18 Z981 18),(R u40 Z2019 40),Z3619,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1064,(R u34 Z2131 34),Z3741⟩,⟨Z310,Z1226,(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z588,(R (R Z1470 u31 31) u61 61),Z2965,Z4016⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z3412,(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R u111 (R u107 Z2207 107) 111),Z3826⟩,⟨(R Z401 u104 104),Z1271,(R (R Z2722 u55 55) u61 61),Z3953⟩,⟨Z630,Z1510,Z3015,Z4036⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z3489,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),Z2265,Z3895⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2782,(R Z3974 u79 79)⟩,⟨Z697,Z1538,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4053 u103 103)⟩,⟨Z935,(R u40 (R u34 Z1918 34) 40),Z3582,(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨Z261,Z1197,Z2344,Z3915⟩,⟨Z518,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3994 u103 103)⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),(R (R Z3227 u125 125) u128 128),Z4071⟩,⟨(R u82 Z1008 82),(R u40 Z2026 40),Z3637,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1071,(R u98 Z2148 98),Z3762⟩,⟨Z318,Z1230,(R u59 Z2614 59),Z3939⟩,⟨(R Z612 u92 92),Z1479,Z2989,Z4021⟩,⟨Z817,(R u98 Z1735 98),Z3446,Z4096⟩⟩,⟨⟨Z172,(R u82 Z1114 82),Z2223,Z3848⟩,⟨(R Z405 u104 104),Z1280,(R (R Z2747 u119 119) u125 125),Z3957⟩,⟨Z634,Z1515,(R u63 (R u59 Z3023 59) 63),(R Z4041 u112 112)⟩,⟨(R u82 Z903 82),Z1854,Z3496,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),(R (R Z2299 u47 47) u61 61),Z3900⟩,⟨Z471,(R u82 Z1331 82),Z2789,(R Z3978 u79 79)⟩,⟨Z715,Z1542,(R (R Z3198 u61 61) u64 64),Z4058⟩,⟨Z949,(R u98 Z1938 98),Z3595,(R Z4139 u112 112)⟩⟩,⟨⟨Z281,Z1211,(R (R Z2376 u109 109) u112 112),(R Z3919 u79 79)⟩,⟨Z541,Z1401,(R u59 Z2914 59),(R Z4000 u112 112)⟩,⟨Z782,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3321,Z4075⟩,⟨Z1025,(R u40 Z2034 40),Z3670,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1077 18),(R u98 Z2160 98),Z3803⟩,⟨(R (R Z348 u79 79) u103 103),Z1247,Z2691,Z3944⟩,⟨(R Z616 u92 92),(R (R Z1499 u95 95) u125 125),Z2997,Z4027⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1742 98),Z3458,Z4100⟩⟩,⟨⟨Z186,(R u82 Z1121 82),Z2241,Z3866⟩,⟨(R u1 Z421 1),Z1288,(R (R Z2752 u119 119) u125 125),(R Z3962 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z1528,(R u63 (R u59 Z3036 59) 63),Z4045⟩,⟨(R u82 Z910 82),Z1874,Z3536,(R (R Z4127 u109 109) u115 115)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),Z2330,Z3905⟩,⟨Z497,Z1341,Z2802,Z3983⟩,⟨Z721,Z1548,(R Z3202 u61 61),Z4062⟩,⟨(R Z966 u115 115),(R (R Z1984 u47 47) u55 55),Z3614,Z4144⟩⟩,⟨⟨Z293,Z1215,(R u40 Z2446 40),Z3924⟩,⟨(R u107 Z548 107),Z1411,Z2946,Z4008⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z3328,(R Z4079 u103 103)⟩,⟨Z1046,(R Z2088 u43 43),Z3690,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R u34 Z2119 34),Z3735⟩,⟨Z302,Z1223,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨Z568,Z1455,(R (R Z2961 u123 123) u125 125),Z4013⟩,⟨Z793,(R u98 (R u65 Z1694 65) 98),Z3366,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1094 18),(R u107 Z2200 107),Z3816⟩,⟨Z384,Z1265,Z2700,(R Z3949 u103 103)⟩,⟨Z621,Z1504,Z3007,Z4033⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1810 34) 40),Z3465,(R Z4106 u103 103)⟩⟩,⟨⟨Z194,(R (R Z1151 u31 31) u55 55),(R u107 Z2257 107),Z3878⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),Z2776,(R (R Z3969 u79 79) u103 103)⟩,⟨Z693,Z1534,Z3111,Z4050⟩,⟨Z922,Z1905,Z3553,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1190,Z2341,(R Z3912 u115 115)⟩,⟨Z512,Z1381,Z2898,Z3988⟩,⟨(R (R Z749 u31 31) u47 47),Z1606,(R (R Z3224 u125 125) u128 128),(R Z4067 u103 103)⟩,⟨(R u82 Z997 82),(R u40 Z2020 40),Z3620,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1065,(R u34 Z2132 34),Z3756⟩,⟨Z314,Z1227,(R u98 (R u82 Z2586 82) 98),Z3936⟩,⟨Z596,(R (R Z1471 u31 31) u61 61),Z2966,Z4017⟩,⟨Z797,(R u98 Z1730 98),Z3424,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u111 (R u107 Z2209 107) 111),Z3827⟩,⟨(R Z402 u104 104),Z1273,(R (R Z2724 u55 55) u61 61),Z3954⟩,⟨Z631,Z1512,Z3016,Z4037⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),Z3491,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1156,Z2269,Z3896⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2783,(R (R Z3975 u79 79) u115 115)⟩,⟨Z698,Z1539,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4055 u109 109)⟩,⟨Z936,(R u34 Z1924 34),Z3589,(R Z4136 u112 112)⟩⟩,⟨⟨(R Z270 u2 2),Z1200,Z2345,Z3916⟩,⟨Z524,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),Z3317,Z4072⟩,⟨(R u82 Z1009 82),(R u40 Z2028 40),Z3639,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1072,(R u98 Z2151 98),Z3763⟩,⟨Z320,Z1231,Z2647,(R Z3940 u79 79)⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2992,(R Z4022 u103 103)⟩,⟨Z820,(R u98 Z1736 98),Z3451,Z4097⟩⟩,⟨⟨Z177,(R u82 Z1115 82),Z2235,Z3849⟩,⟨(R u1 Z408 1),Z1282,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z643,Z1516,(R u63 (R u59 Z3025 59) 63),Z4042⟩,⟨(R u82 Z906 82),Z1866,Z3498,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3901⟩,⟨Z472,(R u82 Z1332 82),Z2793,(R Z3979 u79 79)⟩,⟨Z718,Z1545,(R (R Z3199 u61 61) u64 64),(R Z4059 u115 115)⟩,⟨Z951,(R u98 Z1948 98),Z3596,(R Z4140 u112 112)⟩⟩,⟨⟨Z282,Z1212,(R (R Z2377 u109 109) u112 112),Z3921⟩,⟨(R u107 Z542 107),Z1404,(R u59 Z2915 59),(R Z4005 u115 115)⟩,⟨Z783,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3323,Z4076⟩,⟨Z1037,Z2064,Z3680,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1081 18),(R u98 Z2161 98),Z3806⟩,⟨(R (R Z350 u79 79) u103 103),Z1248,Z2692,Z3945⟩,⟨(R Z617 u92 92),Z1500,Z2998,(R Z4028 u115 115)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 (R Z1745 u66 66) 98),Z3460,Z4101⟩⟩,⟨⟨(R Z188 u66 66),Z1126,Z2242,Z3868⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2753,(R Z3964 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z1529,Z3071,Z4046⟩,⟨(R u82 Z912 82),Z1875,Z3538,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2331,(R Z3906 u103 103)⟩,⟨Z498,(R u59 Z1345 59),Z2804,Z3984⟩,⟨Z722,Z1549,Z3220,Z4063⟩,⟨(R Z967 u115 115),(R u40 Z2013 40),Z3615,Z4145⟩⟩,⟨⟨(R Z296 u66 66),Z1216,(R (R Z2458 u47 47) u64 64),Z3925⟩,⟨(R u107 Z554 107),Z1412,Z2947,Z4009⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z3335,(R Z4080 u103 103)⟩,⟨Z1051,(R u107 Z2093 107),Z3697,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R u34 Z2125 34),Z3738⟩,⟨Z308,Z1224,(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨Z575,(R Z1468 u31 31),(R Z2962 u123 123),Z4014⟩,⟨Z794,(R u98 (R u65 Z1695 65) 98),Z3375,Z4090⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1095 18),(R u111 (R u107 Z2201 107) 111),Z3817⟩,⟨Z396,Z1267,Z2710,(R Z3951 u109 109)⟩,⟨Z622,Z1506,Z3010,Z4034⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3467,(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1153 u31 31) u55 55),(R u107 Z2258 107),Z3879⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2779,(R (R Z3971 u79 79) u109 109)⟩,⟨Z694,Z1535,(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨Z924,(R u40 (R u34 Z1916 34) 40),Z3560,(R Z4133 u112 112)⟩⟩,⟨⟨Z244,Z1191,Z2342,Z3913⟩,⟨Z513,(R (R Z1388 u92 92) u95 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3992⟩,⟨(R (R Z750 u31 31) u47 47),Z1617,(R (R Z3225 u125 125) u128 128),(R Z4069 u109 109)⟩,⟨(R u82 Z999 82),(R u40 Z2021 40),Z3632,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1069,(R u34 Z2137 34),Z3758⟩,⟨Z315,Z1228,(R u98 (R u82 Z2587 82) 98),Z3937⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2977,Z4018⟩,⟨Z814,(R u98 Z1731 98),Z3434,Z4094⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),(R u111 (R u107 Z2214 107) 111),Z3829⟩,⟨(R Z403 u104 104),Z1274,(R (R Z2726 u55 55) u61 61),(R Z3955 u115 115)⟩,⟨Z632,Z1513,Z3017,(R Z4038 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u104 104),Z3493,(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1161,(R Z2275 u112 112),(R Z3897 u79 79)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2787,(R Z3976 u79 79)⟩,⟨Z701,Z1540,Z3177,(R Z4056 u112 112)⟩,⟨Z941,(R u98 Z1936 98),Z3591,(R Z4137 u112 112)⟩⟩,⟨⟨Z275,Z1202,Z2374,Z3917⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R (R Z2911 u104 104) u128 128),(R Z3998 u109 109)⟩,⟨Z780,Z1646,Z3318,(R Z4073 u115 115)⟩,⟨(R u82 Z1012 82),(R u40 Z2029 40),Z3641,(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1074,(R u98 Z2154 98),Z3764⟩,⟨Z329,Z1235,Z2652,Z3941⟩,⟨(R Z614 u92 92),(R (R Z1496 u95 95) u125 125),Z2994,(R Z4024 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),Z3452,Z4098⟩⟩,⟨⟨Z184,(R u82 Z1119 82),Z2236,Z3854⟩,⟨(R u1 Z417 1),Z1285,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z650,Z1525,(R u63 (R u59 Z3029 59) 63),Z4043⟩,⟨(R u82 Z907 82),Z1867,Z3521,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3902⟩,⟨(R Z483 u2 2),(R u82 Z1334 82),Z2794,(R Z3980 u79 79)⟩,⟨Z719,Z1546,(R (R Z3200 u61 61) u64 64),Z4060⟩,⟨Z960,(R u98 Z1949 98),Z3602,(R Z4141 u115 115)⟩⟩,⟨⟨Z287,Z1213,(R (R Z2378 u109 109) u112 112),Z3922⟩,⟨Z546,Z1406,Z2922,(R Z4006 u115 115)⟩,⟨Z784,(R (R Z1656 u95 95) u128 128),Z3325,Z4077⟩,⟨Z1038,Z2070,Z3684,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1083 18),(R u98 Z2163 98),Z3808⟩,⟨(R (R Z351 u79 79) u103 103),Z1259,Z2693,Z3946⟩,⟨Z618,Z1501,Z3001,Z4030⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z3462,Z4102⟩⟩,⟨⟨(R Z190 u66 66),Z1129,(R Z2247 u43 43),Z3873⟩,⟨(R u1 Z426 1),(R u18 Z1296 18),Z2755,(R Z3965 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),Z1530,(R u59 Z3074 59),Z4047⟩,⟨(R u82 Z914 82),Z1877,Z3540,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2332,(R Z3908 u109 109)⟩,⟨(R Z506 u66 66),(R u59 Z1350 59),Z2805,Z3985⟩,⟨Z723,Z1550,Z3221,Z4064⟩,⟨Z970,(R u40 Z2016 40),Z3617,Z4146⟩⟩,⟨⟨(R Z298 u66 66),Z1217,Z2488,Z3927⟩,⟨(R u107 Z558 107),Z1413,Z2948,Z4010⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z3337,(R Z4083 u109 109)⟩,⟨Z1052,(R u107 Z2094 107),Z3703,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
