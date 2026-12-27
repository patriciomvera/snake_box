import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 15637749897) (lf 15906611405) (lf 7718330451)) (node (lf 43432789794823) (lf 62126769446957) (lf 133605361377491) (lf 3260675)) (node (lf 118208171532435) (lf 3691405335) (lf 68725987057755) (lf 3342663)) (node (lf 18144022470673) (lf 1745101) (lf 127008761233574) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 113813011087502) (lf 1675403390463148084)) (node (lf 113811198828687) (lf 132503030833297) (lf 14832804051) (lf 3277079)) (node (lf 32437673615379) (lf 103916399648939) (lf 121510733389981) (lf 3539291)) (node (lf 106113677893777) (lf 1646665) (lf 59930564976683) (lf 1687630))) (node (node (node (lf 9597722763) (lf 131955757547606) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 123709085573321) (lf 16376463576)) (node (lf 7674638256168252850316) (lf 11289920813158069854226) (lf 119311441748167) (lf 3326245)) (node (lf 120409073901723) (lf 68723839311917) (lf 1585320401323098144) (lf 3457387)) (node (lf 1368103) (lf 15638012041) (lf 68726792478765) (lf 123155772080156))) (node (node (node (lf 112709673787531) (lf 133056342933606) (lf 112709673787531) (lf 112709673787531)) (lf 97318524510351) (lf 8855446076609906966672) (lf 2072701)) (node (lf 12013723795) (lf 4094107701) (lf 14564384969) (lf 3391803)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 15705358563) (lf 3342711)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 1657386792527921232) (lf 133051511095326)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 1695823) (lf 16443662515)) (node (lf 113809185431691) (lf 62126769446929) (lf 981902380739747986) (lf 3350935)) (node (lf 118209782210711) (lf 12282380438) (lf 68725718605853) (lf 3408207)) (node (lf 53328528793617) (lf 56630151012359) (lf 62129453998121) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204810) (lf 62127843434569) (lf 16980549845)) (node (lf 7600842271574581174410) (lf 132504104607889) (lf 16443449557) (lf 3490077)) (node (lf 50031738740763) (lf 12550758555) (lf 123709890863261) (lf 3408225)) (node (lf 864779649745649808) (lf 7047094345) (lf 1630361895557480490) (lf 1884262))) (node (node (node (lf 10403045515) (lf 126458467762266) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 123709085573265) (lf 1900760)) (node (lf 5570207763) (lf 133602810945683) (lf 118761685926086) (lf 3162411)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 123709890961617) (lf 3309933)) (node (lf 56628540203047) (lf 58829979607051) (lf 13429788191944845393964) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 138554169589866) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 50033618231379) (lf 1711436585662906428)) (node (lf 14161436819) (lf 7852171285) (lf 1794139) (lf 3350935)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 7047274595) (lf 3391869)) (node (lf 3825541159) (lf 7315497035) (lf 132507057856689) (lf 131953073193006)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 10994736874783114616842) (lf 1504246261309030414) (lf 16309313747)) (node (lf 113810124972175) (lf 106114751783081) (lf 5973385299) (lf 3547567)) (node (lf 963870386419851410) (lf 35737953558569) (lf 68725987057693) (lf 3162451)) (node (lf 53330676293661) (lf 127008023060679) (lf 132506789404841) (lf 133050571571216))) (node (node (node (lf 1006739467) (lf 128656685744206) (lf 1006739467) (lf 1006739467)) (lf 4094042157) (lf 62128917192781) (lf 942183)) (node (lf 82209907429036952849072136) (lf 8855301943827497287824) (lf 16443416725) (lf 3473695)) (node (lf 120407194837147) (lf 35738222026797) (lf 9298167940976811344076) (lf 3539297)) (node (lf 1008911880453062800) (lf 14027399367) (lf 130307900137643) (lf 2064508))) (node (node (node (lf 13624369291) (lf 138553095848026) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 132505178579089) (lf 2072763)) (node (lf 3422773267) (lf 837769598330101906) (lf 1777753) (lf 3408175)) (node (lf 121506840682651) (lf 103916399599773) (lf 123709823844560) (lf 3457393)) (node (lf 127005338443943) (lf 120410416455883) (lf 139104396091597) (lf 105563719991326))) (node (node (lf 1171471) (lf 1450033) (lf 63228026183699) (lf 16980549821)) (node (lf 116558702747794) (lf 16443220149) (lf 1558295504352788506) (lf 3506497)) (node (lf 88521357615247) (lf 12953551024) (lf 128108608643271) (lf 3539325)) (node (lf 7046832169) (lf 7315628109) (lf 132506990543024) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 113813078204559) (lf 1099011914909499570)) (node (lf 113811198697611) (lf 132504104607919) (lf 5973385237) (lf 3457297)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 123709890977997) (lf 3359067)) (node (lf 123705863954589) (lf 127008023044231) (lf 16175145129) (lf 1425454))) (node (node (node (lf 5033287691) (lf 119861129461846) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 62128917192721) (lf 843831)) (node (lf 114910844690577) (lf 32439150206995) (lf 5973401671) (lf 3195173)) (node (lf 102815008776339) (lf 68723570860077) (lf 1843297) (lf 3309929)) (node (lf 1417385) (lf 15638077641) (lf 1062978719843958954) (lf 105563585773596))) (node (node (node (lf 42333143965709) (lf 133055940280416) (lf 42333143965709) (lf 42333143965709)) (lf 1360113478899417102) (lf 132506252353681) (lf 1925339)) (node (lf 10403094675) (lf 1482805) (lf 123709622509781) (lf 3162419)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 1013430876934635680) (lf 3309941)) (node (lf 127005875364007) (lf 120410416439435) (lf 1080994218401956012) (lf 123155906297886))) (node (node (lf 43433863553039) (lf 62125695688745) (lf 118211795902611) (lf 1139544861982818492)) (node (lf 30238650327047) (lf 3825655847) (lf 990912328639266970) (lf 3195205)) (node (lf 87971601793166) (lf 696393) (lf 127558852821190) (lf 86871082516496)) (node (lf 11342766217) (lf 13758980237) (lf 7852679251) (lf 126456051843126))))) (node (node (node (node (node (lf 141838208024582) (lf 105565599039546) (lf 141838208024582) (lf 141838208024582)) (lf 1400875) (lf 14832738445) (lf 7718199347)) (node (lf 43433863667727) (lf 62125695672337) (lf 120410953375891) (lf 3285391)) (node (lf 118209782145171) (lf 3691307031) (lf 53332555816989) (lf 3162443)) (node (lf 35736342749213) (lf 14228750536) (lf 1908841) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 837765199746654346) (lf 1712209) (lf 16980549875)) (node (lf 6420178585566483398790) (lf 106114751733905) (lf 16443416787) (lf 3244315)) (node (lf 50029859659795) (lf 12685107379) (lf 139103322218709) (lf 3244381)) (node (lf 123705863938193) (lf 5973286983) (lf 1630362445917470794) (lf 1753174))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 132505178595529) (lf 1999080)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 119311441748119) (lf 3162407)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 1585320401323032608) (lf 3506539)) (node (lf 30239724216359) (lf 1663051) (lf 68727060930637) (lf 126454307012636))) (node (node (node (lf 95118293049483) (lf 138553901154406) (lf 95118293049483) (lf 95118293049483)) (lf 97318524477583) (lf 8855446076609906933904) (lf 68726792364093)) (node (lf 14161207443) (lf 3825639445) (lf 15101272277) (lf 3473723)) (node (lf 1302559) (lf 1581121) (lf 16242229475) (lf 3187075)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 1657386792527921200) (lf 138549069316126)))) (node (node (node (node (lf 9799024774) (lf 123157785346106) (lf 9799024774) (lf 9799024774)) (lf 32438747488267) (lf 44535523139599) (lf 134706483716307)) (node (lf 87420906365063) (lf 106114751783085) (lf 1089988771796639890) (lf 3416479)) (node (lf 118209782145159) (lf 100617260679318) (lf 68725987057749) (lf 3457359)) (node (lf 53330676293663) (lf 12027736550504451858438) (lf 1621353597059530792) (lf 126453501706256))) (node (node (node (lf 1188989886728839174) (lf 119860592590926) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 3288703019) (lf 62128917192783) (lf 16980549813)) (node (lf 7600842271574581174406) (lf 7084346957107568115856) (lf 14564368533) (lf 3522845)) (node (lf 85231410240267290920763402) (lf 846779546229620890) (lf 139103322218653) (lf 3473761)) (node (lf 1008894837821505680) (lf 7047159881) (lf 15906726115) (lf 1917034))) (node (node (node (lf 11476787339) (lf 128657491050586) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 132505178595473) (lf 2072819)) (node (lf 1812127763) (lf 102816619585683) (lf 118761685926038) (lf 3195179)) (node (lf 1286173) (lf 106115557187741) (lf 123709890961569) (lf 3285391)) (node (lf 56628003266567) (lf 12175256455500821782538) (lf 139104396091627) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 133057014022256) (lf 112711552868493) (lf 112711552868493)) (lf 96768768688270) (lf 63228026200147) (lf 1711436585126035516)) (node (lf 1243039680132456466) (lf 12685058227) (lf 1558296054712647754) (lf 3375425)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 7047274567) (lf 3416479)) (node (lf 2751782921) (lf 6241787981) (lf 132506789224625) (lf 138550143057966)))) (node (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 10994736881380184383498) (lf 1504245711217672206) (lf 16309313715)) (node (lf 113811198713999) (lf 97318524493969) (lf 7852433491) (lf 3383707)) (node (lf 963870385950048390) (lf 1531963) (lf 68725718556701) (lf 3277139)) (node (lf 53330676293649) (lf 127008023109831) (lf 15638257865) (lf 138548129792016))) (node (node (node (lf 1812045835) (lf 131955220676686) (lf 1812045835) (lf 1812045835)) (lf 3288702989) (lf 53331750395921) (lf 942167)) (node (lf 97317584773263) (lf 8855301943827363070096) (lf 9003002018649834406036) (lf 3490079)) (node (lf 120407060603027) (lf 35738222026781) (lf 9298167940976811344028) (lf 3195235)) (node (lf 368681) (lf 14564270279) (lf 15772442827) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 126458870415456) (lf 13624500363) (lf 13624500363)) (lf 26941189349391) (lf 132506252353737) (lf 1990891)) (node (lf 5570256915) (lf 1089971177462849682) (lf 53332287348821) (lf 3457327)) (node (lf 103914386186381) (lf 106115557138589) (lf 123709823844512) (lf 3482023)) (node (lf 100616656707719) (lf 129206509478091) (lf 139104396091565) (lf 113260301500446))) (node (node (lf 43431850270727) (lf 35737416622125) (lf 12470512451469814947858) (lf 16980484317)) (node (lf 116560313360530) (lf 1098981675319574676) (lf 14832853203) (lf 3522881)) (node (lf 88521357582479) (lf 12953551008) (lf 128108608643239) (lf 3383707)) (node (lf 7046897705) (lf 14027432139) (lf 132506722107568) (lf 117659958689846)))) (node (node (node (node (lf 11208302727) (lf 119859653066816) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 114363102478534) (lf 2007157)) (node (lf 96217938911367) (lf 132503030849681) (lf 7852499029) (lf 3490065)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 139103322218715) (lf 3391835)) (node (lf 106113677910161) (lf 963883583378350214) (lf 15638012073) (lf 1490998))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 123709085573325) (lf 712759)) (node (lf 6493974569610265067656) (lf 32439284424723) (lf 5973401623) (lf 3227941)) (node (lf 120407194820755) (lf 68723570860061) (lf 53332555800657) (lf 3342697)) (node (lf 1482921) (lf 14027399305) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 9887797121271134789642) (lf 138553498501216) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899384334) (lf 8855446076609906966728) (lf 1925307)) (node (lf 12013707411) (lf 3825639475) (lf 14564384981) (lf 3309875)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 1859683) (lf 3342709)) (node (lf 127005338427527) (lf 129206509461643) (lf 1135037413930401964) (lf 126454441230366))) (node (node (lf 25840603750411) (lf 35737416622097) (lf 133605361361107) (lf 3162371)) (node (lf 47832447049751) (lf 3825655831) (lf 1810525) (lf 3227973)) (node (lf 87971601760398) (lf 178126521466952) (lf 127558852821158) (lf 95667175669776)) (node (lf 15637749927) (lf 14832771277) (lf 7852679219) (lf 128655075131446))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 15906480269) (lf 16443662563)) (node (lf 87420906365067) (lf 62126769446953) (lf 133605092909203) (lf 3293443)) (node (lf 100615985488007) (lf 100617327796375) (lf 68725718605909) (lf 3195211)) (node (lf 53328528793629) (lf 1630279) (lf 62129454243913) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430763) (lf 53331750412365) (lf 16443662549)) (node (lf 7600770206283894702214) (lf 132504104607913) (lf 14295916693) (lf 3375389)) (node (lf 32437673615371) (lf 12550824107) (lf 123709890928797) (lf 3318163)) (node (lf 123708011454621) (lf 7047028807) (lf 1630362445917470762) (lf 1785946))) (node (node (node (lf 11476770955) (lf 138552827412566) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 114912858284177) (lf 1999064)) (node (lf 1204243) (lf 100617462112403) (lf 119311441649815) (lf 3211559)) (node (lf 8043618172539944263818) (lf 68723570810909) (lf 1585320401054597152) (lf 3539307)) (node (lf 56628003282983) (lf 58829979623499) (lf 68727060930605) (lf 128653330300956))) (node (node (node (lf 112710479093899) (lf 131957099724906) (lf 112710479093899) (lf 112710479093899)) (lf 96218744414351) (lf 8855446076609772716176) (lf 1711436585663037532)) (node (lf 12013756563) (lf 7852204085) (lf 15101272265) (lf 3506491)) (node (lf 10551681742394114621454) (lf 35738221944865) (lf 16242262243) (lf 3219847)) (node (lf 1384489) (lf 1679437) (lf 1657386792527724592) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 126456320278586) (lf 2617319431) (lf 2617319431)) (lf 58827831894059) (lf 1504246261309063238) (lf 134706483716275)) (node (lf 113809185431687) (lf 97318524526737) (lf 1089990970819895442) (lf 3482023)) (node (lf 819742003734659206) (lf 12282282134) (lf 53332555767837) (lf 3490127)) (node (lf 35736342732817) (lf 118211393167559) (lf 16175145191) (lf 128652524994576))) (node (node (node (lf 109962438189190) (lf 123159127523406) (lf 109962438189190) (lf 109962438189190)) (lf 4094009387) (lf 53331750412305) (lf 16443416757)) (node (lf 1187857) (lf 8855234388183685070992) (lf 16443482325) (lf 3359007)) (node (lf 87421711769747) (lf 1548349) (lf 139103053717661) (lf 3490145)) (node (lf 1008911880453079196) (lf 5973286921) (lf 15906726091) (lf 1966192))) (node (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 132506252353741) (lf 2072811)) (node (lf 3422740499) (lf 133603213631667) (lf 118761685827734) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 123709890896033) (lf 3375473)) (node (lf 10847144912192706764806) (lf 12175328513094859710474) (lf 132507057873101) (lf 95668115193886))) (node (node (node (lf 112711552966797) (lf 138554572243056) (lf 112711552966797) (lf 112711552966797)) (lf 96768768655502) (lf 63228026216531) (lf 16980549869)) (node (lf 99516339626131) (lf 16443154611) (lf 1558296054712647706) (lf 3408193)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 7047274535) (lf 3473789)) (node (lf 7046766631) (lf 7315529805) (lf 132506990739664) (lf 102266795671606)))) (node (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 114912858300615) (lf 16309182643)) (node (lf 96217938911371) (lf 132503030849705) (lf 6241853525) (lf 3178761)) (node (lf 963870386419851398) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 88521357631633) (lf 118211393151111) (lf 15638257833) (lf 1277980))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 62128917192777) (lf 942135)) (node (lf 114909770817679) (lf 1466419) (lf 1761367) (lf 3522847)) (node (lf 102814874558603) (lf 68723839311931) (lf 9298167940976811278492) (lf 3309923)) (node (lf 434217) (lf 15638012103) (lf 15772442795) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 128657893703776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417126) (lf 123709085524113) (lf 1990875)) (node (lf 5570453523) (lf 1089973376486105234) (lf 53332287348809) (lf 3506479)) (node (lf 121506840682645) (lf 139101174472885) (lf 123709823778976) (lf 3506545)) (node (lf 127005875314855) (lf 113813212455051) (lf 132507057627309) (lf 117658348077086))) (node (node (lf 25840603766799) (lf 35737416622121) (lf 120410953392339) (lf 16980484285)) (node (lf 1237015) (lf 1499191) (lf 14698569931) (lf 3547567)) (node (lf 720663361889681550) (lf 106115489988768) (lf 128108608413863) (lf 1179664)) (node (lf 7046766601) (lf 14832738507) (lf 1085497268139327664) (lf 119858981978166)))) (node (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 114363102478478) (lf 68727329415253)) (node (lf 113810124955783) (lf 106114751766673) (lf 7852433429) (lf 3522833)) (node (lf 32437539397651) (lf 1414163272302936090) (lf 123709890977949) (lf 3473755)) (node (lf 123705863954577) (lf 1035941177416278150) (lf 1080992019110232232) (lf 1523770))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 132505178595533) (lf 1684408939645157430)) (node (lf 7674566190327676371080) (lf 63225878470707) (lf 5839151127) (lf 3260709)) (node (lf 102815008776331) (lf 68723839311925) (lf 1585320401323098192) (lf 3359083)) (node (lf 1482925) (lf 15638143177) (lf 68727060930667) (lf 117658213859356))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 8265082710607389065360) (lf 1794235)) (node (lf 14161191059) (lf 4094074931) (lf 123709622509769) (lf 3326259)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 194621209362531) (lf 3211639)) (node (lf 127005875298439) (lf 1053962173398221003) (lf 1135039063399170220) (lf 128653464518686))) (node (node (lf 43432789794827) (lf 62126769446959) (lf 120410819158163) (lf 3187075)) (node (lf 10256777044238822162438) (lf 30239992635415) (lf 53332555817045) (lf 3293509)) (node (lf 87421510402190) (lf 1679561) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 11879653513) (lf 15906513101) (lf 64329148555315) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 8707854109071898132620) (lf 16443662547)) (node (lf 96216999387275) (lf 62125695639569) (lf 1089990970954121427) (lf 3326211)) (node (lf 118208171532423) (lf 12282380454) (lf 68725718605901) (lf 3359055)) (node (lf 35736342749201) (lf 56630687948871) (lf 62129454243881) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 1053937981860438154) (lf 62127843434573) (lf 16443662517)) (node (lf 7600842263877932630150) (lf 132503030800529) (lf 14832836821) (lf 3391773)) (node (lf 50029859659787) (lf 12550824091) (lf 139103322218701) (lf 3375457)) (node (lf 123708011454609) (lf 5973352521) (lf 1630362445917274154) (lf 1835104))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 132506252353743) (lf 16376463576)) (node (lf 1543675923) (lf 133602945179827) (lf 118211661586583) (lf 3309863)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 12986944727638820388896) (lf 3244397)) (node (lf 30239724199943) (lf 58829979639883) (lf 13429734148749316948012) (lf 131951865233436))) (node (node (node (lf 112711552835723) (lf 133056611369066) (lf 112711552835723) (lf 112711552835723)) (lf 792729753094504590) (lf 1728595) (lf 1711436585663037500)) (node (lf 14161240211) (lf 7852236853) (lf 1008925627905638600) (lf 3522875)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 1892455) (lf 3375485)) (node (lf 3288670247) (lf 6241755211) (lf 1657386792259289136) (lf 123156980039726)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 58827026554891) (lf 1504246261309063182) (lf 134706483585203)) (node (lf 96217938927759) (lf 132503030849709) (lf 1089990970954113170) (lf 3514795)) (node (lf 963857191810515078) (lf 100617260679318) (lf 68725987057741) (lf 3539279)) (node (lf 53328528777233) (lf 127007486189767) (lf 132506789404873) (lf 131951059927056))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 62127843434513) (lf 1135041812513849524)) (node (lf 82209907429036952849072140) (lf 8855301943827497320592) (lf 14832803989) (lf 3408159)) (node (lf 87421711769739) (lf 35738222026805) (lf 139103053652125) (lf 3514795)) (node (lf 1008911880453079184) (lf 7047028745) (lf 15906726059) (lf 1982578))) (node (node (node (lf 11476885643) (lf 133055537627226) (lf 11476885643) (lf 11476885643)) (lf 8707709976289488486540) (lf 123709085556881) (lf 2072795)) (node (lf 5570224147) (lf 133602945163411) (lf 118211594469526) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 123709622460577) (lf 3408241)) (node (lf 100617059377319) (lf 12175328519691929477130) (lf 132507057873069) (lf 102265185058846))) (node (node (node (lf 774704907479523466) (lf 138554706460786) (lf 774704907479523466) (lf 774704907479523466)) (lf 96218677297294) (lf 50033618214931) (lf 16980549853)) (node (lf 98966516703378) (lf 12685058197) (lf 1558296054712582170) (lf 3473729)) (node (lf 88521357615255) (lf 106115557105825) (lf 6912794663) (lf 3506557)) (node (lf 3825606697) (lf 5436448781) (lf 132506990739632) (lf 105565330604086)))) (node (node (node (node (lf 4764917767) (lf 113262583201856) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 114912858267791) (lf 133605898215603)) (node (lf 113810124955787) (lf 106114751783057) (lf 7852466261) (lf 3178765)) (node (lf 1269787) (lf 11584825526706189451290) (lf 123709890978005) (lf 3211609)) (node (lf 106113677910173) (lf 127007486173319) (lf 16175145161) (lf 1294366))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 4094009357) (lf 53331750363153) (lf 843863)) (node (lf 114910844559503) (lf 32439284441139) (lf 5973401683) (lf 3178789)) (node (lf 120407060603019) (lf 68723570860085) (lf 9298154428528259072156) (lf 3178857)) (node (lf 160532187676712) (lf 14564335817) (lf 15772246187) (lf 102265050841116))) (node (node (node (lf 1155085) (lf 131956428636256) (lf 1155085) (lf 1155085)) (lf 11142049619144025096206) (lf 132505178546321) (lf 1990843)) (node (lf 10134659219) (lf 1089973376620322962) (lf 1549287205854937160) (lf 3522863)) (node (lf 103914654638221) (lf 106115557073053) (lf 123709555343520) (lf 3539313)) (node (lf 100617059360903) (lf 129207314800843) (lf 1135039063399415980) (lf 119857371365406))) (node (node (lf 43432789811215) (lf 26941189333009) (lf 133605092925651) (lf 139104664527037)) (node (lf 30238650327059) (lf 3825655859) (lf 14698569883) (lf 3178821)) (node (lf 87971601793174) (lf 12953452704) (lf 127008828350631) (lf 85771570872336)) (node (lf 11879653543) (lf 15906480331) (lf 1990771) (lf 123157516910646)))) (node (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 114363102445710) (lf 68727329415221)) (node (lf 113811198697607) (lf 132504104607917) (lf 14564368595) (lf 3277077)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 121510733455517) (lf 3490139)) (node (lf 123708011454623) (lf 1035945575462789254) (lf 1925227) (lf 1572928))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 114912858316945) (lf 16443580633)) (node (lf 7674638247921714299016) (lf 63225878437907) (lf 12617969311018801217558) (lf 3309861)) (node (lf 120407194820747) (lf 35738221912093) (lf 12986944727638820388896) (lf 3391851)) (node (lf 12081004712) (lf 14564270217) (lf 62129722712109) (lf 119857237147676))) (node (node (node (lf 95117487743115) (lf 131956831289446) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 8855378520966094717072) (lf 1135040162709586106)) (node (lf 10403111059) (lf 7852171315) (lf 15101272279) (lf 3359035)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 133606435250403) (lf 3252619)) (node (lf 819750800968704134) (lf 981897982156300426) (lf 1974385) (lf 131951999451166))) (node (node (lf 25840603750407) (lf 62125695688721) (lf 133604958691475) (lf 3227907)) (node (lf 100615985488019) (lf 3691405351) (lf 53332555817037) (lf 3342661)) (node (lf 1318945) (lf 1745097) (lf 127558852591782) (lf 102264245534736)) (node (lf 15637815465) (lf 14027432077) (lf 64329148424243) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9e3c4827f0fcd 0x1f9613f82890fc9 0x1f943bd827d0f01 0x1f961db83828ef7) (w 0x21c621083b10839 0x1bac439c7730d59 0x21de3b986ea90eb 0x59a43cc87506d5)) (q (w 0x12c051487b8252 0x24c21f841c90fb 0x1bce34886f290ff 0x1acc1b6868f0de1) (w 0x220e094880a9103 0x1b3a442c55f0af1 0x62c2a248878ee6 0x2124094880c9113))) (q (q (w 0x223600f800a9117 0x5ac447c8730e4d 0x1b7e3b986de9123 0x10e43c548938e4e) (w 0x10e43bc489590be 0x21dc36748978fbe 0x226600f841e8d9f 0x1f9244dc04d0015)) (q (w 0x227e20f889d87e6 0xe0a450c7730e99 0xe0a222c43f088a 0x14400548a387aa) (w 0x229e34886b4914b 0x1aec3a3c75f0e8d 0x1bea454c1b70b92 0x17261bd85c90e8e)))) (q (q (q (w 0x1d5434dc72f0d35 0x87e10f826e8e8f 0xdb2455c8870e99 0x140c3e348ad84fa) (w 0x1d4c35848af909a 0x7dc0f148b18da6 0xc22459c26b04de 0x18dc40648b581ea)) (q (w 0x22e60948168916f 0xac412748bb8316 0x12c04c80890082 0x227e44f8420917b) (w 0x96245ec8bd037d 0x1f343e788bf841a 0x62c0c387888f9b 0x230e0ce817a9183))) (q (q (w 0xb0435b87630db1 0x4240be46d9836e 0x231e19a8366918b 0x1332464c01b0059) (w 0x5a2465c3b1076e 0x1b7c37548cd9162 0x1a0c35e81b6919f 0x17b234fc69f0d07)) (q (w 0x127c44e46bd8b96 0x23460ec857a913b 0x234e1b5887502d5 0x1ca246ac21d0015) (w 0x155a46bc7690ed6 0x2840bc48d9888e 0x1a4e349876691b7 0x1bc446ec72f0e59))))) (q (q (q (q (w 0x1c2a470c54311bf 0xa941bb470b8ea6 0x2396229855691c7 0x1b54386c72f0e19) (w 0x23a612d841111cf 0x1ab2475c355037d 0x223c2a146938d26 0x1bb20b2c1650d5b)) (q (w 0x1c62476c7690ed6 0x23c639388ef8ee6 0x1b92479c35b02c1 0x1dac37048f58d1e) (w 0x1c7a47cc6af11ef 0x23bc3b348f591ea 0x23f6470836a91f7 0x23fe096812f0015))) (q (q (w 0xd82075c69f01d5 0x1a7e1b98377048a 0x1b041bd86890dfd 0x148c22083829203) (w 0x240e2a985570a4e 0xe0a482c3930835 0xdd2483c5270a46 0x120426449098492)) (q (w 0x1b4e34686d29217 0x243e377890d84b6 0x50a488c0970015 0xe0a0a1c1450012) (w 0x4fc00541458876 0x1dcc38a49138276 0x179c34887568e2b 0x245e34886d6922b)))) (q (q (q (w 0xc3a48cc28b06e9 0x1dac3b4491b83b2 0x247634786b28ed3 0x9aa48fc28b037d) (w 0x1a3c36a49218142 0xdea347c6b304b6 0x1a2436046b38dee 0xb8c37f8689836e)) (q (w 0x2540bc46c186f6 0x249631186449247 0x6da48fc291123d 0x221c39346b98d72) (w 0x237c1b5492784b6 0x24ae24184ca9253 0x24b609e81390015 0x4f4497c09502f9))) (q (q (w 0x24ce050817c9263 0x206640c86331049 0x209641d863310b1 0x1eba49ac29906e1) (w 0x235c2a349378caa 0x24ee1ec800a9273 0xdaa49ec2cb0015 0x38c49d493f921e)) (q (w 0x250e3b987069283 0x251e20889458e4e 0x21b24a4c76b0e35 0x107a4a5c8630b1a) (w 0xa64436494d8726 0x188c32047eb8fd6 0x254638586b0929f 0x163441e49538822)))))) (q (q (q (q (q (w 0xa7c1ba49559082 0x106c02680a292af 0xfd41c14959883e 0xc1a4adc5550836) (w 0x10ec4ad495d85d6 0x14640a1805492bf 0x257448f414387ea 0x7642bf496183b2)) (q (w 0x25960ec826e92c7 0x107c20e839f00a6 0xccc3e549678132 0xccc3e14969866a) (w 0x22040b5496b901a 0x1f0408d88469103 0x25be10e826a92db 0x22c40b549718132))) (q (q (w 0xd740af497384b6 0x11e426549758a5e 0xbb430482d488f3 0x73c148826c92ef) (w 0x1f6c08c87c292f3 0xef42f9497b901a 0xfcc232497d876e 0x107c21083b712ff)) (q (w 0x260e34687509303 0x1f0442d8509108d 0x261e1fe85dc930b 0x26261bf838108c9) (w 0x107a3b9c7730e79 0x83418e498b872e 0x243c1b6498d8676 0x264645585e2931f)))) (q (q (q (w 0x176a4c9c3f307c1 0x26562f985ef07fa 0x2a39ec8770e79 0x4b40bb4997813a) (w 0x266e080800a9333 0x8f40df499d820e 0x26863b1867a933f 0x268e0db80030d6e)) (q (w 0x1e62103c207041e 0x83412e420f8142 0x964367836a934b 0x19f433d8002934f) (w 0x19f61d8839e8cf7 0x26a608280ff0015 0x107a4d5c7690e9d 0x186c33349ad804e))) (q (q (w 0x108433e841c935f 0x26c611e82288cfb 0x1b844d9c76b0da1 0x9bc4d8826c936b) (w 0x26de467831c9363 0xa944dcc36106e1 0x26f60dc81bb1377 0x1b9a4dfc4430705)) (q (w 0x1b7c3b346918d22 0x270604e817a8dcf 0x10824e1c5110cc9 0x228438349c587ae) (w 0x1d4434686ee8e0f 0x1d460fb81e08d1b 0x5e2450c09b0015 0x88e111804f0096))))) (q (q (q (q (w 0x1d024c8c99104b1 0x271e37187418ea6 0x272611f824504d5 0x169a4e5c1f704d5) (w 0x271c18e49cd841a 0x1dac39f49c78b4e 0xcb4370831c939f 0x163c2f6468b8d16)) (q (w 0x22ae45582588dc3 0x1c4239fc9b30e7d 0x6fa388c6f70ec6 0x1d8c38149b38ba6) (w 0xdec1e586f70e07 0x274622385508797 0x1e3a4e9c19f0f2d 0x9f43f4c7e904f6))) (q (q (w 0x1dec3f449d584a2 0x275e2de866a8fd3 0x132c4ecc3b30739 0x39c00549db899e) (w 0x13741c684cc93bb 0x27862de85e493bf 0x10824f1c2d50611 0x14641c149e58726)) (q (w 0x136428b855093cf 0x27ae19d87b893d3 0x27b60128029099d 0x106a4f7c4a70705) (w 0x15942bc49f1871a 0x27d60de82b293e7 0xe0a44ec89d0999 0x13741c149f78952)))) (q (q (q (w 0xe5426744d989b2 0x27ee0cc855493f3 0xc3a4fec4e50705 0x13dc0be49ff856a) (w 0x2806106880289ef 0x279a501c4a10705 0x6e415745178a2e 0x14840d842af8562)) (q (w 0x160c30d86408563 0x28162c1864893cf 0x9ba503c1ff0c91 0xf6c4ce4a098442) (w 0x51622081449417 0x1082220c24d1211 0x245436b49098142 0xa8c01680bc8daf))) (q (q (w 0x1bda48ac0850182 0x1bde1bd80031342 0xaee15b82bb1345 0x268626584a10aa5) (w 0xe0a4eec9dd0995 0x2140bc445388a6 0x283e166830e941b 0x28462ab83fb0aa5)) (q (w 0xe0a509c5830c85 0x24040db4a1588aa 0x15541db85529203 0x20e408f87bc942f) (w 0x2140ce81789433 0x287607181129437 0x150250fc3b30735 0xe0429a49299252))))))) (q (q (q (q (q (q (w 0x10e42a245338a66 0x288639787548a6b 0x2a511c4810995 0x132a512c0490042) (w 0x9aa513c4cf0766 0x42c0054a29852e 0x2402516c1031457 0x223c2a04a2f8476)) (q (w 0xc22519c1671463 0x1dac3574a35858a 0xee41d8857e946f 0x28ee26f84ca9473) (w 0x117a51ec34306d1 0xdfc2a885530346 0x10042ed4a3f8702 0x290e15285ee9483))) (q (q (w 0x10ac20789450a79 0x291e2de85a2948b 0x1c6a524c58d0be5 0x13bc43d871b946e) (w 0x138c4fe4a378252 0x114e226845293fb 0x292e1e3811b09dd 0x17cc2f682491481)) (q (w 0x293e10b81be949b 0x294632c86530919 0x5a4529c88f0a89 0x295e03b842d14ab) (w 0x1e5252cc11902cd 0x133a52dc7750302 0x14042774a5d8726 0x272e4e5826e94bf)))) (q (q (q (w 0x298620f802112b1 0x298e02880490839 0x13b4532c8f10a81 0x1cb6510872c94cf) (w 0x1be43b2871709ad 0x10d42f044d786f6 0x251420647178b0a 0x294c0b34a218a8a)) (q (w 0x29a621585e094a7 0x29ae0ea85910af5 0xdea536c35b06e5 0x23b433546ff8dfe) (w 0x223e447816694df 0x5e2538c3db0015 0x9c2654a7382fe 0x8c20d4a758992))) (q (q (w 0xcec18d4a77883a 0x29d41ce84c894f3 0x106c53b839e94f7 0x29fe26f864494fb) (w 0x782540c4df0aa1 0x2a0e1838309004a 0x1912542c8f10a85 0x38c1844a878946)) (q (w 0x2a2e2ca86489513 0x2a362ca81d50af5 0x199237dc6fb06f5 0xe6a547c5e11356) (w 0x2a462bc857b0052 0x1902549c3970b01 0x1c9c2a14a958b1a 0x2a66094831e952f))))) (q (q (q (q (w 0x19a254dc1fb0b39 0x4a42774a9d8c36 0xe601c83ce953f 0x28421e7c6fd06f5) (w 0x1d6431046fd833e 0x2a8626f8a7a8eb3 0x5aa551c599037d 0x1ad637a80f50d6a)) (q (w 0x1dc20789450a85 0x1c46388837a954b 0x1c7a4a3c9470a89 0x21dc38c471f8e5e) (w 0x21de14f81be8e33 0xa9c553c2a1037d 0x155425385569553 0x2ab6070800a9557))) (q (q (w 0x19a2557c3930991 0x16342f64ab18dce 0x2ad603b81689567 0x5a255bc3850821) (w 0x23224a9c07712a6 0xd8c3f448c983f2 0x25d603689748fd3 0x28fa55cc0951411)) (q (w 0x14a40a14a3f8a4a 0x257e1be895e8287 0xa342c6850005 0x19fc00146878d0e) (w 0xe34080028cff 0x6da340c6b7036d 0x1afc0db46b78d76 0xdee37c837a836f)))) (q (q (q (w 0x18f235dc75d0c79 0x1dac353463d8ec2 0x1a663a986988d4f 0x1a72354c72f0d51) (w 0x1bd4355469d8dea 0x1afe3b186c28d57 0x1cca361c7630d91 0x1d9436546c98eca)) (q (w 0x1bd63b287048d97 0xdea35cc7650d71 0x1d7c33f437b8eca 0x1ade3af86b68cff) (w 0xa37cc75f0df5 0x1c9434240038e96 0xf3e39283ce8d0b 0x1a1a36ec6e90db9))) (q (q (w 0x100c0a146878dd2 0x1ba600289668287 0x1c2237dc18914ad 0x47c53c47059292) (w 0x6e00d81e08e13 0x17c2392c245037d 0xc542d3472f8802 0x1cce34685e4862b)) (q (w 0x5a23a5c2a5037d 0xf4453e47538e36 0x1d7e4a881688ebb 0x45c0bc47618826) (w 0x1341f0476380e2 0x1dae20f841b0ecb 0x17b42f982490bb5 0x295e1a0868892cf)))))) (q (q (q (q (q (w 0x13ba53cc13d0015 0x142408f866b11f6 0x189454a4abb8676 0x5e4020815a957b) (w 0x1a341b54abf825e 0x14245254ac1866a 0x2b164c185e49587 0x1222563ca6f06d5)) (q (w 0xbbc0794ac981c6 0x5dc0ad815d01ae 0x113c0d1855481af 0x1ccc1b542ef8a52) (w 0x2b2e4d586668e67 0x51a3afc75f081d 0x10bc3af4acd800e 0x3fc1844acf80ee))) (q (q (w 0x2a569c2cf15a3 0x16345264ad5820a 0x2b6615a830895af 0x17cc2dd8271158d) (w 0xc1a563c58d0bda 0xe642674adb83ee 0x2b7e2718abc95bb 0x9c4570c32d06e9)) (q (w 0x2b963b4866895c7 0x1aba573c8fb09d9 0x1c6c2764ae995ca 0x47c573866895d7) (w 0x1c2c2094ae78676 0x141cf841e95db 0x2bc61f08aef809a 0x17fc2764af394fa)))) (q (q (q (w 0x133257ac6690e12 0x2140054af781ea 0xad445a4af98116 0x2bee1e78738916b) (w 0x171e2e383cf0e91 0x10823a4c08b02f5 0x142457348a5914a 0x2bf61a981be95cf)) (q (w 0xddc1b982450559 0x24062e0890095ff 0x1c22580c5bd0bc1 0x142430185f91562) (w 0x180e2c68a908bf3 0x2bd2558c4670995 0x13b257ac509023e 0x2a22581c11b0a12))) (q (q (w 0x3640794a8981d2 0x133a582c16102ba 0x1c442394b078046 0x2c260e0857a8e23) (w 0xe0a585c8dd0a79 0x1322296c52d0a5e 0x2c36275838508ce 0x133426480e30919)) (q (w 0xe442c78578961f 0x2c4e1c885789623 0x2c562f883b90bdd 0x6fa58bc2c7037d) (w 0x38c0054b1983ee 0x1be439185149637 0x104401c840c8a2b 0x1be60858adc8073))))) (q (q (q (q (w 0x1502391c6890e75 0x15ea56ec66911ae 0x59a58ec581076a 0x133258fc0f5114e) (w 0x1ab40b34b218732 0xedc1de86bc9647 0x2c9607283088d7b 0x2c3a593c4530aa9)) (q (w 0x2c3a594c37f0762 0x259a595c37f0722 0xc1a2c7c37d0b1e 0x2bac0b34b2d859a) (w 0x2cbe344875a95d7 0x147e290851f0705 0x190a290c2a906ed 0x1da43348b318c36))) (q (q (w 0x2b1c21185430e52 0x1adc3668210958f 0x2cce0838b208d6f 0x162a563c58d158d) (w 0x235c3354afb95f6 0x144419d854311af 0x15e401481de966b 0x7741864b378af6)) (q (w 0x13842664b39820a 0x266c2654b3b8722 0x13340388ab6967b 0x165c1c14b3f82fa) (w 0x138426d83829683 0x2d162c985789687 0x2c82589c5931625 0xecc5484b478216)))) (q (q (q (w 0x16343244b498af2 0x129c1fd87e49697 0x2d362cb86488fcb 0x19125a7c5cd0bd9) (w 0xcd41b44b518c5e 0x2d5619a836a96a7 0x4325abc62b0c85 0x160c2bc4b59804a)) (q (w 0x2d76165830e96b7 0x260c33289e70bc1 0x279e39487690e56 0xe00186a101f9) (w 0x6fa07ec5990c91 0x8f415546a18c56 0xfcc1fa8a8096bf 0x2b0656085e696c3))) (q (q (w 0x2d8e2ce81bb0c5d 0x6fa5b2c3351251 0x2da60ea8b678586 0x2d3a5b5c8f109dd) (w 0x189c3224b4f88a6 0x2dbe261830896db 0x163a5b8c335158d 0x1894273858f876e)) (q (w 0x18841bc858a96e7 0x2dd646e874286f3 0x2c025bbc0f302bd 0xd241b84b798856) (w 0x2df61668a8296f7 0x4325bfc55f1625 0xcec57a4b81800a 0x2e0e0ff859c95eb)))))))) (q (q (q (q (q (q (q (w 0x15e25c2c5cd0705 0xecc53e4b878726 0x18b43224b898836 0xe5444c84cc9717) (w 0x2e3631486449133 0x2a5c7c4a30705 0x2e4e0468b918112 0xf3635987030799)) (q (w 0x1c0e2cc858d03c1 0xbca5cac6290705 0x1cb42f240ed81da 0xdfc1c68b0e972f) (w 0x2e6e025841c9733 0x1a22475c35911d5 0x1b625cec281050a 0x840ef4b9f85b6))) (q (q (w 0x160c13885e29743 0xde25d1c64306e2 0xde6344873b0eb6 0x1d62344c1a106e5) (w 0xfd44f74759879e 0x2cbe597862093df 0xb9e17384970eb1 0x10725d2c3b50835)) (q (w 0x40c2654ba787b6 0xb9c3324ba9890a 0xfdc2f642e78cd6 0x10f42c689051757) (w 0x2ebe1e9841a975b 0x259a4dfc43d137d 0x2ec61c184430b2e 0x132a4f8c44313e1)))) (q (q (q (w 0xf4c53e4bb3890a 0x1d9420f4bb586fa 0x5e23b2c393120a 0x2ee62108bb780a2) (w 0x1c925ddc2f106e5 0x2eac4b34bbd85d6 0x1dac1da89669757 0x110c1be86550ca6)) (q (w 0x280e1fa8a02977f 0x15125e0c43d1761 0x2f162f08bc38e5a 0x1066267841909f1) (w 0x15fa549c1dd1525 0x12325e3c1dd072e 0x136c2464bc9893e 0x13340718aae9797))) (q (q (w 0x37c52e4bcd8726 0xe3c5a24bcf81ce 0x2f460fb81de968b 0x179a5e9c5950c85) (w 0x10e429a8bd58e5a 0x2f6607f817697af 0xc1a5edc8f50639 0x1af43b54bdd856a)) (q (w 0xdca35ec37d0766 0x18ac3224bdf91d6 0x2f8e256838297c3 0x1d2a5f2c7531585) (w 0x10042f64be7853e 0x16342bc4be98706 0x2fb621d89fc97d7 0x1ba5f7c5b90cbd))))) (q (q (q (q (w 0xd1c0df4bf18082 0x2fd6254862e97e7 0x2e5c29a4bf78c86 0x63c56e4b978872) (w 0x47c2764bf98a22 0x2ff62c185e697f7 0x133258dc0251635 0x14045b24bff872a)) (q (w 0xb8c06480ea96cb 0x13b40f782330932 0xda41b5814f029a 0x1c9c37986ab11de) (w 0x1b02064c3330e62 0x7bc11983ef0932 0x1332075c14f029a 0x2d52119c943156e))) (q (q (w 0xf82171c50111c2 0x19aa360c421087e 0x127c44f4ab78676 0x30064fc8395099a) (w 0x2782537ca6f16a9 0xb943344c038d1a 0x1a02602c33d06d2 0x2d52603c27304ea)) (q (w 0x1a12604c335136e 0xe0a605c123024e 0x1544606c5290a4a 0x9cc13a81b6981f) (w 0x841318bd084eb 0x30462428a5c97a3 0x6fa5adc55b16b5 0xb8a609c35306ae)))) (q (q (q (w 0x14f260ac19304f6 0x9aa5b5c12916d6 0x27c0054c17851e 0x2642104c198132) (w 0x307624f84889837 0x186260fc0d50db1 0x2d3c4fe42c98592 0x16bc2f84c2189c6)) (q (w 0x2b2624f8ac89847 0x1504612c8f109d5 0x25164a2840e984f 0xdca614c4490aa9) (w 0x3640b04c2b86a6 0x7ec0f140d982ba 0x5ec01184cc985b 0x30c60cd8376985f))) (q (q (w 0x962619c34917e5 0x47c4c64c3584fe 0x30e608d8168986f 0x275a61dc18f0f65) (w 0x1b9e19d898d0dce 0x30f61ca808d083d 0x13e261fc1c104b5 0x106c21087e50092)) (q (w 0x24e44eb4c4187b2 0x2d8c32249398872 0x16ec2f24b638c92 0x132458d84cc9887) (w 0x1b5e36b825a988b 0x22ae4f0820d1155 0x5f2623c3f308b9 0xdaa624c1010276)))))) (q (q (q (q (q (w 0x2f2426649b7936e 0x264e4c9841e9897 0x90c0df4c4d9212 0x314602789b0989f) (w 0x242444ec89d083d 0x276a484c39513f2 0x8b44d14c538906 0xa2c14886a098ab)) (q (w 0xa246018b5498af 0x31660ec830c9807 0x242605081071211 0x10741c980531165) (w 0x25c5dc4c5b883e 0x16040fd81de9773 0x26d418e41df8af2 0x317e106885498bb))) (q (q (w 0xdaa630c65310a9 0x1332631c333031a 0x31961ca89f9093e 0x169a4dac9b50631) (w 0x4040bb473f8e7e 0x31a61c9858098cf 0x77a635c13f02f1 0x6ec4f14c6d8726)) (q (w 0x133a4f1c30d03c2 0x7144d14c6f9896 0x1cb42a341c58396 0x144437341cb93c2) (w 0x268e13f877e8a8f 0x160c30d8acb0bc5 0x1a02565c6490c8a 0xfec2324c718d86)))) (q (q (q (w 0x279444e8a5c98e7 0x1b3c12a489d8726 0x31d614f8b7a8d9f 0x133263bc3930afd) (w 0x96a63cc3bd076a 0xcec3e34c7b80f2 0x132c01189d898fb 0x8418649d9899e)) (q (w 0x8c2c04c7f93c6 0x240894c818042 0x26a40be4c83800a 0xc640e08bdc990b) (w 0x2f7648b869104aa 0xc3418381051559 0x32262b28580990f 0x110c4b383b5083d))) (q (q (w 0x32362c6857a9917 0x323e0dc81f71371 0xc1c08281e10376 0xcdc18c4c918612) (w 0x14940a242b7856e 0x32560ff8afe9927 0x2e1264bc9ef0aa9 0xed41cf4b8592fa)) (q (w 0x326e2de86669933 0xe7a64ec4ad0c89 0x165c2f64c9f8766 0x264613e89909943) (w 0x1de2651c637103d 0x1e0a652c0790106 0x329e65287d300ea 0x32a63f88639105d))))) (q (q (q (q (w 0x179a655c3870821 0x10ac5e24cad885e 0x207c31c87ee978b 0x25164a28544995f) (w 0x18ec3d14cb18856 0x1e0265ac79b1967 0x32de40e87d10312 0x1ea431b86390fe5)) (q (w 0x32e631b87a28fe7 0x14043d84cbb8f52 0x1ea265fc7a5197b 0x330e3cd8cc18c72) (w 0x20143e981190f75 0x1f7c08c87c6998b 0x14442a04cc79022 0x332e21c87749993))) (q (q (w 0x2002666c63710bd 0x103a667c8630c72 0x9f440b4cd18856 0x335631b883a99a7) (w 0x1f42666cccd1081 0x8a266bc8170106 0x28941344cd9847e 0x8cc3934a2584d6)) (q (w 0xcac32b82d28467 0x1c1e383840e85a7 0x33761e38cdb93c2 0xe6a450c0951141) (w 0x157c2c04b1d963a 0x3146628826e99bf 0x26c2670c4a10911 0x20ca671c26f0432)))) (q (q (q (w 0x1f2a672c42d0872 0x2762673c5010a06 0x114c2f946f98df2 0x33ae27c865e99d3) (w 0x33b640585030f6d 0x1032677c943081d 0xf1c2074cf1878e 0x33d60968c6699e7)) (q (w 0x319a67bc48513b5 0xa46254c678272 0x26c0be4cf993da 0x2bb438e4cfb820e) (w 0xc3a576c4eb070a 0x266c0be4cfd83ae 0x8c62586f899ff 0x4f40a0800b013a))) (q (q (w 0x34060af81b08df3 0x5f2681c0230015 0x29c0be4d058046 0x3412684caad1a0f) (w 0xf1c3d54d05820e 0x1efc28888509a17 0x195c6374ce799ce 0x154c508853698df)) (q (w 0x343e32d82269a1b 0x73439bc6bf0e6d 0xca6194826e9a23 0x14da689c5830af5) (w 0x261268ac37d06fe 0x345450b498599ce 0x34662de87dc9a2f 0x346e2658a750219))))))) (q (q (q (q (q (q (w 0x196c32b85650af5 0x347e2278a149a3b 0x348600f802504d9 0xa3c0df4d23955a) (w 0x158a693c2951a4b 0x2a6a694c5b90ca6 0x190c3228d2b877a 0xdfc54d86489a5b)) (q (w 0x34be696862f0952 0x361d6800d0055 0xae230837d08c5 0x150a230c38108b9) (w 0xd341b844638856 0x34ce2c685ee9a63 0x6aa69ac4530aa1 0xf1c3eb4d378896))) (q (q (w 0x34ee1e384ee9a73 0x34da22bc4570705 0x34f62f88d37888e 0xe7269fc4a30289) (w 0x35062468b0f000e 0x1b6c0e681b50581 0x4406886850d8e 0x95412c8319063a)) (q (w 0xd9c37588870dbe 0xd418e46c7841a 0x1b6e44386df04b2 0x8341b386c70dd6) (w 0x1b6e10686da8d8f 0x1f5a6a1c20d0b49 0xecc4424d458a02 0x16542bd4d47877a)))) (q (q (q (w 0x352e02881489a93 0x353622480930839 0x1daa6a7c6370fa9 0x354653e839f07ea) (w 0xb526a9c0291889 0x3556176860f01d2 0xee42ce85eb04d5 0xdfc1c0845e9aaf)) (q (w 0x21a26adc5511ab3 0xbb41834d5d878e 0x35866aa83089abf 0x29ea6b1c1030015) (w 0xdc26b2c4c9076a 0x9a26b3c28b06b2 0x38416a4d698096 0x6fa6b5c30d060e))) (q (q (w 0x26462d4d6d839e 0x35a66b4826c98b7 0x265432184a91709 0xc8c1834b858c92) (w 0x24b44624d6f9ad6 0x32646ab841e9ae3 0x322e1be8c8a9933 0x35ce1be83e110e1)) (q (w 0x19226bac5991329 0x35e62648d77876a 0x19226bdc09512dd 0x7b457d4d7d89a2) (w 0x1de40c987d895f7 0x10ac3f848c19182 0x18b41c14d7f8ffa 0x360e26c85569b03))))) (q (q (q (q (w 0x23f26c2c42b0a89 0x2b2247ec3330322 0x230465b4ac98986 0x360f5800c9183) (w 0x305a0f5c4431941 0x42c67e44438432 0x2ca61db8b28996f 0x35e235ec3b70d79)) (q (w 0xe044af4cfd89c2 0x316e0028c5a92bf 0x24526bac1b91ae9 0xdf43ae4915800a) (w 0x2a400280aa8ebb 0x44400381148153 0x4462708b988157 0x245208ac65d18dd))) (q (q (w 0xcec2fc49158336 0x31360508c4c8bf3 0x322637c9cb1931 0x90c2ec40c9823e) (w 0x2c1e00f8b068bb3 0x99a64cc1d70619 0x940bd4cd999b2 0x2b360028acc9af3)) (q (w 0x361e01485751859 0xdc26c4c8dd0a81 0x36360df8d8b86aa 0x363e41b842d0f25) (w 0x14c6c8c2430451 0x35a46c845b18b62 0x27f43224d9184d2 0x36561e38aba9b27)))) (q (q (q (w 0x276a51ac0ff1469 0x1c0f04d9788ce 0xbac6b78d9985aa 0x367617583089b37) (w 0xc326cfc39d0999 0x2d40d54da1803e 0x36963b489d69b47 0x4b45ec4da78e52)) (q (w 0x36ae0ec8d2c9b53 0x36b607f82cf061d 0x31346b9cd73073d 0x36be029867c989b) (w 0xc326d8cb57037d 0x13c5124db39b56 0x1f640d38778944b 0x3fc5928bd89b6b))) (q (q (w 0x36e609781789b6f 0x15426ddc5030f0d 0xdfc1c084a108be 0x36fe0cb8a6c9b7b) (w 0x30aa391c7230b15 0x75c0054dc1832e 0xbc43214dc3990e 0x1e24217882c9b8b)) (q (w 0x230e04788c29b8f 0xc226e4c0990015 0x16026e5c64305da 0x3fc5924b1d963a) (w 0x141ed867c964b 0x26a459289329b9b 0x3fc0be4dcf9b86 0x374e2de8b969ba3)))))) (q (q (q (q (q (w 0x1eba6eac3c709e1 0x26242734dd78c32 0x16a61e385a89bb3 0x10162f6840512cd) (w 0xb26edc21904d1 0x136c32243c18782 0x377e04980be9bbb 0x2406f8d0f0655)) (q (w 0x378629484d89a1f 0x2cb26f1c027021d 0x2c25becb7d03ee 0xa2c5bd47478e8e) (w 0x379e251862e9bcb 0xbca6f4c1cf1865 0xa441b840f181e2 0x37b6640800a9bd7))) (q (q (w 0x2e926f7c4ad16c5 0x107a5d2c59d0772 0x120453a4df18052 0x37ce6d3846294eb) (w 0x278254eca9d0c89 0x27824d5c9d71356 0xb0c1954df59306 0xa8c5b3434f869e)) (q (w 0x941844df7853a 0xc226fcc2cd165a 0x74e01281d316ce 0x1bfa6fdc72d13c1) (w 0x196c2b24dfd973a 0x380626f810e9bff 0x358a701c4c5021d 0x129c3224d63996e)))) (q (q (q (w 0x846d04e058c52 0xee41db86489b43 0xb34161862e9c0f 0x382e0eb826e9c13) (w 0xc22706c135069d 0x383e165832b01be 0x1de2708cda10015 0x40c1844e1384fe)) (q (w 0x385e0ec83069c2b 0x2da61848b690619 0x16645fbcbf70c91 0x386e30d86449c33) (w 0x316270ec59517ed 0x2f340054e1f8212 0x388e15283709c43 0x1dfc20e80791009))) (q (q (w 0x95412d820d00e2 0xaf408f831e9c4b 0x20343e18861041a 0x389436888f70c72) (w 0x1ffc31887f89c4b 0x20ba712ce250fff 0x22fc0388079083a 0x47c18f86e30da6)) (q (w 0x1e2c4308207057a 0x71c0e1880d0f86 0x81e71287ff0392 0x21223ffc2c5060d) (w 0x81c4278e258c62 0x10b421b83cc840f 0x13bc29f820b08d6 0x252446e831f17f6))))) (q (q (q (q (w 0x47c36886d511ee 0x1e420e8830886f 0x72421b825b00e2 0x2154433884b057a) (w 0x1e3442e880f0ff6 0x6fa103c2070f8a 0x81a15ec2d701e2 0xaf406281bf05b2)) (q (w 0x81e3cc84d102fe 0x1c0df87030ffd 0xb6664381aa857b 0x22e421bc1190f7d) (w 0x14fe347846b82d2 0x204c427c6311019 0x5f43cb8ca70a7e 0x368416c81c1004a))) (q (q (w 0x5fc154827114ee 0x81c15e81470016 0x193c326864b04e2 0x27bc2c685eb09f6) (w 0x165c1c183e50a5a 0xaa414f8e050c86 0x19142a587991c46 0x19441b883730cf2)) (q (w 0x4240d54207926a 0x3c215ec9e309ce 0x240df82bd05ae 0x152c2968207000a) (w 0x190c32285970b1a 0x194432586791c0a 0xdc4154829f06e6 0x22fa078c9351c46)))) (q (q (q (w 0x190a103c20d0e7e 0x3c61b880f10bd2 0x3c215ec58d166d 0xdc414f8e230d42) (w 0xb5e2c18b3081e3 0x1f1216cc8eb01e1 0x19dc521453f8232 0xb6407885990c86)) (q (w 0xb66311864281e3 0x211a2a5c20d138d 0x104233bc82d078e 0x18c442e46a18ade) (w 0x10da4e3c8670e7f 0xf1c51b44378252 0x18cc31b88609487 0x20d2702c7a31663))) (q (q (w 0x18e44304e2380f2 0x1e8a430c79b0c6a 0x18d43fc4e2781f6 0x63c3ba4e298c62) (w 0x38ae31a879a831f 0x146a94e2d8f5e 0x47c09487b29aa7 0x38c608d87b69c5f)) (q (w 0x22e2713ce270f35 0xdca719c2591162 0x1d43ba4e3586aa 0x964473840e9c6f) (w 0x38e6319883e91cf 0x8343c680750fb9 0x38f62628b489c77 0x20a271fc0751c65))))))))) (q (q (q (q (q (q (q (q (w 0x1b52720c8350c66 0x47c3ca4d899b12 0x391622585f29c87 0x391e1da83bd1215) (w 0x39261d883b71215 0x392e23180831121 0xdaa209c0830825 0x7b42c54e4d84fa)) (q (w 0x20c4164e4f8ada 0x394e04189729ca3 0x220272ac71b1605 0x1d6a72bc27b00ea) (w 0xb7c16086210dba 0xe1c1e3885c8583 0x208a1c3c411081e 0x2172310c9d50ef6))) (q (q (w 0x96c45f87fb0392 0x21a446388208393 0x1d6e2de8d428dbb 0xdd272cc29706e9) (w 0x2f6c2774e5b853a 0x397e27d815c9cbb 0x3986094807502d1 0x38fa731c19f02f1)) (q (w 0x1d43ea4e3f841a 0xf3e28583ce9ccb 0x6fa52bc33d14ad 0xf3a149c28d0526) (w 0x26d412a43cf8a1e 0x399e2fb8d6a936b 0x1c8a39ac7350ab9 0x440e641f383e6)))) (q (q (q (w 0x1512734c25504b2 0x39ae21a85e10756 0xf2a39ac3cf0e69 0x1404287850b0856) (w 0x23744eb89e11cd6 0x1bbc37887691306 0xf2e2de836b0dda 0x39a2736c3c3153d)) (q (w 0x262a35fc6810d7e 0x23c0bc4e69811a 0x17261f885c89cdf 0x150a4b7c08712dd) (w 0x2641354e718a02 0x1a1c380838a9ce7 0x1c060fb8b368717 0x283259bc09f1361))) (q (q (w 0xf6420e4e75825e 0x19ea73cc0891cef 0x16343214125824a 0x35260e88d489cf7) (w 0x265273ec1190f79 0x2ec273fcd330486 0x11242ab475d8eba 0x3a0e32c88389d03)) (q (w 0x13ba742c2891959 0x1c42743c66b0b42 0x28a2744c491074e 0x2b7c2294a298406) (w 0x3a362238a489d17 0x3a3e18e88f902d9 0x155a738c4391ce1 0x3e433d4e919a3e))))) (q (q (q (q (w 0x3a5617d83689d27 0x31c00783a70ded 0x19a41f78031093a 0x5a40b385410a86) (w 0x23743b3814f029a 0x1b9436f86a9123a 0xcec08c85110636 0x4a42808b228063)) (q (w 0xfbe1758934818f 0x292a37bc4311bf9 0x5142a84dfd8e36 0x3a662818bfa9d2f) (w 0x154a74dc59719d1 0xc6a593cb2709c6 0x107274ec36905ee 0xc62639c87118e6))) (q (q (w 0x221c36f825505fe 0xbdc17c89b49d3f 0xcd474f86eb118e 0x25f42008382918f) (w 0x48409249b58be2 0x3a4a092c6810243 0x304c1b940f781ee 0x3a7e28086689d27)) (q (w 0x155a472c9fd11c9 0x14a40a28ea193fa 0x9fc4f04ea38a4a 0x155c29489fc9d4b) (w 0x9fc3c24ea78aaa 0x3aae31489be9d53 0x1a12756c27104b5 0x162a342c07f00f6)))) (q (q (q (w 0x8e42f285e30752 0x172c2f84eaf8462 0x67422c85549d63 0x26d625389b49d67) (w 0x154a75ac4470be5 0x22c412c4eb7920e 0x3aee1e38a9e9d73 0x16f436d83cb0b4d)) (q (w 0xdac3758773041a 0xb021e5c33504fa 0x17545a046db81aa 0x115a5a0c5f10be6) (w 0x3af65a0845788a2 0x26a275fc20d0631 0x3b060bb8179010a 0xc7418c80d1173d))) (q (q (w 0x293e527826a9d87 0x31641838d691a45 0x1d43c24d2383b2 0x34b41768d2e9d8b) (w 0x21ec45a831a9d8f 0xdac37588730dbe 0x8a413448b58252 0xef45c14ec99ad2)) (q (w 0x19125c1c92505b2 0x2d5c315859d077a 0x3b3600a81209d97 0x307a767c0831171) (w 0xf1c4e64c1f85b6 0x3b460e78d6a939b 0x31761068c5d117d 0x28c62808a311cc1)))))) (q (q (q (q (q (w 0x2a0a5c2cb850bdd 0x1512769c58d0532 0x22c412e48919122 0x9b43cc4ed582d6) (w 0x3b662cc85f29daf 0x299c2a084bd111d 0x12dc25d8aea911f 0x10e4436488f911e)) (q (w 0x3b6e04c89ca95d7 0x1eea76ec07511a5 0x9146994edf8686 0x9ec76e4ee1849a) (w 0x1fe42c687fc9dbb 0x1e0c215878e8ff3 0x10b43c54ce599ca 0x46c5194ee3905e))) (q (q (w 0x1f8631987e09467 0x302a772c5950afd 0x12b47044ee780fe 0x129c1de84e69dd3) (w 0x17ca775c6450c86 0x3bb62258599054e 0x3bbe10a828d04d5 0x5aa713ce270f2d)) (q (w 0x140c5194ef18106 0x9ec03c89a69467 0x2b1656286b09de7 0x3bd640b80790f01) (w 0x29a6231872d14d1 0x3bde2158bd508c5 0x1e1a77cc3c714bd 0x117277dc7930a02)))) (q (q (q (w 0x2c542f88efd87f6 0x35166a287e29dff 0x3c063e3834310d9 0x3c0e3e3811b1099) (w 0x30e26fecdfd1871 0x4a44474f05914e 0x3c1e2168c14911f 0x1eea784c6330f91)) (q (w 0x35aa785c82b023e 0x7041864f0d83aa 0x94c18e4f0f84b6 0x1bc4372836b04a7) (w 0x3c4e4c185e29e23 0x3c0278acb671505 0x52278bc369115a 0x191278cc005000e))) (q (q (w 0x9ec71f4d819b02 0x3c76280888e9e37 0x3c7e17c82fb1ca5 0x21cc47b86eb1d39) (w 0xea43ac4e9d8d5e 0x3c8e70486449e43 0x34c33f86a30255 0x4ae319881281a7)) (q (w 0x1a8e41885bd1065 0x1ef2409c74d17f9 0x7e400d4f099e12 0x21a4280884a8037) (w 0x3c96313864283f3 0x2a62793c1850f71 0x17445594a99841a 0x3cae12685ee9e53))))) (q (q (q (q (w 0xf2609383c909e1 0x1c82796c11902d1 0x46c5674f059e0a 0x39843c64f2f878e) (w 0x1dda798c80f0fba 0x1f7a799c1850312 0x96c0b48e139c26 0x20c279ac917114e)) (q (w 0x219279bc805117e 0x1e3a79cc811041a 0x1dfc3c687931156 0x205445c87e29e77) (w 0x371c03c88aa9e7b 0x2b0a79fc82d0f12 0x6f41564f059e0a 0x30ec3bc4f418376))) (q (q (w 0x20c3e74c3b9e66 0x268c4084f33900a 0x20cc13f87829347 0x3d1628884629e87) (w 0x1dda7a3c1810f81 0x331c13f877f0232 0x39f673e88069e93 0x275a798cf311095)) (q (w 0x6245184f4b8ece 0x3d360c5879e9463 0x1eba7a7c18b0f2d 0x3d4e3d18f518c66) (w 0x1e5c0c2c1850f29 0xdc415481aa9eab 0x46452a4f5786e6 0x1e843ce80830856)))) (q (q (q (w 0xc6a7acc7950f5a 0x1e5250cc8071432 0x144441b418f831e 0x20c3d04f5b8f76) (w 0x2fda7afc1691ebb 0x2cb60fb81ff165a 0x3d163ca8f450f59 0x3d7c3ca81190f39)) (q (w 0x6841bb4f5f8f2e 0x2cb27b1c2a31ec3 0x20c61c4b2d8376 0x1eb27b2c7cb106e) (w 0x1e5a7b3c7a10856 0x21227b4c7750312 0x218a7b5c8390c6e 0x1ea27b6c8450c6e))) (q (q (w 0x1e43c34f6f8c6e 0x1a8c41b4f719056 0x3dd64ae8d6a9ee7 0x3dde41b86a30cd5) (w 0x5640ae84af01e5 0x12be31684e682b3 0x14827bcc1a11cb5 0xe3c5304f7b8342)) (q (w 0x18b418389bf09ce 0x3dec5fb864905da 0x22427bece7b0b1a 0x374a7bfcca719ca) (w 0x7e44268dd384fe 0x198633085011df6 0x3812344c35b0d11 0x3d5a7c0c1bb1e1a))))))) (q (q (q (q (q (q (w 0x16345fb82f11efa 0x18cc4354f579cf6 0x133c01489da9efb 0x9fc4554f83861a) (w 0x3e1e03a84391f0b 0xdcc1b882a30355 0x3e260dc81bb06c2 0x57a7c5c5011c95)) (q (w 0x3e361ab8371048e 0x3cf44284f8f8356 0x3de61ab8f789e7b 0x181c30a8b6f0c89) (w 0x190c2b9861896df 0x132431f85789f23 0x13142ba86489f27 0xc1c7c886051f26))) (q (q (w 0x16027c9cb6f0612 0x133a7cac305098a 0x3e541868f978aea 0x184c30486450c86) (w 0xdc25b7cb6f1f26 0x190a7c9c29f1e56 0x3d847c44f959aaa 0x19845754f618546)) (q (w 0x19862a285411df6 0x2bae40a812910a1 0xdca7c4c3f70be1 0x2bf67bc81a115fa) (w 0x57a7ccc27f0395 0xfec2984f9b822e 0x1e1c094877e9f3b 0x3e7e0b5816700ea)))) (q (q (q (w 0xab40d5835306e1 0x19227d0c1bd15fe 0x3e8e2c68bad1686 0x3e9628881190dcd) (w 0x6843c28a311d05 0x211440380310f7a 0x3e9e09b84f89d07 0x366c7d4c58d17ed)) (q (w 0x2f2c7c14fab85d6 0x13440148e8314c2 0x191473d89e30bd6 0x6fc17682c51b96) (w 0xdc41b9829f0552 0xc3412886591f56 0x18ba5e5c309056a 0x3e342678eeb095a))) (q (q (w 0x15d407280db01d2 0x6ac5fb81bf05aa 0xc247638aff1f42 0x29442674eeb861a) (w 0x15d42688e8309b6 0xb146e583730c8a 0xad418682eb05da 0xc43de4a518612)) (q (w 0x3a42678845100e 0x6fc16a85751ef2 0x3b1c7758a5117ee 0xc3429c82511796) (w 0x2fda528c309056a 0x10b43c84bcb9b96 0x18c47714e83906a 0x1b5446e85451d06))))) (q (q (q (q (w 0x13445308ca704b6 0x191413882a90bd6 0xb5417582ed06e2 0x163438180070052) (w 0x101a741c1c104a2 0x175c1b883730172 0x2c03081bd05d6 0x13d42798b4305aa)) (q (w 0xc2426784cd01d2 0x7742ba87a30cbe 0x2f2c7418ec71dd6 0x944184830d14a2) (w 0x20c65844f58a72 0x2054106886894a3 0x31fc6f889e29963 0xa44f14df1861a))) (q (q (w 0x3c32741ca89061a 0x31d478a4ee38376 0x20c21588909e1b 0x2d9c6fb8b7a9123) (w 0x1eec08d882a9e2b 0x229c0b581670106 0x19744c285410e62 0x14e407a8f7f15fa)) (q (w 0x1e145eb88409eff 0x3c545bd811504e2 0xc342c185750596 0x3e365e5830916d2) (w 0xdcc0b581a11d89 0x1ef4398834b114e 0x20e42808a330a82 0xffc7cd4a33908a)))) (q (q (q (w 0xd2c52980f307f6 0x6ac211898908ca 0x14e457f8fa114c2 0xe0c5438aae94a7) (w 0x1c420f843f1686 0x150439888a702d6 0x40c5298afd130a 0x1974519839318d2)) (q (w 0x3e3407a8f7f168a 0x14e4128865b0aca 0x245c75683709467 0x15140d587310696) (w 0x9446538ce515fe 0xc340e08f150a72 0xef45a84a538612 0xb0c5fb859d06fe))) (q (q (w 0x6ec70c4b519506 0x38760dd8e1c9d5b 0x21ac762c63110bd 0x20bc31888349eff) (w 0x14446d38540906b 0x21bc43387c91b4f 0x21746d387c28f93 0x3dfc3e4863110c6)) (q (w 0xdc4196834b0cb6 0x1f267568e1d165a 0x219e393842d19dd 0x1e8441c8f8b1081) (w 0x15d45874cef908a 0x2d9c0df83070c5a 0x57a6d3c6450c92 0x12b425881ab026a)))))) (q (q (q (q (q (w 0x18bc1b9829d048e 0x369c0de834916f6 0x33bc5a381030016 0x191429c80f50cba) (w 0x12c47c74cef89a2 0xc9c7748e0915fe 0x33bc1848b691e2a 0x134429c82510c8a)) (q (w 0x2abc2518b0e99df 0xe4c2664da78726 0x3e2e31888629e2b 0x20c79981291055) (w 0x34b27c6c16b02ce 0x7dc1b84f8f8c46 0x227a7cdc3071506 0x37742464fa18726))) (q (q (w 0x20226eec0e91aaa 0x2d1c0054ced99da 0x139c5df8f569f57 0x39ec7d186490952) (w 0x16444ca4f578b1a 0x2e8a7d6c1b9054a 0x19944eb861b065a 0x1cac39489830ed2)) (q (w 0x3ec67568f0c9f5f 0x287e01384c5143d 0xc1c7d9c6090c85 0x3ede0ea85951f6b) (w 0x3d527dcc1890ee9 0x1e927ddc1bf06a6 0xaa432a87751462 0x1dd40d087949f7b)))) (q (q (q (w 0x3ef43d68f871f4a 0x194c3d5837306e2 0x1504449831c9f7b 0x1e92449c5010252) (w 0xcb44498fbf8caa 0x1ec43d5820d1f7a 0x3eea449c6530f3a 0x91429c87751ec2)) (q (w 0x3eee0bf837306ee 0x249a449c8930312 0x3ef603a853504fe 0x150427a8b1f0e61) (w 0x28c40948fbb111e 0x1e743d887a50a02 0x13d632c88931dc6 0x1edc58fc11b1011))) (q (q (w 0x192471e8bca9f83 0x38f65f5858d1eae 0x224c29c856504a2 0x2bf43ca4f5789ea) (w 0x3e1c7d287751f87 0x1e743d887ad0f56 0x3b8c27a8f571f4b 0x1a2c1b844f59126)) (q (w 0x38fc73082710d5e 0x1a2e094820d0312 0x224e27a84d11695 0x3d403a843902c9) (w 0x94477587751f72 0x6fa0b2c7ad0a72 0x5947bc81a11776 0x19643d285010252))))) (q (q (q (q (w 0x3b8c3d8879d0c8a 0x224c27a84d10ca6 0xba42fd875882cb 0x1da40a686690932) (w 0x1abc21884350d4e 0xc2407a81671646 0x46419d8031056a 0x5940c287950a22)) (q (w 0x13d43ce87b10f5a 0xbc41b841659126 0x3e1c3ba42e99e82 0x1e743d887ad0f56) (w 0x14e47b08fa48933 0x59644981650932 0x194c24cc6310f5d 0x250c350825a89eb))) (q (q (w 0x1a863ab874d122e 0x1ea2449c27f195a 0x34bc6b544f589ea 0x13d60b284f49777) (w 0x2a0c15a80311f85 0x1e743d88fbb1ec2 0x35aa018c0ad0a72 0x3efa6ccca831b32)) (q (w 0x1e743d587750d16 0x594128803109ea 0xc60b287a90932 0x1e5a0b2c43913c1) (w 0x13d607880318062 0x1922345c64b0061 0x96c26888871026 0x1d46b581c11f7a)))) (q (q (q (w 0x1dd47a0868b0872 0xdc4344817f04e2 0x1eb43cb825106e6 0xd6e018835b09ea) (w 0x3d62344c64b0f5d 0x191426884db1f42 0x2cc14e81bf0c56 0x14e41b983710356)) (q (w 0xd6c3cb81850062 0x3b8c31987a309ea 0x1a2c3d786310f52 0x18c43d48ee311d6) (w 0xc634587af0062 0x1efa1adc27f17ad 0x2aba27aca5910f6 0x18bc67787a30946))) (q (q (w 0x2e5c26886450c66 0x9c47a08b2d0eea 0xd2c1b983710342 0x38f43d685bd0f5e) (w 0x94429c86570aca 0x1ec4018865b0f56 0x13443e48a528d17 0x10ac72589e701ea)) (q (w 0x1eb42de87a11e8a 0x14e432b85651c7a 0xc432d87ab04a2 0x1ec434587950a22) (w 0x13446d386448d17 0x1a2c32e8a8d1466 0x196c2b28e3d0f46 0x94429c80310cae)))))))) (q (q (q (q (q (q (q (w 0xc432b87af0c66 0x1f2632b84988d17 0x1a2e018868b0f52 0x5fc0c2834b06e5) (w 0x1eba0c2c0310d16 0x7fc2bd434b8cae 0x233412c468b83aa 0xc432881849027)) (q (w 0x61631887a88063 0x1e5a466c6330fa9 0x2dbc5b940318062 0x14e43298b4b1cf6) (w 0xddc1ab874a91d7 0x1d2e0cb8dc106e6 0x28ce42e8637107d 0x28cc50c8ebf116d))) (q (q (w 0x3e0c26d8bc0916f 0x1cc434888b70212 0x261432284230a86 0x195430486150be2) (w 0xa7c1b8832d049a 0xad40c78539037e 0x194c3a58c91058e 0x22de01888eb04a2)) (q (w 0xb1c45b81b91375 0x944475874b1922 0x16ac5f548b78062 0x139c70383b30dc2) (w 0x39ec5e584a90212 0x20e21d9cb4b0b1a 0x210c3de884515ea 0x22dc1d946e1900e)))) (q (q (q (w 0x139a1d9c5390062 0x2f2c421c4a9098a 0x163473d8beb0b1e 0x1072475c5651696) (w 0x23aa488c93b1222 0xece29c88b70766 0x4246ee8df11f05 0xdc432185eb1c0a)) (q (w 0x2a0c51a82eb12ee 0xc41288ead1b32 0x26ee32c83b3116e 0x37041bb82a51b31) (w 0x4144884a19832e 0x31fc27b49119be2 0x244470281091f06 0x28d432185eb0cbe))) (q (q (w 0x3664175837105da 0x94450c8c91137a 0xecc4dd88b70062 0xc1c309868a8767) (w 0xecc57f81d506ee 0x13de018819704a2 0x9fc2f382d717f1 0x21943c687c50676)) (q (w 0x3e1216bc80f10d2 0x3d6c3bb87c700f2 0x31f245bcce50a22 0x24461068bdd13c2) (w 0x1e3c2e082770db1 0x275c33582df01a2 0xcb43348ebf063a 0x22dc488827106e2))))) (q (q (q (q (w 0x33942fb82f5041a 0x14447cc40d18d22 0x3443bf87b71022 0x1e461a40d199ca) (w 0x1e4c658883710da 0x260c3b482d701a2 0x1cc43958729122e 0xb5a068cce50a8a)) (q (w 0x9de432878d0872 0xb5e3bb84390f8d 0xcec16fc9d71099 0x10e440848b7986e) (w 0x26ee16b88b70efe 0x22dc3bb827f0f8d 0x204245bc6911222 0x26ec45b877f1d4a))) (q (q (w 0xb7436c48b78d22 0xc7412a85bf03da 0x17942f3846f063e 0x3a6408f827f0872) (w 0x21443e5884510da 0x22dc40a87931962 0x23bc4c1876904ee 0x1cac39489170d22)) (q (w 0xbd433087310e4e 0x11be29c89850bee 0x16fe211841f19c9 0x260c3b488b70f55) (w 0x150c398872b0e52 0xc1c0b985750b7e 0x35f432286090612 0x261423784d10f62)))) (q (q (q (w 0x3edc57f865516de 0xecc32980310a72 0x11be27b818f04a2 0x2bfc0ff81f71f69) (w 0xecc018819706ee 0x18dc3de44f784a2 0x182432246618f86 0x94464880d109a2)) (q (w 0x24e43c240d18062 0xcec5198ccd0c6e 0x22de44a82d70a22 0x1984488c5bd1669) (w 0x22dc49cca33199a 0x203c6e98810916f 0x22de7b688b70efe 0x1dc43488ebf1465))) (q (q (w 0x14ec16b833b0cd2 0x1e74322861b1272 0x63c45b84d10f62 0x27e464781e0916f) (w 0x4241868d2d1aaa 0x63c1d980d1116e 0x13dc64882c7056a 0x194c018846f04a2)) (q (w 0x2bfc0fb8d6a81a3 0x9440cb8dc106ee 0x11be06883b30062 0x1e4430d8a1306b5) (w 0xcec319866910d6 0x1cc43488f090dc2 0x1ca43b4872711de 0x13de29c89850a82)))))) (q (q (q (q (q (w 0xc345e58ddd1f2d 0x21ba45bc1090612 0x1da437084f70c66 0x23bc39886910e52) (w 0x14e44c285410e4e 0x23bc3b486e10256 0x1cc439387290d22 0x4ae29c89850a82)) (q (w 0xc2415a87090f49 0x23742a185bf02e6 0x19a43b8876f0d22 0x1e543ce818f0676) (w 0x186c1748d6b0aea 0x13443d88d7d0c8a 0x63c01888b70256 0xecc0688ee315fe))) (q (q (w 0x11bc29c898504a2 0xbac1b8412b8cb2 0x4ac5dd8c911e82 0x3441d9803104a2) (w 0xba4321412b88de 0xd6c3e344f797ee 0x17ec43545bf8eee 0x9dc3348ebf13ae)) (q (w 0x1ca434889830ed2 0xcec2a087310e56 0xd6c43642778a22 0xd6c40846e18f26) (w 0x16fc37082770efe 0x2374665854284ef 0x144419d86690ede 0x1e743d887ad0f2a)))) (q (q (q (w 0x9dc26886450c36 0x63c12884f70b06 0x3441d9846f0256 0x5ec0978e1081a3) (w 0x23d45fd412b82ee 0x2b5409542778e12 0x66c73a812b95a6 0x127c2c984e68767)) (q (w 0xb1c5b686431f22 0xbc464883090212 0xa741b082c712ba 0x14e4128837306ee) (w 0xc406883b30336 0x11be0428c6a8767 0x16fe00581dd190d 0x1d22435c085176d))) (q (q (w 0x39d4005486f820a 0x66c45bc86f1b52 0x2fba49cc03101a2 0x2c2ee846f10d6) (w 0x164c2b984e70702 0x324432286430212 0xbac4ae82f11b3a 0xa7415483610446)) (q (w 0x36dc437837306ee 0x3441d989390336 0x34612885390062 0x88e57c810902f5) (w 0xece14f8f2b06e9 0x1240538bcf0015 0x177609d8bd888df 0x2ec06083bb0059))))) (q (q (q (q (w 0x24e61ab89568777 0x4240bb846f02f5 0x3ec432d88ea88df 0x255e711879091d7) (w 0xf024ddc09702f9 0x192c5df42018402 0x188612886208783 0x343a50cc1951ce9)) (q (w 0x16647694a3581c2 0x2b560788eac94a7 0x3a6a59ac49f1b79 0x61c76e4b7386fe) (w 0x2efe0c38e56976f 0x384a5e0c1811e5d 0x6cc7574bcf9e92 0x2f5e1508ebc8367))) (q (q (w 0x23aa230c37f08c1 0x94429c80d10cae 0x5dc37c817a91d7 0x3df442046f998ce) (w 0x7ec6b7837097df 0x13dc5a881bb165a 0xc447586570336 0x3dca5fcc0d104a2)) (q (w 0x160c2bc83850822 0x1e3261ac5e70bca 0xd6c2f18c6b8b7a 0x1b84395898317de) (w 0x10e463546e18a82 0x31f62f385e318d7 0x1da42a18c6b0cc9 0x31f43aa874f11ba)))) (q (q (q (w 0x1ec43d686450c36 0x66c0bf86e109a2 0x2614475865b0cae 0xc40cb80d10cba) (w 0x2fcc1b846e18a72 0x1b841388bf396f6 0x160c32d8565151a 0x34432b8bf909ee)) (q (w 0x944018819b11d6 0x13dc64a83768dc3 0x2fe637088eb04a2 0x31ae437892d1d81) (w 0x2cb61a38b2d037d 0x3440188c6b17f1 0x1b8606886570dc2 0x5c40a08cf91ae1))) (q (q (w 0x15d408a4bf98212 0xb0c16584f71a5e 0x66c0848309061a 0x23ac068803104a2) (w 0x8c62544f78dc2 0x13dc37c48eb960e 0xc4370810901a2 0x1be6166830889ef)) (q (w 0x344370810909ee 0x13de32880d18062 0x1dfa370c4391b75 0x2a625c811172e) (w 0x168412b4c6b9432 0x2d144028079081e 0x190c324862909ce 0x1c9c2c189171286))))))) (q (q (q (q (q (q (w 0x14d421c835b0e62 0x203c408877f1896 0x38e44ab42578a72 0x245c12a825b041a) (w 0x255e67285450e62 0x25fe20f897f0841 0x190c324862909cd 0x151437088ae9897)) (q (w 0x96c36a88dd0a82 0x312c2ba897f00e2 0x3c244ab8b450c9e 0x66c6df853904ae) (w 0x35ac0e080f10aca 0x6fc1ac837104e2 0x94427b8f811b32 0x1e1212bc0d10062))) (q (q (w 0x179c21c87910c66 0x83412a88870e9a 0x1eb46be85830f56 0xdc413882570f3a) (w 0x35ac0e081bf06b2 0x13dc7c080f10336 0xdc212bc03101a2 0x95a370c3551e82)) (q (w 0x9440cd86e10c9a 0x95e06880f10062 0xd541ac8b191ad5 0x95a1aac37306ee) (w 0x34427b835502fe 0xd56151837684af 0x192c12b44f7837e 0x2974684425781a2)))) (q (q (q (w 0xb5400480e501d2 0x7dc33883708f23 0x1c3c88d2d1b32 0xc34184865105aa) (w 0x66c07886e10212 0x95c06882510c96 0x36dc70847918062 0x4240bb817b0092)) (q (w 0x255e71a81be915f 0xc412b8791115d 0x95e2de88548063 0x2d2a3c8c0310f4d) (w 0x1f843ea497f9842 0x3ce413f878c8fc3 0x4144e04b19841a 0x312e08f87ca9383))) (q (q (w 0x31f640485090f6d 0x2cb252dca5b0f2d 0x7fc5fb4b2d848a 0x294c3214c8f8376) (w 0x22aa648c2eb05e2 0x47c3734c95885e 0x1f0c08f88489997 0x33e628d855499df)) (q (w 0x1f62684cd230f31 0x30ee61d87891e8e 0x1502687c0991b99 0xa5c5704d6f8a02) (w 0x6fc1ab891895c3 0x369e59a848c9233 0x2a6b6c2c31ad9 0xe1457b4dbb9c2a))))) (q (q (q (q (w 0x36f621c8efa95ef 0x36fe13582030639 0x98669482610839 0x1e3a6e6c7910f31) (w 0x374e3ef8cc7156a 0x374a6eec47714f5 0x374e0bf819f034e 0xdc2708c1bb1da1)) (q (w 0x6fa711c3570516 0x24643cc4e399ef2 0x325613f8c949233 0x261271ec8f90635) (w 0x215408c86e70caa 0x395e3e0880b0fb2 0x39d619d81190635 0x1ecc3eb85091995))) (q (q (w 0x2682665c7cf0fba 0x26862278d1f09b2 0x215a665cccb0fbd 0x214272bc85b1cae) (w 0x1f8c41b87931782 0x3a6e43688690f96 0x3a964058f3f10a9 0x30e2756c2911a45)) (q (w 0x20243db877f00ea 0x1b1400081cc9d5f 0xb740f386b90db2 0x2a6418e825d0462) (w 0x23dc369820d117e 0x609486af0d62 0x2a0a0f3c7cd0fb9 0x19c203423195b6)))) (q (q (q (w 0x118c4788d3a80cf 0x293a16ec11f0a06 0x6946e946b9923e 0x1f6c52c87c28d8b) (w 0x293e75787ce8f9b 0x2b6e04180011d9d 0x239a6e9c3591cb5 0xb2c70a4e5b878e)) (q (w 0x3af60e78d689d5f 0x24aa760c2cf1c29 0x9041dd492b8206 0x3d3c3e8424184d6) (w 0x55c05f4ed19e9a 0x6545ec40c38186 0x1074124898682af 0xf6c04c826b1a52))) (q (q (w 0x1b3c1b549878442 0x2f0e5e185e68d9f 0xf32769cf270fa1 0x3b7627784ed0926) (w 0x3b4c0c8818b0f65 0x205c0c587d29da7 0x36fe3488dbe9dd7 0x23a62b5856d11d1)) (q (w 0x2544624f279126 0x1c163828cf09e57 0x367a258c4b102bd 0x367e246837f093e) (w 0x276a5cdc0531735 0xa5475e4d9f9b3e 0x3cbe062800a9d7b 0x3cfe14a81cf04d1)))))) (q (q (q (q (q (w 0x106a7a2ca8913c5 0x12433e4f47937e 0x64c3ba4f4980a2 0x39e62258e789e9b) (w 0x3d5e3728ad90635 0x3afa7acc19902f5 0xf444fe4f5b856a 0x2cde0eb8b369ec3)) (q (w 0x1c632848d13f1 0x23ae00388ea9efb 0x185e63486170615 0x19241838d151535) (w 0x13420f4f81834a 0x3e1e3128a7e9f0b 0x1e625ccc4dd1731 0x3e5e1388f9184d6))) (q (q (w 0x117a7ccc33b0f75 0x40c6294fa59c0e 0x3ec6348831c98a7 0x243e456827d121d) (w 0x178a5d3c097174d 0x13c27c4fb584fa 0x88c2374fb79362 0x243613f890c88df)) (q (w 0x1d9648283f50ec9 0x300a6f7cdef0c89 0x1e464a4fb9885e 0x1be021806e9f77) (w 0x1d227dec18d0ee9 0x145c2a84749820e 0x3f16633800a9f87 0x1e525d9c1011765)))) (q (q (q (w 0xa244d54fbd9f7a 0x36966d286ec9357 0x1ff27e3c6250c89 0x3a163f8877d1d0a) (w 0x35d27e4c58d1691 0xaf42c6857b03ee 0x3f364b4879c9f97 0x137c55e84771541)) (q (w 0x3f460cf85529f9f 0x10827e9c21d1165 0x41c6174fd587c2 0x3f5e1d884c8985f) (w 0x26aa7eccae313c1 0x2740be4fdb8686 0x1fb27efc1071fbb 0x3f8640087fd1582))) (q (q (w 0x19127f1c9650f31 0x3f9e2658fe58c0e 0x396a7f4c55702de 0x20dc4288cb100f2) (w 0x34ea72dc8690f26 0x1b9c3fe47058e0a 0x1b9e40087fb0f6a 0x21a441b8d3b10a1)) (q (w 0x190430384c89fd7 0xe0a7f6c3b90762 0x3fa41fd8fed1f0e 0x5f42428d029fd3) (w 0x3fa44ce84cb099a 0x312e62588509a07 0x20321eec3f507b9 0x29ea7f7c7ed0c72))))) (q (q (q (q (w 0x194c7f8cad71fca 0x3fce2a6864b1a2a 0x212a7fac2470565 0x15c0a742df85be) (w 0x1dd47dc879c80af 0x1eac3d887a10f5a 0x286c32986571fe6 0x3fa4681817f0c96)) (q (w 0x1aac02b80549fef 0x34ec72e87210406 0x209c08f833b078e 0x206c3dc8821102e) (w 0x192c27d8ff71006 0x3fa432983dd0cae 0x15e0cf817f1a06 0x15e02b81731fcd))) (q (q (w 0x28446868fcf08bd 0x192c68a80570aae 0x15e7f48d031436 0x3fac1eec4ed05bd) (w 0x117a355c7691292 0x155c2298fcf9fda 0x15c0cc85250a52 0x15e7f48d031436)) (q (w 0x1a0a681cd871889 0x3014115871303de 0x19a4249847316aa 0x7c266447386d2) (w 0x3b3c41846838046 0x1bac10688731096 0x1eb2389c36b1812 0x10dc3898fe784fa)))) (q (q (q (w 0x340c4d887991996 0x1c4e4b4817f0c92 0x1c8451b86f31d29 0x21446258feb078e) (w 0x1f8c4008869106e 0x1c4e0bf89690e26 0x209c6cac5bd1b29 0x1ee440d8821102e)) (q (w 0x34ec3e24e959046 0xc7419d87bb0f7e 0x13d435788f71292 0x36543ef4fe9886e) (w 0x1f5c3e987dd0f66 0x26c468186489fef 0x1c22681c6570ca6 0x82c42587c50576))) (q (q (w 0x22fc0e381c3040a 0x23dc21b825b1026 0x11ac35886d30d5e 0x3fa417e831e8417) (w 0x1b4c1058b1904ba 0x11ac35786b111ee 0x340c3cc8ca70dce 0x194c3258ff7086e)) (q (w 0x69c74d865702fe 0x194c32587131d2a 0x354239420b8cae 0x25a418e86ab0636) (w 0x21cc375876911ee 0x10dc23582bb8d5e 0x1c6c79e42fd9fee 0x3a5417e8c4b1fd6)))))))))) (q (q (q (q (q (q (w 0x1c434180a5034e 0x192c2fb84b50416 0x1e7432b817f0ca6 0x195c02b84fb1fe6) (w 0x80c0a185368417 0x1c7c3b383dc8287 0x50c18e86e50dbe 0x346a0a1c4670942)) (q (w 0x15c10580091fca 0x18546a9830e8417 0x2ea451584cb0016 0x194c3258ff087bb) (w 0x50c26547138a9a 0x1c415d84f501ea 0x13ec25a896905fa 0x10dc32b864b0bee))) (q (q (w 0x3e020a1c6531fee 0x3a545b786450c12 0xf74329864b0286 0x246c1ce414382fe) (w 0x132c26687990c2a 0x28dc45380f51eca 0x312c7f583c70e42 0x1f8c434883710a2)) (q (w 0xf740028ff30286 0x345402b865309f6 0x50e105817f0c96 0x20442de8e1b0cc9) (w 0x292c47787670e26 0x201440788150f6e 0x13ec0a187cf1012 0x345402b86570ca6)))) (q (q (q (w 0x104441841438c96 0x61c0c187768417 0x50c7e38d0c8577 0x165c60641438c96) (w 0x192c17ec54d149a 0x155a1eec1430ca6 0x50c29283dd08a6 0x1de47dc87d087bb)) (q (w 0x18563e987dd0fbe 0x188435886d30391 0x26c43cc8ca71f3e 0x2c4c0028d53003e) (w 0x13242428611021a 0x195c07a8c0d1aee 0x50c0d281a30c2a 0x194c02b83dd02fe))) (q (q (w 0x19041da8c0c8e27 0x1c4c26584cd0c0e 0x4a427647138286 0x155c7f68c0c9237) (w 0x1e4a389c1430e26 0x28ae0bf81a3159e 0x103c51bc0770f25 0x28ac2ab84231a3e)) (q (w 0x4a4277871d0e16 0x20dc428886d078e 0x1c4c515c7e310d2 0x194c32584fb07ba) (w 0x1e7402b81430a4a 0x1c6c48d43dd8cae 0xbf42ab471390f6 0x206a17ec52508a6))))) (q (q (q (q (w 0x212c3c3884d1f72 0xcd414488b49497 0x20cc4158783102e 0x190407a8c7896df) (w 0x33f423386070e26 0x18546078b6f1496 0x5fc2a681a50346 0x50c17e83dd09f6)) (q (w 0xf76325865300ae 0xf742ab8d1f1f9d 0x50c17e85290a4a 0xbf4515864b0ca6) (w 0x15c329864b09f6 0x293217ec1430a4a 0x149422983dd8b2e 0x10bc66d4529981a))) (q (q (w 0x200c3bf828900ee 0x155a2a6c1a50346 0x14a4408854d1fda 0x203c40a8c0d078e) (w 0xbf43e78809100a 0x194c32580570286 0x2d5465740578cae 0xf1c27587210de6)) (q (w 0xbf621682e28287 0x14a642a88210f1a 0x231426686830739 0x50c294454d8212) (w 0x1fd431c88488287 0x9c42a681430c2b 0x128429884010be2 0x2b5c2cb8a7b08ce)))) (q (q (q (w 0x54432984fb149a 0x14cc0cb87a1032a 0x50e0bf864b00ae 0x50c0a8c4611f39) (w 0x192c02b8533032a 0x2b5c7f28d648287 0x1536329864b149a 0x11842508a191679)) (q (w 0x30bc2a683fb0a62 0x192c02b85330286 0x23bc5868cf08287 0x150a515c3c71286) (w 0x64c2a14a4b82fe 0x1faa586c85b104e 0x290477f82711cb6 0x1c9c5258b0d1272))) (q (q (w 0x13ec3c98d8f1456 0x21a442d85df0a66 0x2a2efc851106e 0x1fae50c8c2f1766) (w 0x194c0a185df032a 0x192c02b85330cae 0x15c0a8854c8287 0x83471941518c96)) (q (w 0x177e7b487a68a9b 0x29063fd863910b9 0x2082525ceeb1059 0x206a586c8550316) (w 0x4a43824b3d8316 0x6fc2508bd68e0b 0x2b5c2cc8b6d1aca 0x544329864b149a)))))) (q (q (q (q (q (w 0x2dbe76887a682a3 0x1e5c3d287050f41 0x128426483850f56 0x54421183fb0a62) (w 0x15c329864b09f6 0x371c60141438286 0x54640e88570f12 0x339454bca2b152d)) (q (w 0xa24294415182a2 0x54441088650f1a 0x206c6728c0282a3 0x211c4258787109a) (w 0x30bc005415182a2 0x1e840a881951432 0x205c0c9878282a3 0x371c4d54529905a))) (q (q (w 0x215c42a8789066a 0x275c3c749ab903a 0x1dea657c3350326 0x2c4f0812f1246) (w 0x1d343b38caf1046 0x64c40d477b82fe 0x28ac3bd4caf8f0e 0x1e323bdc17f185e)) (q (w 0x32bc3bd88210326 0x14a629489ab19ca 0x14a23bdca2b1e95 0x5440bf8c2f18d6) (w 0x14cc32984fb1766 0x54602b864b0286 0xb6c17d80cd0db1 0x21ec18d81ef0502)))) (q (q (q (w 0x229c3488b5506d2 0xcd47bb87710de6 0x20cc41588170252 0x23ec4eb45298fa6) (w 0x19dc3ec8335153e 0x207442b884710aa 0x1bcc5a988228db3 0x290c54f872105f6)) (q (w 0x2a5c21587df0ffa 0x16f44f349ab878e 0x2134215846313cf 0x1c7c7ab49ab9356) (w 0xcd466dc0f5195f 0x208c0948a43153e 0xf1c54b842b0fbe 0x16f419a88d69a07))) (q (q (w 0x340c426881b08c6 0x2ac435548d79356 0x118c591872901ea 0x219409483350856) (w 0x235c3ee884b1042 0x1b6432585f70a52 0x10ac3bd46ab8ca6 0x1dee19a818b0fbe)) (q (w 0xe9419b856b0e45 0x169c4eb822b03e2 0x1d043b389e116f2 0x1c7447787051306) (w 0x208c54f842b0b7a 0x7c61e3877b0fa2 0x1f72115cb3d0fad 0x8ac0f88705961a))))) (w 0x54436c86ab1496 0x15c0a1865309f6 0x2a3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,3173083187703512645638),(6,145141507874825),(13,126455515504777),(21,1080987069898670224),(24,106115153797167),(28,827043686533867342118183862342),(43,73450545571837270575210702),(51,71334740861516989502693515),(55,774704908217745549),(84,927837191354318991),(85,117659959279767),(97,62871116281940435107168392),(99,309514329630138465305336471574),(100,874013476387037888069861900317),(104,1135013221251162159),(105,25087350714439489479065606),(107,66498742218955219549765772),(108,8117414157133615882380),(117,386576056749472643801173466243810168381466),(118,9002857884217955819667),(120,16980517057),(123,1751930493697449994),(126,16175005865),(136,1089990971021189321),(138,968382784086392978),(144,1751932692720738310),(146,17833574498879822037737478),(149,8965941866526252703882),(161,601711705027769379068824895547),(162,123709286916303),(168,4929172769079147181925002491437115),(171,6752224489640446550161),(172,56826155070416369027793036),(178,111225787599529899735777297),(194,1884275),(199,85771571437601),(217,13578424996245335941165),(219,222104838832168),(226,31131758528153741401669642),(228,747786514375139103323181146126),(229,2535581007247682056356713288040480),(233,842273747176317063),(239,8523413684433464967302),(243,747786512751789650465547075598),(245,132506990534857),(249,3874275662227241861164),(252,9298212975316300472413),(256,15637487750),(259,32644945066125572801159182),(261,100953939941847834881998862),(263,113810124955694),(271,1058448728514674830),(273,7932924198398517723281),(280,1035928531555983534),(281,106695673542787255820214286),(288,435807790716392139002450395270),(297,94902890714776554564698127),(299,8634085101539662078048),(304,584378731421040985658298343599),(314,1819489987075645487),(315,37782326473739374294351901),(329,98967926202513),(343,1080969475564880016),(344,67708000345700844627566736),(347,11585118260682304167978),(349,702640711069343775),(350,8892371099298955641000),(352,4317051569788667977746),(356,9003105606938620502163),(361,56826413423925238221193362),(363,8855139796093801996316),(364,16980533480),(366,279806791223248854758038175773),(367,940906974040123966614305194044),(369,309514329630138468605683433504),(371,940872212995096054234085949512),(372,9039985566143269421200),(375,123708816728209),(382,2535541388330057441329611268161553),(394,109411771653769707727052827),(404,842269348727054478),(421,1532018),(423,6899906541816393212058),(426,106114214789265),(429,34155991763778151293124625),(444,35365286554310748594864168),(445,216059672625224),(451,827014676888993628745944915982),(453,30830781564451929039388678),(473,1085495066498539680),(477,53198934889708114599313542),(480,133606837706953),(484,12765628834200420605963),(485,309519165923789298674753200160),(486,32039633624114613744893962),(487,1824026575072108616),(494,9298244509317503516873),(503,1085473625216540847),(514,9298244509318241714317),(521,12322780866295170981919),(524,544759813907237043329574289551),(539,981870484633411611),(544,130305081319584),(545,1085496714558021774),(546,116562259992721),(553,132506252378321),(555,132505379938449),(560,1008923428546789520),(561,12987016787981905813536),(565,86446239585456102966550542),(567,571993284664942018605995933830),(569,34714232176000836032643961585131396813145961136146),(572,972895731307430035),(588,1982567),(599,9039913521745585832117),(600,74054823978158554413744268),(619,400867651473735752),(620,123709622509772),(634,86446239585456102966550550),(635,869293695673041041),(650,37480131907821365445066780),(651,123709890977992),(655,121510733349021),(656,132504104468625),(660,23021327195926065716020356245241204277404448022560),(662,139103053611165),(665,1135030266232520860),(666,12987016787981636993041),(671,8633778846316015902747),(675,309519165923789295375412863002),(677,32644945066126123295170586),(678,264946673646399610962649014286),(711,9298244509318174679241),(724,13355924648408021327914),(728,130305752514731),(735,1040432129908031626),(739,33853944816845430664527916),(740,37480722275694266527842348),(748,1080994218401956011),(750,986388934446801043),(751,123155906691105),(764,4612203982417885093917),(769,8892371099301103386824),(778,126458468417626),(779,601708682491827883464031781014),(784,1080969473349263407),(798,1837531326975754294),(816,126458199769116),(827,8265123242997524987979),(829,213856219643910),(830,8486466158039661658246),(831,218254266155014),(832,213308745809960),(833,118761685377159),(834,1823983689688825871),(835,224851335921670),(836,2072690),(837,1040455771018895529),(838,3023169),(839,1292559484488826894),(840,3547451),(841,3121439),(844,3481873),(845,3514641),(846,3547409),(847,9298028310144358809756),(848,111527207249060129654824974),(849,8855491110951476633678),(851,3416349),(852,3514653),(854,1292586425543950368),(857,213310893555784),(858,1950141653927059470),(859,32038452888361113923944458),(860,7121253956603356496011),(861,1765473732937826358),(862,9335137988668561154249),(863,6125540256393235927987932551790632),(864,579421832554398342737652990090),(865,3186987),(866,708174246322318525155548987471),(867,18943669410322057190275958781503733807),(868,3219811),(869,3219755),(871,19647258394225192691089440),(873,3481903),(875,34155991687194967395319822),(877,4317051569790614159411),(878,792357796103220073476047437872),(879,3383611),(880,9335133471322622247056),(883,41875550224940676663520618621694238746),(884,64685206127272410331078795),(889,3547457),(890,3219787),(891,279803768429039432424491483185),(892,133603213631638),(893,3579064710499651502097),(894,1013428677173059743),(895,224306009833544),(896,70126220951324129169359015),(897,1085495614979235974),(898,8634085138376321482785),(899,1661872248267030542),(900,11585118278274758623261),(901,3481935),(902,3514703),(904,34457559077345613054541842),(905,27808651527885493341773846),(906,3383639),(907,13577312604388663763017),(908,2842945),(909,2842911),(911,3514715),(914,103915929870504),(918,3023201),(919,1085489020191482032),(921,34156139261156903793066016),(922,37783138180027561815023688),(923,2957607),(926,2974017),(927,128658296430698),(928,3481963),(931,111526358554691710335696904),(932,968361891486376071),(933,132504104460445),(936,1035925232752582790),(937,1562766664964194318),(940,4317051569790144544820),(941,109412398870107956040917039),(942,5111763977949803436262902183100623),(943,24181431311140196295327758),(944,23879015370781403396653070),(945,87971600752655),(946,70730683838633239379574991),(948,3416445),(949,8634058125577939419334),(953,3383659),(968,123158255820847),(996,1532007),(998,708171221535739103332985470998),(1008,133055269552158),(1010,14832836817),(1011,8264925050529462878257),(1012,1080959577744744497),(1013,73450213503390456376172689),(1017,15436791990),(1020,1049438776252481590),(1023,100617462005907),(1033,14508844018487257410519054),(1036,133055269830720),(1042,133055941099616),(1050,133056343687246),(1057,9039913521744646299799),(1063,126456320385082),(1072,16242229430),(1075,13023838208638473871374),(1077,914318695957930123),(1079,824246703410520199),(1080,113813011112078),(1081,3383583),(1082,2629919),(1083,1085473625149415592),(1084,1292568831210160160),(1085,10551947470165694996502),(1086,6420237140058287759494),(1087,932357836364963985),(1088,19647110820264355939139598),(1089,8264979067335235330075),(1090,1094503917638443206),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1094,83022926962826),(1095,29319845736439718850330655),(1096,279803768576604364068803043350),(1097,279805884750195533073965260814),(1098,8855473062466563088465),(1099,8855148803293056737310),(1100,972895730972352647),(1101,111610229284998),(1102,1040449725315334286),(1103,977397681265098894),(1104,96217938935951),(1105,954876934080757899),(1106,7637843844463923937414),(1107,3547423),(1108,37480722275684918531293224),(1109,309519165923712734181814820878),(1110,11806425149669892284448),(1111,118209782218911),(1112,2482463),(1113,8486322025257252274310),(1114,453113559839192391425502478367),(1115,824246703410618513),(1116,10551947470165694996494),(1117,86441775180659589822799886),(1118,4868362675143939162794154221756555),(1119,11142315338119512449038),(1120,1008911880251637793),(1121,1013406134097330321),(1122,968374535870169230),(1123,37781330205429361757511722),(1124,13423141001),(1125,118211527385238),(1126,117658348314654),(1127,2629947),(1128,1044962122311065775),(1129,19647258394216945615552526),(1130,842269349062525062),(1132,1085491219751624864),(1133,932341340871843994),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,132504104542368),(1138,1085491218946269344),(1139,24181431311148993462222862),(1140,31738103154494604124217358),(1141,8929206034601757237383),(1142,3121473),(1143,3383643),(1144,2892123),(1145,76472675527300427052908684),(1146,2842939),(1147,3416379),(1148,2580767),(1149,3121499),(1150,29319845686888028321480733),(1151,87421711769734),(1152,309517956997911143298609086504),(1153,1139534415280070816),(1154,1040449725382910154),(1155,139103322218696),(1156,968387731083485319),(1157,1094495120471548102),(1158,15680241395252085268494),(1159,34154552733070276633559054),(1160,309519165923789306921090285597),(1161,120407194820742),(1162,62871522186872349894213771),(1163,3547439),(1164,7121253952754529050670),(1165,12765561280206010277919),(1166,3514655),(1167,106114953126063),(1168,932341891634380959),(1169,788217906391629963),(1170,16980533464),(1171,1589797059895279630),(1172,29319845722916825407553568),(1173,986407080079843475),(1174,102815008776326),(1175,788217356300238987),(1176,842269348257251467),(1177,932341340804694166),(1178,132504104698031),(1179,1794162),(1180,1085473624679514269),(1181,986402131471908998),(1182,842273747645841542),(1183,19647258394225192422604814),(1184,8080624277619236593798),(1185,3383631),(1186,29319698112943136232964110),(1187,29319698112943135964528654),(1188,3416411),(1189,1135035207524417638),(1190,1040449725382910094),(1191,139104530268376),(1192,2744607),(1193,24181431293125797785845777),(1194,1049456368438526038),(1195,1139516820140916896),(1196,62871780463815627174445190),(1197,68009899709672679297040544),(1198,103916131229862),(1199,1013423729370775712),(1200,8523265060698026549423),(1201,1044962120432017583),(1202,1040432130981970062),(1203,9298244509318241714380),(1204,1134992872366907451),(1205,8486340029205837258813),(1206,8265123215508995563547),(1207,842269899086766219),(1208,932347939015483531),(1209,14508844000472858901004302),(1210,9334975834338937225364),(1211,134702658117778),(1212,869295345141883022),(1213,8486340030308973068315),(1214,132505715417264),(1215,1085496718383702241),(1216,72543814295617704243101838),(1217,3481969),(1218,1135030266030686301),(1219,76171182131349388753494155),(1220,1080987070167130256),(1221,1040445877024571527),(1222,94905289007684416478355482),(1223,19647110820272602746191886),(1224,34156139369243293977493518),(1225,70730204160228680669446282),(1226,9298244509318241452204),(1227,932332543839166602),(1228,720663362091008147),(1229,968361341193633926),(1230,118208171532426),(1231,98967926169768),(1232,8302003221998886633617),(1233,8855274904080005603375),(1234,11142315338119445266446),(1235,19647258394225192691040270),(1236,100615985488010),(1238,936862532081139847),(1239,1711502556964683836),(1240,8633913992245169733770),(1241,1139543212782157992),(1242,1085489020795486384),(1243,19647258443765338347929626),(1244,76169447916702588443394204),(1245,932332544376094859),(1246,9298244486775166017692),(1247,132505379938511),(1248,932345738918355079),(1249,14020088509751603503133),(1250,1058466322848465038),(1251,133056612319338),(1252,103915594293390),(1253,96218677321870),(1254,109411771653779054783848495),(1255,3416427),(1256,1085491220020134095),(1257,123708011454494),(1258,1080943079768596527),(1259,14020088508102268911676),(1260,8486470663288824971407),(1261,8486470663288824971398),(1262,7969961798984629567622),(1263,1013428127551529110),(1264,13577366650333239574576),(1265,599232499111764944048062873734),(1266,1040449725315760270),(1267,106695673137442950203801680),(1268,1013430327111753936),(1269,7084252354570109820987),(1270,118211594215559),(1271,121510599155912),(1272,1085485721589465289),(1273,1089999768255258822),(1274,8855301946026721869968),(1275,134704738697416),(1276,968389382498336903),(1277,1013430876397363357),(1278,15101272268),(1279,100616455241779),(1280,7084387452663326171179),(1281,121510196502728),(1282,1769577),(1283,14496964777),(1284,1058442130840731787),(1285,8670938102376451793047),(1286,720663361889640587),(1287,1094477526070509718),(1288,123709555318944),(1289,1998953),(1290,1013426478418329745),(1291,123709823721632),(1292,87421711687819),(1293,1013397337668722827),(1294,963886330949066886),(1295,119310837670039),(1296,29319698112943136233275424),(1297,1094495120471548054),(1298,792729752087707787),(1299,118211594494102),(1300,869290945081884715),(1301,1022603762376565184480989020239),(1302,118209782145162),(1303,32946327979816185804161037),(1304,309514329630174494103362068497),(1305,128658297241706),(1306,6936818040514165268627),(1307,9297807599670978142223),(1308,127007620407462),(1309,123709488251030),(1310,11806479192865420607517),(1311,8855450584058294812829),(1312,128658296979562),(1313,264946977058585753522872246294),(1314,34155733486843123370377230),(1315,13356005721448725102666),(1316,132506654998704),(1317,8265069192108837552161),(1318,9298244509318241820880),(1319,5801308944722386652897029327806496),(1320,279803768576604378913216659487),(1321,8892380088356335665329),(1322,29319698112917294823981070),(1323,1842040971433844776),(1324,10551803340134145040406),(1325,86871888756769),(1326,1040449725517127830),(1327,12765709902292852490266),(1328,62871780463815627778539664),(1329,114363102093451),(1330,1562802403186245664),(1331,29319845736440270149648410),(1332,34156139369260889183739936),(1333,1085494518957400233),(1334,139101174235293),(1335,309517654212968340240143351840),(1336,1058459725509836934),(1337,87421510336545),(1338,1094495120471548039),(1339,114363102478471),(1340,842260551895761030),(1341,8486475169637500305608),(1342,8486466158589753508040),(1343,16376406231),(1344,123709823836368),(1345,1035928531555958952),(1346,1562802403186180128),(1347,14497259731),(1348,14161469587),(1349,15503917225),(1350,127008761110697),(1351,37783212016548400826384464),(1352,8560329705974331457736),(1353,1040455772629557383),(1354,134156593717464),(1355,4381532820947998282513641844105248),(1356,94904624852840169098043423),(1357,1080992019110232231),(1358,1711486614045950012),(1359,12765561280205473407007),(1360,8486515702034146640072),(1361,132506788987052),(1362,240188175867049786649616834577),(1363,1085466478122434705),(1364,132503232192657),(1365,123709354016928),(1366,98416425255046),(1367,1040450275608510671),(1369,132506990731472),(1370,10551893412126692425745),(1371,14020088505352482938909),(1372,1058442130840871051),(1373,4612172457219889520669),(1374,1094507216106094805),(1375,8117288055794293702795),(1376,309519165813032273038830600224),(1377,104576695564619044209549341),(1378,1292595222710714416),(1379,596756919013758955509357445152),(1380,119861331779735),(1381,7969556451925602828336),(1382,981886983818403975),(1383,34155069322960886986653713),(1384,100617260621971),(1385,133602944999571),(1386,133057081778345),(1387,9298244509318174712016),(1388,12282150963),(1389,18943669410329915909079727572120764447),(1390,37783211944482009621430304),(1391,1094507216106168533),(1392,869290946088542269),(1393,106113609998385),(1394,1878069771875614780),(1395,4612208486017445355549),(1396,1292601820317450300),(1397,9298140900131283918875),(1398,60147454136610015368790030),(1399,69521130771167260804972683),(1400,4746653365566915466453483746058440),(1401,579425459663930110651060027592),(1402,940939013525403965817992208413),(1403,118761684787223),(1404,87420973490319),(1405,3874275668825586860071),(1406,106114147655825),(1407,8855306445777454497936),(1408,13577366650333239771216),(1409,12765709898993713274909),(1410,66498742345067554189582476),(1411,118211594018951),(1412,127558852821031),(1413,1932097572630626384),(1415,8929206035155875692742),(1416,1085494518957662409),(1417,127008761372873),(1418,132506990485680),(1419,1094475326778867880),(1420,594281947880267333963476230187),(1421,116009685147786),(1422,8523413693231168536710),(1423,8043618117555973234715),(1424,1040450275608019079),(1425,29319845686869884500394006),(1426,100615985520787),(1427,132506252443808),(1428,1089990971021205705),(1429,8929264583050610270409),(1430,9298028311794096201905),(1431,4317051569788533702696),(1432,16242229335),(1433,1040450275608092807),(1434,8855450582408893153424),(1435,70729798237272470224715911),(1436,127005875232903),(1437,127008023060630),(1439,827009236169709322316370542671),(1440,1085484072388919469),(1441,14564384972),(1442,127008761307337),(1443,1040450275608289415),(1444,8560329705974532849870),(1445,16175128792),(1446,16175005897),(1447,8892389116998885998797),(1448,623994928667391429725727867048),(1449,11806479192865622130720),(1450,11806479192865622065184),(1451,16980443317),(1452,819746952006787218),(1453,127006881423459),(1454,842273746773524627),(1455,7084346957107501006992),(1456,123709488210123),(1457,76171255940843682332836040),(1458,309514329630174497402702397472),(1459,842273747646120104),(1460,1040434330542112918),(1461,240188176272918691969226989599),(1462,16309223605),(1463,123158188507169),(1464,596756919013758955509357436960),(1465,132506252288176),(1466,2974049),(1467,544757697290793402271590924428),(1468,111225787599529900205940815),(1469,106115422879917),(1470,8966153550553756868782),(1471,1094503917571203273),(1472,819742003734659211),(1473,1139544312495521969),(1474,1135039612819210412),(1475,1044962122311327951),(1476,8486479672687237652682),(1477,14497259701),(1478,16980312277),(1479,134704336044232),(1480,932325396946477190),(1481,113809252556943),(1482,139104664256712),(1483,34156139337730741036646417),(1484,8929237561452778873033),(1485,114363102224523),(1486,1842034374364004401),(1487,34456489031063754745643026),(1488,819750800968704143),(1489,13577902622674797863020),(1490,8855486620551492485288),(1491,1058460275534192779),(1492,1094493471136735379),(1493,9298244509318241714379),(1494,1085494518219399373),(1495,1058460275534569670),(1496,9298244509316899528908),(1497,1094493471136538771),(1498,8671005660219488985293),(1499,2398346971400487747601),(1500,932353985255563403),(1501,76171255940843680319332532),(1502,103915862761640),(1503,2398328957001978265617),(1504,34156102417216046910119953),(1505,34155991763778153507848224),(1506,34156139369260888915304480),(1507,1044962121035997319),(1508,1089990971155439762),(1509,1135040162575081622),(1510,1040450275608486035),(1511,594267439737468380210417491995),(1512,100067437764751),(1513,16376455337),(1514,1589832797848731696),(1515,132505379643537),(1516,824246703410593939),(1517,1562782060006162458),(1518,130872971751863002314694698),(1519,139101174300832),(1520,16980312245),(1521,134705007132872),(1522,2535566147130843000300927109513230),(1523,132504104632497),(1524,8892375600151817486536),(1525,132506655146182),(1526,123709622460623),(1527,133057014841456),(1528,774704907479539853),(1529,106115422879912),(1530,1135041812513890484),(1531,138554707345588),(1532,4908875494824631283617992176525458),(1533,12765561280206010277917),(1534,1657452763560935472),(1535,972895730904776839),(1536,968387729405624455),(1537,309519165923712737481087778833),(1538,114859759342597481028821024),(1539,1747432393037717551),(1540,37781330205425513064038426),(1541,1824007878944710662),(1542,123709890822301),(1543,1013428677374443677),(1544,8966158069548157419667),(1545,106115557032093),(1546,309514329630138468605683425297),(1547,1085463729074946190),(1548,113811198722191),(1549,932356186829086859),(1550,981904030141407378),(1551,34457448275268036261675048),(1552,1085496718383653081),(1553,1085496716772638891),(1554,1589821252104241226),(1555,29319845736440270149992480),(1556,1013430876330262673),(1557,106115020095645),(1558,1049465169229701254),(1559,972895727750733959),(1560,106114684543121),(1561,106115557187752),(1562,4103791775647391256785247818511335553931542542),(1563,94905289007702009469853725),(1564,10551947455322220896270),(1565,1008893188419747873),(1566,968388282986668167),(1567,1360178899908419598),(1568,8080651300866537078923),(1569,1657454962584191024),(1570,972895730300936330),(1571,8265082710607321956496),(1572,986406526565638286),(1573,9298140883638609731611),(1574,38884584370724171464149310769110007942),(1575,130304208887976),(1576,8633913992245169840270),(1577,69521315270132644193656966),(1578,18438037404183536125165574),(1579,1139545408852598959),(1580,127005875363990),(1581,7933036814229268979851),(1582,32340979549718945017839630),(1583,8634085085593119088683),(1584,133605696028768),(1585,11806208973588706598929),(1586,968391031765778567),(1587,968376734960574611),(1588,1040455773166624934),(1589,716158662213771398),(1590,69823804979453883109982342),(1591,576949579437753854169768378502),(1592,164380478373928),(1593,72543814313632103021019278),(1594,132504104689837),(1595,1044962121573064870),(1596,128107534688406),(1597,11142189231282564939793),(1598,8043618171438351753274),(1599,599232499111764944048062873743),(1600,127008760782983),(1601,117659959222411),(1602,824246153319137418),(1603,100616455315594),(1604,1089999768187879590),(1605,9298244509316563935374),(1606,132506655146150),(1607,138554706895017),(1608,8892199942172217614513),(1609,1013431426220679325),(1610,309519165923708230582120095758),(1611,8302012228651271651488),(1612,100617059221639),(1613,14020088509751939129404),(1614,14832828629),(1615,1035947225669755014),(1616,132506990543049),(1617,126456722808896),(1618,711647911263723535),(1619,927828394320977935),(1620,126457663111246),(1621,12322888959833724805134),(1622,13577312602188029493265),(1623,12802864628353636720666),(1624,9298212957725321977899),(1625,1753143),(1626,1753270),(1627,968374537145409671),(1628,1753191),(1629,1884374),(1630,138544975421531),(1631,138553095626845),(1632,1884215),(1633,1884342),(1634,7600896314770914394139),(1635,8855274911783164182555),(1636,12987070831177165439005),(1637,4868357726708106529163214493966366),(1638,131956832125040),(1639,138553901629564),(1640,12322934001327489499150),(1641,7600923311624432263215),(1642,123159664451680),(1643,7600923336362504347663),(1644,579413066993516285054074077322),(1645,12802864578875546091543),(1646,309519165923762285324668370958),(1647,1094503917571063974),(1648,995415378779332754),(1649,6862977020473640075402),(1650,1080977169931051089),(1651,1135026963334570077),(1652,1085495068646342832),(1653,623994928445985477490598428826),(1654,8265123232005697019962),(1655,8486484144393913065499),(1656,12322906976431257542726),(1657,12322906976431257542670),(1658,968361891486474387),(1659,73450730012249808406995078),(1660,1139534415481405600),(1661,968370137823658119),(1662,14430126281),(1663,7932816108707785031814),(1664,4543804502870635784723267415310476),(1666,968383331963191431),(1667,510083890325488161882828259462),(1668,127005875372078),(1669,128648968003659),(1671,8671005660219421614219),(1672,13319008618069786681350),(1673,127008760971369),(1674,1135028616763613340),(1675,9298172442926029996188),(1676,8633787863964255625246),(1677,7969961829223346978962),(1678,127558852501670),(1679,123709286916241),(1680,96768768532615),(1681,127005875372207),(1682,1085466478122492072),(1683,132503232192687),(1684,1062978720112394410),(1685,1080992019110371495),(1686,134156526600359),(1687,9298249016216269521063),(1688,139101174456496),(1689,132506990731440),(1690,1085491220020134100),(1691,8892272009660383608988),(1692,8043492043707663343646),(1693,12765628834750780792858),(1694,72846488427326089379168412),(1695,1103505617925578959),(1696,4908912642396202648349303235002568),(1697,13355929156955920621615),(1698,9298140884736309698590),(1699,1094503917571219657),(1700,127008761045161),(1701,8043694749126906568850),(1702,1013423729169260689),(1703,117658348216350),(1704,4746653366473757432139193024839814),(1705,118761685573767),(1706,134704335896755),(1707,70428415436174596618125454),(1708,1080981022584717456),(1709,72543851202621599353782416),(1710,9298212923638247186507),(1711,134702456807590),(1712,1103497919666249878),(1713,7932924208295196156042),(1714,8597218685024632193230),(1715,139101174358189),(1716,96768768655499),(1717,1089973376687440038),(1718,6899906540717217251495),(1719,12987070831177367224352),(1720,7932942225441410891910),(1721,4746653365566915461945481910894726),(1722,1135039612953428137),(1723,14497161415),(1724,752189109372567687),(1725,842269899086880907),(1726,1900633),(1727,8855364996965891448886),(1728,118760947646645),(1729,1013428127618662560),(1730,12987016787981637378080),(1731,128106460790951),(1732,1364644019581943840),(1733,139101174407344),(1734,1139516820409385128),(1735,9298086833846011830353),(1736,8744810635517526139046),(1737,16376406220),(1738,37783101309053013278023709),(1739,8486470661086043488339),(1740,73148498426729119549341864),(1741,599232499222458924238951006376),(1742,103916131229846),(1743,599232500292500697545736077446),(1744,12282093703),(1745,8265082685865290072207),(1746,11843372707404541820988),(1747,599235522865317664702025842832),(1748,824246703410618515),(1749,1099010262756090023),(1750,1094475325906346131),(1751,69521130766643865874161798),(1752,139103791579304),(1753,1099010262756090006),(1754,7121168378859754864656),(1755,100616052662419),(1756,720663362090942603),(1757,968374537145106566),(1758,76170370064718250629636177),(1759,130872714015405558066536474),(1760,106115020087453),(1761,824254949747736714),(1762,15570804917),(1763,8265069165717538734161),(1764,932341339932188806),(1765,127555631227030),(1766,123158255820974),(1767,932345739924988042),(1768,824246153319178382),(1769,1139516820207960209),(1770,12765628834200420999194),(1771,1099002567986659442),(1772,72543814295621553272455312),(1773,1058442681200779430),(1774,73450730016758360065032392),(1775,62871780364736984255660168),(1776,1013431426757615773),(1777,963879732268687506),(1778,106115422871725),(1779,1135041812513841332),(1780,7121294495598079500455),(1781,106115489980585),(1782,1040455768535589002),(1783,76171255940843682668413128),(1784,4908912639373555927299068930474130),(1785,309519165923789313519502458912),(1786,15680295474736128458800),(1787,7121285486199533084817),(1788,133603213631623),(1789,13023964328121953026096),(1790,264946977058585738679398146062),(1791,16242204859),(1792,8302012201159990853766),(1793,8006783231187345358982),(1794,16242229462),(1795,1712329),(1796,9298262511619103187123),(1797,824254950485901447),(1798,6899906541816393212043),(1799,846779546565165203),(1800,1089973376687399081),(1801,8855148803289835233310),(1802,118209782366355),(1803,127005875388591),(1804,1135040163179036841),(1806,138554707337385),(1807,1040449723704926367),(1808,8523368657784717525126),(1809,106114617548957),(1810,126458467868762),(1811,117659959279639),(1812,15436529779),(1813,1491059),(1814,1982646),(1815,711654509138894875),(1816,6862891406993494630427),(1817,225322920576877649162462814222),(1818,139101174407328),(1819,79167991570447),(1820,869293695404581009),(1821,70727990267133884027461647),(1822,1292566082363998234),(1823,264946673646399610962649014289),(1824,133055269945422),(1825,85768014356507),(1826,1085495067438088337),(1827,1094502817254269129),(1828,1094495120404390089),(1829,279803768724178316658479456278),(1830,11806425149670160719904),(1831,197919140020263),(1832,8265069139324829949967),(1833,23878056036510077672480790),(1834,10588994098295986184221),(1835,41875611087040486634792030763651694639),(1836,869298093920878737),(1837,41875428490876228158322461255531888687),(1838,27808651491857247890653210),(1839,6936696433977169379421),(1840,86441553675605619815735313),(1841,1013416029702013070),(1842,7895918079570966880271),(1843,837770148085809267),(1844,1040445877024596103),(1845,111234162421339913628229664),(1846,12766061180315008196639),(1847,788217906391629969),(1848,106390084321065885076029457),(1849,932341891634380939),(1850,11585118260681968443421),(1851,986402681496125579),(1852,1085487920612253835),(1853,16376537319),(1854,7896044218846057586715),(1855,76171219020335037667475627),(1856,1013428677307007121),(1857,599232500034174211926862971030),(1858,911196412064095052748571549750),(1859,7708172341677700124820318760296474),(1860,34457669766817254902169618),(1861,1094507216106168529),(1862,1085494518890487984),(1863,18136064199188363872485390),(1864,1013428677642551441),(1865,106114147680413),(1866,5111761502069282085085689812615227),(1867,1013430876934668495),(1868,12765583798204147130397),(1870,86742825904327642453377050),(1871,14020088509750865256508),(1872,123709018439840),(1873,1013431426086076573),(1874,38884462646547523806025379523173154863),(1875,123709018079389),(1876,7895855044022208176175),(1877,1139545412074086607),(1878,1040437629077020841),(1879,118210050842771),(1880,1139543212648169648),(1881,1085491220019667089),(1882,1085495068646301872),(1883,1139534415280013472),(1884,1292559484488859662),(1885,104576031414278396255363103),(1886,1085468127255666827),(1887,11585037196439035723823),(1888,133605092679827),(1889,6368958884011645846577117779017768),(1890,131956831314032),(1891,9298249016216269512871),(1892,8633913992795529773222),(1893,1139542662556590248),(1894,14351832623166603354135),(1895,86441553765684210439553055),(1896,105563720261665),(1897,864778000343506977),(1898,14206428078128464511811598),(1899,96768164479022),(1900,132505111232681),(1901,932341341543014539),(1902,57491484122092335728539755907505143818),(1903,7600761188634916823101),(1904,132506654843053),(1905,1089998115900416169),(1906,127006881947814),(1907,14942272553111431372815),(1908,9298262516566905512115),(1910,132505044066449),(1911,842269349196734606),(1912,10551893420373096783894),(1913,23878683284360327426474001),(1914,7600923328665922953231),(1915,34155991763780352463994912),(1916,104576695564622343550132250),(1917,9298140877039728304144),(1918,8265136755452319170704),(1920,9298239962829606625341),(1921,8855419025868774957083),(1922,309517351944682983435171766286),(1923,309514329630133965006056054801),(1924,133055269535772),(1925,8043708243427744768027),(1926,72846267003352858871840936),(1927,11142657661718971670542),(1928,1059696320886729280101571313679),(1929,1914091971288039472),(1930,1040450275608486038),(1931,792357796324418850233786949664),(1932,981886983952621703),(1933,264946673867810079443064709137),(1934,37782510941182860168790047),(1935,23878388113937700028153887),(1936,35365286554300854936633396),(1937,9298131907229909442739),(1938,16309354677),(1939,279805581670185881383974608910),(1940,1139543212379734221),(1941,7932924206644854997131),(1942,10551803340134145040398),(1943,9262120979),(1944,5801348568476083368658189708288032),(1945,7600896314764337471503),(1946,8782877617357913024862267493269518),(1947,747786513489713412628992614414),(1948,8855491099955487432747),(1949,41875550224941885146564326238527291406),(1950,708177872841491411418101317646),(1951,1085468127255675049),(1952,1080963428250927248),(1953,8855364976073895190575),(1954,599232500034115663481835536518),(1955,1085484072322023622),(1956,8486466158036507517062),(1958,79171347292193),(1959,86867928686625),(1960,1982551),(1961,1982678),(1962,86871888371745),(1963,15791237168294584082458),(1964,1013397337870090382),(1965,11585361481450796834863),(1966,113252852031503),(1967,86445796998760756905631776),(1968,1013430327245922507),(1969,106114214764689),(1971,131955220553809),(1973,126458468679770),(1974,138553901891708),(1975,1884247),(1976,8043708236831480209423),(1977,9298240005716868702286),(1978,1089975026156232870),(1979,940910601039015841510602686524),(1980,106114483200145),(1981,132504104444049),(1982,8929206034605582499975),(1983,133057014972528),(1985,8486470663288825241750),(1986,936862535571259531),(1987,133605764030677),(1988,1085481873164558512),(1989,138553901154419),(1990,5801308950768048777592174132060182),(1991,1139544312495521959),(1992,96768432914478),(1993,132506721984685),(1994,127557510316211),(1995,93468018221102),(1996,7600761188634916790331),(1997,8486371572000851640494),(1999,708167595791243854139286085654),(2000,8523373161384681005198),(2001,132506655056079),(2002,1080978823360118928),(2003,8117553796212875042955),(2004,1135040163179454644),(2005,8523368657783106977930),(2006,9298244509318174482601),(2007,106694824587215559631659100),(2008,1950091627960025114),(2009,16309354675),(2010,13577312604388730609711),(2011,38884381549102805915778324874065657998),(2012,309519165923708233881460408337),(2013,37783101309046414865981457),(2014,85771571175457),(2015,1990746),(2016,8043618171433854951451),(2017,1013430327178821832),(2018,7932942212797027139718),(2019,16309223637),(2020,8892371099301304778958),(2021,76171219020334487576166574),(2022,1135009371148263485),(2024,1013430876934512799),(2025,69520134529876093897367686),(2026,70730204160229230425260170),(2027,972895731106586825),(2028,911182205488357403853501104189),(2029,309519165923766788923356061713),(2030,932332544376094855),(2031,968387730009702535),(2032,41875550106098430973608688668591390752),(2033,1040432130646196270),(2034,16309223635),(2035,131945757810735),(2037,856730678146176996341057290266),(2039,126456320933946),(2042,8855301943827094438029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c3c987eb0fc5 0x10ac54b817f0326 0x20dc428886d104e 0x13ec0a8885b10d2) (w 0x192c02b85330ca6 0x3d0c45541518286 0x36e4672879900e2 0x2c0978a191246)) (q (w 0x7c641688311066 0x8ae3cc80711929 0x28644918db90f12 0x215c42a800b025e) (w 0x1b666358ce48d57 0x150c54b89e71099 0x160c30286408e47 0x9fc2f381c9186a))) (q (q (w 0x1e343cc80710212 0x28644918db902ee 0x1c8c432800b025e 0x1cac48b89431306) (w 0x1b642a187310e4e 0x65c61781f10d56 0x7c6329864b1766 0x132c47784671235)) (q (w 0x31c2a180f50e4e 0x68461584f68ef7 0x20ac3bd8ce51ef2 0x1e6227bc82d0fa6) (w 0x3b3c2d380711452 0x229c3a087891172 0x4a4390871d159e 0x19dc3ec85bd153e)))) (q (q (q (w 0x1fae42b884710aa 0x1e6420182970181 0x22e4767853100e2 0x1c8426588a70942) (w 0x6845218a9f01ea 0x108c2158ce50fbe 0x14cc27d8a97078e 0x213421587229157)) (q (w 0x1dea391c4fb1156 0x1f7442588650856 0x7c427b87eb0e46 0x192c299865309f6) (w 0x13de57189d683e3 0x16f43a687670bca 0x248c11587868e47 0x2c0978a191b72))) (q (q (w 0x1eac61787231456 0x30bc35586d90f5a 0x8ae329817f1766 0x275c6e38ae10f31) (w 0x1d043b38723139a 0x16f454f871d11de 0x211c42a86770fb2 0x28ac39146ab90ae)) (q (w 0x1e940bf87ad0856 0x1e8411586ab0f56 0x194c27d81f102fe 0x5443d8864b0a66) (w 0x1e7432580570286 0x195c3ce40578cae 0x103c3b18d3a8287 0x5461e3894311de))))) (q (q (q (q (w 0x7c63d384df00ad 0x3972115c20d0f31 0xf1c355c11f0676 0x1d066e081be8e47) (w 0x26d460682a914b5 0x177a26ec54909ba 0x192c26e85331ef6 0x1fbc0848f8289bb)) (q (w 0x119c56b881f0c72 0x206c41083c709d6 0x1c9c37988ef16aa 0x134427d85410e62) (w 0x129c29c853107f6 0x2b5c4578cc28a93 0x14c41fd854902fe 0x1e843d884a70a72))) (q (q (w 0xfec32989b504e2 0x15c25385390a62 0x72a2a4c64b03e2 0x72e5b288230856) (w 0x7bc24985c1165d 0x30145a98e9f0cd6 0x16f418a4493866a 0x72c249882313ae)) (q (w 0x1bcc69d83c709d6 0x1c9c3b988ef0e62 0x72e2a087290ed2 0x124e40d833505bd) (w 0x3022e0c4d10395 0x1e643c6808f032a 0x2d9413e828904e2 0x124c2e0882110ca)))) (q (q (q (w 0x13442a087290ed2 0x14f40a887268b83 0x1d8e0bf87ad0856 0x10ac3b7cb0b0edd) (w 0x1eaa249c84d0926 0x13442e084930ec6 0x13ec2a487a10f62 0xfec29986530bee)) (q (w 0x129c29c85310806 0x152632581f100ae 0x20ac40b8a4b16c9 0x1f422e0c539106e) (w 0x2d5440d88211d76 0x1cc439386f311de 0x17043298ed10a82 0x1ec432584d104e2))) (q (q (w 0x14c41fd84fb136a 0x7c402b84a70a72 0x14a22e0c5490c96 0x11ca294c8371496) (w 0x246c19a831d019e 0x1f74410812910f6 0x1a4447787690396 0x1c9c39486f3114e)) (q (w 0x275a0e5c5410e62 0x62c3ef842b0ede 0x10ac5b54473866a 0x11cc41187d10ec7) (w 0x124c0e58705078e 0xf1c3b141cb8a72 0x21a4428886d0fc6 0x170429481cb08e7)))))) (q (q (q (q (q (w 0x17dc27d84b50a92 0x15c26886530c96 0x1d020e5c1f10a72 0x29344da893903fe) (w 0x129c29883fb0ca6 0x192c29c8533032e 0x22c08086d88927 0x45c672817702f2)) (q (w 0x5464778d3b02a2 0x3704294cf63037d 0xb7a2a4cce51ef2 0x65c0a8884d1fb2) (w 0x1cac4c187270f56 0x152429e87290ed2 0x54442842df89a2 0x14f439382df10d2))) (q (q (w 0x65c24987a10a92 0x14cc268865309f6 0x15c32581f10a72 0x36240e441518396) (w 0xdcc0aa82f3058e 0x2f9c1a98ad70c7e 0x9c414c8799194e 0x13747bd8a4d136a)) (q (w 0x14cc268865309f6 0x7c429c853107f6 0x72c02b84a70c96 0x3aec3ef415582a2) (w 0xc5469d41c9909a 0x1e943b988ef078e 0x23bc0e485bd13ae 0x150439487690e4e)))) (q (q (q (w 0x30216fc4fb09a2 0x1c43c682970342 0x3b3c45c8ab50f32 0xb7c3ee884b0252) (w 0x13ec2a08731114e 0x13dc4f042df89a2 0x1ca44c1876905e7 0x1eb4215853d0e56)) (q (w 0x13ec16f87ab02fe 0x5543d0847309a2 0xfec20181cb02a2 0x7c429c85330a62) (w 0x1344329864b09f6 0x15e0a18057094e 0x1c8a0a1c28f0f31 0xcd47794151841a))) (q (q (w 0x1a0c0054155841a 0x7c61068ef28397 0x10b403c88670a85 0x11ce3138a9485bf) (w 0x396a249cf4d0f4d 0xc4c6c7879304f6 0x13de38d8d3a89bb 0x1e6437588731d9d)) (q (w 0x17061fd872e8a93 0x1b660948bdb1235 0x2d6a382c1870ee9 0x33c42d18b79070a) (w 0x1db44a187731306 0x275c2de842b0ece 0xa243c545a3878e 0x275c47d8d3a8e5f))))) (q (q (q (q (w 0x1d8e7d887708e83 0x1e623b6cd190fbd 0x281c1bb476f8106 0x62c5428a9e8ef7) (w 0x219e65b87988fd7 0x215a455c1830f29 0xa441bb425784ae 0x20ac215884c91af)) (q (w 0x7260e4886491f7 0x2a7a49cc3c7148d 0x39724d5c18b14ca 0x1eea4dac11f0666) (w 0x1f624e6c82b1d32 0x3b4c40e87c10306 0x281e14d826c93cf 0x28a63e9842b0fbd))) (q (q (w 0x1e7a515c2210f31 0x9f41b34a4b8926 0x29960d08e5886cf 0x1e5a542c6390f69) (w 0x20da455c79f1156 0x39545274a979dbe 0x202440a87b70f9e 0x19242cc8f0c949f)) (q (w 0x2b862178fda9563 0x3932571ce4d0f59 0x2f043bf4b0b91da 0x203c3db88110f9e) (w 0x3c0c5f24b0d900a 0x199259ec8650fbe 0x10b45524b5b8d46 0x2dae6028c06954b)))) (q (q (q (w 0x34ec01a807301a5 0x250c477840f09d6 0xf1c21685430e4e 0x34e27b816880e7) (w 0x132c266846715d9 0x2bb60d7815889ef 0x1d34231836513c1 0x10ac3a1877311ba)) (q (w 0x20c435185a486cb 0x74477245a5906e 0xe640ed858083a3 0x1f7449c87de83b7) (w 0x95c42d4bc18fc6 0x2c2e58589d697b7 0x29ea0c4c1891549 0x3c9a552c4a1094e))) (q (q (w 0x3ccc12c4be5885e 0x3d41194be784fa 0x8ce2158e4b08c6 0x115622a819d0aad) (w 0x301e3d9818d0ef1 0x17b2615cd390fb9 0x2b241844c2f8b32 0xaee15d8c06986b)) (q (w 0x15c53d8aa51a81 0x30346f08b2a954b 0x32566b1830e980f 0x382a65bc1ff1ad1) (w 0xfdc5784d03803e 0x2bc622385f114fa 0x2e22552c5171549 0x2e2626f84471ec2))))))) (q (q (q (q (q (q (w 0xbac0df834905a1 0x9342f84d0d86e2 0xa7c1bb83710a9e 0x30d661a86189a33) (w 0x190c2cc8d19162e 0x14243554d198caa 0x34e61e3820d0d57 0x2052239c473037d)) (q (w 0x20326c4cfeb1896 0x1eda705c7c30676 0x2024402880f1bfa 0x3c346cd8a829bfb) (w 0x2e2428b89d09b37 0x20fa70dcb731d1a 0x20e21c3c3c7070e 0x103c1c388491956))) (q (q (w 0x32ae1e387fa870f 0x38c60b3887b1c61 0x14da6b0cd610c89 0x1e1229bcd350b82) (w 0x1dc0b54e559cca 0x396e03a816a9cb3 0x10fc0448b431c41 0x23aa72ec9e5120a)) (q (w 0x1a0c71048eb803e 0x3a361a186689ccb 0x301a57bcaf70821 0x8344734c078a3a) (w 0x1bac5aa4e9b878e 0x9c46844ebb90e6 0x9c413f8d089da3 0xdac7268ed09da7)))) (q (q (q (w 0x3b7e07a8e589da3 0x2c72772cd5f0c89 0x35ac11e8d031bfe 0x37fe0ec8c591a46) (w 0xdcc775c72506ed 0x3b7c1864eff86aa 0x1b5c3ab81c1114e 0x5a276fc083195a)) (q (w 0x3c3608c8c6310ea 0x38526c0cb431b01 0x40c23c4f27858a 0x124425b871088f3) (w 0x150c1f885e48923 0x3d2e21887270e9a 0x2e3a5ffc10b17fd 0x2e3e32486450b2e))) (q (q (w 0x19a7a6c0830821 0x10e405840678baa 0x132c1768de68163 0x13143244f618612) (w 0x31e663c859c9ecb 0x1d475cceb902d5 0x357e6af8e7a9ed3 0x3e060028009021d)) (q (w 0xec00a81e918a9 0x5a412d82590196 0xb84453891702d6 0x31562418a5c8077) (w 0x29227c1c6291529 0x276a7cecab30492 0x3f3e0038fb19512 0x34ca7ecc19502ed))))) (q (q (q (q (w 0xec1b54fdb8b9e 0x3c3a01dc6f306da 0x25460b4f0f922e 0x28960048a249fd3) (w 0x251a1dfc3bf0059 0xd0c72649478856 0x3fc64c984209fdb 0x5f27f9c1d90b01)) (q (w 0x111c7ce43298652 0x3fe605c84649fef 0x4e46fc8bf90619 0x260c5bc4bf9820e) (w 0x13442c185410e56 0x24e26fcc6450c86 0xe147a64b7596ea 0x3ff614a87989ff7))) (q (q (w 0x2a5238dc71b09e1 0x6fa7ffc58d1842 0x38fc3ec44438886 0x36ba800c78910aa) (w 0x89411480050132 0x400e08b84ec9b5f 0x26fc1c18ab31769 0x165c5794bb583d6)) (q (w 0x17c452485f30ba2 0x1c462e4af39d62 0x2e6c04c805498bb 0x1e62758c3d914c6) (w 0x8bc18e500584de 0x14c20342398472 0x347c2aa5007808a 0x23443cc5009833a)))) (q (q (q (w 0x67422a8eb6a017 0x14ac0cc85529d6f 0x35066a08486a01b 0x2ad2314c6290c81) (w 0x22e2807c40f12a2 0x103a808c1290e36 0x13ec38585510846 0xf1c0b480d30d62)) (q (w 0x19242cc89b2a027 0x2a8e55186489367 0x35aa80acb8d0705 0x1d4480bc64b0ca2) (w 0x192c14788610be2 0x21864d985f11546 0x192c43088991c09 0x23e418e486197c2))) (q (q (w 0x2a8e04b8e769367 0x2162430cb4b10c1 0x26fa73bc8530c62 0x2022430c861171a) (w 0x2072718c4f51c62 0x3f5280cc18f0926 0x3f563818029000a 0x1e8280dc1050619)) (q (w 0xec42bc501d90c2 0xa242f24a919522 0x12f625e8166a03f 0x255e1aa8dd312ad) (w 0x35a40524dd3834e 0x1e8a810c979039e 0x16445450238c66 0x1794170833f03d2)))))) (q (q (q (q (q (w 0x22b41b5825b015e 0x245c34e874d1fda 0x63438789430de6 0x63622585f080b3) (w 0x17ca0c4c3c70311 0x33b46fe433f8b22 0x1f5c16e87dc8b23 0x1f4c3e787d90fbe)) (q (w 0x15c432048a98f66 0x2204181898e99db 0x28ba181c0831e3e 0x2bc0fa83af092a) (w 0x14d436b85e50a86 0x1a6c21c8f4b0162 0x221c3a686d511ba 0x118a0fac27f04b6))) (q (q (w 0x10e42a143af8a02 0x59614481648d37 0x268a4c7ce850fdd 0x28be12d825d1632) (w 0x37f626984d50dfd 0x1caa742c077201d 0x3c7e05785450d32 0x403e54084df1549)) (q (w 0x1da4743ce870639 0x22e435788f71292 0x195c43288110676 0x164c32450258ca6) (w 0xf1c742502789ca 0x1e3c432883319ca 0x9bc04382b2a053 0x742815c21d1ad2)))) (q (q (q (w 0x1f12816ca8b143e 0x1f8a817c8690a12 0x2a7c3db4ccb9996 0x204254fc7b30f7e) (w 0x9aa818c84d0252 0x2e1c4f285eb00a6 0x316e04a810918b6 0xdda819c27d04a9)) (q (w 0x39d2596c373165a 0x13c6ab48f991f2 0x36ba81ac0a114c6 0x23146878c6f043a) (w 0x2846e78005206a 0x119281ac1bd0376 0x3ebc2a043b7876e 0xef42ce4faf8b7a))) (q (q (w 0x2eec32181bb206f 0x2ed62e68bb4a073 0x1d421c8ac502d1 0x1c1e38385e4958b) (w 0x285a22dca3f08b5 0x1d44b9503b8332 0x396e0c38e5aa07b 0x40fe42d8cd1106d)) (q (w 0x9a2820c6551869 0x6fc0e7835f123e 0x2fdc0ff8268a087 0x6fc0e79043059a) (w 0x1e640688e76a087 0x7fc191837081a3 0x2abc08750458c92 0x2a43288de716a2))))) (q (q (q (q (w 0x2dec6f28c751bee 0xb343229045037e 0x2a600f82c30596 0x196c2628c8916a1) (w 0x379463a810f0ca2 0xb0c16582cd037e 0x2d46054801f060a 0x41162ca8e030afd)) (q (w 0x41143288e0101a1 0xc1400f80a916a2 0x410a054c2cd0596 0xa446f58d310642) (w 0xb0c5a881b90152 0x3461828d688153 0xb0c1668cb717ed 0x29ec7024321860a))) (q (q (w 0x191c7048de706fe 0x2641618d6903fe 0x1f6a5a8c2cd060a 0x7fc3214cb78932) (w 0xb345a88bf501a2 0x34604c902d0586 0x1f743e98ae10ef1 0x2d463e887e30f66)) (q (w 0x260c2f38ce51b8d 0x26145a8816b0d62 0x347432e81590b06 0x9143d6865b035e) (w 0x348c7d4902b04e2 0x104024807101ea 0x21c04a88c10132 0xdfc1de8f2296a3)))) (q (q (q (w 0xb0c1668bf70b3a 0x349669282689a3b 0xb340688b511a3a 0x87418282c30596) (w 0x3492068c0950152 0x38225a8c2c31e7e 0x137c3228ee91ab6 0xb340df8d1d1bfe)) (q (w 0xc1410e8b510586 0x21c04c80d10642 0x1d5c2f18bee81a3 0x24f40858f528643) (w 0x10bc4494b51859a 0x2cf659e884c9127 0x177c5b78df706ed 0x18cc41d4d2582fe))) (q (q (w 0xdac4768e9e9ab7 0x1f7c5bc87e29bd7 0x27826ffc7dd0fa6 0x1db45474f2384fa) (w 0x1f7c3f187b30a12 0x2fb45c64a8f8fae 0x12643d44f3f828a 0x40b65a1810ea057)) (q (w 0x40aa821caa11c09 0xb3416186511f52 0x1e2c1a18bb69f53 0x411640f88630f86) (w 0x12c677484b11c11 0x411e20f854f1301 0x207442b8bdb1f69 0x4241668f52a093)))))))) (q (q (q (q (q (q (q (w 0x874182826ea097 0x1944068504d96a2 0x1232826cb51209a 0x41343cc504f8946) (w 0x99c0ff8d1ca09b 0xb345fb80d112ca 0x8747d483050586 0x3e942ac40d196a2)) (q (w 0x574032805d205a 0x22ac0028135181a 0x41460bf859b0ab3 0x414468e85930ab1) (w 0xb2c166865117ee 0x3ea48258b510586 0x412c692817f06e6 0x2194069884c8ab3))) (q (q (w 0x34c42350518fbe 0x414477b87d910aa 0x1f7c77b87d8a0a7 0x218a829d0530106) (w 0x12644e38f7f1bf2 0x160468e4df99cee 0x2fdc7d4830503fe 0x93a82ac2c3059a)) (q (w 0x37e441a424f8436 0x93c0df85951bf3 0x287c201840120aa 0x13ec7748645205a) (w 0x412c5a880050596 0x3ea41618bf70ab2 0x100616686510aca 0x57c32284ab01e5)))) (q (q (q (w 0x100e16182cb0962 0x128c255c4c91c09 0x19481683830c8a 0x412c16581350806) (w 0x166c2ca839d0802 0x19445fb8b51000a 0x12aa258c2c3059a 0x26146fc8de717ea)) (q (w 0x166c1ce84b10cba 0x15645a880050b2a 0x19441618bf71f52 0x8cc4b644ab859a) (w 0x28a454742339e06 0xdc441044b18fb2 0x9c413e8e4b0cee 0x8cc82990510ec2))) (q (q (w 0x1a4c0b342338106 0x1eec41b811b16b6 0x261425882331056 0x287c322865d0c36) (w 0x16042c180f5070a 0x142b28bf7021e 0x4d403184028467 0x12ac0df8d1d0466)) (q (w 0xb0c16582cd0802 0x412c7d48b51060a 0x196c3288559209a 0x208c780836a80c7) (w 0x260c37585e3026b 0x2b2a119c6b110e6 0x20cc41b8817152e 0x1a8a119c2331de2))))) (q (q (q (q (w 0x100677888370cb6 0x179c2118a81021d 0x21cc4c186eb026a 0x3d411984010d62) (w 0x108c7fd4135800a 0x1c2c0878a810992 0x8ce07a8ef10d62 0x4d41198cd31065)) (q (w 0x19146f38bf70b06 0x2a0209ac0051c02 0xdc46fb810f1f4a 0x38241c08ee91f52) (w 0x412c0318e010c8a 0x8ce1658b51000a 0x9f4565865b0ed9 0x1f443d987e30686))) (q (q (w 0x3ea482681350fbe 0x38043228ee90ab2 0x2d44002904b00c6 0x8cc16682cb0586) (w 0x38043228e09147e 0x3ea45a880050596 0x18e32880632096 0x4d65e4904f0c89)) (q (w 0x1912119c4e31719 0xc8c03144019c02 0x12ae6a287d880c7 0x104e77889510825) (w 0x12c66728dc710ad 0x218c2a1827d1bf5 0x271c7bf8853103e 0x3ba42a945598932)))) (q (q (q (w 0x1416584011c02 0x1944692904b16a2 0x2cb22cdc17f2096 0xf6c2b246938ca2) (w 0x43c3b0cc6913ca 0xdc40ff8d1d12a3 0x141668bf70646 0x412c05480631f52)) (q (w 0xb2c161830516a2 0x13141cf40a98ca2 0x2254280855892db 0x1264431884910a6) (w 0x16ec01d83208ab3 0x31a445e88190fc2 0x188403885830b2a 0x303420143218112))) (q (q (w 0x20f42ac90451732 0x12647a883210fb6 0x10404483230cba 0x2d4418280f50092) (w 0x1e641618bf70b36 0xb342b2904b0152 0x194406880630cb6 0xf6442443219f52)) (q (w 0x1741018c0b00aa 0x45c3c586bf036e 0x1fc3e1833d0682 0x3fb41b581671cb6) (w 0x1bcc48b88a70076 0x9f42de85e30eae 0x271c40f88630fb6 0x34740f284991efe)))))) (q (q (q (q (q (w 0x166c5a880f505ea 0x1e641618bf70b06 0x196c166904b0152 0x3ea432880d100c6) (w 0xb2c19089510642 0x18c5a88005060a 0x30e202ed04b059a 0x1f8478488391caa)) (q (w 0x17c1dd40639ea2 0x2da4763405f800a 0x79648e80628153 0x6fc70c80a90619) (w 0x2a602e82c3059a 0x1c467286ad02d5 0x1042101ca090132 0xf1c3af42c38972))) (q (q (w 0x622190c855059b 0x2e0c6b544038a02 0x177c81e44b983ee 0x15660b187890fce) (w 0x1f022cdd001108d 0x215442d882d02a2 0x5464c2880b108e 0x3a9a35fcca712e5)) (q (w 0x1d7e29281a31a3e 0x154c2aa84e31429 0x68c3afc2ef0ebe 0x1f7c0418b3c8fc3) (w 0x20e6419886d0f8e 0x2c0a45ec19d0445 0x23bc439811b097a 0x25463758797097b)))) (q (q (q (w 0x19ac11d849d165d 0x53c0a68e8d180a 0x46c25e86a50ece 0x7bc28486330f2e) (w 0x1e7c51e834306d6 0x40b4414d92a2 0xa343cc40018252 0x8ee7458f9c829f)) (q (w 0x7ca24ec42f0821 0x3d4225ec5e30752 0x39ea352c79d0cae 0x30d45b649518c4e) (w 0x30d24e3c2c70c4e 0x32046714a158c7e 0x28a60ec8b1d000a 0x28f60d3829706ed))) (q (q (w 0x12a44be845309cd 0x25f673d8b4b1492 0x28446d80df02f5 0x343c1108964947f) (w 0x88605081091352 0x190c64f84a9113d 0x2b2e0028f48951f 0x28481a8a8f0c91)) (q (w 0x3d22547cdcf000a 0x298a596c04f12ca 0x411a512ca250172 0x4446374b2f9c06) (w 0xa5c597864916c6 0x2cf601281d904c6 0x37225a8c1d90f31 0x37946b64b69803e))))) (q (q (q (q (w 0x3b1a61cc30d0612 0xbb40df8d670c12 0xc246d98c59039e 0x73c7644cd3861a) (w 0x358c3ea4ce3837e 0x211464d883e9a1f 0x13d435787691b76 0xc140bf80f51a1e)) (q (w 0x142481244f59ede 0x213478187c710da 0x201a64dc6550fbe 0x203400586370206) (w 0x36ac30d8c9b09ea 0x9a449080710132 0x338c711823f1392 0x192c32a8561138e))) (q (q (w 0x5fc6908d230ca6 0x13d61b8832d06ee 0x36ac33882f11775 0x348c1b884f51eea) (w 0x2a3e0848a8e89eb 0x31bc3248c9f113d 0x2cf449d8ba49a4b 0x349470a8b2f0c92)) (q (w 0xbc43168373151e 0x36ac12f82631776 0xa5c012830503b2 0x67c6ec493b8522) (w 0xe4c0058b2f1736 0x2a3e1379047004e 0x190c81c83bd16d2 0x3841b98ee505da)))) (q (q (q (w 0x24ec1838f751ad6 0x284087493b852e 0x16046348a8f004e 0x3b945ab83bd0b3a) (w 0x3dd46b580e106e6 0x2a3e3268565060e 0x24ec5478c571b55 0x247a49dc291052e)) (q (w 0x2c5c1838dab0c4e 0x13d4148828b1276 0x192227accd30f42 0x10840b78575165e) (w 0x2c1c183d500aa 0xfcc20f493b804a 0x30dc3bb43f38842 0x1dfc3c9878d0f0e))) (q (q (w 0x25cc357807511ee 0x139c0d28ccb1f3e 0x3fc1f985750c92 0x2d141c1893b0206) (w 0x70407a86250c0a 0x1954325865302fe 0x190c2b98c349277 0x1e6432a893b0c8a)) (q (w 0x15d4823493b860a 0x1f52547c6450c86 0x2cbe7a88e5512e6 0x3e841c784e7033e) (w 0x3d43cc84a9208e 0x3d4472a438f82fe 0x2abc597879896d3 0xe0c23284a3033e))))))) (q (q (q (q (q (q (w 0x164c2ba841f07e6 0x24ec547838f0c92 0x91c14e837302fe 0x7dc4cf81bf048a) (w 0x70407a82710462 0x67c3f34247860a 0x2cba1c7c3771862 0x20ec0cf81a71d52)) (q (w 0x18945578f5112aa 0x15d41f983830946 0xc432486450b26 0xddc0bf81c10f32) (w 0x9fc3ba49558ace 0x138c547862f1276 0xd6411f8799034e 0x6fc4aa83710496))) (q (q (w 0x91c1bb80f503aa 0x92e3cc80310f4e 0x1e3c31780751935 0x69c27187df151e) (w 0x25541258857033e 0x7540df835906ae 0xdc407a87990062 0x92e123837702fe)) (q (w 0x202c42b87e70b35 0x65c0d286530caa 0x19c41b08bf70342 0x2a0c69681b903f6) (w 0xddc1b8817f0496 0xc143cc8031048e 0xba45478afe848f 0x136c41d424b8376)))) (q (q (q (w 0x15d4820889f1ea2 0x166e32286430ae6 0x3d44222894d1075 0x69c2cd86270c5a) (w 0x107c5f6859a9077 0xbc46e286450aea 0xc441d803106e6 0x91c0dd81e10496)) (q (w 0x91e18280250f32 0x3352125cf8f1ced 0x15643ec859b8212 0x3d43cc885310ae) (w 0xddc0dc8361034a 0x1d445418d2d0ce2 0x7043cc80311f36 0x1f622acc305004a))) (q (q (w 0x19c642b87e712e6 0x3e044828d3f155d 0x1343388e010802 0x5fc0b980a30012) (w 0x70407a81d515fe 0x156241dc071004a 0x20ec7cd8d2d05e2 0x156618287990062)) (q (w 0x24ee1b880b306e5 0x69c00581031049 0x15543d349558062 0xddc05b841b13de) (w 0x15cc2ba904112aa 0xbc46e28645077a 0x1e6401881bb03c2 0x24ec0448305004a))))) (q (q (q (q (w 0x3baa1dec2470ab2 0x317c747499f86aa 0x202c3e081190ca6 0x69c0d08db512aa) (w 0x24ec19683bd133e 0x156405680910112 0xc4012824700e2 0x2ab2123c0f50f32)) (q (w 0x395a1dec01f0112 0x3bfc0d381a10c96 0x16722accd6b0ca6 0xdf41c08f811f42) (w 0x3b94176902d0c86 0x38455685590376 0x3dd22acc307077a 0xa8c14e8373162e))) (q (q (w 0x24ee1838c310336 0xddc7ba8245162d 0x2556183835506e6 0xcb47ba8ebf18c1) (w 0x2c5c73b499f9016 0x2e4151829d1316 0x1abc47b899f06e2 0x36d440587c114b2)) (q (w 0x25540bf81a70342 0x2b41de893b0ab2 0xc1c15a80f50062 0x1dc44d78ba28547) (w 0x2f6c19d8bdd0eae 0x1f640cb87c110b6 0x215c42a820d1ed2 0x5fc018880b0f12)))) (q (q (q (w 0x29621dec37104e2 0x3da43f1455991f2 0x227a47cccb10f26 0x10042718da1004e) (w 0x67c4d7c9770c8a 0x35ac329864b077a 0x38407a83711e82 0x1e6412382a3060e)) (q (w 0x26be07089ae877b 0x26144eb4a8f833e 0x65c325865510b6 0x1b7c7b487670fb2) (w 0x1f9c42a899f041a 0x2a3c405878910ae 0xef41968f750ca6 0xad407a803102fe))) (q (q (w 0x1e6412382a3060e 0x3dd40ff8fb2877b 0xef41b9837715fe 0x1e6412383070546) (w 0x1b4c71b825c848f 0x2c6418c82a38dc6 0x28ba18cce131346 0x1f721dec2551c76)) (q (w 0x23dc75f831b0a7e 0x1e7429fc3bd0da2 0x69c0d2819f0632 0xddc0fb87248633) (w 0xad40e0832d0632 0x137c6b084ca8633 0x14fc19d87b08e4b 0x6940cf879d0f2a)))))) (q (q (q (q (q (w 0xdc41b98271034e 0x267c1758318933f 0xad418681c10f32 0xc5a18cc2470612) (w 0x384c58c8bcf0546 0x69453642a38a7e 0x24743278062862f 0x9c432583bd0daa)) (q (w 0x296c151832d06e2 0xc2415a81c10f32 0xc5c123830d0e4a 0x7dc57f40638632) (w 0x18c3ce42a386ee 0xc646e982a3033e 0x1b5a031c247061a 0x15d44ac842316d2))) (q (q (w 0x2fbc0e087990b06 0xc6c0f286e48633 0x9c45e78371065a 0x5fc0d2879d0632) (w 0x1c9415a87990546 0x3b1c5e581dd0cb2 0x18c32683090ca6 0x256a0f2c247061a)) (q (w 0xc660d384491556 0xc64151819f03c9 0x3b1c5e585930aea 0xc34031864d0ca6) (w 0x2ef2031c2470612 0x7961b9837706aa 0x1e6401880630f4d 0x91e3298d6a80c7)))) (q (q (q (w 0x1b4c418825b0382 0x3cb440986b1041a 0x1eec3e98cc5194e 0x20140bf81a5033e) (w 0x18c7a18031105a 0x20ba18cc4f50f32 0x18342be88290c6e 0xc343218a1f09be)) (q (w 0xa8c7ba81ff0ef6 0x20b418c837315fe 0x13d43cc803100c6 0x329c71e8f2c8633) (w 0xcb43dd87d3198a 0xdc40bf81a5033e 0xc621dec80506ee 0x20b415a83bd1e82))) (q (q (w 0x13d43cc80630062 0x67c35f87d28633 0x704151817f077b 0xc64184830701ea) (w 0xc4031882d1e86 0x3902151c4f50f32 0x19142b9904109be 0x8c40df82f11b8a)) (q (w 0x25541aa81e5048a 0xa8c0d3837306ee 0x1e640188063105a 0xa741b8406389ea) (w 0x3d0c1de41e586b2 0x3802151c17f105a 0x3d42ac4319833e 0xd56183830d056a))))) (q (q (q (q (w 0x2db47928d2b060d 0x25b420f43bd858e 0xdca27ad01b02e6 0x21dc1bb453f92ba) (w 0x166c69e457d8a7e 0x3464126835710a6 0xb5414f861306e2 0x191473d8031037e)) (q (w 0x39da2cdc0e112ee 0xdc42f584f5135e 0x15f42cd895d058e 0x39ec32286430b2e) (w 0xc1c18680e112ee 0x37c227ac0630062 0xbb46e58e7b0bd6 0x15f618282c5058e))) (q (q (w 0x166e08784c512b1 0x4245d38c8b09cd 0xc64005859b02e6 0x16b45d5459b937e) (w 0x2407f80a3083a 0x18b44df8ab30b36 0x294c0128b4b1cf6 0xaa42be83090462)) (q (w 0xbc473d8a828553 0xaa6154837105d6 0x194c32a843d1fa9 0x1c0c6cd85f11b42) (w 0x6fc7c98ee1049a 0xdda2bec87706e2 0x15f415483731922 0x15f679687948553)))) (q (q (q (w 0x166e12d86d5123a 0x18c3cc82a909e9 0x2a7c19d88508553 0x23dc4a4831b09de) (w 0x13be21b846b0d5e 0x35d227ac57d0f39 0xaa41528ad50ca6 0x1af448342a980c6)) (q (w 0x111c4818cf90aaa 0x229c23581e68afb 0x3c415441e7922e 0x21da154c7a100c6) (w 0x238c1b983771922 0x246c2ff8e9e8d7f 0x25243b4831b0bff 0x22e409486af11ee))) (q (q (w 0x359c6c649038a02 0x6ac049841e92b7 0x40d4322896d1a6e 0xd4c0eb83090b2e) (w 0x25741f78dc505e2 0xa646918377126a 0x9344908d3c92db 0x25b40df8e23047e)) (q (w 0x25b614c8377126a 0x6e4671865315a9 0x25b614c896d0376 0x6ec4de85cb19c5) (w 0x17346c945cb8532 0x197a4cfc4470be2 0x158470d8645142a 0x6fc1f782f1133e))))))))) (q (q (q (q (q (q (q (q (w 0x17c412685cb12b6 0x25b42238eb5034a 0x1e8449a83771a46 0x18e03182a90532) (w 0x323c68e42a98ca2 0x172e1b88f9b16fa 0x6fc18381fb17ed 0x195c1a48323068e)) (q (w 0x2e44a6810e8647 0xab451a819b0166 0xcac2ba88a4929b 0x8f45fb883b1c1e) (w 0x7744a681bd053a 0x172c34983070612 0x356a41dc371191e 0xc3409a8575099e))) (q (q (w 0x20ec02e82cb1796 0x197442c83230b96 0x1e64018882d0cae 0x20d241dc0630552) (w 0x383c195816f167a 0xef4316825f0cba 0x7640df834706e2 0x2a418381cf1b56)) (q (w 0x1a4c41d8de51872 0x2d8a0b7c0630552 0xc6409a810f19fa 0x18b412f865d1c1e) (w 0xd1c1b883bd0c56 0x36ac0eb81d9037e 0x67c02e8307039e 0xaa63498de51872)))) (q (q (q (w 0x2a6a315c16f00c6 0x174183862d8aea 0x19147b084c919fa 0x3abc26f81350c92) (w 0x1eb241dc65d0ca2 0x2dec1388b690dae 0x7ec2a881bf0846 0x2fdc5fa84ad0b06)) (q (w 0x69c3cc82e90c5e 0x12b60e08693033e 0x15d42a78a610f41 0x12b469686450c86) (w 0x1944349819f034e 0x18c0b7883b0c56 0xc1c02e830c82df 0x195c031816f00bb))) (q (q (w 0x195c031416f80c6 0x163c18c8842895b 0x28d45a58e7b17d6 0x196c49a82310aca) (w 0x2b540df834706e2 0x2a40e98309095a 0x1a4c078805d18ea 0x133a031c16f00c6)) (q (w 0x5be1c984850206 0x12b60148027141d 0x5f2315c29b0be5 0x18be0a0809b020a) (w 0x3ce241dcb4310c1 0x6043c0484384fa 0x60615d87b90fa2 0x2d3a15dc6350f5d))))) (q (q (q (q (w 0x4b40ab48a58702 0x25360038c5282af 0x1c8a4adc2171fd1 0x138c31447238a12) (w 0x17e0dc805e8c53 0x25524b6c9a91a1d 0x2bbc53e49558d26 0x268e0b18f8c933f)) (q (w 0x132a4d7cb4b1561 0x60c78640e981d2 0x283e0248b2c8307 0x3132191c34d0645) (w 0xdfc22d434d8142 0x2856163904088b7 0x9021c7c271071d 0x185c52e42418372))) (q (q (w 0x28d613f8ac48c2f 0x166a449c0791125 0x24420e459b94b6 0x15cc2dc4a5b8892) (w 0x305c0268d290bde 0xa3c10c82690b9e 0x3a607080e88bdf 0x283a530cbf9115d)) (q (w 0x40c7e74a0f800a 0x116e1c0845a94db 0x90250ac6271429 0xa448104241851a) (w 0x168e28085a2851b 0x5a2039c18900e5 0x62603a827b10f2 0x3da243cc4d11b09)))) (q (q (q (w 0x16345c24a8f84f6 0x2aae3f28904953f 0x3112558c4451879 0x32041c980051f42) (w 0x1322562cc6d18d2 0x6942a9460b8c16 0x81e10387ce95df 0x5b258ccc170f31)) (q (w 0x1040ac416d8d1e 0x13ac08b8e5e82b3 0x10dc58f4b2d89e2 0x12e60dd84b8963f) (w 0x3b8a597c1cf0f31 0x12e416cc59505b2 0x18b61da862c8973 0x35ac316864f161d))) (q (q (w 0x137c3248be1124a 0x192c6b542338466 0x1e225a7cd8b167b 0x1e6403c8ca5033e) (w 0x2da60318d6703ca 0x384251bca370fc5 0x1e43c74b7b8c96 0x359c5bd81be96fb)) (q (w 0x5a432e8f0296f7 0x1e3c03b817f0d8a 0x67c3ef8063034e 0x1740de8b3c970b) (w 0xb1c50f8c88967b 0x10240dd8be11d96 0x2e8e186830700c6 0x34b42b98a151ea5)))))) (q (q (q (q (q (w 0x3714178864509be 0xdcc12281bf0a7e 0x2a3465d4ba586ee 0xc1c0ff86430c1a) (w 0x137c1bb81f7191e 0x32ea5d2cba50ef6 0x7fc4dc4bbd89be 0x2d8c2ce83bd0372)) (q (w 0x18c2048d590772 0x13ec5744bcb8c92 0x1f6c5408e0b156a 0x20f4431878b12f6) (w 0x1b3415c867e907b 0xc6c01f82110d6e 0x16f41b8832d063a 0x178413882870506))) (q (q (w 0xe2447b8983195a 0x2b3c4a986af0d62 0x18c449842f156a 0x84632a8498807f) (w 0x2a0215cc1a5086e 0xe14422890b00ae 0xae44a9803f0932 0x5fc0318409085e)) (q (w 0x126201fc6490b06 0x2a6c15ccd151c8e 0x1e4c3c283551502 0x20f4324803f0eee) (w 0x191430d8bcb1ede 0x67c0d381a5177a 0xfe0318ba502fe 0x403c6b284f31a29)))) (q (q (q (w 0x102401f87d51502 0x2ef45e58f6f0c92 0x2e940cf81a7034a 0xae4807403f80c6) (w 0x137c3248bcb1502 0x10245d281a5034e 0xfc3ce42b980c6 0x217c15c8ccc807f)) (q (w 0x326c7a8403f807e 0x17e457342b99082 0x191442687af0c36 0xae426f86590ca6) (w 0x23dc3cc831d1e72 0xd54357807703b2 0x21b43ef8cc70676 0x18c3e388110d8a))) (q (q (w 0x2e940d2819f02fe 0x274c5d242b9807e 0x1ac448687988bc3 0xd5479681c103b2) (w 0x5fc3ca806300ee 0x2e942f087b1034a 0x203a2f0c2b9007e 0x13d432986b11bea)) (q (w 0x160c32182e917ee 0x69c0bf87991dbe 0x3b4c40a842f034a 0x1f3c03b803f0572) (w 0xae60318ba5033e 0x3b947a884df100d 0x348c145891f162e 0xae40ec8e171d5a))))) (q (q (q (q (w 0x26c215cc03f0bc2 0x16d668185810b6a 0x1ebc28485f91235 0x28bc32c86530f0e) (w 0x3cb439086b10da6 0x7643cc8ca71e6a 0x36d408c83550382 0xae43bb877f0f26)) (q (w 0x14e40318409007e 0x6940d3819f02fe 0x69c3ba403f974a 0x195c5fa42b9974a) (w 0x764321864905d2 0x32b45c2435580ba 0x1b54443891d0e9a 0xae40e081a504b6))) (q (q (w 0x1e6465383550b06 0x69c01f805d03b2 0x18c2048ba5033e 0x1740ea8bf304e2) (w 0xaa42e542b9807e 0x34ba154c2b9007e 0xaa41a383558cae 0xfe01f805d0572)) (q (w 0x1924154c4df1c09 0x2d3c0df8f8f03f6 0xdc46c58d3106b2 0x359c6cc41fb807e) (w 0x2e0c25c8ecb037e 0xfc0fd86510573 0x1786328803e83f7 0x1f5433fc64b1ea1)))) (q (q (q (w 0x69c3ce8ca70b36 0x9c418b8409033e 0x17843cc803f0466 0x255c57f423380c6) (w 0x178425c81c10466 0x374c1564233807e 0x178425c8233167a 0x19345d14233807e)) (q (w 0xc5e6b381d9037e 0xfc2f084b90466 0xb640df423383f6 0xdc46c58d3106b2) (w 0xfe01f81fb0466 0x7ee3c487e718f5 0x1e6480b80310495 0xd640df82d9007e))) (q (q (w 0x2dec6988d8b06e2 0xc5a119cd8b1a62 0x92e11982b90972 0x38cc106864d10a9) (w 0x193c6da88470106 0x1b840bf80ad0336 0x18c11982711c6a 0x92c3cc80311016)) (q (w 0x193c42342b9807e 0xdcc6e38b691d36 0x19341ac81e510aa 0x215c40582b9037e) (w 0x12e412587990062 0x9c401f80630812 0x37320f2c6510466 0x9c2da4233807e))))))) (q (q (q (q (q (q (w 0x316402e8aad1b42 0x3b92125c1d91c2e 0x348448f89772072 0x8cc12581e50ca6) (w 0xc1c18680e100ba 0x3b9481b86428573 0x7945dd8e1105da 0x17418382330496)) (q (w 0x247c66c837085b3 0xef402e8da10572 0x2c119824b05b2 0x386183830d01c2) (w 0x10ac3938943070d 0x326c08187a708c6 0x261418481730016 0x34bc71186090caa))) (q (q (w 0x2fcc178817f19c6 0x1c4131837106ee 0x75c0e7806303ca 0xfc12580e11a5a) (w 0x27241b842b98466 0x73c1de81bf0516 0xae4119824b01c2 0xb6670a8e048573)) (q (w 0x79415c8ec70016 0x8cc07081d70496 0x79476382d88573 0x92c07082b90ca6) (w 0x3840eb800b0466 0x355469640e18466 0x424184830d13b6 0x38400280630812)))) (q (q (q (w 0x92e66a88528467 0x4bc49187990062 0x8cc070803f032e 0x28cc4888f6c8573) (w 0x381466686610ca6 0x10240f28ce50f3a 0xfc125823300c6 0x3a12119c2b90466)) (q (w 0x102442386770252 0x194c42a86550497 0x214c6e387d90932 0xfc42b87891016) (w 0xb6611980630812 0x31a18bc6552055 0x367c431884901ea 0x79403184090932))) (q (q (w 0x38140708009000a 0x18c20482d919ca 0x229c45c8f6a86b3 0x276a1c3c3870e1e) (w 0x361407a84d11ac2 0x250c45387271cb2 0xef603184090e1e 0xc244ed8d551b65)) (q (w 0x38400280630812 0x160c5bc88508973 0x13440fc8649078e 0x260c3938d850d36) (w 0x3d40b586b110e6 0xe1c1de8cd10972 0x1418b83590ca6 0x1e642048ce501c2))))) (q (q (q (q (w 0x1dc0f282d90062 0x194c814438780c6 0x10241ac884d2062 0x8441c3806305b2) (w 0x1e2a1acc38710be 0x12e43c243878422 0x3bec063888f01ea 0xd643c983870f0e)) (q (w 0x1e64031840919ca 0xd660f282d90062 0x37fc3ee856b19e1 0x12644a189830ca6) (w 0x1f5c2a187270e56 0x79403184091a8a 0xe1c10887da870f 0x339411983590fb6))) (q (q (w 0x846031840905b2 0x334440783c71011 0x12641de86530caa 0x3840028637100e) (w 0x1dc406881105b2 0x8443e780630efe 0x3d437c42118466 0xc46538d2f0ce2)) (q (w 0x18c204879905d2 0x34b40e081e5007e 0x6aa119c21100ba 0x37940e781bf1c1a) (w 0x1a4c0708233043a 0x8ce108805d007e 0x73c195836f17e5 0x794498821d01a2)))) (q (q (q (w 0x38409e869300ba 0x344174835481a3 0x84402e8d2d0466 0xc8c2e540d183ca) (w 0xa5c5f9421183ca 0x34402e8211039e 0x8ce17886b88423 0x3840438d2d039e)) (q (w 0x73e068829706e2 0x2574133821706c1 0xdc41bb81a1039e 0x3840f28297010e) (w 0x1f020e7c21101a2 0x3d40d08db50ab2 0xc344aa893b056a 0x68640580ad060e))) (q (q (w 0x6ec0dc8f631371 0x216c0d081e10ea2 0x8440e787990062 0x140f2803f01a2) (w 0x7dc11940d181c2 0x14696875104c6 0xd8415c85de839f 0x9140e789550a7e)) (q (w 0x5fc349837306ee 0x3840f2803f01a2 0x25540bf81a081a3 0x91c75241a180ba) (w 0x18c20482711e82 0x216c0d0885700ba 0xfc0f287990062 0xdc43298f74839f)))))) (q (q (q (q (q (w 0x6840e787e71d4a 0x1e64018885710b6 0x79401f80630812 0x80c3ef41a180ba) (w 0x101c27d87a71dee 0x2ae4504902d0082 0x16042b285ab0b66 0x190c0bf8a1f0b06)) (q (w 0x2c5c1b9802b1dca 0x258414b891f12ee 0x348c75682710516 0x17418680f50342) (w 0xfc0318409060e 0x3440708009000a 0xba44428bf48343 0x10443218649070a))) (q (q (w 0x1b5436b870d0b06 0x371c75281fb00f2 0x70420487e70f12 0xc442d885700c6) (w 0x3440d081d90f32 0x2fda0e7c03f03ca 0x1f620fdc1e50ca6 0x3d40bf819b1ca6)) (q (w 0x7ec1788dcb06e6 0xc40e080630c86 0x3440d081d90f32 0x1a3c79641fb807e) (w 0x5fc0cd87d90106 0x20c08c816c8407 0x1f64111882482db 0x28546ce80f502da)))) (q (q (q (w 0x2bf43e0820306e6 0x73c070800903aa 0x7643cc80311016 0xfc0d081c101a2) (w 0x1a7c178864500c6 0x7ec2b9820306e6 0x1f0440581c100c6 0xc40ea81cf15fa)) (q (w 0x3440d081d90f32 0x211a070c03f03ca 0x194c32c885915ea 0x1abc47b89490ed2) (w 0x1f640bf80831e5a 0x384138838f06ee 0x202c42d885700c6 0x7540e78afd0f82))) (q (q (w 0x6840ec87990062 0x38601f81e501a2 0x47428985fd0581 0x3afc3ad89d70cce) (w 0x23dc4e78769131a 0x20c3ec411d8676 0x1b4412a825d071e 0x95c42a820d023a)) (q (w 0x73c57e87c101c2 0x7540e082f51016 0xc442d885700c6 0x3440d081d90f32) (w 0x211a070c1e5007e 0x18c0418f050cba 0x2154349817f10b6 0x7643cc80310cb6))))) (q (q (q (q (w 0x3440d0803f03ca 0x1e4383411d81c2 0x19743c48dc70cee 0x215c03184090336) (w 0x215442d82570d26 0x7643cc80310cb6 0x2fcc138803f03ca 0x38406881a103aa)) (q (w 0x1d346e389e082db 0x96c3e0888715fa 0x5b43ec8083023a 0x196c5f9885504e2) (w 0xc442b885b01c2 0x7040ea81d90f32 0xfc0f280d10342 0x17d201fc0630812))) (q (q (w 0x381c2c785db0462 0x34601f80f106fa 0x1f6472982711329 0x12a406884e70212) (w 0x9444d787030c86 0x70432d81d300c6 0x3d4349817f00ba 0x3c463a80a90612)) (q (w 0x37a449a40d1807e 0x342070c05d007e 0xc607087990062 0x27ca068cee1153d) (w 0x294c5a58951143e 0x18c20483090462 0xfc14f82a5037e 0xa7c1528b16823b)))) (q (q (q (w 0x18c4429416d807e 0xf7c2288c468343 0x8642f785f10b72 0x2fdc0df85970b9e) (w 0x196407880630812 0x348c329856315aa 0x1e443cc803f0532 0x2a241678cea839f)) (q (w 0x368c2f841d38016 0x24d471189c9049a 0x1e443cc829906ee 0x33243de41e5807e) (w 0x1c9c0058e15108a 0x3c44b6816b10e6 0x1e6414c837702fe 0x1c43d3803f0f22))) (q (q (w 0x7ee18480f51b42 0xe042ed86531661 0x17c40fd84b509ce 0x13440d58087016a) (w 0x371417885970c8a 0x348c078836107de 0x1e6414c8377126a 0x79401f80310f22)) (q (w 0xd4c14681be810f 0x10246d080871ef6 0x1e443cc893500c6 0x2fa043c1e5007e) (w 0x3e040228b4308a2 0x229c7188cb683f7 0x19644c285410e62 0x6ac0fd82290ca6)))))))) (q (q (q (q (q (q (w 0x191407a84d1077e 0xfbc1a982f10612 0x9ac4bc81d7037e 0x3c40f2808704da) (w 0xddc0bf8d23126a 0xc43c887990532 0x17c2043c7a7007e 0xe042308c230bb6)) (q (w 0x165c322810909ce 0xfbc6e282f10612 0x102413589c9037e 0x26f40cd893500c6) (w 0xa641bb8087032e 0x3c401887910f32 0x17040e941ab807e 0x17c458a8c4708ba))) (q (q (w 0xfbc0df81cf049a 0x5cc0b880950612 0x65c4de81ab1b42 0x24d41bb80870336) (w 0xc43c887990532 0xfc07880630812 0x153c7e384528063 0xb540df824d0be2)) (q (w 0x38449a803107de 0x21e01f829906ee 0x403c550844d171d 0x21c1848319021e) (w 0x67c14680a50012 0x28f45b983771a46 0xfc03184090532 0x1482043cda10062)))) (q (q (q (w 0x1afc01f40e1834e 0x294c4bf811c8357 0xfc14c80310462 0x357c1548ee4823b) (w 0xa9414f81bf060a 0x4740b6803f0062 0x39ec3928e04839f 0x5b417681cf0152)) (q (w 0xa7c15281bf023a 0x47601f803101e2 0x8fc01f8087182d 0x353a0b6c11d06e2) (w 0x1f6a0e7c7a909ea 0x39f418d41d39a9e 0x23dc0e98f6f100e 0x102465381cf0d5e))) (q (q (w 0x18c1b0816d0f32 0x6940bf80e101e2 0xfc01881ab033e 0xdc417582b5065a) (w 0x31d405440e1823a 0x382054c03f01e2 0x10242fa8597201e 0x2a41b0824d00c6)) (q (w 0xdc407882eb034a 0xfc01881ab023a 0x153c4bb864480c7 0x26f46cc82cf00c6) (w 0x694054836102da 0x4741b880f105d6 0x3b8401f80310356 0x3c417580a906c2))))) (q (q (q (q (w 0xc40d581a5007e 0x17ca031c11d06e2 0x6ac01f86490a9e 0x8a2054c11d0062) (w 0x10042a780091846 0x21c178826b0c8a 0x16643818bf3037e 0x6ac0cf803f0152)) (q (w 0x9408e83710062 0xc60318309060e 0xc40dc816d1505 0x4741b8806301a2) (w 0x1e22018c03f01e2 0x40b45c7403f8496 0xc43cf40638012 0x2a665f8542810f))) (q (q (w 0x2052068c75309d9 0x1f8c434885115b6 0x3bbc3cc40e1906e 0x1e4c1718786823b) (w 0x1f420b6c77f0f02 0x1f5c3e787e305c6 0x73e814884c8357 0x5a20e9c1291ba9)) (q (w 0xc320f2c46b1f82 0xfc40541fb83ee 0xfe3ec882d10aa 0x292101c04d07c5) (w 0x2142108c0070012 0x21b481f82319aba 0x5744f34233906e 0xc84416424782fe)))) (q (q (q (w 0x582125c7d9108e 0x5b20b0c0f3035e 0x1de20b6c78919ca 0x6ac3e887df0512) (w 0x93672887d88357 0x95e4a184110f41 0x20ca146c501106d 0x330a14fc7df0106)) (q (w 0x119c58142a58062 0xa36146882a8553 0x21ba15cc8dd1ead 0x10ac7b942c1832a) (w 0x29ba16cc5e70bc6 0x325c74042e9866a 0xbc668b844914b6 0x30848138be30aa1))) (q (q (w 0x163422388a51ffe 0x129c3f28be88633 0xc8e13e87988643 0xd56411842b102d) (w 0x32721acc9fd0c91 0x10ac4084361894e 0xe1e14a8ed886df 0x1a021c7c5cd185d)) (q (w 0x7bc3358c05046a 0x3aa11ac36b06d2 0x3e144f840eb874e 0x19aa1dec38d137e) (w 0x116422d43bf8ec6 0x360c26c84491a3e 0x18fc30c42ef85de 0xfbe5c48fc287bf)))))) (q (q (q (q (w 0x2d2a226c0570cbd 0x121a22cc58d0642 0x12845018145120a 0xc43cd445b8a2e) (w 0xee42f5859c88d7 0x1f4c71f8830890f 0x79c38784110f06 0x254a0f3cb0d194e)) (q (w 0x20ac3df8787163e 0xa2c3cc81e70fae 0x108c1388aef0dfa 0x15442a980b902fe) (w 0x12866a0904283cf 0xdf425081d91ad5 0xabc0de83810876 0x8448278d1a894f))) (q (q (w 0x160413780230736 0x361c5878f528423 0x129c32484870422 0xdf42b2823d0372) (w 0x2e4157843b0702 0x263c3468c628423 0x1fbc3da877d0fda 0x19242c187af0c6a)) (q (w 0x121c70f8a28847b 0x2344250439b8372 0x844806823d0736 0x193c3288271055e) (w 0xdf42a980b90aca 0x10ec32586790702 0x914124864d0aa2 0x1f7474d87d68423)))) (q (q (w 0x70415189730f3a 0x329c58785811c4e 0x19243cc8385090e 0xc437e828b03ce) (w 0x14e41c0843b0422 0x193c32881b904e2 0x108c325864d0aca 0x15442a980b902fe)) (w 0x3cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,3173083187703512645638),(6,145141507874825),(13,126455515504777),(21,1080987069898670224),(24,1581239),(28,827043686533867342118183862342),(29,130868618266211813188427790),(31,38884462676264130927647717288361721888),(43,1094496220117393614),(44,55663714498246034059790665755568250894),(46,12550856870),(47,6494033124651959435403),(49,72845566076601708743581830),(51,72845898136035275971076235),(55,774704908217745549),(57,2170458015767001613509831021527057),(67,1499200),(84,12987642854850899345440),(85,117659959279767),(88,673473537104535523494402834440),(97,62871116281940435107168392),(99,309514329630138465305336471574),(100,874013476387037888069861900317),(104,27808651527870649867649038),(105,264946977058585738679398121486),(107,66498742218955219549765772),(108,8117414157133615882380),(112,2810212435535938036314063761064562042285187104),(116,118761685672083),(117,47189460052425859396275059923991371802),(118,9002857884217955819667),(120,16980517057),(123,1751930493697449994),(126,16175005865),(136,1089990971021189321),(138,968382784086392978),(142,842268247806033966),(144,1751932692720738310),(146,17833574498879822037737478),(149,8965941866526252703882),(154,133055538421906),(161,132503030833198),(162,123709286916303),(166,58034269075629479643316253),(167,97318390079534),(168,5111746643766496111482519551737903),(170,309517351501898090115840081937),(171,824246153520504977),(172,465519862336850895075680575627),(176,304929558831391210225083280264569799442572),(178,111225787599529899735916561),(182,343044507239979073989135416893476788502544),(183,8966158069548157690003),(192,864778000343892001),(193,19647221500728248306376718),(194,1884275),(196,19647258389713345988214801),(198,1085497266461343889),(199,85771571437601),(208,126458870521952),(213,343044507118220237439298888728319677956126),(217,13578424996245335941165),(219,222104838832168),(226,31131758528153741401669642),(228,7018308004812538888719964559761467),(229,972895726811078794),(231,39881586497198852799296118438804840474),(232,127006881996969),(233,104576031409769848825667615),(237,1040455773166362759),(239,8523413684433464967302),(242,86446239720617418101612558),(243,626470203729605040697773531309),(245,132506990534857),(248,264943047090355745753244368913),(249,3874275662227241861164),(250,279803767248294670625837031438),(252,9298212975316300472413),(253,100617193595030),(256,15637487750),(257,1053962173398212751),(259,3772919407976569945140582282412046),(261,100953939941847834881998862),(263,113810124955694),(271,1058448728514674830),(272,8670902060383414247575),(273,7932924198398517723281),(277,95664692748331),(280,9298212975317508284491),(281,6774948801943641015287354764525582),(282,960756330244797690802749276192),(284,1414190210337841178),(285,1094507216106168493),(288,6457139636504540332166),(291,554663635604325655665584472097),(293,38884462676264129894350790795062362126),(294,8265069173412978876431),(295,71333560175304735051579531),(297,94902890714776554564698127),(299,1860099901170958350),(304,584378731421040985658298343599),(314,1819489987075645487),(315,37782326473739374294351901),(326,9298140911124588765262),(329,98967926202513),(335,8855364983772758269967),(338,1884353),(340,12766097227253968789533),(343,1080969475564880016),(344,67708000345700844627566736),(347,11585118260682304167978),(348,13024225557238151340058),(349,1982519),(350,8892371099298955641000),(352,824246153520488583),(353,12322825909438941618190),(356,9003105606938620502163),(358,264946674421302465400494309390),(361,56826413423925238221193362),(363,8855139796093801996316),(364,7464550728467797728579036809797680),(366,279806791223248854758038175773),(367,29319845682389375690997777),(369,309514329630138468605683433504),(371,940872212995096054234085949512),(372,37782916774043986778521632),(375,1013428124397052049),(376,623989789920897730672067838097),(377,7708226831593123118503808989888592),(382,2535541388330057441329611268161553),(385,23878683261842879380979743),(394,109411771653769707727052827),(395,1884379),(396,1085496718316544207),(400,1085495068377948360),(401,95665095450673),(404,6899870504772298784910),(415,1085494517749383337),(421,1532018),(422,4746653365566915461932288912212102),(423,6899906541816393212058),(426,8855365002463449587776),(428,15571099852),(429,34155991763778151293124625),(432,1810645),(434,7362824205291480153206371719323709),(435,11806425149670160793647),(439,8855274878243026100282),(444,35365286554310748594864168),(445,216059672625224),(451,132505111224489),(453,30830781564451929039388678),(455,1085496716772876457),(471,106390084321065885076414496),(473,1085495066498539680),(475,8855446081008154804368),(477,53198934889708114599313542),(478,8892299034010014261387),(479,37782916774041237999403034),(480,133606837706953),(484,12765628834200420605963),(485,309519165923789298674753200160),(486,32039633624114613744893962),(487,1824026575072108616),(494,9298244509317503516873),(495,8966167082795397693618),(503,72846267147485640811733192),(505,113813212414094),(512,9003024504757972779142),(513,37782879903088132489469969),(514,9298244509318241714317),(521,23879015370789649801011222),(524,544759813907237043329574289551),(539,981870484633411611),(544,130305081319584),(545,8892389088408227872910),(546,116562259992721),(550,76170960707363512923046074),(553,132506252378321),(554,1013428676904345745),(555,132505379938449),(556,132506655105224),(557,73148535495878545237467336),(560,1008923428546789520),(561,12987016787981905813536),(565,1581110),(567,571993284664942018605995933830),(569,8966203114341128306856),(572,972895731307700371),(584,4206258514807447158802),(585,123154966519841),(588,1982567),(590,12322933991431280402446),(597,9298167939323516395550),(598,1094484123408851079),(599,9039913521745585832117),(600,1080987069696835665),(606,7464206541237453842163649529380908),(619,400867651473735752),(620,123709622509772),(622,41875428490876226608705872226968625199),(631,2810190652146569483155411855225516885367054350),(635,534855082268526168386226962446),(650,37480131907821365445066780),(651,123709890977992),(655,121510733349021),(660,869293695673016465),(662,139103053611165),(665,1135030266232520860),(666,12987016787981636993041),(667,623994625882480176606483972252),(675,309519165923789295375412863002),(676,97022716900882642953830431),(677,32644945066126123295170586),(678,264946673646399610962649014286),(702,1139543211977072800),(711,9298244509318174679241),(712,38884462676264130927638662805811617806),(721,571966081251154743316013768764),(722,896344759624742151614636867626),(724,13355924648408021327914),(728,130305752514731),(735,1040432129908031626),(736,132505983885488),(739,33853944816845430664527916),(740,37480722275694266527842348),(748,1080994218401956011),(750,986388934446801043),(751,123155906691105),(764,4612203982417885093917),(767,517286689366230118061172669833153459150879),(769,8892371099301103386824),(773,9039999095636198351046),(778,126458468417626),(779,73450766905738507796660374),(784,1080969473349263407),(788,139103792013525),(789,1085495067505189009),(790,131957033328807),(791,8080516178032161185927),(798,1837531326975754294),(816,126458199769116),(829,213856219643910),(830,8486466158039661658246),(831,2072663),(832,213308745809960),(833,118761685377159),(834,1823983689688825871),(835,224851335921670),(836,2072690),(837,1040455771018895529),(840,3547451),(844,3481873),(845,12987016787981905428497),(846,3547409),(847,9298028310144358809756),(848,111527207249060129654824974),(849,8855491110951476633678),(850,712762),(851,3416349),(852,3514653),(853,4612095886679368613917),(854,1292586425543950368),(857,213310893555784),(858,1950141653927059470),(860,7121253956603356496011),(861,1765473732937826358),(862,9335137988668561154249),(864,579421832554398342737652990090),(865,3186987),(867,18943669410322057190275958781503733807),(868,3219811),(869,3219755),(871,19647258394225192691089440),(873,3481903),(875,34155991687194967395319822),(876,27808651527886044909617183),(877,4317051569790614159411),(878,792357796103220073476047437872),(879,3383611),(883,41875550224940676663520618621694238746),(884,64685206127272410331078795),(889,3547457),(890,3219787),(891,279803768429039432424491483185),(893,3579064710499651502097),(894,1013428677173059743),(895,224306009833544),(896,70126220951324129169359015),(897,1085495614979235974),(898,79169199546399),(900,11585118278274758623261),(901,3481935),(904,34457559077345613054541842),(905,27808651527885493341773846),(906,3383639),(907,13577312604388663763017),(908,2842945),(909,1292583126337929242),(911,3514715),(913,37782879876059936313393181),(918,3023201),(919,8486150854381987700785),(921,34156139261156903793066016),(922,37783138180027561815023688),(923,2957607),(926,2974017),(927,128658296430698),(928,309519165923766794971609792538),(931,111526358554691710335696904),(932,968361891486376071),(933,132504104460445),(936,1035925232752582790),(940,4317051569790144544820),(942,5111763977949803436262902183100623),(943,123705796829329),(944,73148535450834849361936523),(946,70730683838633239379574991),(948,3416445),(949,8634058125577939419334),(950,8855491084563197567006),(951,95662813470735),(953,3383659),(957,118760209195168),(996,1532007),(998,708171221535739103332985470998),(1008,15100780689),(1012,1080959577744744497),(1013,240188176272882659873069162527),(1017,15436791990),(1020,1049438776252481590),(1023,100617462005907),(1033,14508844018487257410519054),(1036,133055269830720),(1050,133056343687246),(1052,41875550224951558840868848560834469920),(1053,1139543211305984204),(1057,72544183090809514660061227),(1063,126456320385082),(1072,139104395919567),(1075,968374537145081902),(1077,914318695957930123),(1079,824246703410520199),(1080,113813011112078),(1081,3383583),(1082,2629919),(1083,1085473625149415592),(1084,12987485171139580911648),(1085,10551947470165694996502),(1086,6420237140058287759494),(1087,932357836364963985),(1088,19647110820264355939139598),(1089,8264979067335235330075),(1091,3383599),(1092,12986944725439260139551),(1093,8486484160886587252763),(1094,83022926962826),(1095,29319845736439718850330655),(1096,279803768576604364068803043350),(1098,8855473062466563088465),(1099,8855148803293056737310),(1100,972895730972352647),(1101,111610229284998),(1102,1040449725315334286),(1103,977397681265098894),(1104,96217938935951),(1105,954876934080757899),(1107,3547423),(1108,39881586512057762335909090680954421278),(1109,105563720744993),(1110,11806425149669892284448),(1111,118209782218911),(1112,2482463),(1113,8486322025257252274310),(1114,453113559839192391425502478367),(1115,824246703410618513),(1116,10551947470165694996494),(1117,86441775180659589822799886),(1118,8302003207705168330897),(1119,11142315338119512449038),(1120,1008911880251637793),(1121,1013406134097330321),(1122,968374535870169230),(1123,37781330205429361757511722),(1124,13423141001),(1125,118211527385238),(1126,117658348314654),(1127,2629947),(1128,1044962122311065775),(1129,19647258394216945615552526),(1130,842269349062525062),(1131,106114617516192),(1132,1085491219751624864),(1133,932341340871843994),(1134,3514721),(1135,2892097),(1136,1445708812874547232),(1137,132504104542368),(1138,1085491218946269344),(1139,24181431311148993462222862),(1140,31738103154494604124217358),(1141,1089990971020664967),(1142,3121473),(1143,3383643),(1144,2892123),(1145,76472675527300427052908684),(1146,2842939),(1147,3416379),(1148,41875428411633556984606132144085139478),(1149,8855419053355559501905),(1150,29319845686888028321480733),(1151,87421711769734),(1152,309517956997911143298609086504),(1153,2535585955985303143781221217329166),(1154,1040449725382910154),(1155,139103322218696),(1156,968387731083485319),(1157,1094495120471548102),(1159,34154552733070276633559054),(1160,309519165923789306921090285597),(1161,120407194820742),(1162,62871522186872349894213771),(1163,3547439),(1164,7121253952754529050670),(1165,12765561280206010277919),(1166,3514655),(1168,932341891634380959),(1169,788217906391629963),(1170,16980533464),(1171,1589797059895279630),(1172,29319845722916825407553568),(1173,986407080079843475),(1174,102815008776326),(1175,788217356300238987),(1176,842269348257251467),(1177,932341340804694166),(1178,132504104698031),(1179,1794162),(1180,109412398870107956041179215),(1182,842273747645841542),(1183,19647258394225192422604814),(1184,8080624277619236593798),(1185,3383631),(1186,29319698112943136232964110),(1187,34155733468823776454246414),(1188,3416411),(1189,1135035207524417638),(1190,8486488680436113793171),(1191,139104530268376),(1192,133606837903541),(1193,24181431293125797785845777),(1196,62871780463815627174445190),(1197,1085463729074856075),(1199,1013423729370775712),(1201,1044962120432017583),(1202,1040432130981970062),(1203,9298244509318241714380),(1204,1134992872366907451),(1205,8486340029205837258813),(1207,842269899086766219),(1208,932347939015483531),(1209,14508844000472858901004302),(1210,9334975834338937225364),(1213,8486340030308973068315),(1214,132506655047856),(1216,72543814295617704243101838),(1217,3481969),(1218,1135030266030686301),(1219,76171182131349388753494155),(1220,1080987070167130256),(1221,1040445877024571527),(1222,94905289007684416478355482),(1223,911196412064140109638250856502),(1224,34156139369243293977493518),(1225,70730204160228680669446282),(1226,9298244509318241452204),(1227,932332543839166602),(1228,720663362091008147),(1229,968361341193633926),(1230,118208171532426),(1231,8486466158589753491595),(1232,8302003221998886633617),(1233,708167596529302768272017711126),(1234,11142315338119445266446),(1235,19647258394225192691040270),(1236,100615985488010),(1237,240188176272918688670088126495),(1238,936862532081139847),(1240,8633913992245169733770),(1241,1292566082363932698),(1242,27808651491859996669722653),(1243,19647258443765338347929626),(1245,932332544376094859),(1247,132505379938511),(1248,932345738918355079),(1249,14020088509751603503133),(1250,1058466322848465038),(1251,1094498968896200885),(1252,103915594293390),(1253,96218677321870),(1254,856720401243413320762238025787),(1255,3416427),(1256,1085491220020134095),(1258,1080943079768596527),(1259,14020088508102268911676),(1260,8486470663288824971407),(1261,8486470663288824971398),(1262,7969961798984629567622),(1263,1013428127551529110),(1264,13577366650333239574576),(1265,599232499111764944048062873734),(1266,1040449725315760270),(1268,1013430327111753936),(1269,7084252354570109820987),(1270,118211594215559),(1271,121510599155912),(1272,1085485721589465289),(1274,8855301946026721869968),(1275,134704738697416),(1276,968389382498336903),(1277,1013430876397363357),(1278,15101272268),(1279,100616455241779),(1280,7084387452663326171179),(1281,121510196502728),(1282,1769577),(1283,1085463728604979342),(1285,8670938102376451793047),(1286,720663361889640587),(1287,7896138809287613046923),(1288,123709555318944),(1289,1998953),(1291,123709823721632),(1292,87421711687819),(1293,1013397337668722827),(1294,963886330949066886),(1295,119310837670039),(1296,29319698112943136233275424),(1297,1094495120471548054),(1298,7637740264971633303691),(1299,118211594494102),(1301,129204093018158),(1302,118209782145162),(1303,747788327911460538984306098190),(1304,309514329630174494103362068497),(1305,128658297241706),(1306,279807093454505574191325200401),(1307,9297870661063897899023),(1308,127007620407462),(1309,123709488251030),(1311,932341340871843987),(1312,128658296979562),(1313,264946977058585753522872246294),(1314,34155733486843123370377230),(1315,13356005721448725102666),(1316,132506654998704),(1317,123158188392481),(1318,9298244509318241820880),(1319,41875103893079899000691297442077204512),(1320,279803768576604378913216659487),(1322,29319698112917294823981070),(1323,1842040971433844776),(1324,10551803340134145040406),(1325,1013423729169129617),(1326,1040449725517127830),(1327,12765709902292852490266),(1328,7932942225441410998407),(1329,114363102093451),(1330,869298093920854161),(1331,29319845736440270149648410),(1332,34156139369260889183739936),(1333,1085494518957400233),(1334,1035946125621125267),(1336,1058459725509836934),(1337,87421510336545),(1338,1094495120471548039),(1339,114363102478471),(1340,842260551895761030),(1341,8486475169637500305608),(1342,8486466158589753508040),(1343,16376406231),(1344,123709823836368),(1345,1035928531555958952),(1346,100066027954204),(1347,14497259731),(1348,14161469587),(1349,15503917225),(1350,127008761110697),(1351,19646778751849431402987537),(1352,8560329705974331482318),(1353,1040455772629557383),(1354,134156593717464),(1355,9298086840439994327101),(1356,94904624852840169098043423),(1357,1080992019110232231),(1358,1711486614045950012),(1361,986402681496264843),(1362,69521536658088626178605256),(1363,1085466478122434705),(1364,132503232192657),(1365,8523391176882903441610),(1367,1040450275608510671),(1368,968390482009923719),(1369,132506990731472),(1370,10551893412126692425745),(1371,14020088505352482938909),(1373,4612172457219889520669),(1374,1094507216106094805),(1375,8117288055794293702795),(1376,309519165813032273038830600224),(1377,104576695564619044209549341),(1378,69823804979456633566838958),(1379,596756919013758955509357445152),(1380,119861331779735),(1381,1035945575932190859),(1382,981886983818403975),(1384,100617260621971),(1385,133602944999571),(1387,9298244509318174712016),(1388,12282150963),(1389,18943669410329915909079727572120764447),(1390,37783211944482009621430304),(1391,1094507216106168533),(1392,309519165923766788373600247825),(1393,11806997106822836772896),(1394,1878069771875614780),(1395,4612208486017445355549),(1397,9298140900131283918875),(1398,37222278570141407825091914340938940556),(1399,1013430876934512797),(1400,4888640139939974774716667598012592),(1401,76473450403171203775324336),(1403,100953275899579284265820174),(1404,87420973490319),(1405,3874275668825586860071),(1407,8855306445777454497936),(1408,13577366650333239771216),(1410,66498742345067554189582476),(1411,118211594018951),(1412,127558852821031),(1413,309519165923766780676683456544),(1415,8929206035155875692742),(1416,1085494518957662409),(1417,127008761372873),(1420,1085462629361762350),(1421,116009685147786),(1422,8523413693231168536710),(1424,1040450275608019079),(1425,29319845686869884500394006),(1426,100615985520787),(1427,132506252443808),(1428,1089990971021205705),(1429,8929264583050610270409),(1430,856711332602670283501880361034),(1431,100616656707630),(1433,1040450275608092807),(1434,8855450582408893153424),(1435,70729798237272470224715911),(1436,127005875232903),(1437,127008023060630),(1439,827009236169709322316370542671),(1440,1085484072388919469),(1441,14564384972),(1442,127008761307337),(1443,1040450275608289415),(1444,8560329705974532849870),(1445,16175128792),(1446,16175005897),(1448,127005875298350),(1449,11806479192865622130720),(1450,11806479192865622065184),(1451,16980443317),(1452,819746952006787218),(1453,940906974040069923420387377230),(1454,842273746773524627),(1455,7084346957107501006992),(1456,123709488210123),(1457,76171255940843682332836040),(1458,309514329630174497402702397472),(1459,842273747646120104),(1461,7870515857365382683056121332490272),(1462,16309223605),(1463,123158188507169),(1464,596756919013758955509357436960),(1466,106692315775975040398090319),(1467,544757697290793402271590924428),(1470,8855085735304879267855),(1471,1094503917571203273),(1472,819742003734659211),(1475,1044962122311327951),(1476,8892366595152055836879),(1477,14497259701),(1478,16980312277),(1479,132505648390348),(1480,932325396946477190),(1481,113809252556943),(1482,139104664256712),(1483,34156139337730741036646417),(1484,8929237561452778873033),(1485,114363102224523),(1486,1842034374364004401),(1487,34456489031063754745643026),(1488,819750800968704143),(1491,1058460275534192779),(1492,1094493471136735379),(1493,9298244509318241714379),(1494,1085494518219399373),(1495,1058460275534569670),(1496,9298244509316899528908),(1497,1094493471136538771),(1498,8892389107102408892621),(1499,2398346971400487747601),(1500,932353985255563403),(1503,2398328957001978265617),(1504,7342856270845887489854323978526750),(1505,34155991763778153507848224),(1506,34156139369260888915304480),(1507,1044962121035997319),(1508,1089990971155439762),(1510,1040450275608486035),(1512,100067437764751),(1513,16376455337),(1514,1589832797848731696),(1515,132505379643537),(1516,824246703410593939),(1517,9298240005718076661856),(1519,139101174300832),(1520,16980312245),(1522,34155954789203220348674062),(1523,6125797787819870336855373083172906),(1525,132506655146182),(1526,123709622460623),(1528,774704907479539853),(1531,138554707345588),(1533,12765561280206010277917),(1534,1657452763560935472),(1535,972895730905047175),(1536,968387729405624455),(1537,309519165923712737481087778833),(1538,114859759342597481028821024),(1539,8929264586899236511901),(1540,37781330205425513064038426),(1541,1824007878944710662),(1542,123709890822301),(1543,1013428677374443677),(1544,8966158069548157419667),(1545,106115557032093),(1546,309514329630138468605683425297),(1548,113811198722191),(1549,932356186829086859),(1550,981904030141407378),(1551,34457448275268036261675048),(1554,1589821252104241226),(1555,29319845736440270149992480),(1556,1013430876330262673),(1557,8634058098081557733406),(1558,1049465169229701254),(1561,106115557187752),(1563,94905289007702009469853725),(1565,1008893188419747873),(1566,968388282986668167),(1567,1360178899908419598),(1568,8080651300866537078923),(1569,1657454962584191024),(1570,972895730300936330),(1572,986406526565638286),(1573,9298140883638609731611),(1575,130304208887976),(1576,8633913992245169840270),(1578,8523382168583599734931),(1580,127005875363990),(1581,4888632711090444258377875238084747),(1582,43223045924703183296651290),(1585,11806208973588706598929),(1586,968391031765778567),(1587,968376734960574611),(1588,1040455773166624934),(1589,716158662213771398),(1590,69823804979453883109982342),(1591,576949579437753854169768378502),(1592,164380478373928),(1593,72543814313632103021019278),(1595,1044962121573064870),(1596,8855486620552029077654),(1598,8043618171438351753274),(1599,599232499111764944048062873743),(1600,127008760782983),(1601,117659959222411),(1602,824246153319137418),(1603,100616455315594),(1604,1089999768187879590),(1605,9298244509316563935374),(1606,132506655146150),(1609,1013431426220679325),(1610,7932924208295196278922),(1612,100617059221639),(1614,14832828629),(1615,1035947225669755014),(1616,132506990543049),(1617,126456722808896),(1619,927828394320977935),(1620,126457663111246),(1621,8633895931661332865078),(1622,13577312602188029493265),(1623,12802864628353636720666),(1624,9298212957725321977899),(1625,1753143),(1626,1753270),(1628,1753191),(1629,1884374),(1630,138544975421531),(1631,138553095626845),(1632,1884215),(1633,1884342),(1636,12987070831177165439005),(1638,131956832125040),(1639,138553901629564),(1643,7600923336362504347663),(1645,12802864578875546091543),(1646,309519165923762285324668370958),(1647,1094503917571063974),(1648,995415378779332754),(1649,70729023460508926341406892),(1651,1135026963334570077),(1652,1085495068646342832),(1654,1099005317906890951),(1655,8486484144393913065499),(1656,12322906976431257542726),(1657,12322906976431257542670),(1658,968361891486474387),(1659,73450730012249808406995078),(1661,968370137823658119),(1663,7932816108707785031814),(1664,4543804502870635784723267415310476),(1666,968383331963191431),(1667,510083890325488161882828259462),(1668,127005875372078),(1669,128648968003659),(1670,7121262966002171576466),(1672,13319008618069786681350),(1673,127008760971369),(1675,9298172442926029996188),(1677,7969961829223346978962),(1679,123709286916241),(1681,127005875372207),(1683,132503232192687),(1684,1062978720112394410),(1689,132506990731440),(1690,1085491220020134100),(1692,37782879876059936313434141),(1693,12765628834750780792858),(1696,599232500292505204447992463560),(1697,13355929156955920621615),(1698,9298140884736309698590),(1699,1094503917571219657),(1700,127008761045161),(1701,8043694749126906568850),(1702,1013423729169260689),(1704,4746653366473757432139193024839814),(1705,118761685573767),(1706,134704335896755),(1707,70428415436174596618125454),(1708,1080981022584717456),(1711,1085494516071702694),(1714,8597218685024632193230),(1716,96768768655499),(1719,12987070831177367224352),(1720,7932942225441410891910),(1721,4746653365566915461945481910894726),(1722,1135039612953428137),(1723,14497161415),(1724,752189109372567687),(1725,842269899086880907),(1726,1900633),(1727,8855364996965891448886),(1728,118211191832757),(1729,1013428127618662560),(1730,12987016787981637378080),(1731,128106460790951),(1732,7018337715373481954060030478090332),(1735,9298086833846011830353),(1736,8744810635517526139046),(1738,37783101309053013278023709),(1739,8486470661086043488339),(1743,599232500292500697545736077446),(1744,12282093703),(1746,11843372707404541820988),(1747,599235522865317664702025842832),(1748,824246703410618515),(1750,1094475325906346131),(1751,70730646913613845308473515),(1752,139103791579304),(1753,1099010262756090006),(1755,100616052662419),(1756,720663362090942603),(1758,76170370064718250629636177),(1759,130872714015405558066536474),(1760,106115020087453),(1761,824254949747736714),(1762,15570804917),(1765,127555631227030),(1767,932345739924988042),(1768,824246153319178382),(1771,1099002567986659442),(1773,1058442681200779430),(1774,73450730016758360065032392),(1775,62871780364736984255660168),(1776,1013431426757615773),(1777,963879732268687506),(1779,1135041812513841332),(1781,309520072249192106574746091552),(1782,1040455768535589002),(1783,76171255940843682668413128),(1785,309519165923789313519502458912),(1790,1837521980254511180),(1794,16242229462),(1795,1712329),(1798,6899906541816393212043),(1800,1089973376687399081),(1803,127005875388591),(1806,138554707337385),(1807,1040449723704926367),(1808,8523368657784717525126),(1810,126458467868762),(1812,15436529779),(1813,1491059),(1814,1982646),(1815,711654509138894875),(1816,86446239720617418101612566),(1820,869293695404581009),(1825,85768014356507),(1826,1085495067438088337),(1828,1094495120404390089),(1829,279803768724178316658479456278),(1830,11806425149670160719904),(1831,197919140020263),(1833,23878056036510077672480790),(1834,7895918111459421577231),(1836,10551893412126692392977),(1837,10551830369978246414353),(1838,8523364149786708156550),(1840,86441553675605619815735313),(1841,1013416029702013070),(1842,8523368657784717566090),(1843,837770148085809267),(1844,1040445877024596103),(1845,111234162421339913628229664),(1846,12766061180315008196639),(1847,788217906391629969),(1848,106390084321065885076029457),(1849,932341891634380939),(1850,11585118260681968443421),(1852,1085487920612253835),(1853,16376537319),(1855,76171219020335037667475627),(1857,599232500034174211926862971030),(1858,24181431311140196295327761),(1859,63145348290970494991996903881989120026),(1860,34457669766817254902169618),(1862,14020088509750529499165),(1864,1013428677642551441),(1865,106114147680413),(1866,5111761502069282085085689812615227),(1867,1013430876934668495),(1868,12765583798204147130397),(1869,264946674421302480245042307086),(1870,86742825904327642453377050),(1872,123709018439840),(1873,1013431426086076573),(1875,123709018079389),(1877,1139545412074086607),(1879,118210050842771),(1880,8080610766818475344011),(1881,1085491220019667089),(1883,1139534415279677585),(1884,14508844018487257410486286),(1885,10588994084000791658528),(1886,1085468127255666827),(1887,11585037196439035723823),(1888,133605092679827),(1889,6368958884011645846577117779017768),(1890,131956831314032),(1893,1139542662556590248),(1894,14351832623166603354135),(1895,86441553765684210439553055),(1896,96722588789153246367678496),(1898,14206428078128464511811598),(1899,96768164479022),(1901,932341341543014539),(1902,57491484122092335728539755907505143818),(1904,132506654843053),(1905,1089998115900416169),(1906,118759538204838),(1907,14942272553111431372815),(1910,132505044066449),(1912,10551893420373096783894),(1913,23878683284360327426474001),(1914,7600923328665922953231),(1915,34155991763780352463994912),(1916,104576695564622343550132250),(1917,9298140877039728304144),(1918,8265136755452319170704),(1923,309514329630133965006056054801),(1925,8043708243427744768027),(1927,15975704609030874193934),(1928,1059696320886729280101571313679),(1929,1914091971288039472),(1930,1040450275608486038),(1931,792357796324418850233786949664),(1932,981886983952621703),(1933,264946673867810079443064709137),(1934,37782510941182860168790047),(1935,240186966941090537341242687500),(1936,35365286554300854936633396),(1937,111225787599529898595065903),(1938,16309354677),(1939,118209782390931),(1940,1139543212379734221),(1941,7932924206644854997131),(1942,10551803340134145040398),(1943,9262120979),(1944,5801348568476083368658189708288032),(1945,7600896314764337471503),(1947,747786513489713412628992614414),(1948,8855491099955487432747),(1949,41875550224941885146564326238527291406),(1950,708177872841491411418101317646),(1951,139103322120399),(1954,599232500034115663481835536518),(1955,1085484072322023622),(1957,15200626076826045120544),(1958,12322785372643577421855),(1959,86867928686625),(1960,1982551),(1961,1982678),(1962,86871888371745),(1963,15791237168294584082458),(1964,1013397337870090382),(1965,11585361481450796834863),(1966,113252852031503),(1967,86445796998760756905631776),(1969,106114214764689),(1970,127557778858135),(1971,131955220553809),(1973,126458468679770),(1974,138553901891708),(1975,1884247),(1976,8043708236831480209423),(1977,9298240005716868702286),(1979,940910601039015841510602686524),(1980,106114483200145),(1982,8929206034605582499975),(1984,117658348609675),(1985,1139543212379799765),(1987,133605764030677),(1988,1085481873164558512),(1989,138553901154419),(1992,96768432914478),(1994,127557510316211),(1995,93468018221102),(1996,7600761188634916790331),(1998,132506654998701),(1999,708167595791243854139286085654),(2000,8523373161384681005198),(2001,132506655056079),(2002,1080978823360118928),(2003,8117553796212875042955),(2005,8523368657783106977930),(2006,9298244509318174482601),(2007,477882638265465842423747510304),(2008,69521167655635011272597638),(2010,13577312604388730609711),(2011,38884381549102805915778324874065657998),(2012,309519165923708233881460408337),(2013,37783101309046414865981457),(2014,85771571175457),(2015,1990746),(2018,7932942212797027139718),(2019,16309223637),(2020,8892371099301304778958),(2021,76171219020334487576166574),(2022,1135009371148263485),(2024,1013430876934512799),(2025,69520134529876093897367686),(2027,972895731106586825),(2028,716158662750683281),(2029,1085496718316142765),(2030,932332544376094855),(2031,968387730009702535),(2032,41875550106098430973608688668591390752),(2033,1040432130646196270),(2034,16309223635),(2035,131945757810735),(2037,856730678146176996341057290266),(2038,96718677764131256539545629),(2039,126456320933946),(2040,8634058125027579117706),(2041,1040455772025577647),(2042,8855301943827094438029),(2043,1085494518890487981),(2044,72543814259587258091184289),(2046,132503030800430),(2049,1558330689396105298),(2050,93469629595694),(2051,8707854109071897878667),(2052,1013430876665798801),(2053,1044962122311065646),(2055,8486515702034012422344),(2056,27506087995559712257204238),(2057,4564076983260720467581598351704078),(2058,139102718099656),(2060,1008911880117420065),(2062,139104395919438),(2063,13577312604387119996945),(2065,1753203),(2067,15503990985),(2069,1982694),(2071,9298212941231439978587),(2072,8855419042361449373723),(2073,11142342363015744405542),(2077,1013430875927601309),(2078,14508844000472858901004305),(2084,7464550728467797809687260811755567),(2087,1103514964244193426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c1ac83b91729 0x91412486790aa2 0x34d42f5862883cf 0x1e8a0f3c55103ce) (w 0x241c1da867f161e 0x79c28d864b0a46 0x84433786408423 0x38bc3db41e783ce)) (q (w 0x84621b88090236 0x8f63dd8333102d 0x32d2124c20d1061 0xc4716428b8062) (w 0xe6e217901e8547 0x35ba21bc27d0bc9 0x134710443b89a2 0x121e44c8905083e))) (q (q (w 0x3ae2a180eb0a81 0x1bac393836b06d2 0xccc35788730d4e 0x129e32a80568943) (w 0x2922254c00719ed 0x2ed225ccd3307fa 0xbfc3fb44f58702 0x1b4c0188e7504b6)) (q (w 0x1abc358881d11ee 0x9fc03a8f2d0306 0x216c42b87c10fb2 0x21b20c1c0ad1876) (w 0x21cc21c87271992 0x1d408c8f2d14aa 0x3b3434b451b8f2e 0xcc02d825b02d6)))) (q (q (q (w 0x3c7c52a8917114e 0x1d439885c50b86 0x1f2c29a827f172e 0x146c3e382d70f66) (w 0xce0568c3b0306 0x125c21983a70b8d 0x2adc3348543040a 0x14444c6831d0d36)) (q (w 0x1da447b81190676 0x3cb443987270d5e 0xeac2e4405b80ea 0x179c45f82390a1a) (w 0x10e413f8a350d36 0x1b4c393805b10da 0x1ac443988f71306 0x1d408c8f2d0d5e))) (q (q (w 0x48434a405b8f2e 0x5a4058800d002a 0x229c34e825b02d6 0x3603a827f122e) (w 0x1ee42c580311509 0x393c0fa893f036a 0xeac33183cf0e72 0x1d5c34d85e70bca)) (q (w 0x9fc03a800d0e62 0x1f1c16b87b30f96 0x30ec0c1803300b6 0x1d1c2f3400d815a) (w 0x7ca00ac3ab075a 0x61c0c440338ada 0x2c67d6887680b7 0x1e7a0c1c20d118d))))) (q (q (q (q (w 0x6463ca87a70322 0x26ea0dacc0d13f5 0x27c3cc41f594c6 0x34cc0fb82bc840b) (w 0x11c41c54239991a 0x13ac009803508da 0x23bc679840d1a76 0x1e7a009c3c71286)) (q (w 0x27045b740358e0a 0x278216bc03102fe 0x3f721d6c8230c42 0x1d401d43cf820a) (w 0xd0c3e1440d84f6 0x195c7a9443390c6 0xd601a879688e3 0x29da24bc75f1155))) (q (q (w 0x1e721fac3fb07ea 0x16345e3450d88e2 0x3d4a290c7ad0a37 0x19642b245238caa) (w 0x3df229aca930caa 0x7740028a2d0c2e 0x119404684208a7f 0x139c1c083e10ed6)) (q (w 0x2f1c2c98397000a 0x23628d85350a7e 0x21cc3b98a471e61 0x269c29086eb1962) (w 0x192c0af832d06d6 0x1e6416380f30fd2 0x2a4c2ad8db30616 0x14fc2388f19010e)))) (q (q (q (w 0x5fc1fa84e30a6a 0x16fc018895f0352 0x18fc00380050a36 0xf0c4c580711cd2) (w 0x27f45f68a7707f2 0xe5c0ee8cdf011a 0x2fb44c5801f178e 0xe5c0ee8cdf011a)) (q (w 0xc1c3068644811b 0x3d440468a9303ba 0x23629a853f0f46 0x21d443d41dd9976) (w 0x137c5ff447196a6 0x7c4d644e783ba 0x293c27787968a37 0xc2c0ad82b5130a))) (q (q (w 0x195c4e38f1901e6 0x1e645e485610c96 0xf445d783f905ae 0x27c01081af0786) (w 0x119c5018071013a 0x30f453b8b4309c2 0xe544fc8c651802 0x1c0ee8bff0216)) (q (w 0x86273808d0062 0x8421e8b4317fd 0x2343d4402183ba 0xc2454d8f94813f) (w 0x42c4fc84e1061a 0x126432b87a317fe 0x27c010808d0c6e 0x2360858c008043)))))) (q (q (q (q (q (w 0x2cda04fc2070fb9 0x9f45e1415b800a 0x1404c8fd2840f 0x854147826885af) (w 0x26842ab421583ae 0x1845cd805484d3 0xe560448a6307aa 0x27d21fcc1791155)) (q (w 0x2140ba44e78376 0x304400544ef825e 0x148604e8097133a 0x14d62118a810961) (w 0x6fa29fc64b0f61 0xa9c150854f92a2 0x2c2150c6350f5e 0x35bc77a818f1b82))) (q (q (w 0x1d0c48b88dd117e 0x8340c185a90e8a 0xa8413884d10812 0x2d943d340b18ab6) (w 0x134414c879f0926 0x9c431d87a309be 0x5443a5881c8ab3 0x15643cc81830162)) (q (w 0x102431a87af0cae 0x9c431d87a309be 0x6c2058c2a109d2 0xa640be817b11fe) (w 0x3f2c5e88029143e 0xa84058857b0af2 0x1e8c26f84090b1a 0x167c3d882f50c76)))) (q (q (q (w 0x2c631a87af0c96 0xa867d68f2510ed 0x1ebc32980b10f55 0x18d43d78fbf0c6a) (w 0x15665d68b428163 0x1e8405884b91685 0x2c631d87a30ab2 0xe0c1d8860b1621)) (q (w 0x2c45a543b192ce 0xe0c5bf83b08163 0x2d0c55e8a95129e 0x20821d8c58d0972) (w 0x20c18187a50a9a 0x2dbc32a87970f42 0xa843cc86350f5e 0x156426f82710abe))) (q (q (w 0xec45a5858d0c96 0x1e8c31a87af0162 0x1c042bd40b18c76 0xec42c680b10543) (w 0x18ec3d186350f5e 0xa3c2a740b185ea 0x1e8c1d880b1052a 0x2c631a87af0c76)) (q (w 0xe0a14ac3351d39 0x351c4f7430387e6 0xe4c20d84870eca 0x137c2ab454d80ae) (w 0x2c60588cc08a9f 0x3772164c4850591 0x29ea2acc37f09b6 0x140442945639fae))))) (q (q (q (q (w 0x2c0808a5c8ad7 0x25c0508ac50c22 0x162e1c9889f013a 0xac20384410bad) (w 0x267404280411686 0x192c32a844d0406 0x1efa220c17309be 0xcec20787c5078e)) (q (w 0x250c1198add16b6 0x150439487690e4e 0x16a42d24599930a 0x1e43c6459b841a) (w 0x167e7b8859b1062 0x1696432835b0f19 0x16947d7859b1099 0x339a2cdc6430b06))) (q (q (w 0x165457f859b032e 0x28bc11981c10afe 0x245c18987990b3e 0x1c9c3b989430e62) (w 0x166e26884b10a8a 0x175c2b9900704dd 0x74435c81bd1e4a 0x18140058b430b36)) (q (w 0x40408384c50ab6 0xc4c32a844d0882 0x2c401586530c96 0x330426d858b09be) (w 0x18ec3d186350f5e 0xf7c2bc41d185ea 0x179c79c831c87bf 0x9bc138832d0f32)))) (q (q (q (w 0x16542b983bb06e6 0x260c32183130b06 0x108c398872b0d22 0x245408b804f0a82) (w 0x28640308179130a 0x2c0e88b430336 0x138426f84d10c0a 0x162c2208101020e)) (q (w 0x2c4660865309b6 0xbd431d87a30626 0x18d43d786550c96 0x213438487c680c3) (w 0x1a444c182d910da 0x12c42a287310e56 0xb4413882971b82 0x160c2ca82b51a1a))) (q (q (w 0x1842bc81df07be 0x2c4189864b0caa 0x162c32984df09a2 0x18d43d78cc109b6) (w 0x40408384c50986 0x18617a863b0f46 0x5ec097812d1bd9 0x18620e8c19702ee)) (q (w 0x1240a3848501ca 0x3dda14bc17702f6 0x1c411984111f32 0xe1416880e502fa) (w 0x18ec3d184cf0c32 0xc4c31a87af05ea 0x2a168c9850162 0x32045d083bb925e))))))) (q (q (q (q (q (q (w 0x1ae40ef417182e2 0x5c40be8acd028e 0x13042bc85810b2a 0x19540e88297090a) (w 0x250c3b482d082e3 0x137c2a287270e52 0x5c432581d10caa 0x134432984db0b16)) (q (w 0x1e8c1898cc100c2 0x18d43d782f50c76 0x74414b819b0962 0x162c32a84df0626) (w 0x330403080b109b6 0x18ec3d186350f5e 0x16f43e2417185ea 0x199456e833b0f8e))) (q (q (w 0x1c40be81171fd6 0x12c447787690b32 0x15040cd87270e52 0x74618989850d3e) (w 0x175c20380b70055 0xddc101835702a6 0x65c0bb817b06e6 0x5c430d862303a2)) (q (w 0x195402b8b4309be 0x18405884d10ca6 0x1e8c66084db0b16 0x18d43d782f50c76) (w 0x80c5f88406816f 0x51c028840682e3 0x1be0b8817d00de 0xac037864b0bad)))) (q (q (q (w 0x370416482970336 0x15c05b81bd0c4e 0x2c418986551686 0x136c2c5865309be) (w 0x18d43d780611982 0x1be17a863b0f46 0x2de2b88611099d 0x1e642cf8d430415)) (q (w 0x250c18985bb1b22 0x181432141718ee6 0x3304030806f016e 0x18ec3d186350f5e) (w 0x1e94721831a80c3 0x1bcc348836905ee 0x3a542a089690e62 0x192c037c0b1130a))) (q (q (w 0x18ec3d184df09a2 0x18d43d7855f00c2 0x14847d040b79982 0x167c2078f3683a3) (w 0x82e3cc83c30c42 0xd7c11f89c900aa 0x8fe18980f302be 0x401c203826b0415)) (q (w 0x6ec0de85d70566 0x245c4a18773047e 0x5cc2a287310e4e 0x286406b802b0962) (w 0x2c032812f0c96 0x2c418981070202 0x156c03084df09a2 0x195402b80b70abe))))) (q (q (q (q (w 0x330426d81d11686 0x18d43d7863b0f46 0x101c0b887268417 0xac25882030a8a) (w 0x24bc50c817d055e 0x15dc0058065025e 0x184426783850732 0x137c26880b10c96)) (q (w 0x2dc2af855b00c2 0x7445a1865500ae 0x18ec3d18cc109b6 0xae10586350f5e) (w 0x28bc45f82f90db9 0x1bcc48b87730b3e 0x18842a287310e4e 0x5c605883130962))) (q (q (w 0x5c2101c19509dd 0x24bc3cc82030c96 0x18426f84d1025e 0x195405b855f0ab6) (w 0x1e8c66084db03a2 0x82c31a87af0c76 0x13447ec81708407 0x157c2ad806109be)) (q (w 0x74432a80b7025a 0x82c0158cc109b6 0x18d43d7863b0f46 0x2de31a87af0c96) (w 0x12c42a282570e4d 0x1e644d88071011e 0x133c1c28577016e 0x82c101802b090a)))) (q (q (q (w 0x18d43d7855f03a2 0x134466080b10626 0x18ec3d184db09be 0x2de60187748057) (w 0x2c43d687b10f56 0x1954678881a82e3 0x1ba101c821102e 0x13440be8c49025a)) (q (w 0x192c329806109be 0x1214660810114ba 0x18d43d7863b0f46 0x250c0b882028417) (w 0x23c25885450e4e 0x192c52e83850416 0x121408084cf0ca6 0x330405886350f5e))) (q (q (w 0x18ec3d184df09a2 0xc542d1420380c2 0x206c2de83c714be 0x208c4138821102e) (w 0x1c9c477877302e2 0x330405884b10a8a 0x8fe0508fa08417 0x192c0378c6b0415)) (q (w 0x80c32a823f0ca6 0x330431a87af03b6 0x1e8c26d84df09a2 0x76e01580610c76) (w 0x77c50f89990015 0x1bc0ca8a190e92 0x1e8c26f84d11982 0xac03082f50c76)))))) (q (q (q (q (q (w 0x2b14325865303b6 0x330432a84db03b6 0x1e8c31a87af0056 0x2082037c2f50c76) (w 0x194c0b88827075a 0x12c42a2872b1306 0x1e64562864b00de 0x1ebc030802b03b6)) (q (w 0x134466080b10c6a 0x18ec3d184db09be 0x1e8c26f87a705ea 0xe4c1f9402b8c76) (w 0x1be1c9830280c3 0x1ba0b8c1971b71 0x9ba0edcaaf08ee 0x6fc32482170aea))) (q (q (w 0x352426486450c4e 0x2ccc0058fe5012a 0x1e8c31a87af1766 0x77e0158cc10c76) (w 0x1322101c2890ee9 0x77c308860519da 0x18d43d7802b1982 0x17a0efc63b0f46)) (q (w 0x259202fc0850336 0x6646d4420b843a 0x95e0ce8e6e847f 0x5ec0be81971599) (w 0x2f542a1426b820e 0x68e0d182ee84df 0x1d2450c8cf50015 0x9fc493869a852f)))) (q (q (q (w 0x9ae04e826a8593 0x2c9c28c88e50a2d 0xbb402e82d485a3 0x2a0c32281e101d2) (w 0x4bc49142ed9696 0x9400f821e85df 0x10840298ff0843f 0xbe62c68e7e85ef)) (q (w 0x2a181c1d916b9 0x1c6452f431598aa 0x105c2bc43ad96aa 0x349a1efca490b1a) (w 0xb1e70b8d23058e 0x5e220bcee106bd 0x47c3dc415982b2 0x98e13187988883))) (q (q (w 0x11363cc815b0015 0x1dd2277c7050f2d 0x26c43cc45198346 0x34d423b85628a43) (w 0xef22adc9d10aa2 0x156c24c43bd86fe 0x2a922adc7a909be 0x156e26f855b169a)) (q (w 0x25c0d4863908d5 0x6a414c80a28ae3 0x2cc2b8800b1766 0xe0c29b8b61083a) (w 0x274460688d90f52 0x137c44c8b4d07de 0x274464e855b088e 0x1ea424c84df0ab6))))) (q (q (q (q (w 0x156e1c984868a6f 0x14de26f8b4b0a6d 0x14da2b8c2b51c2d 0x15d681585738c96) (w 0x34d22bbc64f0a6d 0x14dc59589071f06 0x15cc2bb857509be 0xc0e1818faa8a6f)) (q (w 0x242431784ad1b4d 0x132c26685370016 0x424461893109be 0x2ea424c45738f36) (w 0x24c418187a90ae6 0xc0e26f879b0212 0xc0c2b9c6570575 0x330c25684cc8607))) (q (q (w 0x2c59987a90932 0x12b64ce84df0272 0x15d63418eaf0015 0x1c0538bcd1981) (w 0x12b40be85750f36 0x137c181899d015a 0x137c256817d0396 0x1d247e244ad933a)) (q (w 0x12b62568775033a 0x18d43d784a70aa5 0x5dc04b81090f36 0x12b409e84df02f2) (w 0x1d344f0853e8aeb 0x2cfc3d7894300b2 0x1e7c13e879b0c6a 0x2cfa02cc7a1085e)))) (q (q (q (w 0x1642bbcf0f0e1e 0x5cc04b87a1085e 0x4f43cf827d00e2 0x35c42b9879a80b3) (w 0x15d40cc879500b2 0x1409e8a1b0eea 0x137c1818799095a 0x14fa02cc5370f5a)) (q (w 0x9f432987ab0306 0x77c3d784ad8f32 0x1e7c29b87ad0c6a 0x15d63cd80590f3a) (w 0x15d22c5ce490a2d 0x36543d8457594e6 0x194c32587a10f56 0x1e7429b87ad13ca))) (q (q (w 0x12b445987950f4a 0x13c09786350f5e 0x1e6c2ba813f00a2 0x1402c879d0f3e) (w 0x1eaa256c5370f5a 0x108c39985a10c9a 0x13ec28487b10aa2 0x26dc47784f117f6)) (q (w 0xa2463183330dd6 0x5fc23387a50f2a 0x45c09f812f0eea 0x231445e817b0996) (w 0x1e743cf84ad0212 0x14dc3d6800900b2 0x4242bb44ad89be 0x15de32a82ba8aeb)))))))) (q (q (q (q (q (q (q (w 0x1eac2ccc6530575 0x1e6c2bb87a51d36 0x1e643f4842f0aea 0x25402487750f42) (w 0x12b40388085012e 0x1e7c29b87ad09be 0x29a256c0590f3a 0x3a0c0bb8e65033a)) (q (w 0x1e6c34184cd0996 0x16426f87af0c6a 0x15d612884ad133a 0x2cfa0e5cbb30395) (w 0x1e5463186eb1286 0x1dd43d08199085e 0x1e6412b893302ee 0x1eb426f81cb0aea))) (q (q (w 0x1643ce879f0a6e 0x5f40e5c4ad133a 0x1e7c29b87ad0512 0x72a2bac4ad133a) (w 0x6743cc817504fa 0x1eb42ba87751186 0x12b44ce879f0a6e 0x2ccc53a902a82eb)) (q (w 0x132c073800b028e 0x12b44ce817b0332 0x72e0ba84df00b2 0x72c2bac68313b9) (w 0x137c256899d02ea 0x22ac603855282eb 0x72e0ba84df02fe 0x3c01b82bf0005)))) (q (q (q (w 0x3cb473a8003863a 0x2b02007c11914b2 0x15441448423140a 0x1e540d18c070eea) (w 0x1bac43986df001e 0x12d43d883351da2 0x1e7c29b87ad09be 0x18d43cd81750f2e)) (q (w 0x1ebc31887a90396 0x137c50285e6801f 0x1e7c29b87ad0512 0x1d5c2068d08806f) (w 0x1dd42a88423006e 0x1e5c3cf81a30a56 0x6fc0f381cb02ea 0xde26f8a8b17c2))) (q (q (w 0x296479680030635 0x3b4437588730dbe 0xdc3ca83330232 0x1e6c3d481cb001e) (w 0x1eb425a86350c62 0x5d43cb879f0a6e 0x1462001c79d0f5e 0x5d44558797030e)) (q (w 0xfec2a6400f8f3e 0x3f1c2c983830a2e 0x137c32440378c92 0x2b0468f8202830f) (w 0x108c0c385831f8e 0x192c3d880370aa2 0xc007879d0f3e 0xde26f85370f5a))))) (q (q (q (q (w 0x119c54084fb1235 0x1dd407a84490996 0x1e5c3d28e6110f6 0x137c007879d02ea) (w 0xc32a88ef10e6 0x2d5449287b0830f 0x1e7c13e81870dd6 0x1eb4001800f0f3a)) (q (w 0x2a720c3c4df0a6e 0x13ec29f81cb866a 0x137c3b38f871d2e 0x79e001879d0f3e) (w 0x2643d28e6d0839 0x22645d4800b0caa 0x3a5c0a28cc309f6 0x1e740ba87971f0e))) (q (q (w 0x1e6401b84df0006 0xde0f388ef030e 0x1ec42118d1f016d 0x1eac253864b0aa2) (w 0x1e7c7c380370ca6 0x14dc3d6800f0f3a 0x195c001c00309be 0xde22d8aae801f)) (q (w 0x1d0405bc65b0f55 0x137c59580370f42 0x13ec00185370f5a 0x3c3d8902b0f4a) (w 0x43410f8798806f 0x275c7688fed0f56 0x1abc43987690dd6 0x132407a80e302ce)))) (q (q (q (w 0x12643d48391099a 0x147428b87951156 0x1eb426f800f006e 0x5d43cb879f0a6e) (w 0xde3d884fb0006 0x1bb43b489d7016d 0x13ec3d68e2d1da2 0x1474455902b0f62)) (q (w 0xc0ba879f0a6e 0x14946bb8b0e816f 0x1e9408d8795181a 0x5d43cb84df016e) (w 0x40aa01bc00f006e 0xd0c3ca800f180e 0x19443cf87b1006e 0x194400140378006))) (q (q (w 0x1e640ec805c816f 0xa244f08757081a 0x9f41058798830f 0x11e41a1800b0e66) (w 0x68c68f80b50f2a 0x1eac2de81870eea 0x1ea43cd8b470cb6 0x5fc00784990576)) (q (w 0x1e7c2a885530846 0x1eb400181750f2e 0xdc05b87b10a6e 0xaa43d2400389be) (w 0x195c1518002801f 0x2d62c58056806f 0x2de03b8af71cb1 0x2524264890b001d)))))) (q (q (q (q (q (w 0x2ad44a986af070a 0x1ec43ba87970232 0x5fc0d3819f0f2a 0x2d42a98aef0c96) (w 0xdc3ce800309be 0x3e92007c4230f42 0x3c15d403787f6 0x3e00180310f36)) (q (w 0x3c2a884a70575 0xc018879b09be 0x137c2ad8cc2801f 0x2d600780030062) (w 0xaea08cc2a50005 0x51408c8aaf08ee 0x1e6c26f800f016a 0x1eba007c0030062))) (q (q (w 0x13fc35940b599be 0xa5c659411989fa 0x3d3c0bf88b70f36 0x124c3d383630322) (w 0xd5c1a9852882eb 0x64632c8c88830f 0x79e01885770f35 0x14fa101c1750f3e)) (q (w 0x2c43d6842b05e6 0x1c7447789830ece 0x194c3d087ab1a76 0x1e6c15182a513ca) (w 0x1e9c3d285030062 0x4f43ce811710d6 0x1d24005808502f2 0x194c6858a448417)))) (q (q (q (w 0x18d405887af0f5a 0xc43cd857509a2 0x1e8403887950a06 0x1e740bd81770122) (w 0x82c0048c670202 0x1e7c0bf87951eaa 0x80c3d287a702ea 0x87e7b18e928417)) (q (w 0x3a9a151c70f0821 0x1e8a154c52508a6 0x111c20e42bb801e 0xd4e07d82ba857f) (w 0x1eba1b1c64f0f49 0x3e7423943918952 0x11ce0ba879e88b7 0x5fc7aa821f0bbd))) (q (q (w 0x3a5440144938a72 0x4a419a831a8933 0x12a61478dda894f 0x3e9a256c64f130d) (w 0x244228cc3d90a3e 0x217428c87c30406 0x193c4068863095a 0x108c22284750cba)) (q (w 0x214c33e841d10e2 0xf6404480051a9a 0x2172256ce7910be 0x203442f85470cb2) (w 0x149632788630cba 0x1494429844913d1 0x224002867d1cf2 0x12b6256879907b2))))) (q (q (q (q (w 0x1eba292cb7d1065 0x17dc16a44818902 0x14a631387ae85ab 0x1eba295c6530f5d) (w 0x17dc2b245378abe 0x153630687ae8a7f 0x1eba2afc6110f5d 0x18143d745658c26)) (q (w 0x12362fb848c8aeb 0x1eba2c5c6230f5d 0x11ec3d7447788ee 0x11fe23f87ae88f7) (w 0x123a245c5f70915 0x12143d7448f8bee 0x166e30787ae890b 0x197a2cfc6070f5d))) (q (q (w 0x18943d745a38bee 0xb3e16787ae8b4b 0x2c3a2d4c5f71031 0x2b7c3d745ab8bee) (w 0x16d656987ae8b67 0x1eba2dcc5f71651 0x2db43d745c39752 0x4462fb81108b8b)) (q (w 0x278a1e0c3c10f5d 0x17dc5b145c78bee 0x172e2fb8c7e8b93 0x1eba2e7c5f71c39) (w 0x17dc70245e1924a 0x17d62fb88348bdf 0x3842095c12b0f5d 0x17dc5cc45fd8bee)))) (q (q (q (w 0x181e7c387ae8c0b 0x23aa304c5f71e89 0x17dc7be460b8bee 0x183e2fb8d9e8c1b) (w 0x1eba308c5f71dc5 0x2ecc3d7405780ae 0x185e2fb8dee8c27 0x379a30cc5f71a81)) (q (w 0x3c943d746238bee 0x189e4a887ae8c4b 0x4d2314c5f717ed 0x8ec3d741358bee) (w 0x18be2fb8bc88477 0x413a31cc5f70ec1 0x271c3d7464b8bee 0x5be0b787ae8ca7))) (q (q (w 0x1eba32acec10f5d 0x76c3d741d183a2 0xbb62fb82ec83b7 0x1eba32bca230f5d) (w 0x15643d743b18762 0x197e6d687ae8ab3 0x642163c2c70f5d 0x116c3d741918bee)) (q (w 0x212c106903288b7 0x20822fbc809109a 0x206c3e888031532 0xca401481148cdf) (w 0x1232194c107000e 0x26c1944671966a 0xa646ba8c328653 0x19de32889350cb6))))))) (q (q (q (q (q (q (w 0xca449982d71335 0x19fe4918fc485af 0x137c37e8fa50aad 0x19fa346c19f04ae) (w 0xe94678467f8652 0x1c9c53489430026 0x1fec40085430b7a 0x1fdc3f887f50ffa)) (q (w 0x196c01886310c6a 0x12c40cb865d130a 0x19dc328868d0336 0x4e1a5867f02fe) (w 0x1bc4c08b8b0d71 0x2c4c2e783930016 0x398c080853f0336 0x24cc1a588db05ae))) (q (q (w 0x19dc32880130142 0x4e32d80310652 0xb5e09c832914f1 0x3abc3cd40138026) (w 0x19de19485730016 0x1da456389d70ff9 0x1fdc1b585010dda 0x1fbc3fd87f51002)) (q (w 0x196c491817f0ae6 0xca410e80951166 0xb5c79580130ca2 0x19dc6bd82710cba) (w 0x1fc202cc01300b2 0x139c3be8c5b00e6 0xd0c28087b51432 0x1fec3fa88010fee)))) (q (q (q (w 0x24c400983130fde 0x194432e892302fe 0xca404a88b31af6 0xb4c1a5865b0a7e) (w 0xb5c7958059065a 0xc0c33b821d0012 0x3a1a009c34b0c6a 0x16608f85090676)) (q (w 0x1cc2039c12f125d 0x24a42a082711b7e 0xc0e67d83ba85af 0x279400580531241) (w 0x3cac71543298142 0xd0e5a18a948677 0xa646b48c2d1329 0x313a14cc0050062))) (q (q (w 0x184418684c51dca 0x89429f81d91fe6 0xbe21ddc5af0486 0x175c17ccc8d04be) (w 0x90c11281850a7e 0x17a42bd44c58b5e 0x2d0c54845739b22 0x97c2c68a49152a)) (q (w 0x61429f85d10ae6 0x19b42d78243044a 0x19b4321425f898a 0x2f143fb4573898a) (w 0x17a631a87f10ff2 0x1344086892302fe 0x15cc6c385ab099e 0x142b385bb1502))))) (q (q (q (q (w 0x12341fe8673009e 0x193c12f85d90702 0x6140ec8009098a 0x408c2d78243044a) (w 0x5fc26885e88ae7 0x159c2dd837317c2 0x19cc540857b0cea 0xeec12f85d907fa)) (q (w 0x313c0028573163a 0x13140c2853f1a92 0x18462d78243044a 0x91c2f484d11a35) (w 0xeec54086110676 0x16ec2b9857b163a 0x140c285670a7e 0x90c1128045009e))) (q (q (w 0x12341fe86730cea 0x16bc12f85d90702 0x284c00484c50c9e 0x3f2a123c4c50cda) (w 0x175c10e81850a7e 0x90c2d782470ca2 0xbb450f8dca84bf 0x29ac2c68beb0c06)) (q (w 0xdf412f8a6b189e 0x194410e85db0bae 0x14fc1218005048e 0x89a123c1850b5e) (w 0x175c0c2853f05f2 0x16bc12382290ca2 0x158432942478486 0x64c17e425f8c4e)))) (q (q (q (w 0x281c3fb82710efa 0x1fcc80787ef1b22 0x1fc473d829903c6 0x12c00280b11002) (w 0x97c294837d0452 0xd2c1128387189e 0x1a242eb85db07fa 0x16bc12389370486)) (q (w 0x78e123834b0f3a 0x78c40480b10fe9 0xff41c38c4f04be 0x1a2411285db0bae) (w 0x16bc123834b126e 0x325471441e38486 0xe047a3837d073e 0xc941a58a7704ca))) (q (q (w 0x89c1fb841d0452 0x78c2ed843d1736 0x14fc17c82430b5e 0x2e6c11482270696) (w 0x90c2d785db087a 0x2794811422583c6 0x16c40258689044f 0x894328822903c6)) (q (w 0x1f0a123c5af0486 0x91c0c242658c62 0x8a2112c2250d12 0x175c1fe86511736) (w 0x90c0f182250bb2 0x5240ae41e38b5e 0x17dc3cc40d981b2 0x70401881d91036)))))) (q (q (q (q (q (w 0x89625e85e48293 0x1a22114c1bb1d95 0x10d437b4243a046 0x1ea43188688848f) (w 0x288431a8caa8533 0x18d434442ed8856 0x1ff417687f085f3 0xd8c34482ed85f2)) (q (w 0x2f7a17ec7a70c9a 0x1fba17ec2fd02fe 0x5d634481750c6a 0xbf40ba82ed0f4d) (w 0x16541c28a1f061a 0xa642bd858118d2 0x14fc268824309be 0x5d61b1864d0d12))) (q (q (w 0x90e1c183ff01ad 0x512122c24506bd 0xbb6264848708ee 0xba217ec0791d35) (w 0x2da192c2710b76 0x263a19dc8731286 0x39ca1ddc5830b1a 0x110440d43f7842e)) (q (w 0x174421e85f087fb 0x12360188e2a8883 0x393413e8f130ddd 0x13165628e28897b) (w 0x363c4a5862b10d9 0x13442a245298846 0x180c7e48b4c8ae7 0x3f344f588268af7)))) (q (q (q (w 0x16c63b381ca8b5f 0x32622ebc22f0425 0x25c44645d98216 0xe4c26182ec8bb7) (w 0x17a62dd85e285db 0x17de1a5865d091d 0x18e1c080631311 0x3d1a301cc250a85)) (q (w 0x10821dec3bd1146 0x84a308c0e31726 0x15b436185e30b7a 0x18ae5aa880d0d02) (w 0x218c694856d0bd1 0x8b431585e111f2 0x3ae4170802f03d2 0x393443e80a312e6))) (q (q (w 0x260c12889d5115a 0x5ac43986eb0d62 0x264516422d80e2 0x1e7c277822c8bc3) (w 0x1e645ff803101ea 0x3d1c3d68f470696 0x260c5fe8c76845b 0x3ae435881c11e72)) (q (w 0x2dbc211816b12e6 0x8b4176855b0a56 0x130c03880f50696 0xc42f087990c42) (w 0x8b67a387970c22 0x203432c820d0e7d 0x64402e82ed8c62 0x13be4b98eb90382))))) (q (q (q (q (w 0x5fc46081450aad 0x188411685ab09de 0x3d47a385e10f32 0x1e5c30884c30062) (w 0x38c200422d80e2 0x8b425184c317fe 0x13bc5c7846489df 0x1844116837f0702)) (q (w 0x200a116c41b0986 0x8b421044ef8f92 0x1786094871a845b 0x1cfc31888bf1019) (w 0x3ce401985e68bd3 0x11dc1c189bf0742 0x17453884230bd2 0xb84547903d0382))) (q (q (w 0x8dc3698983177e 0x396c3588699015e 0x2edc13d842300ea 0x404427740338eea) (w 0x207c1ec80751036 0x119c019800b0f02 0x2302019c3c30062 0x100403140af801e)) (q (w 0x200c1a585ab0c96 0x1e0440d80752022 0x38841ec83c308ce 0xfcc01880af0066) (w 0x3d40718797083e 0x18e11684c317fe 0x76e31c8a3903b5 0x7043ba827b2079)))) (q (q (q (w 0xcc710806303b6 0xfcc20f8031015e 0x1e5c2618bff045a 0x21ea019c0f501c6) (w 0x14c40b040638bc2 0x1a2423b83590ca6 0x1c844538e310c62 0x5120b0c031015e)) (q (w 0x2cb40af81af094a 0x13c4275821109f6 0x58440641db88ce 0x2bc233806303b6) (w 0x194c0df41618062 0x58440686311392 0x119c01880af00c6 0xd2c3258646815f))) (q (q (w 0x11c1f987a5015e 0x158420f8edb1aae 0xf6c029805112ca 0x130c5ff800b07b2) (w 0xf0c019879901c6 0x226c07a8797045a 0x8b42618bff01c6 0x128c26186448067)) (q (w 0xcc044841f088a 0x38c2618bff0016 0x38c010810e8067 0x11ec1c140338066) (w 0x146c1f9853f1472 0x2be00f8581138a 0x363c0800d1005 0x38c01984c71bc5))))))))) (q (q (q (q (q (q (q (q (w 0x16bc7e688028067 0x1e2477d8542821f 0x108c1e1860282c3 0x7c013851b0842) (w 0x2ae01980aa83b7 0xcc0718ab10219 0x76a116c0ab08ee 0x1a2430a8ccf0a02)) (q (w 0x8b42ef84670f4e 0x2ac2638025016a 0x76e0718033021a 0x19640ed80331c55) (w 0x8b66348e2883b7 0x2c6c7328a3900dd 0x8de26384c3090e 0xd66071803316b1))) (q (q (w 0x100601980e31701 0x14fc05583590459 0x330a0edc03303b6 0x11dc20082370066) (w 0x2aa019c0ab03b6 0x32d2019c033001e 0x2ae715814508ee 0x131c2ab8173083d)) (q (w 0x2ac28d8a1d0986 0x13cc67040ab8066 0x2ac08480e30aa2 0x122c49b41db8066) (w 0x76c60e849f045b 0xcc055810901c6 0xcc08487a28157 0x8de24f8a8683b7)))) (q (q (q (w 0xd662958659091d 0x36ba11bc2370289 0x9b613683f703b2 0x2482055c2370155) (w 0x122211bc0a104da 0x3fe4374422d845a 0x8dc116837f0702 0x8842fb8a0f02f2)) (q (w 0x2ac07180a10016 0x9b60198109020a 0x260c46e80a92091 0x209a200c6ef0de2) (w 0x208441188031222 0x160c3204487903a 0x1ee2200c4730802 0x10045718487890e))) (q (q (w 0x1e6423d8689021e 0x38c08485f70846 0x11cc22284a3093e 0xcc01880ab1432) (w 0xd640ed863304da 0xd6601980e30212 0x38c1ac89890459 0xd6601981090156)) (q (w 0xd64200c9a90065 0x1ec41e5879e86b3 0x1a243d687ab0f3a 0x298c247817902fe) (w 0x25c3cc80311546 0x2e9c07181090bee 0x11ee136803306b2 0x216c2d3873d16a9))))) (q (q (q (q (w 0xf0c0bf868917b6 0x298c20e848f02f2 0x207413e80971546 0x202c10688570062) (w 0x1e6407181090bee 0x2e9c23d885504da 0x26a4055803306b2 0x2a547b7426d8066)) (q (w 0xd664df849f0946 0x267c3ce853b16e1 0xdfc25f80a90f62 0x123c24483850d12) (w 0x23741ac8aa3083e 0x119c37586f10e2a 0x2a60c985f7012e 0x5e402384a51a01))) (q (q (w 0x298c20e848919c2 0x2e3a1acc0971546 0xd644df843d093e 0x9ec054836b065a) (w 0x2a601880ad0326 0x267a056c44b0ee9 0x12241bf84a3152a 0x38c0568aa31592)) (q (w 0xcc200826d0212 0x15842478652815b 0x64e210896307b2 0x17ac0c98a95073d) (w 0xdfc24f84a30dd2 0x256c11b81bf045a 0x2a43cc82211d7a 0x76c08280ab01ea)))) (q (q (q (w 0x10042fb809704da 0x2b407180330212 0x2ac3d380310f3e 0x9c05a87f28153) (w 0x2a40718113091e 0x2b61ed8b1b07ae 0xee41948ff91245 0x39c205acb8718da)) (q (w 0x264a0c9c9e10e5a 0x9405487f3015e 0x2b40138033013a 0x2a407181131906) (w 0xcc0838940804b 0xe0c1dc8640815b 0x167c0b983f3083e 0xcc26184c70b56))) (q (q (w 0x2bc5dc800a815f 0xcc263810701c6 0x2d2057c025015a 0x144714855b152a) (w 0x128c23b83e10a7e 0x38c05680af0702 0xcc08380a90156 0x9450580250986)) (q (w 0x176c21040258066 0x9c2638a1c80a3 0x38c02840a98152 0x9601980250152) (w 0x5c2019c4390325 0x15846eb4051812e 0x22e43d240a98a56 0x2b60d28a108157)))))) (q (q (q (q (q (w 0x3c52057c4c1193d 0x2d0c05acaaf004a 0x44e26f80b481c7 0x5c607e85c5037d) (w 0x2d20b9c43b0395 0x49c0b441939556 0x347c540407d80fa 0x76e0ca82968397)) (q (w 0x55c116c2c118d5 0x9b62ca8628846f 0x5c1d2803d0715 0x22444a38a550196) (w 0x5e215808314a2 0x88a01ec08b02f9 0x1e92045c19519ea 0x26cc0b340cb8252))) (q (q (w 0x6ae44b81aa832b 0x3152194c1290329 0x55c68343598206 0x3fc0968009000e) (w 0xe2e45881e482af 0xe7e0b58ee702cd 0x1be05a84db00dd 0x2d02009c0130f31)) (q (w 0xb0c2a243b9851e 0x3dc08c42c38e1e 0x4663ff8e6681ef 0x132404484d9076d) (w 0x27921dbc4210836 0x7bc76143d79326 0x1bcc348836b06d2 0xda62508f2c83df)))) (q (q (q (w 0x2d4a1edc1d90cbd 0x132a200c50111c2 0x154a20dc8dd0876 0x155220fc5571926) (w 0x3c72210cd830a4e 0x14bc479418b8316 0x11ee004810c8877 0x2c9a108c1630421)) (q (w 0x240ac42a98552 0x2d43178a5c82b3 0x2054585880e8913 0x2082245c8031022) (w 0x123e3ee878d0312 0x2d41de849f1881 0xef649b90230726 0x3ac2250c633126d))) (q (q (w 0xe0c4df860900ca 0x1428c802508ea 0x12961ec89f1126e 0x26425fc05b0f31) (w 0x2a8c20e87db12f6 0x229c3e644c187b2 0x42480c85430e62 0x136c28884cb01ea)) (q (w 0x111c4df885308ea 0x12943e184c10846 0x207c3c58863066a 0x12843d18631101a) (w 0xef473c89370062 0x6243ec43bd8cba 0xbb2250c81d0f12 0x1f3c4db88cd13ca))))) (q (q (q (q (w 0x24dc01883d90fa2 0x129609f8049022e 0x1dfc4db822705d9 0x45c49b83d90312) (w 0xc431084a50092 0xc408783bd010e 0x1e2c6018862894b 0x213c76286310e7e)) (q (w 0x3ac44c384230f3e 0x24dc252879912ca 0x1240278031077a 0x18c425644a58086) (w 0x2594438838304ca 0x45c49b83d910fe 0x3022256c049009e 0xbb4406886304fa))) (q (q (w 0x18c43d189e51d8a 0x12408b83d90c66 0x12b43cc83bd126e 0x4fc4558087094a) (w 0xc41fc44a58062 0x25c0c043f982fe 0x60601883f90112 0x18cc17681130f45)) (q (w 0xfe60438937134e 0x7043d183930321 0x24fc4d3863305da 0x18841fc800d126e) (w 0x22404b80990f32 0x12940c083bd00e2 0x16a2006c031021e 0x646318881f13ca)))) (q (q (q (w 0x1e2c3ed897b0311 0x18c43d189e5118a 0xc408781910c66 0x85c1598d688323) (w 0xc44b281d9151a 0xc42fe82b285db 0x12b67b28dca87f3 0xfe46b48ce31536)) (q (w 0x3fd473944c1842e 0x19f426080551396 0x1460d887105da 0x196429f803107b2) (w 0x6443cc4055926e 0xef449b83d900aa 0x156252800d0302 0x3449b83d9044d))) (q (q (w 0xf64002867c8303 0x11d41b084f88323 0x6040c8841d088a 0x154252800d07b2) (w 0x2bc23a85c8801b 0x9418681d90322 0x26460d88710a32 0xef449b83d9000a)) (q (w 0xe341db4055801a 0x2be1ec851906fa 0x1405780250c11 0x3e042e54181926e) (w 0x240c08191012e 0xbac16a4181926e 0x940d7830902ba 0x10404b849f028a))))))) (q (q (q (q (q (q (w 0x64c48280af0112 0x60429189e5016a 0x24006813700aa 0xef449b803107b2) (w 0x24da006c64f0cba 0x2641ec89e51c52 0x300c3be4055801a 0x1fec3f787ed1002)) (q (w 0x15429140af8ffa 0x1f0455b880a80ab 0x38a209bcbdb10b6 0x14fc26241458326) (w 0x15400684750cb2 0x51427c4055926e 0x341ec893700aa 0x3466140558a46))) (q (q (w 0x344f28522801b 0x361ec80550092 0x96202ac0f502d5 0x357a0a2c27b00f2) (w 0x3554541418183b2 0x3f432486451aca 0x1a8447485e68323 0x4f4097810e844f)) (q (w 0x30ac3b6809e84b3 0x32640859022813f 0x2804410410b8a56 0xbb66bc800a85d7) (w 0x22e21b0c5bd14d1 0x7ca1bec5010d5a 0xdb46c282e10756 0x7ce375872706d6)))) (q (q (q (w 0xcfa1a1c4b90685 0x372c31442a7854e 0x206c0948802867f 0x5ec6dc899c876f) (w 0x82c0c743bd82fe 0x1240ac418f8a72 0x1a0c0df800b06ae 0x5fc1de8cf50ef6)) (q (w 0x82e249818f1b82 0x13b2028c051132d 0x32fc29e872711de 0x45c0a9843b0f4a) (w 0x2c1c0bb846706e6 0x3cc55f800b133a 0x82c26884db1686 0x80c24680571b82))) (q (q (w 0x1443d0842d0a72 0xa5c3ba8cf5077a 0x146249817f031e 0x1440a9c00f0f4d) (w 0x133431784ce80a3 0x1440078472831f 0x120c09984f880a3 0x80e222841c8267)) (q (w 0xb2105c4d10169 0x30605e80c103fa 0x30320feca270705 0x107c2a980570b72) (w 0x99c3cc429789b2 0xd5e2d280a884cf 0x277c1c680250991 0xef60498798871b))))) (q (q (q (q (w 0x1e62149c2930f31 0x113c26c43d98536 0xa5e14b8d828877 0x113e26883850999) (w 0x11d6402802b0fe1 0x1b02125c24d0495 0x9360028e69072e 0x7fe0fb81ff0afd)) (q (w 0xe5e24181010995 0x146a986831361 0x304c09781588927 0x302c13a4159832e) (w 0x129607a8f5684eb 0xdaa10ac2150f31 0x237c76844c18662 0x131678e86a48987))) (q (q (w 0x12be73d84af1695 0x216a26cc883108d 0x223a277c4d91812 0x96a278c84b03f2) (w 0x203a12ec25d1086 0x3162279c80b1df2 0x15c4253451981ea 0x146443d86af11ee)) (q (w 0x3c4228dc7b10a33 0x14643cc452391ba 0x26417b89648a4f 0xe4c0b7815b0016) (w 0x10ac0f985e685ef 0x14be62c879883e7 0x14e617a856715b6 0x14ee62c8f811361)))) (q (q (q (w 0x81e21a8589040d 0xf5a29ec0030f45 0x24c126889d08f6 0x24c0ec853a849b) (w 0x109428785428127 0x13043a681f287af 0x131c18641f38dd6 0x259402989b0884b)) (q (w 0x341ac800a88f7 0x46400543599526 0x5aa260c1d90233 0x30a401a40f981f2) (w 0x32643cc44c782fe 0x14ee28189b48a1f 0x23bc3b485ff094d 0xcd437586ed0dbe))) (q (q (w 0x30346f0838c8aaf 0x56e0ad87988ab7 0x6322b8c0cd173d 0x2d0c5a5418d8536) (w 0x1bea14dcab30b9a 0x216c41b879315d6 0x1bcc5aa879c8b13 0x146419a84be8b2b)) (q (w 0x2224405884709b2 0x165439844bf82c2 0x13443cd8589097e 0x117425c864904e2) (w 0x193414d84231c0e 0x163431a86330f46 0x115c26d8b4a88bb 0x117431987a30536)))))) (q (q (q (q (q (w 0x2d0c7c183828537 0x2c141c5825a88bb 0xa3c3cc81af194e 0x7dc5ab81bf1dc2) (w 0x3ca41fd83ff04e2 0x2c4c22e83810972 0x32340e0858d02c6 0xa6c29f857b0b46)) (q (w 0x3e741538db0851f 0x136c7c1438b8b1a 0x16341c584571522 0x43c49481508717) (w 0xe2c2d143fb930a 0xa3e14d853f051e 0x1e6207ec0fd08b5 0x6fc582838707f6))) (q (q (w 0x3e740d78625082e 0x2924138840515ae 0x1a2429589670702 0x58c07e84d10b1a) (w 0x2014201880e8537 0x9c45aa877f1012 0xe0c39884b90de6 0x13442c785891112)) (q (w 0x108c230803f1696 0x14ac0b186890536 0x18940df429b851e 0x16347ce82a707f7) (w 0x542153c29b051e 0x10164c2810f158e 0xa9c22b85a50c85 0xa3e2c6828f0536)))) (q (q (q (w 0x3d9a0e7d031039d 0x399a14dc153051e 0x105e5f082a783b2 0x5d214dc29b2045) (w 0x2e342d5445b83b2 0x1c2c208838508bb 0x20c3ce8ecf0d62 0xa9c3cc87a10f4a)) (q (w 0xa7c52a42a797c2 0xea14fc1632062 0x1cc414f827d1eba 0x92a14fc4d11112) (w 0x1e6414f84d90c9a 0x408c0b182a708b6 0x92e147829b1c56 0xcd428c876f1205))) (q (q (w 0xa6e215886d1022 0xa3419a85571da1 0xa7e4198805106e 0x3b4214dc8fb0536) (w 0x215c19a85190a92 0x202c416884710b6 0xdb6142836c854f 0x116e1be85190edd)) (q (w 0x7ca25fc84d10da 0x1e6413e8ecf10e6 0x12fc3d285670a36 0xa7c41544bf8f3a) (w 0x38ac153829b097e 0x2012125c28f0496 0x14ac432429b86de 0x21b428c879915b6))))) (q (q (q (q (w 0xa7e17a85671066 0x1e641e5852b1061 0xa7c21588370a32 0x23421b7c8fb0536) (w 0x14dc77b87990b06 0x84c4078b9d17ce 0x1f449c8c050682 0x229c3b987691da2)) (q (w 0x1ca42ae86f3122e 0x1b2436587310e4e 0x1a9435d863d0a86 0x205440288110a02) (w 0x84e17a856702c6 0x12fe07a80c70f61 0x14ac29c845b10d1 0xc8c171445b897e))) (q (q (w 0x116c41b43238a32 0x84e109829f0646 0xe8c1d58b010071 0x59a01cc6f506f6) (w 0x12ec04086b30242 0xe435d82c309aa 0x22242a183d70a16 0x21cc4a1898311ba)) (q (w 0x1bac37786f10de6 0x214442683351da2 0xdbc10988091056 0x1a242b382f5054e) (w 0x2d4a01cc28f0496 0x102c17d8a5f0e32 0x21b414a88bb10f6 0x2d4a090c1290856)))) (q (q (q (w 0x14ac17d8f7711da 0xcd4094829510f6 0xa6c090828d106e 0xdb2090cd7f11f6) (w 0x6cc11a42138622 0x302c33d8739036e 0x3e20d9c123180a 0x14ac27940818102)) (q (w 0x1f410980810366 0x229c47789830ed2 0x1c9c39587290de6 0x1fb428085430e62) (w 0x159c40a88051022 0x100417d80c680fb 0x48403e879b0f62 0xa3c12587a50d12))) (q (q (w 0xa5443d407d8072 0x2d4c46784a68103 0x1fdc04082fb0602 0x202c42384d910b6) (w 0x92c344803900fa 0xe1c5eb81be8073 0x25cc33d8b6a80fb 0x15bc1c487690dd6)) (q (w 0x268c20986af10e6 0x133c00e80c28103 0x119c0af89db13b2 0x2d0c61380f300d2) (w 0x3d41c884f709a2 0x45c09381230102 0x1e64799859101a6 0x203c55483c700fa)))))))) (q (q (q (q (q (q (w 0x10b43bf852b04be 0x1404402880d0846 0x32ec2ac8057102a 0x9d200ec1630d12) (w 0x3d3401d81690712 0x229c40281631e66 0x1dfc22b807c8103 0x14ac12f880f0806)) (q (w 0x1da460280810f32 0x1c9c39486f31286 0x156400e85430e62 0x1404402880d1976) (w 0x1ec200ec689102a 0xee40df407d8d12 0x30e12f8081870e 0x1e6404180d30f55))) (q (q (w 0x14ac28081290186 0x119c07a841a8187 0xc7436c83290dca 0x20c40408799041a) (w 0x140419a81290186 0x30e3d1852b04be 0x150c069c0f50571 0x15640618423018e)) (q (w 0xcd478e85010f46 0x61400e812900fa 0xe4200ec7a50072 0x19347c5407d8206) (w 0x3b1413e81f28187 0x3e676788730c62 0x10ac23180d3018d 0xcd42808ec501a7)))) (q (q (q (w 0x1e8442781290186 0x74c07a8d968243 0x48e43988ef10f6 0x135c1d0839d08b9) (w 0x48c3938d8509a2 0xf1c3f584fd09fe 0x12d4762873f0856 0xf1c28087ea8247)) (q (w 0x1cfc09188630856 0x17d442786311d8a 0x3e43d041238bb2 0x48442781230f32) (w 0xe42f7801d0072 0x5aa07cc0391c4a 0x250c39888a715ee 0x3e429541218e4e))) (q (q (w 0x150c2b48b748247 0x1a2440a850106c2 0x2014408829b101e 0x336c5214127901a) (w 0x4a40b188650392 0x1ec419a850101a6 0x34e09381290d12 0x2d4c43d8571094d)) (q (w 0xa0437988a70d22 0x275c1748771050a 0x20dc14683350d46 0x34c34488311066) (w 0xe4091812705ea 0x763d280f9003a 0x22d42538285183d 0x18c357820911ee))))) (q (q (q (q (w 0xbd443d8471032a 0x743d340d3866a 0x7401c8e28803b 0x16c2091c52b01f3) (w 0x297c4d588ef09a2 0x32a43d883c70a02 0x1a247f781291482 0xe409180f90f4a)) (q (w 0x132a00ec7a7003a 0x12e41a18b430c46 0x3e625686288073 0x163429f85790c9e) (w 0x49e01d87568247 0x7481186590245 0x65632c801c8247 0x19220d9c64f0039))) (q (q (w 0x43c26141c989c2 0x82627d851f08c6 0x20c13e81270bcd 0x1c3c35a84ca824f) (w 0x10ac4a3841109a2 0x259423d8fb68427 0x1eb4104821300e2 0x7647f98385084a)) (q (w 0x1eb20ecc5930a7e 0x10ac09342098246 0x160c0ec87990412 0x6540d98123003a) (w 0x6ce6be8d84824f 0x1eb413e803b0e62 0x14fc46887990106 0x408c0918195024e)))) (q (q (q (w 0x142c30f8246824f 0x3ddc3338b0105b2 0x23443b489830b06 0x3b443cc86ed0dde) (w 0x20dc19a83cb0b7a 0x196429f88310c9e 0x7409181271066 0x48e00e89370f3a)) (q (w 0x58c3e1897b06d1 0x49c28887c2824f 0x7662708b4c832b 0x612104c9b302d1) (w 0x24dc00e41238246 0x17ca091c123003b 0x147c2cb8ca1064a 0x48c3d3421389f6))) (q (q (w 0x193429f838a8247 0x740918e2a846b 0x6940568296803b 0x2b626f83531c62) (w 0x2b9c28485fb04ed 0x1324242810c848f 0x254c3ba410d899a 0x157c6a985808497)) (q (w 0x92c1c2810d0992 0x2a0421181630062 0x154c0d38aef0422 0x18ec3d184df00ae) (w 0x1643dd41a7891a 0x69c41588371062 0x15c57786890a56 0x1da44a488f709be)))))) (q (q (q (q (w 0x18ec3d180ad0d5e 0x2b0c3db41a7891a 0x2024402880f102a 0x2bbc3578949034e) (w 0x137c02b80ad0d12 0x1234295863b0f46 0x18d449b80310f36 0x2c8a056c0310f36)) (q (w 0x4320d3c211130a 0x584385849d070a 0xc40b581210d62 0x31c3c3410d82c6) (w 0x73c0868077146e 0x4363d381630962 0x26140d38a4311f5 0x1eac08681bf1ef2))) (q (q (w 0x73a086c4930f4e 0xfc0b087ab1f76 0x20e201fc1630962 0x58c4c281511c96) (w 0x1c9c119803f1c72 0x20c35888730e16 0x171408687991de2 0x14ac54580b1015a)) (q (w 0xadc19c8124807f 0x70c119831f1d7e 0x23dc38582ff038e 0x83435786b11daa) (w 0x4360588ef10106 0x4962a28d6f11f5 0x21cc38587270466 0x29920b0c16b0d62)))) (q (w 0x21ec7188787030e 0x3614092852882c7 0x58c43987270a8a 0x1e643d3816100ee) (w 0x2b42b387ab021a 0xfc268852b0162 0x7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,15101255872),(6,14698537099),(7,1843415),(9,118210050646062),(10,279801350429790208583092281358),(11,18777475346039407842518329999451488287),(13,126455515504777),(14,67707446821770989517668383),(16,13893034119),(18,14161666199),(21,977368534273679392),(24,1581239),(25,309519165923789312967666040849),(26,105563720646689),(27,1080985420631228560),(28,623994626103827574898491048051),(29,130868618266211813188427790),(30,716157013214765191),(31,188589890115945286736119584125370250081885126276669462),(40,1761313),(42,1288112508703596558),(43,995415378846400626),(44,940939013525403961419945697309),(45,2398346971400487780369),(46,12550856870),(47,7121235941104731431051),(48,1040449725315784846),(49,27506087995559712257204246),(51,72845898136035275971076235),(55,1040449725315743886),(57,788217356501565579),(62,8486470661088258187378),(64,1085484072388952239),(67,1499200),(69,968374535870193809),(70,968387731620216967),(73,4746655840237809864089984547668113),(79,326709956585003488761982289980815722135566),(84,1099004767009914994),(85,10552519427318371049486),(86,69823768045425642730422303),(87,41875550224943700085279670314656514080),(88,16173719607),(90,127008090284239),(91,6775032974612055878588697816588305),(96,62871522038245865408266374),(97,129208052318323),(99,309514329630138465305336471574),(100,874013476387037888069861900317),(101,119850727104539),(104,27808651527870649867649038),(105,16717318928734647122732547577992794726103400005654),(107,66498742218955219549765772),(108,4462669911486872350414054800588938),(112,2810212435535938036314063761064562042285187104),(113,127008023109836),(116,118761685672083),(117,58491792259051910611248842437237645338),(118,9002857884217955819667),(120,16980517057),(123,240188478504301524285701414922),(124,9298203966474020118643),(126,1085494518286516338),(133,129204898619527),(135,1135012671697158205),(136,981902930159935603),(137,127008694264015),(138,968382784086392978),(140,6863013045420489228403),(142,842268247806033966),(144,874050957662197947152369704974),(145,554659404363948011002140033055),(147,313090685282473852937870075393962458472462),(149,6752228994339786801266),(153,8117553798961654112403),(154,119860928594035),(155,7707939643711617854771332781965404),(161,132503030833198),(162,11142189240628413808657),(164,6125881982252345275668867631603802),(166,58034269075629479643316253),(167,97318390079534),(168,5111746643766496111482519551737903),(169,1761376),(170,309517351501898090115840081937),(171,7600882812768327278739),(172,7121253952754461941899),(173,8634008573885799260206),(178,111225787599529899735916561),(182,343044507239979073989135416893476788502544),(183,8523364149785433104498),(184,132505648070770),(185,7708187196957802614502143694430240),(186,139104328818854),(192,1085494516071702703),(193,37782879758955350617096239),(194,1884275),(196,19647258389713345988214801),(197,37782510941182860571664415),(198,1085497266461335697),(199,8043748798918967836787),(200,596756620140142960703515844782),(201,1040453024387555530),(202,313090685282530799691018944845631382085646),(208,126458870521952),(209,123709487816849),(213,41875550185329618828039415127968317470),(217,12987552725133991469088),(218,1013424278790725789),(219,222104838832168),(226,31131758528153741401669642),(228,15571017929),(229,1013430876867559569),(232,69823472938063306794721394),(233,104576031409769848825667615),(236,16174997705),(237,118208171581585),(238,117661637206151),(239,788217349924118560),(241,1941675),(242,86446239720617418101612558),(243,1794241),(245,132506990534857),(247,8782565628357388804040473824280608),(248,264943047090355745753244368913),(249,8356632561984554134951846989922336),(250,936862532618076299),(252,9298212975316300472413),(253,100617193595030),(254,968390482211733654),(255,127006882013353),(256,15637487750),(257,954876934013198478),(258,113809051148334),(259,279803768576577352367650185248),(260,18136064199188913963876366),(261,127008023109721),(263,113810124955694),(264,981886983817388059),(265,4888607950173779886822268797935648),(266,8892172917275247042606),(271,106113610784913),(272,8670902060383414247575),(273,7932924198398517723281),(274,911158025053400114022767263788),(275,34155954793723862473629710),(276,139104328925365),(277,95664692748331),(278,824246153520496785),(280,9298212975317508284491),(282,9335137995814648029299),(283,100615985537169),(284,8892393620048824418478),(285,1085494518890209394),(286,7600923335263932358715),(287,1013410532143898771),(288,6457139636504540332166),(289,544757698065646727009542578330),(290,9298023808194401697969),(291,4612203982417817985053),(292,8634004010904221769771),(294,38884604653134077347378233811682967697),(295,71333560175304735051579531),(297,94902890714776554564698127),(299,1013406134097363089),(300,9298023791699646570557),(302,747788327911460495553596801038),(303,8892384605699858407538),(304,584378731421040985658298343599),(305,97317987409966),(306,126454307119132),(307,792727004046802990),(308,8302007728897048887441),(309,65894390201300223350005895),(310,1135034111771353203),(311,34155991763780352531103776),(325,1753281),(326,9298140911124588765262),(329,98967925956654),(332,2072806),(336,8560329705972183736494),(337,1945599024791339022),(338,1884353),(340,132506251952285),(343,1080969475564880016),(344,67708000345700844627566736),(349,1843286),(350,8892371099298955641000),(351,1085491219147604110),(352,824246153520488583),(355,1085494516071653490),(356,279803768724034196522601160718),(358,264946674421302465400494309390),(359,100617327632498),(360,132506252435616),(361,56826413423925238221193362),(362,837768498751094899),(363,29079742750146929419105613692732178458),(364,7464550728467797728579036809797680),(366,279806791223248854758038175773),(367,29319845682389375690997777),(369,309514329630138468605683433504),(371,940872212995096054234085949512),(372,37782916774043986778521632),(373,8633941019883402027051),(374,6161933183980342984842),(375,788217906391654539),(376,623989789920897730672067838097),(377,7708226831593123118503808989888592),(379,4746655841447030926187035054432370),(380,2072631),(382,264946674421302480245042307089),(385,7932888169051407433874),(394,69823546725036849028481158),(395,1884379),(396,1085496718316544207),(400,1085495068377948360),(413,1022603762376443580140264611857),(415,1135034661728338035),(421,1532018),(422,4746653365566915461932288912212102),(423,6899906541816393212058),(426,8855365002463449587776),(427,1035945026377891954),(428,8523413695980551921847),(429,34155991763778151293124625),(433,2072666),(434,7362824205291480153206371719323709),(435,11806425149670160793647),(444,35365286554310748594864168),(446,309514329630138465305336471566),(454,1013428677844263113),(455,1085496716772876457),(458,936862535705043083),(459,986407080079646867),(461,13577312604387052888081),(463,122414291183444772564230166),(470,2535541388329872973888874172645402),(471,106390084321065885076414496),(472,1085494518219145330),(473,1085495066498539680),(475,8043645209524696244251),(477,911194297366356043617564491830),(478,113809185431598),(479,37782916774041237999403034),(480,132505044328562),(484,12765628834200420605963),(485,309519165923789298674753200160),(486,32039633624114613744893962),(487,932345738851205255),(492,132503030603822),(493,8523220017003560591474),(494,9298244509317503516873),(495,8892371099300633378959),(503,72846267147485640811733192),(505,113813212414094),(506,121509928083591),(507,932341891634405515),(508,594267440659900176538755268723),(509,127554892922994),(510,8043645193032022056987),(513,37782879903088132489469969),(514,188590803732896361201441486919669678646815191053230112),(518,15975173127648921772049),(523,76473081459267135488778355),(524,544759813907237043329574289551),(527,1013428677307007133),(528,1139534415212970144),(537,9298194926832661831741),(539,13577312604387119996975),(541,1013429227600093329),(544,1139543210769096880),(545,8892389088408227872910),(546,116562259992721),(550,70729798237272468278558766),(551,118207567044679),(553,132506252378321),(554,1013428676904345745),(555,132505379938449),(556,132506655105224),(560,1008923428546789520),(561,12987016787981905813536),(565,1581110),(567,571993284664942018605995933830),(569,15033958433),(570,65591826610421597983064096),(571,118211795902578),(572,972895731307700371),(573,579425761341856577561457639566),(575,117112149532786),(576,120410953375858),(579,41875550224953371713215537228148113440),(580,69823509831548701609443443),(581,41875550224943700084874300167228350496),(582,1581171),(583,4746559263987459479714847820873754),(584,4206258514807447158802),(587,8301899612269287972897),(588,5111761502069282085085691826634816),(590,12322933991431280402446),(592,4543735167950942730439379034308634),(594,15791237118816493453335),(596,1085496714558021798),(597,9298167939323516395550),(598,1044953324406104245),(599,8892371098201591709877),(600,1080987069696835665),(604,132506654974128),(606,34156139369243294849949728),(608,69822329095795203130835059),(610,4612122917624860639263),(611,8302025738899659407393),(620,8265123232001669980187),(622,41875428490876226608705872226968625199),(627,1080969475833340048),(631,343041848662213785122819237991125008777247),(632,5111746641948974820441273131073567),(634,1085496717175546061),(646,1753146),(647,100615381377070),(650,37480131907821365445066780),(651,123709890977992),(656,8633913987295756763182),(657,874005314993922238866702680079),(658,8855364976076176875535),(659,4685689742280203780257419433869343),(661,1925234),(662,139103053611165),(663,127005875159086),(665,1135030266232520860),(666,8855428065509931876433),(669,29319808766378283138105373),(670,15101067350),(671,15705333875),(675,309519165923789295375412863002),(677,32644945066126123295170586),(678,134705409581170),(679,123709488234656),(683,6510963002542203947807878729392159),(684,1035946126091075698),(685,1013431426623332509),(689,8486475169637500330190),(690,15235178610),(693,8486511148949247336539),(697,1585386372356243488),(698,16443531378),(699,1794103),(701,1085494518957654222),(702,1139543211977072800),(709,16980549746),(716,1925175),(717,134704335839346),(719,16443400306),(721,1135035763589070963),(722,16443416690),(724,117660630016064),(725,8043753311868605218931),(729,1085494518890537074),(730,100615985455218),(732,981902930294153331),(735,1040432129908031626),(736,132505983885488),(737,972895729294139506),(738,14496997490),(739,569508639874179046496250413171),(740,76171182108823694370996339),(741,569508639874179046496250486899),(743,138553968631923),(747,10994750418568285085706),(748,118209782341767),(750,986388934446801043),(759,15436791923),(762,126457662562382),(764,4612203982417885093917),(766,837770147750289523),(770,8302016736099458162803),(771,123709488275570),(772,569516195771272647961903939699),(773,981902925864427635),(774,8043748803866770071667),(775,569518312461471699435135221875),(777,972895727683526770),(779,76171182108826443418501235),(780,569518312498392242719450267763),(784,1080969473349263407),(786,15570739314),(787,132506654777458),(788,138554035830899),(790,131957033328807),(791,981904029939548275),(809,1017933374835564658),(810,118209782112370),(811,986407080079573106),(816,126458199769116),(823,6369256037378551627566080588136495),(824,594279228978066643760893263987),(830,8486466158039661658246),(834,1823983689688825871),(835,224851335921670),(836,2072690),(837,1040455771018895529),(840,3547451),(845,12987016787981905428497),(849,8855491110951476633678),(852,3514653),(853,4612095886679368613917),(861,1765473732937826358),(862,9335137988668561154249),(867,18943669410322057190275958781503733807),(868,3219811),(871,19647258394225192691089440),(875,34155991687194967395319822),(877,4317051569790614159411),(879,3383611),(883,41875550224940676663520618621694238746),(884,64685206127272410331078795),(889,3547457),(895,224306009833544),(897,1085495614979235974),(900,11585118278274758623261),(904,34457559077345613054541842),(905,27808651527885493341773846),(907,13577312604388663763017),(911,3514715),(913,37782879876059936313393181),(919,8486150854381987700785),(921,34156139261156903793066016),(922,37783138180027561815023688),(923,2957607),(927,128658296430698),(928,309519165923766794971609792538),(936,1035925232752582790),(940,4317051569790144544820),(942,5111763977949803436262902183100623),(943,123705796829329),(946,70730683838633239379574991),(948,3416445),(950,8855491084563197567006),(953,3383659),(957,118760209195168),(1008,15100780689),(1013,240188176272882659873069162527),(1017,15436791990),(1033,14508844018487257410519054),(1053,1139543211305984204),(1063,126456320385082),(1072,139104395919567),(1075,968374537145081902),(1079,824246703410520199),(1080,113813011112078),(1081,3383583),(1083,1085473625149415592),(1084,12987485171139580911648),(1085,10551947470165694996502),(1088,19647110820264355939139598),(1091,3383599),(1093,8486484160886587252763),(1095,29319845736439718850330655),(1098,8855473062466563088465),(1099,8855148803293056737310),(1102,1040449725315334286),(1104,96217938935951),(1107,3547423),(1108,39881586512057762335909090680954421278),(1109,105563720744993),(1111,118209782218911),(1116,10551947470165694996494),(1120,1008911880251637793),(1121,1013406134097330321),(1122,968374535870169230),(1124,13423141001),(1125,118211527385238),(1126,117658348314654),(1129,19647258394216945615552526),(1130,842269349062525062),(1131,106114617516192),(1132,1085491219751624864),(1133,932341340871843994),(1134,3514721),(1137,132504104542368),(1139,24181431311148993462222862),(1143,3383643),(1144,2892123),(1146,2842939),(1147,3416379),(1150,29319845686888028321480733),(1152,309517956997911143298609086504),(1153,2535585955985303143781221217329166),(1154,1040449725382910154),(1155,139103322218696),(1159,34154552733070276633559054),(1160,309519165923789306921090285597),(1161,120407194820742),(1163,3547439),(1164,7121253952754529050670),(1165,12765561280206010277919),(1166,3514655),(1169,788217906391629963),(1172,29319845722916825407553568),(1173,986407080079843475),(1174,102815008776326),(1177,932341340804694166),(1179,1794162),(1180,109412398870107956041179215),(1182,842273747645841542),(1183,19647258394225192422604814),(1185,3383631),(1186,29319698112943136232964110),(1188,3416411),(1190,8486488680436113793171),(1196,62871780463815627174445190),(1197,1085463729074856075),(1203,9298244509318241714380),(1205,8486340029205837258813),(1207,842269899086766219),(1208,932347939015483531),(1209,14508844000472858901004302),(1210,9334975834338937225364),(1214,132506655047856),(1217,3481969),(1218,1135030266030686301),(1219,76171182131349388753494155),(1220,1080987070167130256),(1224,34156139369243293977493518),(1229,968361341193633926),(1230,118208171532426),(1231,8486466158589753491595),(1234,11142315338119445266446),(1235,19647258394225192691040270),(1236,100615985488010),(1237,240188176272918688670088126495),(1243,19647258443765338347929626),(1245,932332544376094859),(1247,132505379938511),(1248,932345738918355079),(1249,14020088509751603503133),(1254,856720401243413320762238025787),(1255,3416427),(1256,1085491220020134095),(1258,1080943079768596527),(1259,14020088508102268911676),(1261,8486470663288824971398),(1264,13577366650333239574576),(1270,118211594215559),(1275,134704738697416),(1278,15101272268),(1279,100616455241779),(1282,1769577),(1286,720663361889640587),(1287,7896138809287613046923),(1291,123709823721632),(1292,87421711687819),(1295,119310837670039),(1298,7637740264971633303691),(1301,129204093018158),(1304,309514329630174494103362068497),(1305,128658297241706),(1309,123709488251030),(1311,932341340871843987),(1315,13356005721448725102666),(1316,132506654998704),(1317,123158188392481),(1318,9298244509318241820880),(1322,29319698112917294823981070),(1323,1842040971433844776),(1325,1013423729169129617),(1326,1040449725517127830),(1327,12765709902292852490266),(1328,7932942225441410998407),(1329,114363102093451),(1331,29319845736440270149648410),(1333,1085494518957400233),(1334,1035946125621125267),(1342,8486466158589753508040),(1343,16376406231),(1344,123709823836368),(1348,14161469587),(1349,15503917225),(1350,127008761110697),(1355,9298086840439994327101),(1363,1085466478122434705),(1364,132503232192657),(1373,4612172457219889520669),(1381,1035945575932190859),(1382,981886983818403975),(1384,100617260621971),(1387,9298244509318174712016),(1388,12282150963),(1392,309519165923766788373600247825),(1394,1878069771875614780),(1397,9298140900131283918875),(1398,37222278570141407825091914340938940556),(1400,4888640139939974774716667598012592),(1401,76473450403171203775324336),(1404,87420973490319),(1405,3874275668825586860071),(1408,13577366650333239771216),(1410,66498742345067554189582476),(1411,118211594018951),(1412,127558852821031),(1413,309519165923766780676683456544),(1417,127008761372873),(1420,1085462629361762350),(1422,8523413693231168536710),(1424,1040450275608019079),(1426,100615985520787),(1427,132506252443808),(1431,100616656707630),(1433,1040450275608092807),(1436,127005875232903),(1437,127008023060630),(1439,827009236169709322316370542671),(1440,1085484072388919469),(1441,14564384972),(1442,127008761307337),(1443,1040450275608289415),(1444,8560329705974532849870),(1445,16175128792),(1446,16175005897),(1448,127005875298350),(1450,11806479192865622065184),(1451,16980443317),(1455,7084346957107501006992),(1456,123709488210123),(1458,309514329630174497402702397472),(1459,842273747646120104),(1463,123158188507169),(1464,596756919013758955509357436960),(1467,544757697290793402271590924428),(1475,1044962122311327951),(1476,8892366595152055836879),(1480,932325396946477190),(1485,114363102224523),(1493,9298244509318241714379),(1494,1085494518219399373),(1495,1058460275534569670),(1496,9298244509316899528908),(1500,932353985255563403),(1504,7342856270845887489854323978526750),(1505,34155991763778153507848224),(1506,34156139369260888915304480),(1513,16376455337),(1515,132505379643537),(1516,824246703410593939),(1517,9298240005718076661856),(1522,34155954789203220348674062),(1525,132506655146182),(1526,123709622460623),(1533,12765561280206010277917),(1537,309519165923712737481087778833),(1540,37781330205425513064038426),(1541,1824007878944710662),(1542,123709890822301),(1543,1013428677374443677),(1546,309514329630138468605683425297),(1548,113811198722191),(1557,8634058098081557733406),(1563,94905289007702009469853725),(1567,1360178899908419598),(1569,1657454962584191024),(1570,972895730300936330),(1573,9298140883638609731611),(1576,8633913992245169840270),(1582,43223045924703183296651290),(1585,11806208973588706598929),(1587,968376734960574611),(1588,1040455773166624934),(1589,716158662213771398),(1590,69823804979453883109982342),(1591,576949579437753854169768378502),(1592,164380478373928),(1593,72543814313632103021019278),(1596,8855486620552029077654),(1598,8043618171438351753274),(1602,824246153319137418),(1603,100616455315594),(1605,9298244509316563935374),(1606,132506655146150),(1615,1035947225669755014),(1617,126456722808896),(1619,927828394320977935),(1622,13577312602188029493265),(1623,12802864628353636720666),(1624,9298212957725321977899),(1625,1753143),(1628,1753191),(1629,1884374),(1630,138544975421531),(1632,1884215),(1633,1884342),(1636,12987070831177165439005),(1638,131956832125040),(1643,7600923336362504347663),(1646,309519165923762285324668370958),(1649,70729023460508926341406892),(1651,1135026963334570077),(1652,1085495068646342832),(1655,8486484144393913065499),(1656,12322906976431257542726),(1658,968361891486474387),(1661,968370137823658119),(1663,7932816108707785031814),(1666,968383331963191431),(1672,13319008618069786681350),(1673,127008760971369),(1675,9298172442926029996188),(1679,123709286916241),(1684,1062978720112394410),(1692,37782879876059936313434141),(1693,12765628834750780792858),(1698,9298140884736309698590),(1701,8043694749126906568850),(1702,1013423729169260689),(1704,4746653366473757432139193024839814),(1708,1080981022584717456),(1719,12987070831177367224352),(1721,4746653365566915461945481910894726),(1728,118211191832757),(1730,12987016787981637378080),(1732,7018337715373481954060030478090332),(1744,12282093703),(1746,11843372707404541820988),(1752,139103791579304),(1755,100616052662419),(1758,76170370064718250629636177),(1760,106115020087453),(1761,824254949747736714),(1762,15570804917),(1765,127555631227030),(1767,932345739924988042),(1768,824246153319178382),(1775,62871780364736984255660168),(1781,309520072249192106574746091552),(1785,309519165923789313519502458912),(1790,1837521980254511180),(1795,1712329),(1798,6899906541816393212043),(1803,127005875388591),(1807,1040449723704926367),(1812,15436529779),(1813,1491059),(1826,1085495067438088337),(1830,11806425149670160719904),(1831,197919140020263),(1833,23878056036510077672480790),(1834,7895918111459421577231),(1838,8523364149786708156550),(1843,837770148085809267),(1845,111234162421339913628229664),(1848,106390084321065885076029457),(1853,16376537319),(1858,24181431311140196295327761),(1860,34457669766817254902169618),(1862,14020088509750529499165),(1864,1013428677642551441),(1865,106114147680413),(1867,1013430876934668495),(1868,12765583798204147130397),(1869,264946674421302480245042307086),(1872,123709018439840),(1873,1013431426086076573),(1875,123709018079389),(1877,1139545412074086607),(1879,118210050842771),(1881,1085491220019667089),(1883,1139534415279677585),(1884,14508844018487257410486286),(1885,10588994084000791658528),(1886,1085468127255666827),(1887,11585037196439035723823),(1890,131956831314032),(1896,96722588789153246367678496),(1899,96768164479022),(1902,57491484122092335728539755907505143818),(1904,132506654843053),(1906,118759538204838),(1910,132505044066449),(1913,23878683284360327426474001),(1914,7600923328665922953231),(1917,9298140877039728304144),(1918,8265136755452319170704),(1923,309514329630133965006056054801),(1925,8043708243427744768027),(1927,15975704609030874193934),(1931,792357796324418850233786949664),(1933,264946673867810079443064709137),(1934,37782510941182860168790047),(1936,35365286554300854936633396),(1937,111225787599529898595065903),(1939,118209782390931),(1941,7932924206644854997131),(1943,9262120979),(1944,5801348568476083368658189708288032),(1948,8855491099955487432747),(1949,41875550224941885146564326238527291406),(1950,708177872841491411418101317646),(1951,139103322120399),(1957,15200626076826045120544),(1963,15791237168294584082458),(1964,1013397337870090382),(1965,11585361481450796834863),(1967,86445796998760756905631776),(1973,126458468679770),(1974,138553901891708),(1977,9298240005716868702286),(1984,117658348609675),(1988,1085481873164558512),(1992,96768432914478),(1995,93468018221102),(1998,132506654998701),(1999,708167595791243854139286085654),(2001,132506655056079),(2006,9298244509318174482601),(2008,69521167655635011272597638),(2010,13577312604388730609711),(2012,309519165923708233881460408337),(2013,37783101309046414865981457),(2014,85771571175457),(2021,76171219020334487576166574),(2024,1013430876934512799),(2029,1085496718316142765),(2030,932332544376094855),(2031,968387730009702535),(2032,41875550106098430973608688668591390752),(2033,1040432130646196270),(2035,131945757810735),(2040,8634058125027579117706),(2043,1085494518890487981),(2046,132503030800430),(2049,1558330689396105298),(2050,93469629595694),(2052,1013430876665798801),(2053,1044962122311065646),(2055,8486515702034012422344),(2057,4564076983260720467581598351704078),(2058,139102718099656),(2062,139104395919438),(2065,1753203),(2067,15503990985),(2071,9298212941231439978587),(2072,8855419042361449373723),(2077,1013430875927601309),(2084,7464550728467797809687260811755567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1504173852b0d45 0x1abc43987690e4e 0x31c2808431086a 0x20b441b883310f6) (w 0x2c4056803f1056 0x132c2cf8644807f 0x23c46c240c781ea 0x1eb409485011a76)) (q (w 0x13443d287a70f62 0x14ac3d087ab018e 0x1a2405680b1007e 0x18d42358cb30f3a) (w 0x11ac31a893708d6 0x1e9445c879c807f 0x3ec3d1889d00e2 0x10d407b40ad81ea))) (q (q (w 0x252452a80d10792 0x1eb4357812908ce 0x2b43d28a5d0f56 0x11ac24680f50a56) (w 0x2eb405a84d103ce 0xe4c07183f300e2 0x291a056c03f0516 0x213442884350e6a)) (q (w 0x2c1c7978710818f 0x18c4368467086a 0x1eac0638d6f09fa 0x2ebc34483c3009a) (w 0x15142a08423120a 0x1abc43989cf0e4e 0x12342b380ad02d6 0x2d426884b503ce)))) (q (q (q (w 0xfcc0388bad07ca 0xfc145839301c6 0xa2c05a84df0f4e 0xc5201fc79d007e) (w 0x14ac3fd404d801a 0x2b60658a5480c7 0x1e6c063c0511965 0x15fa01fc031007e)) (q (w 0x285c22f40cb870a 0xfc15240f78aaa 0x314207dc797007f 0x236c0508a3f05da) (w 0x2ee44cd84ce8143 0xe4c13581d1093e 0x39c4408410d816a 0x496404877f102a))) (q (q (w 0x1a4044876501b1 0x3661c983f3087e 0xcb406c889705e5 0x1da402c866b0f66) (w 0x1ca434888ef1306 0x1db439887270e56 0x1f8c25587df1ade 0xfc3e787d90fae)) (q (w 0x43405a84d10f56 0x38c7d18689126e 0x18ec31a87a30a56 0x1b9a06cc46b1982) (w 0xca0b0c7b5023e 0x9fc019416384e2 0x6fc6e28372830f 0x69e471858d0766))))) (q (q (q (q (w 0xcb43bc816306e9 0x22a43f18df3043e 0x1f4c3ef87d71a8a 0x17a0b1c7ab007e) (w 0x2c0c38783053a 0x184c5998799037e 0x11d40ef85c50ef6 0x201441988371056)) (q (w 0x18ec3d18cc10062 0x2c0158b2080bf 0x330440a81c3933a 0x1dfa0e3c63b0f46) (w 0x70c0e7c809030e 0x246431d87a31982 0x20520acc159038e 0xa440158799039e))) (q (q (w 0x33040ac83771516 0x1e8c67a81db1b82 0xb7c3cc41598c76 0x1e3c0ef83c70a02) (w 0x564408886d109a 0x56631d87a303b6 0x260c3b482f31b11 0x1c9c395872911de)) (q (w 0x70e673842b08c6 0x1f1c0ef822b0e45 0x70c408886d109a 0x15dc0b1805f02b2) (w 0x16643d5863501b2 0x330202fc7a705f2 0xc43cd805f034e 0x366088806e80bf)))) (q (q (q (w 0x2d43cc8fbb0f75 0x1f2c3bb802b03be 0x56631d87a30f6e 0xa1c141834506f1) (w 0x2c044f089c313ae 0x1cac39489830ed2 0x16f428884390a86 0x21420b1c8150efe)) (q (w 0x244441b82dd126e 0x58c01580b50962 0x18ec3d1856702b2 0x330407d819b032e) (w 0x16643d582f900be 0xae3d387ad0c6a 0x21dc1d8405f81e2 0x18ec31a87a30c4a))) (q (q (w 0xac02f8fad0b1a 0x2172015c5991982 0x17e4248cef1a76 0x56626f80571fa1) (w 0x21a43e287091095 0x111c27a8ea082c7 0xfbc1ee8550832f 0x1e620d3c4471712)) (q (w 0x75c3cc41c38432 0x26e04d8798838f 0x28a053c251014d 0x94415540a384a2) (w 0x75e10e879883a3 0x1e6204ac0950f31 0x2643cc408f811e 0x79e12882ae8133)))))) (q (q (q (q (q (w 0x1e6210cc2510559 0x9444ac4217842e 0x87e4b88798843b 0x1e620f0c25103c1) (w 0x9442e3422b8dd2 0x92e12885ca8467 0x1e62135c25118d9 0x35343cc42759142)) (q (w 0x9fe60c879884ef 0x1e62140c9330f31 0x373c3cc42839b86 0xa1e1288702850b) (w 0x1e62145cddf0f31 0xd343cc428f9186 0xa5663787988523 0xaf214bce1f0f31))) (q (q (w 0x9843cc429b84a2 0xa76128860884c3 0x1e6214fc9870f31 0x9043cc42a59246) (w 0xa9e128846e8483 0x1e62155cf2b0f31 0x9443a842ad9d7a 0x6e128801a855f)) (q (w 0x2d7a15bc2511f95 0x110c3cc42b984a2 0xb0e4ad8798857b 0x1e62176c8db0f31) (w 0x283c3cc42f3944a 0xbfe671879885f7 0x1e62180ce170f31 0x25bc3cc42218442)))) (q (q (q (w 0x8e612882388623 0x1e620efc1df0f31 0x95c3cc42ef85de 0xc5667d879884af) (w 0x1e62150c2510541 0x12a43cc42c7858e 0xc8e46a8798863f 0x1e62181c3030f31)) (q (w 0xfdc3cc42d785ae 0x1ce0398798864b 0x55a194cc510f31 0xf6c3cc415784a2) (w 0xd161fc87988687 0x6420c0c1810f31 0x42c3cc419184a2 0x9462fe87988217))) (q (q (w 0x1e621a6c4170f31 0x9343cc435388f6 0xd862608798849b 0x1e62050c0a10f31) (w 0x17643cc42f785ee 0x6360c6879886d3 0x1e62049c0930f31 0x235c3cc40818102)) (q (w 0xdbe02887a286db 0x89a015c0c70055 0xac3cd40c780f2 0x434659402b8062) (w 0x3ec0cf85770c6a 0x3a4a07dc02b1982 0x1d7c3bc8fbb06da 0x1f5c6158abb0f66))))) (q (q (q (q (w 0x1db43ef87dd0aee 0x30ac55d410d8fc6 0x1ecc31a89370fae 0x1f8c3b6810d034a) (w 0x3ec01f87cf0fa6 0xfe01582f90b32 0x3ec31a81591965 0xfe2bb802b007e)) (q (w 0x18d42c6823b07f5 0xfc66080f11f5a 0xae235802b0b32 0x91a01fc5090e81) (w 0x3ee3fa80f18bf2 0x11ca086c02b0f3d 0x2d0c80a41598056 0xac001419f8222))) (q (q (w 0x5fc75184c68007 0x107c5f68ea6834b 0xac5b742278332 0x6960d288aa848f) (w 0x17c2178c2f11f79 0x173421e83d304c2 0x23743b3817284c3 0x65a0b9c6e50dbe)) (q (w 0x3620cbc17f00a2 0x241c2a8436d80e2 0x4ee09d828086e7 0x6ae01581ab0fb1) (w 0x6921bac50116e1 0x70406543778056 0xde627483628197 0x67475b843b0841)))) (q (q (q (w 0xe1e0478a4a86f7 0xe262de83410449 0x1e421785a1081d 0x1ec20a2c1450736) (w 0xf0c4d5438b85f2 0x10e46de89050f0e 0x134403880ad0846 0x2d449b83f3049a)) (q (w 0xac00e80e30726 0x43417c86350b32 0xbd431d87a31982 0x77c3cb879d03be) (w 0x763d387ad0f3a 0x9f41c581830f55 0x166400e810d0f3a 0x3a1200ec1590f5a))) (q (q (w 0x1f8c41b87930462 0xaea056c7e315d6 0x5143c941838c76 0x60c00e41df90d2) (w 0x2a2c5a1897c803b 0x8e414d82a10ba2 0x2c43ce41838b1a 0x664154401d803a)) (q (w 0x8e60a18b408163 0x13e2126c9bf0eb9 0xa6e4df847d082a 0xa04096850f0015) (w 0x743cd412d80e6 0x2d540e18f968543 0x240c2ab81bf00e2 0x2c19a85011e4e))))))) (q (q (q (q (q (q (w 0x207c43187db1092 0xac65d8631101a 0x1964010864d04a2 0x684714864d053e) (w 0xa1614f82848387 0x70e0e182a10c9a 0x6bc222814f0515 0xe04296806d160a)) (q (w 0xac088819f005a 0x193c11482510042 0x32434d406d86ba 0x1c412082d70f16) (w 0x25ac3e18503024e 0x222c0df806d035a 0x203440f88530fb6 0x193c76285ef0c62))) (q (q (w 0x84015822906c6 0x1e2a036c2a104a2 0x107410184231806 0x24ac26d8b4307a2) (w 0x168c010800d0016 0xac40f880d10c6 0x1e2c44a8c028193 0x218c42980c9077a)) (q (w 0x17bc318880d103e 0xac036873f1d8a 0xa2a036c2a10386 0x6c40a7844500d6) (w 0x5ec0968381005a 0xac084819f0222 0x83c11481bf0042 0xb6811864f04a2)))) (q (q (q (w 0x344d4813b0015 0x4b407887948193 0x42440688631092 0xb406485ef0c62) (w 0xb6150802100da 0xcc3bf406d8a56 0xbfa093c2710526 0x49c404413b864a)) (q (w 0x203c40888151016 0x261447e87ca824f 0x13ec0d7815c829f 0xf0c6a580470fd6) (w 0x6bc582419f8056 0x31cc4c4846507fe 0x53c0cf8871083a 0x209c42887930872))) (q (q (w 0xcc40d414f8056 0x1e1a0cfc8210f02 0x3b720b2c84b02ca 0xba44eb83e9074e) (w 0xeb45b282e31bd6 0x260c0b285010252 0x1bb437788ef0ed2 0x67c5aa83350dd6)) (q (w 0xbc204802b029e 0x1684174414f8356 0x40c428083ad1812 0x208c432884d10da) (w 0x54c0d5802b029e 0x9c41228293024e 0xac32a800b0276 0x8449b86530d12))))) (q (q (q (q (w 0xa84016806d0ac2 0x195465d406d9976 0x8403680990016 0xa12036c02d0542) (w 0xbcc0d841278d12 0x2314005817b025a 0x83c01586550212 0x14c45bb412d8042)) (q (w 0xc1405481b10b4a 0x9141499005004a 0x14c02383d50502 0x2456582a50276) (w 0x194c096867d0522 0x1a2406481270ac2 0x1b410782a10042 0x2d52012c02b005a))) (q (q (w 0x31a4811402d8aae 0x28ac1b040478a7e 0x2641b0406d9fc6 0x84036c06d0153) (w 0x1482093c0250542 0x31a4096c52f1f02 0x11a0a7cb510a7e 0x941508b51024e)) (q (w 0x18603080e2808f 0x14ac49b82f70259 0x11c01282a116a2 0x54e1678300824f) (w 0xa84023812704fe 0x9140af4127804a 0x139c63981b101e6 0x2e6c02280b91312)))) (q (q (q (w 0x3b5c290835305da 0x83c1a18329200a 0x2d44344852b024e 0xac01280470542) (w 0xe1c110817a804b 0x5fc015804596de 0x11e00e80250f36 0x5fc0508acb0549)) (q (w 0x11c5b780b980a2 0x112023c0250056 0x24c46040f382fe 0x743cd80f300a2) (w 0xca417640938056 0x2d440798093070e 0x940bf879b008e 0x28ea012c01d0056))) (q (q (w 0xdca023c1030906 0x3ce26f81111e7e 0x11c2f741038bde 0x49e6b98ff0808f) (w 0x596012800f1975 0xa84085806d0a55 0x2a40a7406d82ca 0x594150806d02b6)) (q (w 0x42e5a8812c8153 0x42c04c81530015 0x59401281130152 0x2a6150806d02b6) (w 0x1a2c096c5650601 0x85c13b83450566 0x40142908ed706a6 0x2d4403680a9041e)))))) (q (q (q (q (q (w 0x594012802b0542 0x1b60ec8d80804b 0x7645a184790705 0x190c4fb86488153) (w 0x16dc2d6829503d6 0x8415e806d0cfa 0x2a413f414f84c2 0x3420a9c2a1004a)) (q (w 0x1e94094846d197a 0x19340a987a30f2e 0x53c038865904c2 0x1e7401282a104a2) (w 0x303c0d441538f4e 0x27f47508b4d02cb 0x53c1de8153088e 0x94015826104a2))) (q (q (w 0xa546d841538542 0x19f409380531632 0x14e012864f02b6 0x6fc1ea8f270015) (w 0x136c21e8239083a 0x56c01280531076 0x9441d85ee80a7 0x11041318118833f)) (q (w 0x56c0298099033e 0x2184150825102a6 0x2a42f74119804a 0x168c006844c82b7) (w 0x67e15081530232 0x93411c8f27037d 0x67c0ad8381087a 0x54c08c85a304a2)))) (q (q (q (w 0x407208cc2a1004a 0x3240a785a300a6 0x464107802104a2 0x14e15080250812) (w 0xab40df81430275 0x195400540c9804a 0x11fc1ab4119824e 0x4ec4df80808277)) (q (w 0x14ac49b825f059e 0x32408c827f0103 0x84295893704be 0x14e150802500a6) (w 0x6fc29f81431fb5 0x6041288119991a 0xa840298b51004a 0x941508053058e))) (q (q (w 0x5fc0cb804480a7 0x2e40d28b6e808b 0x1e6c012802b008a 0x462022c01d00a6) (w 0x9440228b510302 0x11600e879b004a 0x69404980810015 0x24dc12f80c90142)) (q (w 0x1e6c02280210a56 0xac012805302fe 0xb045664025803a 0x8ca01ec105007a) (w 0x424462830901ca 0x14e01582ea808b 0x20600685dd0015 0x207a049c63306dd))))) (q (q (q (q (w 0x2e601580a18c62 0xb2064c29d0995 0x9f442488630a02 0x9432c8ec50c62) (w 0x46631887da805b 0x193408c802d0341 0x492016c79d0172 0x1c4044803b0e62)) (q (w 0xac401881104fa 0xb42954125804a 0x49472e80a2805b 0x1e8c07180d907a6) (w 0x943e7880b0c66 0x193401682a10042 0x57408741258cb2 0x122407a88d3065a))) (q (q (w 0x28c0d780090092 0x2ebc72e819307fe 0xe4c03880e307a6 0x9f431987a301b2) (w 0xa8401080250056 0x43432c864d005a 0x240c1b687a28093 0x21b442683350316)) (q (w 0x1934016804910ae 0x126092810d0cb2 0x9f4466820b16c9 0x1f7c3ec87d70fc6) (w 0x196408681250092 0x14ac01680250c9a 0x12632c8103005b 0x3663c087e10f71)))) (q (q (q (w 0x2a040c484490f15 0x218c4458617066a 0x17bc31884df0c0a 0x196402480b9109e) (w 0x14ac08c802d004a 0x36603a80d88093 0x124092c1132045 0x2dbc016c52b005a)) (q (w 0xb601683770056 0x9543428279036d 0x19ba024c1c5134a 0x33c066891b11ea) (w 0x336015881b1006 0x1abc06a88f70cdd 0x200c06681670e26 0x336015881b076e))) (q (q (w 0x150438b83c50921 0x23743a684ed14be 0x1b4436a88871292 0xce419b80cd0092) (w 0x209c2de8501077e 0x1954005802f0532 0xedc40d86370f46 0x207c4108053103a)) (q (w 0x8401588031046 0xb40c28317004a 0xb9c2a040498542 0x10c446e876901ab) (w 0x9bc3aa874f086a 0x33c276413b8bc6 0x1a1443988ef073e 0x352067c07f1816)))))))) (q (q (q (q (q (q (q (w 0x35639387671e96 0x35444380cf04b9 0x15b42c38585036e 0x122c1a0833d0276) (w 0x1a2440a85bd0a02 0x2034405880904fa 0x94015880f1022 0x10c44778edc819f)) (q (w 0x4a43758deb086a 0x2d5419a82e3005e 0x21a400581f91096 0xf2c3d840d590aa) (w 0x35410684ef004a 0x9f414c8cbb0caa 0x33c01080250812 0xb40c283170092))) (q (q (w 0x1f8a024c7ad0542 0x1f643ee83cb0d12 0x1243e787d10fbe 0x94016802b030a) (w 0x33e17083888093 0x28c27d806902bd 0x2406e8541065a 0x79426c8ed101c6)) (q (w 0x1342448a5d2062 0x5a40b5811701ea 0x221c48e88dd0dd6 0x704038825d0daa) (w 0x2d4634806f09a2 0x14fc3198b450f46 0x12408680250042 0x1a24034c2a1005a)))) (q (q (q (w 0x28e1e58aea80df 0x13bc0518c090f61 0x8420480d5041a 0x1bc49b802504fa) (w 0xb408680690f3a 0x13c442a40d58542 0x37f410386fe81bb 0x1a1c0db84ff09fa)) (q (w 0x1a141978331111e 0x26dc428807f00f6 0x13bc0518c091026 0x5bc3d180dd041a) (w 0x1bc49b80d5018a 0xb4150827d0f3a 0x1a40868049004a 0x1d9433c40698f5a))) (q (q (w 0x264419684230b76 0x18fc03886cf1786 0xd640e0858309a2 0x31a45c380b500c2) (w 0x1a2413e853f119a 0x1f741e5820d0fc6 0x1f3c3e887df0fb2 0xa84015804900d2)) (q (w 0x1f12024c025005a 0xb40128f310fc2 0xde408140698092 0x1be02481250092) (w 0x8400680470015 0x218a023c0490542 0x21cc375863116aa 0x28ec07a8f9e80f7))))) (q (q (q (q (w 0x191454084a30892 0x137c30286170b92 0x9f403d85ef004a 0x9442780470172) (w 0x4943d6806f0092 0x1be49b80478092 0x13ec2ad810f077d 0x32ec26f86071d2e)) (q (w 0x14c41383b70b7a 0xac40188231042 0x1240238689004a 0x32c203dc06f005a) (w 0x39344db86ed15ca 0x186c08782110916 0x3a5c32284fb0ab6 0x9f401584df0c0e))) (q (q (w 0x11c3448cbb004a 0x1ec037802d0092 0x1d9c30d8e8c80ff 0x1b7c32284fb0f8e) (w 0x1e3c18e8e970346 0x3c6c19a84df0c0e 0x40c4426886d199a 0x1fc4088f3910ca)) (q (w 0x1a24012806f00f6 0x1be0168049008e 0x12403781130a19 0x40a680d880f7) (w 0xac41088271036 0xb43448025003a 0x24dc08987a30ace 0x1ec024804700de)))) (q (q (q (w 0x43c3f0879280ff 0x32c443489b71e36 0x940158aeb10a2 0x212c0a680688147) (w 0x44c3d1802d0056 0x124023806f126e 0xea424d875880d3 0x169c33383e705b6)) (q (w 0x3afc79186c7097a 0x1a410685bd1616 0x1b7c3b987691306 0x1bac37686ef10e6) (w 0x74051833516aa 0x24dc2b3802d0d12 0x1ec024804700de 0x1a6012807f04fa))) (q (q (w 0x5344ea87e10f8d 0x40c4426886d1812 0x1ec03f80691e72 0x1bc08987a3126e) (w 0xb401580470d12 0x2332023c049004a 0x11c02481190226 0x73439b8e4e8093)) (q (w 0x7b41d480110ada 0x12f439989a70d9e 0x1a243f1876d066a 0x1f7413e820d0092) (w 0x11c3e787d10fbe 0x94016801d0056 0x3c8c1728f208023 0x207482483670cce)))))) (q (q (q (q (q (w 0x152c280850507ce 0x1b8c4c185bd077e 0xc7436f87670dd6 0x91c008402d841a) (w 0x2d52008c01106ee 0x240c2ab817304a6 0x222c42988490a02 0x30c05c83350c62)) (q (w 0x11e0128659109e 0x3b2024c0710839 0x6fc196896b058a 0x2f5c4db863f0016) (w 0x9c42f68eed072a 0x110421e85d10f16 0x83441d84db1e36 0x17bc445881f1092))) (q (q (w 0x1e7432786310e7e 0xa84010802b10c2 0x1a60238011004a 0x1c40ca82130265) (w 0x2a421e83d1083a 0x218c429881f0016 0x3431885ef101a 0x4415080210056)) (q (w 0x5cc18e406f80d2 0x212410683350a02 0x2034431888b10a6 0x1bc05c86310e7e) (w 0x11e012804700d2 0x3e747708eab0cf1 0x2a34034c1bf0ba6 0x1af4190864d0a7e)))) (q (q (q (w 0x16344308b570c9e 0x11c7d1902280df 0x1ee29580478022 0x2d0c03fc5a50c89) (w 0x2bb429940a39762 0x5c45a08067048a 0x1043988d6f09a2 0x298c3bf841d081a)) (q (w 0xe0421e839507aa 0x32ec32a800b0146 0x200c40588151012 0x24dc12f80210056) (w 0x1ec02380250d12 0x1e4a033c2a10022 0x2c4348f1b072a 0x34205cc82710a2))) (q (q (w 0x1d4518837d1d12 0x14041ca80cd0f02 0x20741db881b0016 0x10f405c83e5096a) (w 0x19c65d86550146 0x11c344807b126e 0x9415080210022 0x1d44d340c38056)) (q (w 0xe545a0878704e2 0x212c00581bf041a 0x123a03ac43d0702 0x1072062c00b072a) (w 0x302403882711f12 0x10f4062820d0412 0xd7c57640cd866a 0x1d403283950372))))) (q (q (q (q (w 0x45c09482110016 0x2e40618335019a 0x32ec32a80a3087a 0x1ec49b825f00ce) (w 0xa84010802b0d12 0x1960238011004a 0x202c40a84c51011 0x1d65d5841c80cf)) (q (w 0x1c477d807b8896 0x2144000888f1e36 0x74015882710b6 0x2e603380dd004a) (w 0x30e40e8f1d1035 0x33602389370f49 0x9c45d58049134d 0x1262c684b9087a))) (q (q (w 0x112c1ba81290941 0xcd40248967019a 0x37410680b90186 0x14ac49b868900ce) (w 0x159c2c68fa30f46 0x94015804700ca 0xfba023c7970022 0x1962238b89169a)) (q (w 0xafc033c0b303a1 0x1bc5d5853f0d16 0x16347fb83191492 0x2e622382d100ca) (w 0x327c1f980b30439 0x15f40798af313fa 0x1f0a059c44710c2 0x137c0ec80f1181e)))) (q (q (q (w 0x18c42f7884910c6 0x111c01080b3109e 0xa8400880470172 0x2c9a059c02b004a) (w 0x14fc34582bf00ce 0x29240378bab149a 0x2cc2c68ff70632 0x111c01282a10056)) (q (w 0x1dfa033c011008e 0x43c108839500b6 0x28c1c68c0f0016 0x200c65d84df0caa) (w 0x111c15080210056 0x1a24023852b034e 0x16e008802500ce 0xafc1388c5d0189))) (q (q (w 0x2d842e0810f0422 0x2a04051838d181e 0x16c65d84df0caa 0xac344852b034e) (w 0x111c01282a10042 0x16e0338011008e 0x6fc535857517a5 0x16c7fb862700df)) (q (w 0x4402382a100ce 0xddc12380118f2e 0x1cc42a240118022 0x3a4787889509a2) (w 0x8cc18480710122 0x207c13e8109008a 0x18c476285ef10a6 0x8400880250056))))))) (q (q (q (q (q (q (w 0x16e29580479c52 0x1fec1e586891001 0x1fbc3f687f70ffa 0x11c012801d0056) (w 0x151c3dc406780b6 0x1e044dd8237022e 0x61c32a81090016 0x24dc31b881b0f46)) (q (w 0x208440e881f104e 0x9401588031046 0x19c34480210022 0x122a059c04700b6) (w 0x231440482590a02 0x18dc04b800d0f46 0x203440588150016 0x8400880250056))) (q (q (w 0x11c02d80670d12 0x4dc07587c68173 0x1d9c78b8e4d06d6 0x1aa446e86df0dd6) (w 0xad47ab89850636 0xc2408b812f04b2 0x25c0598109118a 0x2e4005800d0022)) (q (w 0x8402d80470d12 0x30e015802500ce 0x18dc19a856b1615 0x33345198f6d1ed6) (w 0x2c00680c30f46 0x1a2401080250172 0x2cc023805b00ce 0x4402380670b6a)))) (q (q (q (w 0x2974544818e808f 0x1e8c1c98109009a 0x8400880470c66 0x2972026c52b0542) (w 0x424244405b8212 0x1a2432786330f46 0x19e00882a1008e 0x8dc08783fd0059)) (q (w 0x209c40d81870f02 0x200c4118821103a 0x1e8c319800d0056 0x2c008809700c2) (w 0x134150802100ce 0x122a016c047004a 0x140450c80b3821e 0x20544078809039e))) (q (q (w 0x3400880250056 0x134c1e684ea8173 0x2d9421a8431096e 0xf2c42581f905c6) (w 0x1ec45aa86eb11de 0x94204827d0172 0x2e63d1800d005e 0x1cc474c84b71991)) (q (w 0x28640f787c70e42 0xcd431989d504e6 0xb941f689008187 0x37ac1d384d303d2) (w 0x2d9436786c705d2 0x140419a80c305c6 0x21344368f3910ca 0x9400e80b91022))))) (q (q (q (q (w 0x1e8c319800d0022 0x30e1d48afa8173 0x1ccc25e85070a0a 0x83419a86cf05d2) (w 0x2154423885b04fa 0x2e4405885717b6 0x25c0068061005a 0x159c00880670016)) (q (w 0x84012804d008e 0x2a2402d402d8542 0x1e8c31985b4809b 0x11c150802d009a) (w 0xf5420e402d8022 0x17c415c8d28808f 0xf4c2e6843d071e 0x11411980910152))) (q (q (w 0x940158fa30212 0x408c008852b0042 0x136150802d0a56 0x6c44ba81fb03a1) (w 0x36dc06d80e50882 0xc2414e81fd0122 0x42426d80450466 0x407401080250056)) (q (w 0x17bc00886890812 0x16e01682a10d12 0x2a345ab832100d1 0x1af429f805b0b1a) (w 0x102480e86890c9e 0x16e02682a1005a 0x2f6405482b10831 0x244c005829d0122)))) (q (q (q (w 0x940158109008a 0x17bc00680110042 0x16c01682a10b46 0x3e740e84045809a) (w 0x374414d809107be 0x2d14489800b08b2 0x340228a8d17d6 0x94015853f0b46)) (q (w 0x4401682a10042 0x7d2006c05b009a 0x195400580a3087a 0x1e2a022c0210212) (w 0x267c211844b182a 0x3dac7b6880d0016 0x840158ca30c6e 0x1e8c01283c1126e))) (q (q (w 0x13402d800d008a 0x16d4008802d0542 0x19e00682a10022 0x26fc034c5a51cf5) (w 0x84005809700ea 0x44006805b009a 0xb4033858d0542 0xa84008800d0b6a)) (q (w 0x1a2402287a2801b 0xb442986310c6e 0x3402680110542 0x1240348bb080b7) (w 0x18cc344885b066a 0x83402d8fa30f46 0x34405881d10aa 0x94015802d009a)))))) (q (q (q (q (q (w 0x137c08480c8801b 0x9471480210bde 0x14ac016c00d0022 0xc242cd8a7e8093) (w 0x2bea026c1091476 0x1f0c1d483eb0a26 0x12f439982e90d9e 0xcd4106822704fa)) (q (w 0x3db4406881f0b7a 0x1e8c5198ccd0c6e 0x1241508689009a 0x44012802b005a) (w 0xabc6434049801a 0xf04022899f15e2 0x84344852b126e 0x124223802d0542))) (q (q (w 0xb60068011004a 0xefa022c00d024a 0x1ee408783fd0a12 0x14c40d82270b7a) (w 0x200c41188271042 0x12600880250056 0x20541138c7d0165 0x14ac34480250056)) (q (w 0x340088045126e 0x141406186ce809b 0x3c8c10684bd0a0e 0x1efc3e285bd13ae) (w 0x26da02dc27d0f96 0x1240128cb11896 0x43c026852b126e 0xac00680450d12)))) (q (q (q (w 0x19a423486da80cf 0x212c0b1902f17f6 0xad40a4830680d3 0x19c0348ebf00b2) (w 0x23bc3b4898300b6 0x1bb437788870dbe 0x7413e8ed10dd6 0x44c3d18567004a)) (q (w 0x13429589370092 0xa843448227021e 0x3401680450022 0x296c4ea40598056) (w 0x47c3558c090786 0x21b442687c71e72 0x124012822700b2 0x44344852b126e))) (q (q (w 0x136026800d008a 0x39ec0fb85751919 0x3f41908eb303a2 0x16347fb8a49008a) (w 0xb4813804d088e 0x44012802b001a 0x5fc11382f0801b 0x193432c8087004b)) (q (w 0x24c006402d88e6 0x1a2449b8048808b 0x1e6c239802d008a 0xac008800d003a) (w 0x27040408024805b 0x114344802d02fe 0x4400e879b08e6 0x3542012c00d0056))))) (q (q (q (q (w 0x236459384e515ae 0x65c223857d05a2 0x1e6c4e08473004a 0x44006817f00a2) (w 0x1e5a006c01d0056 0xac150800d0246 0x32c2084011821a 0x164c0e4402584b6)) (q (w 0xedc166881a805b 0x116015800d102e 0x21a00bc0171789 0xa84006802b0246) (w 0x13600687a08093 0x3d5c08b8a890605 0x19242688d8511ba 0x18c44068863066a))) (q (q (w 0x344ed8c790bea 0xda43268251021a 0x14bc15080110212 0x408c15080110212) (w 0x22c39781f280b3 0xb7467882651286 0x19c227894480cf 0xf1c07388c500e2)) (q (w 0x4244ed88490c1e 0x2534489830280cf 0x19c40640758212 0x12c42fa86310e7e) (w 0x183c07388c5011e 0x16408689db00ea 0x440848369001a 0xa8400882970542)))) (q (q (q (w 0x1d43074059a046 0xda4084830d16a2 0x1643d64067801a 0x3bd447340598f4e) (w 0xf1c3dc82370c42 0x14c327881b05ba 0x205c401864d1042 0x14e015800d06aa)) (q (w 0xc343108ef5187d 0x1ee43988237122e 0x200c28080f108c6 0x1d6015800d102e) (w 0x121c7dd82370f01 0x1d440d86591042 0x205c1aa8053104e 0x3402c802b1006))) (q (q (w 0x14e15080110212 0x96c6c2896b0a45 0x45c44384d10262 0x7cc0e084cd031e) (w 0x20341868029118a 0x29b4119824b0bea 0x9f43188109001a 0xfc4331851480eb)) (q (w 0x179400a814b092a 0x6c449f85450a86 0x2be40e084b11e76 0x5dc274802b061a) (w 0x3c3c3ab87310cb2 0x244c462864f00e2 0x4403a8b390212 0xa84006805304fa))))))))) (q (q (q (q (q (q (q (q (w 0x2c2449f401580b2 0x160c00a8157021e 0x193c32c853f05b2 0x23140388f0f0eae) (w 0x2ce413e802b1226 0x164006805300ea 0x5615080110212 0x20600682491009)) (q (w 0x18b425682d50611 0x246084830d031e 0x3c2c040823d136d 0x206006802b100a) (w 0x1c3c3988879167d 0x2c9446280711e1e 0x2440ab80810856 0x9f4084800d0c9a))) (q (q (w 0x25e78782a28123 0x118c23389cd1009 0x134447788dd0996 0x393449486eb0de2) (w 0x340158985021e 0x25c14640a384fa 0xe1446280710592 0x12c40b681c1025e)) (q (w 0x22c186800b031e 0x5404880a302ae 0x14c13e80751672 0x3402c802b0212) (w 0x1eb481180110542 0x2be43108f0e802b 0x25a029c10900e2 0x16641984b10a4a)))) (q (q (q (w 0x276a00ac0150f4d 0xaaa03ac48106d2 0x276c00584672006 0x23bc1b4808b8212) (w 0x202428084630e4e 0x19540068805102a 0x22c231882a8123 0x26147ab871f11ba)) (q (w 0xaac0398259022e 0x424006802b0016 0x22c00282828117 0x195403a86890122) (w 0x541508109001a 0xa84084852f0022 0x22e65d80758022 0x414048c12d1639))) (q (q (w 0xa840458b510a5e 0x54008800d00ea 0x1ec41e587aa8023 0x4343ce852b0d12) (w 0x1e9c3d680150022 0x1b7c7ad83068023 0x393436786eb0382 0x4200ac20d04fa)) (q (w 0x90a03ac5ef0006 0x3dc81d85550702 0x22e0cc851d0262 0x24da04bc1050a1d) (w 0x15c0e540a380ea 0x1dc02240b38c0e 0x1f4440b87811042 0x3372022c00d0056))))) (q (q (q (q (w 0x1dfc407828900ee 0x343e788051012 0x1e0c601883080ef 0x1c7c25280d28173) (w 0x1e3409481d3078e 0x30e19a87790f0e 0x2d543ee833b0dd5 0x2e406182891806)) (q (w 0x158c233804500ee 0x1a245408535015a 0x3426f80570166 0x28c03a80110a56) (w 0x1eb465c80458542 0x217c0228cba8187 0x4147ac40458186 0x8fc17782750016))) (q (q (w 0x3ee43ba40c38332 0x2be29a80ae818b 0x345c05d88c904cd 0x95c0ce8043009e) (w 0xc540054095812a 0xa8414180448177 0x1e8c059877e8193 0x205463e863715c2)) (q (w 0x2014406880f0f6e 0xac00684991022 0x25614980948167 0x2a0426688cb0739) (w 0x32e26f80570212 0x18dc41780c51999 0x32c3d18a331eda 0x15843298005012a)))) (q (q (q (w 0x1a24059802b0932 0x14ac02280c3001a 0x4403a80a30542 0x18dc062882e812b) (w 0x1e8c5198f6d051e 0x32403e80ff0f5a 0x1a2424c80b3012a 0x114006802b0186)) (q (w 0x1d4150852b0146 0xa418640758022 0x424536818f0c1e 0x14ac42e4095801a) (w 0x207c406896b002a 0x1e8c2f78ccd0c6e 0x6743f08db70446 0xa8402280750056))) (q (q (w 0x3bd45f240a38022 0x208c40b881f0f02 0x2ce0158621001a 0x20343bf842f018d) (w 0x2b32061c00d100a 0x32c68285530332 0x42432b84cd00ae 0x18c431b87a309be)) (q (w 0x2542f740c7801a 0x3a6c42e852b012b 0x30c03c808b1092 0x10bc03a802b0c42) (w 0x31c41780a30f16 0x3400882a1008a 0x393c0f68d108117 0x127465683a50032)))))) (q (q (q (q (q (w 0x1bac37789431306 0x22c4b58e4d127e 0x2cc0158621003a 0x20bc051878b00f2) (w 0x441508045018e 0x31c42f8075001a 0x6602282a10022 0x43c34481750699)) (q (w 0x445a8802b0fc2 0x51440740458032 0x27fc18d40758efe 0x1bac49f86df0382) (w 0xccc631811f00f2 0x22e3e2878d1096 0x1ddc3df842f05f9 0x20404580150666))) (q (q (w 0x664457408b84fa 0x4449b81090116 0x137c7728e668117 0x2d4400886330f46) (w 0x12ca051c0190542 0x3bc68f84770b4a 0x15c2e185c51502 0x2ce3f0800d09be)) (q (w 0x3cf43eb814d0f65 0x42c07a807102d6 0x21cc05987a30a5e 0x1f840228ed10dd6) (w 0x24dc29580870056 0xa8400c80a30d12 0x149c3c340458022 0x1f5a059c087016e)))) (q (q (q (w 0x250c3b980b31782 0x2e476886eb10e6 0x2b42ae8077066a 0x15c35d85350d92) (w 0x3400e84b509be 0x24dc29580870ace 0xa8400c80a30d12 0x29202bc0450022)) (q (w 0x14bc085801f1f02 0x28c295804500ae 0x7e00c800d0542 0x137c2a780370aa5) (w 0xac319853c806f 0x21cc7af40458022 0x43c0868e4d0dd6 0x114006802b0d12))) (q (q (w 0x1a240874057803e 0x11449b40778056 0x206c00088208147 0xac40187d119ae) (w 0x15a000c00d003a 0x2aa02bc0110fc2 0x329c13e879d1d76 0x27c3e940a5801a)) (q (w 0x7434480e1014a 0x14ac051800104fa 0x329c00c8567008a 0x1eb4006801f00ae) (w 0x145c12b80ae8003 0x19c0058b13027e 0x19641cb864f0a7e 0x2ccc006801d0056))))) (q (q (q (q (w 0x18cc3d1801109be 0x1fb200fc0010032 0x4243d887b501f6 0x7414787e106f6) (w 0x1922022c6330f46 0x318c37789830776 0x1fb43be87b50512 0x3400e802b0fde)) (q (w 0x11401b8199052e 0x400c800d003e 0x4431987a309be 0x115428b8552803f) (w 0xeec0124045833a 0x1bbc44389431306 0x10bc03c8c630dd6 0x1fb43f8877d0f6a))) (q (q (w 0x3400e802b0fde 0xc343168648804b 0x6640128109099a 0xac0228621006e) (w 0x18cc3d184df001a 0x7c00c80010022 0x1fbc13e8fe080af 0x108c32481090b06)) (q (w 0x6741bd854f04d2 0x137c000801d0056 0x7c00886330f46 0x39c0538c8480f3) (w 0x42451d86710012 0x188401b8199004a 0x2ccc00f805700f2 0xac31987a309be)))) (q (q (q (w 0x40088019001a 0x18c01f87b4803f 0x43c7f187f10fea 0x37c0a3804f0f62) (w 0x23c49b8689022e 0x74015828f04ae 0x145c8044025801a 0xde02284e309ca)) (q (w 0x40ce807f1d21 0x1fd201fc011003e 0x1a4434404582c2 0x260c02d8045002a) (w 0x1bbc36f88ef0ed2 0x126472686eb0dda 0x1dc27d89070916 0x138c27287a32012))) (q (q (w 0xdc295803f09be 0x7401587e1004a 0x4400c8567001a 0x24da012c01f0002) (w 0x3eec413403f803e 0x200c40b87811042 0x2012022c00d0056 0x2002027c00d00ea)) (q (w 0x1fb43f88063018a 0x3400e802b0fde 0x414084809080af 0x1a2402b8b510a5e) (w 0x381c6064057801a 0x40cc8ea70aa6 0x1a43d140638022 0x77c00a808b00b6))))))) (q (q (q (q (q (q (w 0x23bc3b48983009e 0x1bbc44386df1286 0x20472686eb0dda 0x1a240228063021e) (w 0xac3108567003a 0xfc29580570542 0x40128019003e 0x20dc19a8014808b)) (q (w 0x18e00688051062 0x6d4121812f0255 0x1d61508199181a 0x77c00a806900b5) (w 0x23bc3b48983009e 0x1bbc44386df1286 0x43c72686eb0dda 0x434344806300ea))) (q (q (w 0x137c27184e50f46 0x14ac02b82a1008a 0xac00f8025007e 0x642b38011003a) (w 0x2dbc000c7ad0002 0x24c00040118056 0xac24b8010802b 0xd2008c00102fe)) (q (w 0x4600880010056 0x8042718d1f0179 0x30200cc6430c8a 0x16942c58d1f1a2e) (w 0x21450680430032 0x1d7c01b8db70016 0x743cd801510de 0x40bf801102b2)))) (q (q (q (w 0x4146d0817a802b 0xffc06b812f0016 0x8fc703845f181a 0x340bf8ea71ab2) (w 0x43cd801102b2 0x1e7a008c015003a 0xac00a80111f7a 0xc02440018002)) (q (w 0x6fa001c7971976 0x2d44128853f063e 0x743cd900b0302 0x2d2a008c0010b1a) (w 0x4024801589be 0xc2a00cd0230006 0x7dc0ff854d143e 0xa8431381bf1cf6))) (q (q (w 0x33a407e84df1692 0x642d9823b08a6 0xc2c6800d0092 0x2dba001c7970002) (w 0xc0bf88ab0552 0x19a001c0010056 0x4400681091f62 0x17bc00182a1012e)) (q (w 0x3bf45bb40118022 0x6fc7ce8ee108c2 0x7540be8dcb0082 0xc34097858d1676) (w 0x76c084800b0466 0x408c00681570002 0xc15080010162 0x4c404a40198022))))) (q (q (q (q (w 0x2ce4082824b02fa 0x4415081570032 0x17ba00cc003001a 0x24053401d80a2) (w 0xac0d882a702f6 0x2a9a00fc109001a 0x3411a803904da 0x18cc3d181091b96)) (q (w 0x61415080010b1a 0x5400f40258006 0x2ce431987a3004a 0x6400080030542) (w 0x1a24008c1850022 0xf1c28082de802b 0x202440788150efe 0x7e40f88efa8033))) (q (q (w 0x1e240aa8854803f 0x14ea012c82d10b6 0x1f2c42882311962 0xde0088936806b) (w 0x2ec04d81c70651 0xa84001852b0016 0xd0c03e40398022 0x3408480730072)) (q (w 0xfe00182a10022 0xc150803d18d5 0xa8400882c6808b 0x18dc3d480498002) (w 0x6201fc03f0f46 0x202c4028689008a 0xdc0ac80110a56 0xc006803f02ae)))) (q (q (q (w 0x2b6475f40458542 0x3bcc3c6878702e6 0x1e32027c3350212 0x13c106884b1e0e) (w 0xcd4026801f009f 0x564008852b09ba 0x3400a8045021a 0xa8400181db006e)) (q (w 0x14ac0ed8025007e 0x11408681590022 0xc006803f002a 0x3bcc116878a803f) (w 0x18dc1068335105e 0x7c3d18a331eda 0x4340ac80110a56 0xfc0ab8015008a))) (q (q (w 0x961508003001a 0x7c2bd85751cf5 0x4008800d004a 0xb0c15681be803f) (w 0x4432a8038804b 0x3fc65740398542 0x2034677828300be 0xe43d18637105e)) (q (w 0x540878985001a 0x97c012802b003e 0xa84008852b006e 0xe602480010006) (w 0x45c53384d10321 0x2be44ed88c508ce 0x20144048019007a 0x540a8898502b2)))))) (q (q (q (q (q (w 0x34295801f006e 0xc08480110caa 0x6600080390542 0x20ac4188173186d) (w 0xc3201fc7bb106e 0x10c55480bf0036 0x2be422b800b118a 0xfc01a804f007a)) (q (w 0x4242ac86550032 0x261412f810d02b2 0x54006803902a2 0xc295801f006e) (w 0x6600080110542 0x18dc4178d391019 0x3dac5198f6d0cc2 0x14ac00680190f46))) (q (q (w 0xdc00f80150022 0xd441b40198072 0x54400c8405102a 0xdc00f80150072) (w 0x340158159021a 0x6600080110a56 0x97c01285b50505 0xa84001852b126e)) (q (w 0x1f0a00dc0010022 0x20bc424885d1a72 0x343d8879d018e 0x4400d82a10a56) (w 0x640588037002a 0x1ba001c0010006 0xdc12f80030476 0x44150852b0032)))) (q (q (q (w 0xe18980018002 0x2006c6510001 0x196c0004011868e 0x661938000802b) (w 0x200dc1410001 0x4e4000401f827a 0xae1958000804b 0x201ac65d0001)) (q (w 0x75c00040378696 0xf61a480008073 0x201fc2cb0001 0xd4400040438436) (w 0x1264968000808b 0x2026c21f0001 0xb4c000404f822a 0x16e633800080af))) (q (q (w 0x202fcb670001 0x38340004063869e 0x1a608e800080cf 0x2037ceaf0001) (w 0x174000407394c2 0x1d6127800080bb 0x203bc3110001 0xc8c0004079842a)) (q (w 0xe00185d680fb 0x2009c0130001 0x8140464001927a 0x2cbc02e407f83ba) (w 0x311431789ec8103 0x1c3058ed70052 0x22c7fe805e8117 0x1e603c800510ce))))) (q (q (q (q (w 0xbec01582951b89 0x6fc093805f0072 0x8404083bd00d2 0x10cc6d2836a8057) (w 0x1f4026806704e2 0x218c0108f270016 0xe6018881f001a 0xca026c3bd00d1)) (q (w 0x6fc026878b0512 0x218c40f85010072 0x17bc318873f1092 0x3400a80810062) (w 0xac46040338f5a 0x3e42015c03100a2 0xf641de818d03c6 0xe0421e82388073))) (q (q (w 0x13679380a9037e 0x6fc036843d008d 0x1f404c80811632 0x17bc02680210016) (w 0x5401580810066 0xae0d080351986 0x24e4477860109d5 0x37cc23183650e4e)) (q (w 0x218c40f83c70a02 0x18c42fa873f1092 0xd401887ad001a 0xce66180150056) (w 0x175403585c1080d 0x3c9c05481bf08a2 0xf6403b83e30016 0x212443184030f16)))) (q (q (q (w 0x17d439f80790fb6 0xcc00685ef0c62 0x330c00a8081006a 0xdc00e81a10056) (w 0x4e0098cba803b 0xf402b401d803a 0x16e430c85628057 0xcc2518a7e8067)) (q (w 0x16aa019c4df0ac6 0x403c1bf8649076a 0xf82019c4df0066 0x27446a88a7d07ea) (w 0x1fca01ec447169a 0x1922023c01d001e 0xdc26f81110b3a 0xd400e8cbb0102))) (q (q (w 0x5942a7404d808e 0x111c01884df0222 0xdc00e80650072 0x98c02e4039808e) (w 0x49c01e84e515e2 0x11c00e806500fe 0x264645822a807b 0x111c0068039007a)) (q (w 0x54023801d009a 0xd401985ee8073 0xe400e80370067 0x18481140138026) (w 0xe67158036803b 0x4c01c8b5100b9 0x8bc63880028027 0x4600883708007)))))))) (q (q (q (q (w 0x172001c0030449 0x21c715403983aa 0xd040f48002807b 0x394c75c8881067a) (w 0x9f401d875711a6 0xd440d40038106 0x5c2688121075e 0x208440e83550b7a)) (q (w 0x20c2b38031104e 0x23740d94017896a 0x96c36b86d50b06 0x20c215805d0382) (w 0x33c487404784fa 0x172026c27d127e 0xec3ab804d0382 0x9f4023885510b6))) (q (q (w 0x408c0418567002e 0x18742858664802f 0x39ac026843115f6 0x1d5c3b882d9086e) (w 0x1e82023c03b0e62 0x540098e2b002e 0x16f40234017801a 0x1cfc318886310a6)) (q (w 0x2842fa827d0106 0x4c7158031002e 0x5e3d6800d002a 0x108c08d8c0f0f95) (w 0x8c4428840f2026 0x21a401d870f006a 0x28ea023c0130106 0xbc00180f5026a)))) (q (q (q (w 0x28147da40038016 0xd400185bd005f 0x11c041803b0eae 0xe009827d09be) (w 0xee45380551e1d 0xb40378b470005 0x199a001c56709be 0x2bec39d861d14ae)) (q (w 0x10a42138e4f03da 0x16f4791804d1f6a 0x1dc4001883f108a 0x9f4319803b0eae) (w 0x342b38083007a 0x4c7158015002e 0xb626f802e8007 0x3b443c187e1152d))) (q (q (w 0xb43ab86f3081a 0x205c7b986331052 0x4c018800d0006 0xcc7158017002a) (w 0xe3cb87ad002e 0x16345f580f90af5 0x38ac00a853f001a 0x1e02001c1850006)) (q (w 0x1bc1ad800b0112 0x207441184d10b06 0x3e8c05a8061170e 0x4c2d4881f0226) (w 0x5e31880210062 0x70424480f512e5 0x4c1ac8c6900de 0x5b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100617327558790),(1,113260301803552),(6,253),(7,1843415),(8,12953493680),(9,46),(10,235),(11,8338860667052615008288),(12,1466523),(13,14698143899),(14,127007485706355),(15,10671579275),(16,13893034119),(18,10671579283),(21,58337386221991740048621714),(22,38386042735236656663518087536070352910),(24,1581239),(26,219),(27,114),(28,15503646889),(29,130872971697813208642609166),(31,12282388627),(33,11611234443),(34,12684992669),(36,10671579270),(38,61147023387113378019977302490533330958),(39,118210788769938),(41,8782877634586877454357886777024559),(44,39881383643385304237785020572436398127),(45,118208238706835),(46,1499302),(48,127008023109774),(49,824258249020907674),(55,14429905043),(57,968374535870177415),(58,8707709976289488240779),(61,76171219020335036056608910),(67,1499200),(73,942113),(83,7600707155339020124207),(193,9335137995815990509615),(194,1884275),(199,8043748798918967836787),(240,1035920284480225327),(243,1080969475564634159),(268,8855234387083904811055),(309,69823804979453883109654575),(323,1085495614509203503),(339,571993284664878967660584419375),(347,76171219020334487576166447),(415,1135034661728338035),(487,932345738851205255),(569,15033958433),(599,8892371098201591709877),(600,1080987069696835665),(671,15705333875),(697,1585386372356243488),(701,1085494518957654222),(735,1040432129908031626),(743,138553968631923),(759,15436791923),(762,126457662562382),(774,8043748803866770071667),(775,569518312461471699435135221875),(784,1080969473349263407),(788,138554035830899),(1122,968374535870169230),(1209,14508844000472858901004302),(1245,932332544376094859),(1384,100617260621971),(1404,87420973490319),(1436,127005875232903),(1439,827009236169709322316370542671),(1442,127008761307337),(1480,932325396946477190),(1569,1657454962584191024),(1606,132506655146150),(1663,7932816108707785031814),(1666,968383331963191431),(1673,127008760971369),(1812,15436529779),(1813,1491059),(1826,1085495067438088337),(1834,7895918111459421577231),(1890,131956831314032),(1927,15975704609030874193934),(2001,132506655056079),(2010,13577312604388730609711),(2030,932332544376094855),(2031,968387730009702535),(2035,131945757810735),(2040,8634058125027579117706),(2065,1753203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x16f40e08d131f69 0xb4422883f009a 0x4c13e803b0eae 0x14fc00b86310c66) (w 0x1bc5c8402f801a 0x2104030802d0c42 0x840188013005e 0x72016c53f0c66)) (q (w 0xc00a802d00e2 0x39143c2401d9c56 0xcfa016c27104f6 0x3952017c97301ea) (w 0xb4017807100f6 0x16346468fa30382 0x18cc009800d003a 0xc00a853f002e))) (q (q (w 0x18a2001c1851c56 0x17414381e10376 0x24c0018796802f 0x761cc818e8007) (w 0xc00980a719fd 0x4247f38f0e805b 0x310c02c402f80e2 0x13c022838500ea)) (q (w 0x1d5c0d88063037e 0xbc0f386210962 0x2c042804b0082 0x4244628087054e) (w 0xbe31987a30072 0x2ce4017803f15a1 0xbe71580030026 0x1c3c3988573167d)))) (q (q (q (w 0x1bc08488c500a6 0x17bc76288530856 0x4c318802f0bea 0xa017ce2b0006) (w 0x1cc2f740338b7e 0x7c012800b0066 0xbe0018e2b005e 0xce00a80351fe1)) (q (w 0x2a01cc1070c19 0x8408489bb00de 0x38ac01780032046 0xbc71580210092) (w 0xada010c4730006 0x38a4017c0130306 0xee01080150a7e 0x1c0838d05031d))) (q (q (w 0x163419f403d806a 0x8403781090c1e 0xec01a800d0006 0x14fc2bd85ee807f) (w 0xfc01080150083 0x8c0c78040807f 0xfc003810502fa 0xc01d8015006a)) (q (w 0x9ac71440078042 0x14fc00380130047 0xca01ad023002a 0x1404e8fdd004e) (w 0x160038003006a 0x2d142c684af0c51 0x4c084800d002e 0x5429f80210006))))) (q (q (q (w 0xc2200bc005000e 0xc00b89bb0002 0x141e78007000a 0x72000c003000e) (w 0x1608380250036 0x63c0148019061d 0x9400f800b0036 0xec00080030212)) (q (w 0x160028e288003 0x6fa000c0012045 0x173c003c2190022 0x66c57c81788017) (w 0x2e021800a8023 0x1c01881bd0055 0x4401685cf0016 0x40018013001a))) (q (q (w 0x5429f8031005e 0x40188e290002 0x5f40cd80a6800f 0x1c004810100b6) (w 0x408c00080030026 0x1c01e8002800f 0xc0248007a046 0x401880048013)) (q (w 0x408c0048003000e 0x5429f8022800b 0xc400180131fbe 0x122000c0050002) (w 0xc000801b0072 0x408c0079023000a 0x6e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h12 h59 h61 h76 h92 h95 h111 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R u59 Z2926 59)⟩,⟨Z318,Z1197,Z2102,Z3323⟩,⟨Z551,(R u59 Z1357 59),Z2332,Z3651⟩,⟨Z779,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R (R Z2010 u111 111) u119 119),(R (R Z2989 u50 50) u60 60)⟩,⟨Z346,Z1224,(R u98 Z2148 98),Z3427⟩,⟨Z630,Z1478,Z2364,Z3741⟩,⟨Z817,Z1799,Z2710,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),Z2042,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z403,(R Z1259 u17 17),Z2198,Z3496⟩,⟨Z660,Z1515,(R (R Z2458 u47 47) u64 64),Z3806⟩,⟨Z917,(R u98 Z1841 98),Z2762,Z3952⟩⟩,⟨⟨⟨Z277,Z4155,Z277,Z277⟩,Z1158,Z2061,Z3177⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),(R u124 Z2257 124),Z3591⟩,⟨Z723,Z1551,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3857⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,Z1958,(R u125 Z2945 125)⟩,⟨Z330,Z1202,(R Z2112 u97 97),Z3328⟩,⟨Z557,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2339,Z3682⟩,⟨Z786,Z1765,Z2666,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u81 81),Z2017,(R u124 Z3003 124)⟩,⟨Z350,Z1228,(R u98 Z2157 98),Z3456⟩,⟨Z634,(R u125 Z1493 125),Z2370,Z3759⟩,⟨(R Z824 u76 76),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),(R (R Z3934 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4127,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2046,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨(R u1 Z415 1),Z1271,(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z670,Z1528,Z2472,Z3816⟩,⟨Z935,Z1872,(R Z2778 u50 50),Z3958⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),Z2065,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z452 65),(R u18 Z1308 18),Z2276,Z3613⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u59 Z2596 59),Z3874⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2898,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1046 u17 17),(R (R Z1983 u47 47) u55 55),(R u125 Z2955 125)⟩,⟨Z335,Z1213,(R u34 Z2119 34),Z3339⟩,⟨(R Z561 u76 76),Z1399,Z2345,Z3697⟩,⟨Z793,Z1780,Z2680,Z3915⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4109,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1087 18),Z2025,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z378,Z1233,(R u98 Z2163 98),Z3464⟩,⟨Z648,Z1502,Z2376,Z3764⟩,⟨(R Z829 u76 76),(R u98 Z1826 98),Z2736,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4132,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2053,(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u1 Z423 1),(R Z1282 u81 81),Z2223,Z3538⟩,⟨Z701,Z1534,(R (R Z2482 u111 111) u128 128),Z3829⟩,⟨Z950,Z1880,Z2793,Z3966⟩⟩,⟨⟨Z300,Z1182,Z2083,(R u125 Z3210 125)⟩,⟨(R (R Z507 u66 66) u76 76),(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨Z752,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2623,Z3879⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4068,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z1997,(R Z2962 u123 123)⟩,⟨Z342,Z1217,(R u34 Z2132 34),Z3395⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),Z2357,Z3733⟩,⟨Z807,Z1792,(R u124 Z2691 124),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),Z2031,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z399,Z1241,(R u59 Z2178 59),Z3489⟩,⟨Z656,Z1509,Z2435,Z3799⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R Z2749 u119 119),Z3946⟩⟩,⟨⟨⟨Z262,Z4138,Z262,Z262⟩,(R (R Z1153 u31 31) u55 55),Z2057,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z437 65),Z1288,Z2250,Z3553⟩,⟨Z718,Z1541,(R Z2487 u128 128),Z3848⟩,⟨Z961,Z1893,(R Z2802 u114 114),Z3972⟩⟩,⟨⟨Z310,Z1189,Z2094,(R Z3229 u128 128)⟩,⟨Z529,(R u59 Z1350 59),(R Z2324 u111 111),Z3633⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3897⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),(R u59 Z2915 59),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4050,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1023,(R u98 Z1949 98),(R u59 Z2928 59)⟩,⟨Z320,Z1198,Z2103,Z3324⟩,⟨Z554,(R u59 Z1361 59),Z2333,Z3661⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3906⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u81 81),Z2011,(R u124 Z2992 124)⟩,⟨Z347,Z1225,(R u98 Z2151 98),Z3445⟩,⟨Z631,(R u125 Z1480 125),Z2367,Z3745⟩,⟨Z818,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2043,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨Z404,Z1262,Z2200,Z3498⟩,⟨Z667,Z1516,(R (R Z2459 u47 47) u64 64),Z3808⟩,⟨Z922,Z1852,Z2767,Z3955⟩⟩,⟨⟨⟨Z281,Z4157,Z281,Z281⟩,Z1161,Z2062,Z3197⟩,⟨(R u65 Z447 65),(R u18 Z1302 18),(R u124 Z2261 124),Z3594⟩,⟨Z724,Z1606,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3866⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),(R (R Z2881 u55 55) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1037,Z1962,Z2946⟩,⟨Z331,Z1210,(R Z2114 u97 97),Z3331⟩,⟨Z558,(R (R Z1391 u92 92) u123 123),Z2341,Z3684⟩,⟨Z787,(R Z1770 u33 33),(R (R Z2671 u50 50) u60 60),Z3912⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4104,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u18 Z1077 18),Z2019,(R u124 Z3004 124)⟩,⟨Z351,Z1229,(R u98 Z2158 98),Z3458⟩,⟨Z639,(R Z1494 u95 95),Z2371,Z3761⟩,⟨(R Z825 u76 76),(R u34 Z1813 34),(R u125 Z2731 125),(R (R Z3935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4128,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2047,(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u1 Z417 1),Z1273,(R (R Z2219 u111 111) u123 123),Z3519⟩,⟨Z671,Z1529,Z2474,Z3823⟩,⟨Z936,(R Z1874 u33 33),Z2781,Z3960⟩⟩,⟨⟨⟨Z289,Z4162,Z289,Z289⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R (R Z3201 u61 61) u64 64)⟩,⟨(R (R Z483 u2 2) u12 12),(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u59 Z2602 59),Z3875⟩,⟨(R u18 Z973 18),(R u34 Z1916 34),Z2904,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1048 u17 17),(R (R Z1984 u47 47) u55 55),(R u125 Z2956 125)⟩,⟨Z336,Z1214,(R u34 Z2125 34),Z3341⟩,⟨(R Z562 u76 76),Z1447,Z2348,Z3703⟩,⟨Z797,Z1789,(R u124 Z2681 124),Z3917⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4110,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1088 18),Z2026,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z387,Z1234,Z2166,Z3465⟩,⟨Z651,Z1503,Z2378,Z3767⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),(R u125 Z2743 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4135,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1132,Z2054,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u1 Z424 1),(R Z1285 u81 81),Z2224,Z3540⟩,⟨Z705,Z1538,(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨Z951,Z1881,Z2794,Z3969⟩⟩,⟨⟨Z307,Z1184,(R Z2088 u33 33),(R u125 Z3211 125)⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1337 u92 92),(R u125 Z2308 125),Z3619⟩,⟨Z755,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2624,Z3881⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨Z343,Z1218,(R u34 Z2134 34),Z3397⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),Z2358,Z3735⟩,⟨Z811,(R Z1794 u97 97),(R u124 Z2693 124),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2039,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z400,Z1247,(R u59 Z2180 59),Z3491⟩,⟨Z657,Z1510,Z2446,Z3800⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2753,Z3949⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4140,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2058,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),(R u124 Z2252 124),Z3560⟩,⟨Z719,Z1542,Z2488,Z3849⟩,⟨Z962,Z1894,(R Z2804 u114 114),Z3975⟩⟩,⟨⟨Z314,Z1190,Z2096,Z3317⟩,⟨Z531,(R u59 Z1351 59),Z2329,Z3635⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u59 Z2916 59),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R u98 Z1950 98),(R u125 Z2943 125)⟩,⟨Z328,Z1200,Z2106,Z3325⟩,⟨Z555,Z1381,Z2335,Z3663⟩,⟨Z781,Z1746,Z2653,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1071 u81 81),Z2013,(R u124 Z2994 124)⟩,⟨Z348,Z1226,(R u98 Z2152 98),Z3451⟩,⟨Z632,(R u125 Z1491 125),Z2368,Z3756⟩,⟨Z819,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4123,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z2044,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨Z406,Z1264,Z2205,Z3500⟩,⟨Z668,Z1519,(R (R Z2460 u47 47) u64 64),Z3809⟩,⟨Z924,Z1860,Z2768,Z3956⟩⟩,⟨⟨⟨Z282,Z4158,Z282,Z282⟩,Z1167,Z2063,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R u124 Z2266 124),Z3595⟩,⟨(R Z746 u47 47),Z1620,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3868⟩,⟨Z970,Z1905,(R (R Z2883 u55 55) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨Z333,Z1211,(R Z2115 u97 97),Z3335⟩,⟨(R Z559 u76 76),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2342,Z3686⟩,⟨Z791,Z1777,(R u124 Z2678 124),Z3913⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4105,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1081 18),Z2020,(R u124 Z3007 124)⟩,⟨Z353,Z1231,(R u98 Z2160 98),Z3460⟩,⟨Z645,Z1500,Z2374,Z3762⟩,⟨(R Z826 u76 76),(R u34 Z1814 34),(R u125 Z2734 125),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4129,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2051,(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u1 Z420 1),Z1274,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨Z694,Z1530,Z2476,Z3826⟩,⟨(R Z941 u17 17),(R Z1875 u33 33),Z2782,Z3963⟩⟩,⟨⟨⟨Z293,Z4164,Z293,Z293⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u125 Z3208 125)⟩,⟨Z491,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3615⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u59 Z2603 59),Z3877⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1985,(R u125 Z2957 125)⟩,⟨Z340,Z1215,(R u34 Z2128 34),Z3351⟩,⟨(R Z563 u76 76),Z1455,Z2354,Z3716⟩,⟨Z805,Z1790,(R u124 Z2682 124),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z2028,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z388,Z1235,Z2170,Z3467⟩,⟨Z652,Z1504,Z2379,Z3773⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),(R u125 Z2744 125),Z3944⟩⟩,⟨⟨⟨Z244,Z4136,Z244,Z244⟩,(R (R Z1151 u31 31) u55 55),Z2055,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u1 Z426 1),(R Z1286 u81 81),Z2228,Z3542⟩,⟨Z710,Z1539,(R (R Z2485 u111 111) u128 128),Z3831⟩,⟨Z952,Z1882,Z2795,Z3970⟩⟩,⟨⟨Z308,Z1187,Z2091,(R u125 Z3212 125)⟩,⟨Z512,Z1341,(R u125 Z2319 125),Z3620⟩,⟨(R Z772 u111 111),(R (R Z1656 u95 95) u128 128),Z2630,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u18 Z986 18),(R u98 Z1936 98),(R Z2911 u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,(R (R Z2008 u111 111) u119 119),Z2971⟩,⟨Z344,Z1222,(R u34 Z2137 34),Z3399⟩,⟨Z624,(R (R Z1471 u31 31) u61 61),Z2359,Z3738⟩,⟨Z812,(R Z1795 u97 97),(R Z2696 u114 114),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2040,(R (R u59 Z3042 59) u60 60)⟩,⟨Z401,Z1248,(R u59 Z2186 59),Z3493⟩,⟨Z658,Z1513,(R (R Z2456 u47 47) u64 64),Z3801⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2755,Z3950⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),Z2059,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),Z2254,Z3561⟩,⟨Z721,Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3852⟩,⟨Z963,(R Z1899 u97 97),(R Z2805 u114 114),Z3976⟩⟩,⟨⟨Z315,Z1191,Z2097,Z3318⟩,⟨(R Z536 u12 12),Z1355,Z2330,Z3639⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R Z2644 u123 123),Z3901⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z2921,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1955,(R u125 Z2944 125)⟩,⟨Z329,Z1201,(R Z2111 u97 97),Z3327⟩,⟨Z556,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2337,Z3680⟩,⟨Z785,Z1763,Z2654,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1072 u81 81),Z2014,(R u124 Z2995 124)⟩,⟨Z349,Z1227,(R u98 Z2154 98),Z3452⟩,⟨Z633,(R u125 Z1492 125),Z2369,Z3758⟩,⟨Z823,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),Z2045,(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨(R u1 Z408 1),Z1265,Z2211,Z3505⟩,⟨Z669,Z1527,(R Z2461 u64 64),Z3813⟩,⟨Z934,Z1866,(R Z2776 u50 50),Z3957⟩⟩,⟨⟨⟨Z283,Z4159,Z283,Z283⟩,(R Z1176 u95 95),Z2064,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R Z2271 u76 76),Z3596⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2594,Z3873⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R (R Z1982 u47 47) u55 55),Z2948⟩,⟨Z334,Z1212,(R Z2116 u97 97),Z3337⟩,⟨(R Z560 u76 76),(R (R Z1393 u95 95) u123 123),Z2343,Z3688⟩,⟨Z792,Z1778,Z2679,Z3914⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R u18 Z1083 18),Z2021,(R Z3016 u114 114)⟩,⟨Z377,Z1232,(R u98 Z2161 98),Z3462⟩,⟨Z646,Z1501,Z2375,Z3763⟩,⟨(R Z828 u76 76),(R u34 Z1815 34),(R u125 Z2735 125),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1126,Z2052,(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u1 Z421 1),Z1277,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨Z695,Z1532,Z2479,Z3827⟩,⟨Z948,(R Z1877 u33 33),Z2783,Z3965⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4166,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u125 Z3209 125)⟩,⟨(R (R Z506 u66 66) u76 76),(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3617⟩,⟨Z751,Z1646,(R u59 Z2614 59),Z3878⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R (R Z2907 u119 119) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4067,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,Z1991,Z2958⟩,⟨Z341,Z1216,(R u34 Z2131 34),Z3372⟩,⟨Z618,(R Z1468 u31 31),Z2356,Z3726⟩,⟨Z806,Z1791,(R u124 Z2690 124),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1093 18),Z2029,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z389,Z1236,(R u59 Z2173 59),Z3488⟩,⟨Z653,Z1507,Z2380,Z3793⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R u125 Z2746 125),Z3945⟩⟩,⟨⟨⟨Z247,Z4137,Z247,Z247⟩,(R Z1152 u55 55),Z2056,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z434 65),(R Z1287 u81 81),(R (R Z2247 u12 12) u60 60),Z3543⟩,⟨Z711,Z1540,(R (R Z2486 u111 111) u128 128),Z3832⟩,⟨Z960,Z1892,(R Z2801 u114 114),Z3971⟩⟩,⟨⟨Z309,Z1188,Z2093,Z3221⟩,⟨Z524,(R u59 Z1345 59),(R u125 Z2321 125),Z3632⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2636,Z3896⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2912,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R (R Z2009 u111 111) u119 119),Z2972⟩,⟨Z345,Z1223,(R u98 Z2145 98),Z3417⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2362,Z3739⟩,⟨Z813,(R Z1796 u97 97),Z2700,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),Z2041,(R u124 Z3111 124)⟩,⟨Z402,Z1254,(R Z2192 u47 47),Z3495⟩,⟨Z659,Z1514,(R Z2457 u47 47),Z3803⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2757,Z3951⟩⟩,⟨⟨⟨Z276,Z4154,Z276,Z276⟩,Z1156,Z2060,(R u125 Z3175 125)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),(R u124 Z2255 124),Z3589⟩,⟨Z722,Z1548,Z2525,Z3854⟩,⟨(R Z964 u81 81),(R Z1900 u97 97),Z2859,Z3977⟩⟩,⟨⟨Z317,Z1192,Z2100,Z3321⟩,⟨Z550,(R u59 Z1356 59),Z2331,Z3641⟩,⟨Z777,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z2922,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
