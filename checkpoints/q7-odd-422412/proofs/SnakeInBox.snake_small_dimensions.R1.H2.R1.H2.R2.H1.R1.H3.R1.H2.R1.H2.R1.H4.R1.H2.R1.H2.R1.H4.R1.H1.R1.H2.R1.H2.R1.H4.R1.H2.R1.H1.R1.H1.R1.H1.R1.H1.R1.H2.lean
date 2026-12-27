import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138549069316126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 8929206034056095482002) (lf 136905641107641)) (node (node (lf 96217938927759) (lf 15436636262) (lf 96217938927759) (lf 96217938927759)) (lf 1515577) (lf 68725987057755) (lf 3195173)) (node (node (lf 50029859659795) (lf 133057014022256) (lf 50029859659795) (lf 50029859659795)) (lf 1745101) (lf 1071984270166999238) (lf 3539297)) (node (lf 1482915) (lf 7315529805) (lf 16040943791) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866318) (lf 48934106587159) (lf 141304224653533)) (node (node (lf 97317584773257) (lf 128656685744206) (lf 97317584773257) (lf 97317584773257)) (lf 136901614297241) (lf 1135028616763703500) (lf 3408183)) (node (lf 120407194820747) (lf 118210990497927) (lf 136904835915977) (lf 3506539)) (node (lf 100616656707719) (lf 114912858300615) (lf 9445818464107209818288) (lf 13087473688))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 12148170899) (lf 53332287348761) (lf 17249050873)) (node (node (lf 945853788618653843) (lf 14630559834) (lf 945853788618653843) (lf 945853788618653843)) (lf 16980091061) (lf 53332690018385) (lf 3211591)) (node (lf 121508719763613) (lf 15638077641) (lf 131407411962027) (lf 3309941)) (node (lf 12416589993) (lf 62127843434513) (lf 68727597867123) (lf 100066027552796))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622741) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 30238650327047) (lf 15436914790) (lf 30238650327047) (lf 30238650327047)) (lf 1597507) (lf 958565) (lf 3473751)) (node (lf 88521223381137) (lf 113813212455051) (lf 139104127639757) (lf 3383707)) (node (lf 11745452171) (lf 63228026216531) (lf 9150688575524852891828) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 1360121175480778766) (lf 14832804051) (lf 1153058410180968664)) (node (node (lf 113810124955787) (lf 16107724912) (lf 113810124955787) (lf 113810124955787)) (lf 31339772715033) (lf 68725718605853) (lf 3211559)) (node (node (lf 87421711769747) (lf 138554706460786) (lf 87421711769747) (lf 87421711769747)) (lf 1630279) (lf 1071984270166769830) (lf 3408231)) (node (lf 1482925) (lf 14832738507) (lf 8855513644349823500462) (lf 126453501706256))) (node (node (node (lf 891803995215036551) (lf 16107462768) (lf 891803995215036551) (lf 891803995215036551)) (lf 132503030849709) (lf 12617996333166656897046) (lf 139104664527037)) (node (node (lf 7674638247921714299016) (lf 138552290541646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1116994424628641944) (lf 1135028616360984732) (lf 3375425)) (node (lf 8043492070650799079562) (lf 127008023044231) (lf 136904835670185) (lf 3408241)) (node (lf 127005338427527) (lf 131405532717199) (lf 1666395641519816786) (lf 10201333784))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 133602945163411) (lf 66526963769417) (lf 3162371)) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (lf 1135011022027194524) (lf 1585320401457315920) (lf 3244363)) (node (lf 10551960982613777399830) (lf 15638012041) (lf 1071986469458493610) (lf 3424633)) (node (lf 15637881001) (lf 53331750363153) (lf 68727329415221) (lf 117658213859356))) (node (node (node (lf 43432789811215) (lf 138550679928886) (lf 43432789811215) (lf 43432789811215)) (lf 16443154581) (lf 121510733439131) (lf 3522833)) (node (node (lf 48929945346069) (lf 16644874360) (lf 48929945346069) (lf 48929945346069)) (lf 811075) (lf 2007269) (lf 3391835)) (node (lf 1335331) (lf 120410416439435) (lf 139104396091565) (lf 3506559)) (node (lf 8633859947400709554314) (lf 120410953392339) (lf 66528306077785) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 16443449557) (lf 1153058409375531192)) (node (node (lf 113811198697607) (lf 16644595832) (lf 113811198697607) (lf 113811198697607)) (lf 3825541145) (lf 68725987057693) (lf 3408175)) (node (lf 10537361555) (lf 56630687948871) (lf 62129454243913) (lf 3539303)) (node (lf 1368103) (lf 15906611405) (lf 202317723697232) (lf 136349106503696))) (node (node (node (lf 110510650499207) (lf 100067235512366) (lf 110510650499207) (lf 110510650499207)) (lf 797232803100295312) (lf 118761685926086) (lf 1153060609204256956)) (node (node (lf 5570224147) (lf 15369683030) (lf 5570224147) (lf 5570224147)) (lf 12684976283) (lf 6510338079) (lf 3506497)) (node (lf 1279072873654468620) (lf 1646665) (lf 9150666052578913616040) (lf 3506545)) (node (lf 8486322024707295297670) (lf 1071971074416656526) (lf 134706483716307) (lf 131951596797976))) (node (node (node (lf 13624369291) (lf 13087719478) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 119311441764505) (lf 3260675)) (node (node (lf 954862087519273109) (lf 827488) (lf 954862087519273109) (lf 954862087519273109)) (lf 4228309039) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 87971601793166) (lf 58829979623499) (lf 68727060930667) (lf 3219847)) (node (lf 58827026554891) (lf 114912858316945) (lf 139104933028083) (lf 15369207836))) (node (node (node (lf 81604190059559036492267526) (lf 14362894422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11437260579666835947542) (lf 990912328639266970) (lf 3522841)) (node (node (lf 119307817394313) (lf 131956831289446) (lf 119307817394313) (lf 119307817394313)) (lf 1859779) (lf 1612345848116297798) (lf 3539291)) (node (lf 811043) (lf 8043708269824413548682) (lf 9298226494919463764140) (lf 86871082516496)) (node (lf 11879686315) (lf 133605361377491) (lf 1693419988130267192) (lf 10603986974)))) (node (node (node (node (lf 4764803079) (lf 14631067738) (lf 4764803079) (lf 4764803079)) (lf 131403384971407) (lf 16443416725) (lf 208915598835804)) (node (node (lf 7600842263877932630150) (lf 119860592590926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101717107974297) (lf 121510733389981) (lf 3522863)) (node (lf 14698127515) (lf 118211393167559) (lf 108807751488355205353373736) (lf 3359083)) (node (lf 88858040197222780681601030) (lf 12322848423588720623686) (lf 141303419314353) (lf 10939990040))) (node (node (node (lf 5033271307) (lf 117659421818926) (lf 5033271307) (lf 5033271307)) (lf 63225475784723) (lf 14430126278) (lf 778303)) (node (node (lf 12013707411) (lf 133055269191766) (lf 12013707411) (lf 12013707411)) (lf 12617924762) (lf 6376054863) (lf 3195205)) (node (lf 121506572230797) (lf 14564270279) (lf 1630362445917470794) (lf 3424627)) (node (lf 11879653543) (lf 53331750412365) (lf 134156727894194) (lf 86871887822876))) (node (node (node (lf 15944059559947) (lf 12214599734) (lf 15944059559947) (lf 15944059559947)) (lf 12685058227) (lf 977398781112287384) (lf 3416479)) (node (node (lf 47830836387863) (lf 16107044960) (lf 47830836387863) (lf 47830836387863)) (lf 21475344440) (lf 8929278099347788546210) (lf 3162451)) (node (lf 10671571086) (lf 58829979607051) (lf 68727060930637) (lf 3473789)) (node (lf 96218878664843) (lf 1080978823225868432) (lf 139104664576181) (lf 133051376877596))) (node (node (node (lf 113809185431691) (lf 1597536) (lf 113809185431691) (lf 113809185431691)) (lf 101167352135846) (lf 120410617757850) (lf 3359007)) (node (node (lf 972878685320454280) (lf 131957099724906) (lf 972878685320454280) (lf 972878685320454280)) (lf 1745091) (lf 128108608413863) (lf 3440993)) (node (lf 1859747) (lf 5436448843) (lf 16175194319) (lf 100065222246416)) (node (lf 12685025453) (lf 8929206034056162730178) (lf 141303956283609) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 1744981) (lf 141303956185305)) (node (node (lf 113810124972175) (lf 15704342595) (lf 113810124972175) (lf 113810124972175)) (lf 3825655861) (lf 53332555816989) (lf 3227941)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 1876173) (lf 1071984270166999206) (lf 3162467)) (node (lf 1417385) (lf 7315496973) (lf 16040911055) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 1071953480082833550) (lf 52232775720983) (lf 141304224653501)) (node (node (lf 114909770817673) (lf 131955220676686) (lf 114909770817673) (lf 114909770817673)) (lf 136901614182553) (lf 995415378645057692) (lf 3424567)) (node (lf 14698143899) (lf 127008023109831) (lf 136904835915945) (lf 3539307)) (node (lf 127005875314855) (lf 114912858300559) (lf 9445818464106941382832) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 126455514972206) (lf 5033517067) (lf 5033517067)) (lf 16308936883) (lf 48934106505241) (lf 17249050865)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 12684992669) (lf 12986944728738600517712) (lf 3342663)) (node (lf 121508719730837) (lf 14027399305) (lf 129207851638955) (lf 3252619)) (node (lf 11879653513) (lf 62128917192781) (lf 66528306159701) (lf 10469531676))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 12765570287955624935450) (lf 3383707)) (node (node (lf 47830836371463) (lf 15705350250) (lf 47830836371463) (lf 47830836371463)) (lf 581699) (lf 1876195) (lf 3490135)) (node (lf 88521290514584) (lf 129207314784459) (lf 139104127639725) (lf 3408255)) (node (lf 15772016811) (lf 50033618214931) (lf 9298262528114529304756) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 1597475) (lf 1204363) (lf 1204363)) (lf 11142112669538808283150) (lf 16443416787) (lf 1153058410180968632)) (node (node (lf 113811198697611) (lf 16241279043) (lf 113811198697611) (lf 113811198697611)) (lf 66524279136281) (lf 68725987057749) (lf 3309867)) (node (node (lf 87421711769739) (lf 138555109113976) (lf 87421711769739) (lf 87421711769739)) (lf 47834058006599) (lf 1071983720075411622) (lf 3424615)) (node (lf 1876141) (lf 15906480331) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 1122313) (lf 16241680498) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 12617996333166656798742) (lf 139104664395965)) (node (node (lf 7674638256168252833928) (lf 119861129461846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1116994424494424216) (lf 6510338139) (lf 3408193)) (node (lf 1286173) (lf 7896134315035445444742) (lf 9150666052579048063176) (lf 3441009)) (node (lf 127005875298439) (lf 131405532684431) (lf 1666395641519816754) (lf 15369175064))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 16308920467) (lf 66526963769369) (lf 3187075)) (node (node (lf 10182981059645284720658) (lf 133055537627226) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 516151) (lf 1585320401323098192) (lf 3440973)) (node (lf 10551960982613777399822) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 3449251)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 68727597867093) (lf 119857237147676))) (node (node (node (lf 43433863553039) (lf 13825065027) (lf 43433863553039) (lf 43433863553039)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3490067)) (node (node (lf 10330573028832560988180) (lf 16912449637) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1630403) (lf 1892455) (lf 3440987)) (node (lf 319523) (lf 129206509461643) (lf 139104127393965) (lf 3539327)) (node (lf 1417261) (lf 133605092925651) (lf 66528305946681) (lf 113260301500446)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 131403519221927) (lf 14564368533) (lf 2072701)) (node (node (lf 113811198828687) (lf 16912449603) (lf 113811198828687) (lf 113811198828687)) (lf 8120639529) (lf 139103053766869) (lf 3440943)) (node (lf 120407060603027) (lf 47834057990151) (lf 62129454243881) (lf 3178857)) (node (lf 56628003282983) (lf 14832738445) (lf 202317723664464) (lf 138548129792016))) (node (node (node (lf 900812294115631238) (lf 11677491246) (lf 900812294115631238) (lf 900812294115631238)) (lf 1080961229026328744) (lf 14497276114) (lf 1153060609204125884)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 12013887643) (lf 6376087639) (lf 3522881)) (node (lf 103914654638235) (lf 5436416071) (lf 1925227) (lf 3539313)) (node (lf 7046766631) (lf 1071971074416623758) (lf 134706483585203) (lf 133051108442136))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 136903762043081) (lf 3293443)) (node (node (lf 17044108140563) (lf 1876064) (lf 17044108140563) (lf 17044108140563)) (lf 4228309023) (lf 133606435250403) (lf 3457359)) (node (lf 10738720922) (lf 58829979639883) (lf 62129722712141) (lf 3375485)) (node (lf 10994466657705893576714) (lf 132505178595529) (lf 136905641320661) (lf 126454307012636))) (node (node (node (lf 81605370723237347941498886) (lf 14630469699) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11437260579666835849238) (lf 120960977617050) (lf 3244315)) (node (node (lf 119309428072601) (lf 133056342933606) (lf 119309428072601) (lf 119309428072601)) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3318163)) (node (lf 1368227) (lf 8634004080183119200394) (lf 9298240007367613317292) (lf 9663963152)) (node (lf 12684992683) (lf 120410953375891) (lf 1693419988130136120) (lf 10604027934)))) (node (node (node (node (lf 1543626759) (lf 786467) (lf 1543626759) (lf 1543626759)) (lf 131403384938639) (lf 1761367) (lf 208915598770268)) (node (node (lf 1187857) (lf 13825212494) (lf 1187857) (lf 1187857)) (lf 136901614297269) (lf 139103053766813) (lf 3277107)) (node (lf 10671579283) (lf 127007486189767) (lf 136905372803303) (lf 3391851)) (node (lf 100617059377319) (lf 12322848423588720623630) (lf 9445818464107210014928) (lf 95667712540696))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 11289650596080848748562) (lf 1777753) (lf 25636356158)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 12617859226) (lf 6376054815) (lf 3227973)) (node (lf 121508719730843) (lf 15638012103) (lf 1630362445917470762) (lf 3473779)) (node (lf 12416524455) (lf 53331750412361) (lf 134156727763122) (lf 10469269532))) (node (node (node (lf 24740152582155) (lf 12214640694) (lf 24740152582155) (lf 24740152582155)) (lf 12148170901) (lf 1117012018828214424) (lf 3449251)) (node (node (lf 47830433718279) (lf 16241279072) (lf 47830433718279) (lf 47830433718279)) (lf 2621502) (lf 827491) (lf 3359063)) (node (lf 88521357631641) (lf 99739700883462732043010058) (lf 68727060930605) (lf 3506557)) (node (lf 129204361732267) (lf 1728595) (lf 139104933028053) (lf 136349911810076))) (node (node (node (lf 87420906365063) (lf 1597541) (lf 87420906365063) (lf 87420906365063)) (lf 12349530290) (lf 1810525) (lf 3473695)) (node (node (lf 1269787) (lf 133056611369066) (lf 1269787) (lf 1269787)) (lf 1679561) (lf 131407143526599) (lf 3473761)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 16175194287) (lf 9664225296)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 141303956283577) (lf 131951999451166))))) (node (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (lf 1360121175480811558) (lf 7852466261) (lf 141303956185273)) (node (node (lf 113811198713999) (lf 15705071722) (lf 113811198713999) (lf 113811198713999)) (lf 3825655833) (lf 68725718605909) (lf 3309861)) (node (node (lf 10404098780955983101962) (lf 138554572243056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1876181) (lf 8781695141208057757862) (lf 3342691)) (node (lf 1482921) (lf 100344827939109294114947084) (lf 16040911023) (lf 9664462864))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 1071952929991475342) (lf 52232641470487) (lf 141304224522429)) (node (node (lf 6493974569610265067656) (lf 133054732320846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 833265998702641304) (lf 1135028616763703452) (lf 3473719)) (node (lf 14698111123) (lf 118211393151111) (lf 136905372803273) (lf 3285391)) (node (lf 100617059360903) (lf 131405532717255) (lf 9445818463007429755056) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 128654538260526) (lf 9597722763) (lf 9597722763)) (lf 12282388627) (lf 66526426882073) (lf 17249018097)) (node (node (lf 29139004497941) (lf 126458467762266) (lf 29139004497941) (lf 29139004497941)) (lf 16980091053) (lf 1585320401457348696) (lf 3162443)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 1071986469458690250) (lf 3375481)) (node (lf 15637815465) (lf 62127843418129) (lf 66528306159669) (lf 13087506460))) (node (node (node (lf 43431850270727) (lf 133053121708086) (lf 43431850270727) (lf 43431850270727)) (lf 12685058197) (lf 12765570287405265141786) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 16108003440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 614467) (lf 1908965) (lf 3539287)) (node (lf 88521290514576) (lf 120410282221707) (lf 130307900154029) (lf 3441023)) (node (lf 129204361715851) (lf 63228026183699) (lf 9298276040562678857908) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 1335363) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 14295916693) (lf 1153058410180837560)) (node (node (lf 96217938911367) (lf 16241942642) (lf 96217938911367) (lf 96217938911367)) (lf 3825639449) (lf 53332555767837) (lf 3326251)) (node (lf 10671595675) (lf 56630151028807) (lf 1908841) (lf 3457383)) (node (lf 1876149) (lf 14832771277) (lf 1657386792527921232) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849705) (lf 12617996332616565440534) (lf 139104127525053)) (node (node (lf 1204243) (lf 14362083414) (lf 1204243) (lf 1204243)) (lf 12685041835) (lf 6510338135) (lf 3440961)) (node (lf 10478164980977407000588) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3457393)) (node (lf 6715398561535624495238) (lf 1071971074416656582) (lf 1666395641519685682) (lf 126454038577176))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 8929043885775664726162) (lf 66526426767385) (lf 3195139)) (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 516143) (lf 1859683) (lf 3359055)) (node (lf 10551960982613777367054) (lf 1663051) (lf 1071985919098699946) (lf 3539321)) (node (lf 1400875) (lf 62128917192721) (lf 66528305913909) (lf 10469769244))) (node (node (node (lf 25840603750411) (lf 13826023502) (lf 25840603750411) (lf 25840603750411)) (lf 1499191) (lf 120410684874907) (lf 3178773)) (node (node (lf 10330573028832560988168) (lf 16913309820) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1663171) (lf 57731273482311) (lf 3473755)) (node (lf 352291) (lf 129207314768011) (lf 9298240007368016167084) (lf 83572547584016)) (node (lf 7315234859) (lf 118211795902611) (lf 66527500640313) (lf 117658348077086)))) (node (node (node (node (lf 873787397950750854) (lf 14362632278) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218744414351) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 6420178585566483398790) (lf 16913031292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8120639513) (lf 121510733455517) (lf 3457327)) (node (lf 10537361547) (lf 56630151012359) (lf 66528037642313) (lf 3211625)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 141303419347121) (lf 85772107743256))) (node (node (node (lf 900812294652559497) (lf 13087653934) (lf 900812294652559497) (lf 900812294652559497)) (lf 1080961228892078224) (lf 118761685926086) (lf 1153060608667254972)) (node (node (lf 82814444134824463330082835) (lf 128657222615126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366039781530) (lf 6376087631) (lf 3547567)) (node (lf 121506840682651) (lf 7047028745) (lf 59930565173323) (lf 3359091)) (node (lf 7046897705) (lf 1071970524325265550) (lf 133605898215603) (lf 136349643374616))) (node (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171285) (lf 119311441666201) (lf 3326211)) (node (node (lf 47830433718291) (lf 15435874400) (lf 47830433718291) (lf 47830433718291)) (lf 4228243487) (lf 8634112179769926238370) (lf 3490127)) (node (lf 87971601793166) (lf 50033081278475) (lf 62129722712109) (lf 3391869)) (node (lf 10994736873683535806474) (lf 114912858284177) (lf 136905641320629) (lf 128653330300956))) (node (node (node (lf 87420906365067) (lf 14631329882) (lf 87420906365067) (lf 87420906365067)) (lf 101717107957927) (lf 120960977551514) (lf 3391773)) (node (node (lf 972878685320454292) (lf 136354877866086) (lf 972878685320454292) (lf 972878685320454292)) (lf 1646787) (lf 1612345848116068390) (lf 3375457)) (node (lf 1400995) (lf 8634058123378647646346) (lf 16175194347) (lf 10939924496)) (node (lf 11611234445) (lf 133605092909203) (lf 1693419987324829752) (lf 15369224222)))) (node (node (node (node (lf 4765048839) (lf 1335392) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 52232775721043) (lf 141304224719069)) (node (node (lf 1225023080250851340) (lf 15369617486) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 101717107875993) (lf 139103053717661) (lf 3326259)) (node (lf 120407194820755) (lf 113812943986823) (lf 132506789404873) (lf 3441003)) (node (lf 96218610196615) (lf 12322848423588720590862) (lf 9445818464107210014896) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 11677728814) (lf 2885804043) (lf 2885804043)) (lf 12282405043) (lf 53332287348809) (lf 2105583)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 11946770586) (lf 6375989279) (lf 3293509)) (node (lf 103914654638229) (lf 13490512009) (lf 1630362445917274154) (lf 3506547)) (node (lf 11342766217) (lf 62128917192783) (lf 133605831098546) (lf 10940022812))) (node (node (node (lf 24740957888523) (lf 15369420854) (lf 24740957888523) (lf 24740957888523)) (lf 16443154611) (lf 1794139) (lf 3482023)) (node (node (lf 30238650327059) (lf 16643981408) (lf 30238650327059) (lf 30238650327059)) (lf 21475344440) (lf 860261) (lf 3408215)) (node (lf 88521357631633) (lf 120410416455883) (lf 139104396091627) (lf 3539325)) (node (lf 11611234443) (lf 50033618231379) (lf 139104933028021) (lf 138548935098396))) (node (node (node (lf 96216999387271) (lf 1876163) (lf 96216999387271) (lf 96216999387271)) (lf 12349530278) (lf 53332555817045) (lf 3490079)) (node (node (lf 50029859676187) (lf 136355146301546) (lf 50029859676187) (lf 50029859676187)) (lf 1745097) (lf 131407143526567) (lf 3490145)) (node (lf 1384611) (lf 7315497035) (lf 16040943847) (lf 13087408144)) (node (lf 15906349229) (lf 8929188018558074372242) (lf 136905641238745) (lf 133051511095326))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 1360121175480811534) (lf 14564368595) (lf 141303956054201)) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (lf 8120639543) (lf 68725718605901) (lf 3326245)) (node (node (lf 10404368996933625331722) (lf 136355683172466) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 1026937276964864194) (lf 1044962122311188646) (lf 3359079)) (node (lf 1876137) (lf 14027432139) (lf 16040714415) (lf 9664503824))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 12617996333166656897094) (lf 139104664527069)) (node (node (lf 7674566190327676371080) (lf 136353267253326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1116994424628740248) (lf 1135028616763637916) (lf 3350935)) (node (lf 14698111115) (lf 127007486173319) (lf 136905372803241) (lf 3375473)) (node (lf 127005875364007) (lf 113813078204559) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 16308953267) (lf 66526963769429) (lf 141304157634800)) (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 16980091037) (lf 1585320401457348688) (lf 3195211)) (node (lf 1302559) (lf 14564270217) (lf 1071986469458690218) (lf 3408249)) (node (lf 12416524425) (lf 62128917192777) (lf 68727329415253) (lf 113260167282716))) (node (node (node (lf 25840603766799) (lf 136351656640566) (lf 25840603766799) (lf 25840603766799)) (lf 16443220149) (lf 121510733439179) (lf 3490065)) (node (node (lf 1253401) (lf 16242221170) (lf 1253401) (lf 1253401)) (lf 680003) (lf 1941733) (lf 3359067)) (node (lf 88521156264080) (lf 129207314800843) (lf 139104396091597) (lf 3473791)) (node (lf 15771984011) (lf 102158438002440724053245970) (lf 2039929) (lf 10603749406)))) (node (node (node (node (lf 1597579) (lf 1597603) (lf 1597579) (lf 1597579)) (lf 131403519221931) (lf 14832836821) (lf 1121530463204868280)) (node (node (lf 113810124955783) (lf 16643981379) (lf 113810124955783) (lf 113810124955783)) (lf 8120639541) (lf 68725987057741) (lf 3359023)) (node (lf 120407194837147) (lf 56630687899719) (lf 66528037642343) (lf 3506535)) (node (lf 1026919682631073954) (lf 15906513101) (lf 202317723697256) (lf 133050571571216))) (node (node (node (lf 92918464454791) (lf 16912769148) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 119311441748167) (lf 1153060609204256988)) (node (node (lf 3422740499) (lf 14362124374) (lf 3422740499) (lf 3422740499)) (lf 12685041819) (lf 6510338127) (lf 3473729)) (node (lf 1279072873654468628) (lf 8486466154191170060422) (lf 9150634525732254580904) (lf 3482023)) (node (lf 8486285992611741450374) (lf 936862535504150670) (lf 1666395090623021106) (lf 128653061865496))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 136903762043093) (lf 3227907)) (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 516127) (lf 63229100089443) (lf 3408207)) (node (lf 88521357615247) (lf 50033081294923) (lf 1941613) (lf 3187075)) (node (lf 58827026571307) (lf 132505178595533) (lf 112434528969722038816768052) (lf 10469810204))) (node (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (lf 11437260579666835947558) (lf 120960977617098) (lf 3162391)) (node (node (lf 119307817394325) (lf 128658296356966) (lf 119307817394325) (lf 119307817394325)) (lf 1728707) (lf 57731273482279) (lf 3490139)) (node (lf 417827) (lf 8634058124478226456770) (lf 8855504637150434525356) (lf 85771570872336)) (node (lf 7315234829) (lf 133605361361107) (lf 1693419988130267224) (lf 119857371365406)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 131403384971431) (lf 14832803989) (lf 208915598835820)) (node (node (lf 7600770206283894702214) (lf 117661569302606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 66524279021593) (lf 139103053766861) (lf 3506479)) (node (lf 120407060603019) (lf 98530627489893313900199942) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 56628003266567) (lf 1695823) (lf 141303419314385) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 14497276102) (lf 1139544861982818492)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 12617924778) (lf 6376087583) (lf 3178821)) (node (lf 121506572230805) (lf 14027399367) (lf 58830516477995) (lf 3391859)) (node (lf 7046766601) (lf 1712209) (lf 134156727894226) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 119858981978166) (lf 1155085) (lf 1155085)) (lf 12416622771) (lf 136903762043033) (lf 3350935)) (node (node (lf 30238650343447) (lf 15704342624) (lf 30238650343447) (lf 30238650343447)) (lf 21475344440) (lf 8929260084949279064226) (lf 3539279)) (node (lf 10738720910) (lf 58829174300683) (lf 59930564993069) (lf 3416479)) (node (lf 11745468587) (lf 941365585509941392) (lf 139104664576213) (lf 131951865233436))) (node (node (node (lf 96216999387275) (lf 786499) (lf 96216999387275) (lf 96216999387275)) (lf 101167352135846) (lf 990912328639266970) (lf 3522845)) (node (node (lf 972878684850651272) (lf 138553901154406) (lf 972878684850651272) (lf 972878684850651272)) (lf 1679555) (lf 1612345298024710182) (lf 3408225)) (node (lf 1466531) (lf 1679437) (lf 16175194343) (lf 95667175669776)) (node (lf 15906218155) (lf 133605361344659) (lf 141303956283625) (lf 126454441230366)))) (node (node (node (node (lf 11208302727) (lf 1335397) (lf 11208302727) (lf 11208302727)) (lf 1071953480082866342) (lf 48934106587207) (lf 141304224719037)) (node (node (lf 1225023080250851336) (lf 126457662455886) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 136901614297257) (lf 139103053652125) (lf 3359031)) (node (lf 10671579275) (lf 127008023060679) (lf 132506789404841) (lf 3457387)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 8892402629997261095088) (lf 10201096216))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 66526963769431) (lf 2097390)) (node (node (lf 14161436819) (lf 14630518874) (lf 14161436819) (lf 14161436819)) (lf 12685058205) (lf 53332690051161) (lf 3342661)) (node (lf 121506840682645) (lf 14564335817) (lf 1630361895557480490) (lf 3539315)) (node (lf 15637749927) (lf 53331750412305) (lf 2007157) (lf 95667980976156))) (node (node (node (lf 112709673787531) (lf 126456051843126) (lf 112709673787531) (lf 112709673787531)) (lf 12685090997) (lf 12765570287955625001034) (lf 3514795)) (node (node (lf 47830836371475) (lf 16912449632) (lf 47830836371475) (lf 47830836371475)) (lf 2621496) (lf 893029) (lf 3424599)) (node (lf 88521357598865) (lf 129206509478091) (lf 132507057873069) (lf 3359103)) (node (lf 15772000427) (lf 63228026200147) (lf 9298276040563618513076) (lf 10603487262))) (node (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 12282380454) (lf 53332555817037) (lf 3178789)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 1876169) (lf 127008828350631) (lf 3514795)) (node (lf 1417379) (lf 6241787981) (lf 16040943823) (lf 113259361976336)) (node (lf 15906218125) (lf 8929206032956583854226) (lf 136905641238713) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24361de84af0731 0x243e17182e909e1 0xec2488c33f060d 0x244e31e83b5066e) (w 0xc1c48ac319086d 0x24663b08706922f 0x1aa433cc7610cf1 0x235428788dc9237)) (q (w 0x247e22587ac923b 0x5260a4891b05b5 0x240c46c844b0f61 0x248633086b29237) (w 0x247c46a492385ba 0x1d2c3a4491f91ea 0x1caa493c6ad124b 0x1cae2c987490e96))) (q (q (w 0xb72494c33f08b5 0x78c41e492b852a 0x1154183492d859a 0x24c63b0868e925f) (w 0x24ce16682cb1061 0x1d2449ac74b0df1 0x17cc49bc4c90e93 0x24ee28785929273)) (q (w 0x1bd249ec50f0bdd 0x1da431d493f8cf2 0x53433e865f1283 0x198c3af863a829b) (w 0x1d124a2c7451287 0xa542f949478ec2 0x252e3b086f49293 0x18ec37a87610ebd)))) (q (q (q (w 0x1d124a7c4c9129b 0x24f427889519232 0x25142f949538a1e 0x249e49382dc92ab) (w 0x197438649578be6 0x24f24acc4f70e1b 0x251c34f495b928a 0x2576140827a928f)) (q (w 0x14c24afc36708dd 0xc6421c4961837e 0xe1e1c3891092c7 0x1d8439349658766) (w 0x10e24b4c75f12cf 0x13fc13f496b8646 0xa24b6c2490b7a 0xb6a1a1c3a30686))) (q (q (w 0x1d7c331896f8d52 0x1bfc33349718c76 0x25ce0f182248ccf 0x81c4b7c93112dd) (w 0xf34395893c92eb 0x91c13d472b8a1e 0x25e60d2827c92ef 0xada4bdc9310e4d)) (q (w 0x1cbc33d497d848e 0xc241d9497f8d2a 0x92c08d82b89303 0x26161e684c89307) (w 0x261e25584ad1155 0x22fa4c4c11d08e5 0x262e4c388ad0966 0x18f44b2c9650769))))) (q (q (q (q (w 0xed40248474931b 0x1fba4c7c63d06d2 0x1fc24c8c4ab0962 0x26464c888bf096e) (w 0x1e94241815b0f91 0x131c21f844b1156 0x17b42c949938992 0x1bd439382dd0992)) (q (w 0x6a428445ed8d52 0x92c00a49958c7a 0xa1c137499782ee 0xcec27c852e9333) (w 0x266e13185e489f3 0x267619b833f086d 0x16344cfc9670e0d 0x268e1e783069343))) (q (q (w 0x52a4d2c337065a 0x1aa416c497f92fe 0x7dc31849a78cc6 0x15742cd49a983e6) (w 0x26b60d385029357 0x26be3aa87570ded 0x524d8c2c70571 0x214a4d9c871102a)) (q (w 0x524dac8310126 0x214440489b7810e 0x26dc42649b99062 0x1d4a4dbc82f112a) (w 0x1a3c10449bb8cc6 0x26f637f86fc8d1f 0x270626389bf8d62 0x1a3a369c72f0da5)))) (q (q (q (w 0xe72347c6a90cc6 0x270e37a86630d9a 0x1bfc36a49c5898e 0x196e32d86a28dab) (w 0x1aaa351c93f098d 0xb6c49fc7550eae 0x27263b086e6938f 0x206400a49cb8dea)) (q (w 0x44408a881990ea 0x27243a949cd8232 0x274616682da939f 0x524e9c9c105b5) (w 0x5244ac82f112a 0x1afa4eac81d10f2 0x275e34382f30cae 0x18ea4ecc3230759))) (q (q (w 0xd7423a47658eca 0x114449749db892e 0x27763aa8618925f 0x277e40c80891131) (w 0x27864ea80891135 0x205444b80890029 0x278e4f084ad10e2 0x279625784b91159)) (q (w 0x24c41e49e393c6 0x24c41c49e79136 0x279e4f384ad112e 0x27a641c84ad1079) (w 0x208618388210029 0x27ae17682ef08dd 0x27b646984ab1185 0x27be46f84ab119d)))))) (q (q (q (q (q (w 0x1b7a34fc7610d3d 0x1d8436d49f18e96 0x164c33087328db7 0x1aa2359c6b313e7) (w 0x202400a49f59286 0x1cbc3b349f790a2 0x1a6234ac63b0d2a 0x27e610486618cc2)) (q (w 0x22ea4fdc9f10da1 0x9fa4fec855050e 0x125c18349ff834e 0x215421f88669403) (w 0x1b6c37a4a0390b2 0x281e3ab8754940b 0x237232fc65f0cf9 0x282642c867d850e))) (q (q (w 0x63a505c09302b1 0xbca40ac8b1102a 0x13a43184a0d8d6e 0x20bc0c74a0f89ce) (w 0x1aac16d482f91da 0x5ec32b86869423 0x78404582248caf 0x5402482248d0f)) (q (w 0xaec15b80bb04ea 0xda423a4a1383ae 0x285e16587e4942b 0x183250cc11b02a5) (w 0x12b43f84a1b8ba2 0x13a42dc44bb8976 0xae402782b6943b 0x288602582bc943f)))) (q (q (q (w 0x288e4ea84ab1031 0xb6a4dfc9bf05b5 0x48c0ac4a258d62 0x2240438836944f) (w 0x5cc0bb827e9453 0x47c08d88189457 0x21c0ac4a2d8246 0x10e2518c11f145f)) (q (w 0x26d2519c2eb05de 0x27da51ac2cd0596 0x47c08d8a378596 0x27064e082de9473) (w 0x216251dc1e30a91 0x26bc2654a3d8596 0x28fe2e885b8935f 0x54a520c68f05b5))) (q (q (w 0x12b42634a43823a 0x291e3b086cc948b 0x1d5c3744a498dea 0x1184525c6dd0dd3) (w 0x293e2e88608949b 0x142233dc6d30cf5 0x33a28fc19f0a3e 0x50e13284170286)) (q (w 0x1b42132c2eb065d 0x12f43f14a518e96 0xda42374a53906e 0x69c2c2850894ab) (w 0x29660d3822494af 0x161c3f486870029 0xb3c16687e28d0f 0xbac178850a94b7))))) (q (q (q (q (w 0x297e28784f494bb 0x201640288350029 0x28cc515ca2b0029 0x105c09b80ce94c3) (w 0x204400a4417816e 0x12c43f6481190da 0x1fda531c4bb115a 0x1fe2532c8d50962)) (q (w 0x235a533c7fd099e 0x299c25888db099e 0x96e12d80ce94d3 0x29ae3fa84b111a5) (w 0x207640e84b10fc1 0x29b627184e90b6d 0x22c537c1e10441 0x11441f6843294e3))) (q (q (w 0x6be0b981ae88a3 0x16842ce83410a5d 0x1da637f876894e7 0x29d627284e90c15) (w 0x1cb253bc24504f5 0x10fc4254a798cba 0x122445f4a7b9072 0x152253ec7cd11be)) (q (w 0x15ca53fc1f303fa 0x17ca540c4e7071e 0x1d8438c4a838b82 0xeca542c7450e33) (w 0x6141534a87864e 0x19644ee42a78552 0x1704154c5f30e8e 0x18e434782dc93bb)))) (q (q (q (w 0x11e2544c1950d1f 0x163a545c34d07b6 0x1d2c39c4a8d92f6 0x2a3e31c82d68e73) (w 0x54a548c7610e69 0x7041184a9382b6 0x2a5619280288463 0xb6254bc08f0029)) (q (w 0x18e42488619127e 0x2a6638c8752927f 0x2a443934a9b8a72 0x26ee4dd8734953b) (w 0x15c254fc7450be9 0x97c15c4aa189ce 0x281c3a34aa384ae 0x2a960e088148e8f))) (q (q (w 0x2a9e44d84b5117d 0x19fc554c74f0c91 0x73c0e8817b0002 0x2aae2e087fe8cff) (w 0x1cda556c7530c31 0x2a443a24aaf8eae 0x9c2559c5ab1563 0x1d1435085f30846)) (q (w 0x1cd439b86630cb2 0x251c2f944238c72 0x16b4212841d04e2 0x16aa138c6390846) (w 0xb6a20ec6630e6a 0x1d5c38444238c72 0x16bc27b84258e6e 0x1a860ca8a408cb3))))))) (q (q (q (q (q (q (w 0x239acaab1001 0x992324c64b0c92 0x281c3944265866e 0x1cde2e085ac8c97) (w 0x9961da82650761 0x12a24a3c7570d21 0xa1c3da4a418282 0xa1c49f4aab850a)) (q (w 0x24fe2e084af0f8e 0x2ad646d84af1149 0x2ade42c84af10a5 0x2ae646e84af114d) (w 0x2aee45484af11bd 0x2a9c25584af1131 0x2af61e98306954f 0x186a55fc1950415))) (q (q (w 0x170430c4ac18a9e 0x2b1614388a69587 0x135a563c08f13c5 0x55a26bc17909c6) (w 0x1442a64ac9811e 0x1342a64acb809e 0x17041384acd8096 0x226c256889684e3)) (q (w 0x27944c58367159f 0x132c3a485f495a3 0x2a7e2878a9e95a7 0x1a3a56ac3cd0b25) (w 0x143c2fa468f850e 0x2b662ae854695af 0x1aba366c9670d99 0x12c43f549678cba)))) (q (q (q (w 0x12f43f84adb895e 0xd9c56dcadb1136 0x16fc3174add9322 0x6e40e18a9495bf) (w 0x259e4b3872c95c3 0x2ae2571c50f15a9 0x12c43d44ae5850e 0x1abc16d4ae78f2e)) (q (w 0x1976396865d15d3 0x12c43f24aeb8b1e 0xa1c44847e590b2 0x28062498a0095db) (w 0x125c4104aef88de 0x12bc43644938926 0x27945674af190f2 0x20f45468206959f))) (q (q (w 0x18e455f4a8d8c72 0x275425887e8957f 0x2b7a40ec81d002a 0x1f8a579c5a90a9e) (w 0x18ca3f1c83d0962 0x4942394af58b7e 0x235c25887f895ef 0x2bee397871e95f3)) (q (w 0x2bf60f981f90441 0x1c6a57fc1b90441 0x12bc4084b018eae 0x102c1fe4b0393aa) (w 0x2c1e24d8166960b 0x81a584ca7915a9 0x1c6a4bdcad512f6 0x14fc103871b928e))))) (q (q (q (q (w 0x20c0b349478c72 0x22454b4b0b82a6 0x20264288809156e 0x23c4f084ab13bd) (w 0x23124efcaa7072e 0x18d254bc8d50956 0xbbc23c4b0d882a 0x12bc44f4b0f85da)) (q (w 0x1d3c36c4b1191aa 0x143c56946d98d6e 0x16fc2f94ad3879a 0x1adc3a786c49627) (w 0x22a2362c2f306b6 0x24c4024b158b82 0xd9c23c4b17811e 0x2c6e2a8861a9633))) (q (q (w 0x304130841301a1 0x3461f884788183 0x1c2a130c5510b21 0x160c4ec44138e96) (w 0x276601384388e97 0x2c76219840f060d 0xec258fc38d133a 0xeba590c0930b0e)) (q (w 0xeb2591c023004e 0xc9421c4b258632 0x2ca611b827e964f 0x16b2595c1830555) (w 0x2cb62e085f31562 0x182430882630bc5 0x2cc622285f2965f 0x14e2599c2370579)))) (q (q (q (w 0x16fc3044af395e6 0x95c1524b358a1a 0x18340e4852c966f 0x267c27a4b398c12) (w 0x794112499f8b26 0x2a6e54d861a9677 0xed259ecafb0a79 0x1a6259fc5870126)) (q (w 0x6ec0d7469993e6 0x9fc5a0c27b13e7 0x1e843cc80149687 0x198c3a9861a8f33) (w 0x2d1639385908f43 0x2aa435b46638cc6 0x1352554c2f30002 0x17925a3c5850b02))) (q (q (w 0x525a4c62b04ce 0x13a4597417d82fa 0x5525a5c63d0c12 0x91c13f4b4d80ea) (w 0x2d4612382bc969f 0x18ba4ebc9d702f5 0x122430d4b538822 0x138c26a4b558aa2)) (q (w 0x228425788d689ab 0x20dc257883c96af 0x2d6e19c832a96b3 0x129a4dfc9bf0989) (w 0x1cc2252c4a50602 0xfc421944a78dfe 0x125c1b1847496bb 0x2d86497843696bf)))))) (q (q (q (q (q (w 0x11cc5b1c4150b6d 0xd9c1d643ef87de 0x18240e4860c96cb 0x11e41c4847296cf) (w 0x2dae12385bc96d3 0x255227fc4ff09ad 0x1ba43b14b6d8b82 0x2dc631d845f16df)) (q (w 0x2aa25b9c4ab0902 0xdca5bac34f06aa 0x2dde239846f00a2 0x2de612e85b30bc1) (w 0xae22b8c3910ae1 0x1e843734b7b8246 0x154429c46e788be 0x2df628d85a28f43))) (q (q (w 0x2aa61f183dd1551 0x168c2cd81fb0ae1 0x1c7c39786ec96ff 0x63a38fc53f08be) (w 0x6a40cf801503b2 0x97413382b683b3 0x112c49b85f49703 0xe3423a49378a1e)) (q (w 0x237c32088dc9707 0xc1c1f48370970b 0x12042314b8785da 0x2bfe57f82249713) (w 0x2e2e02880490761 0x13123b1c7630c75 0x2e3e2308b8d9396 0x269e31d89a70ebd)))) (q (q (q (w 0x18f41af85610a89 0x2e4e0af81569723 0x24ec253c4a70df9 0x2e5e12385b8972b) (w 0x2e6628883c70b19 0x2e6e03a815f02a1 0x2e762648a490731 0x13123b3c7670c75)) (q (w 0x163236fc6df126a 0x79c5a84935877a 0x2e8622584c4973f 0x185a5d1c3bf0eed) (w 0x1da43714ba58ea6 0x1bdc26247698c76 0x1efa5d3c7550eae 0x1204241884d058e))) (q (q (w 0x1d543ab87629753 0x9f25d5c6150eab 0x26fa5d6c1a1053a 0x1afc1794baf8902) (w 0x13c44a885f48d7f 0x2240ac4bb18a1e 0x26864d084f09767 0x186a5dac6450c7d)) (q (w 0x2ede37e86ff0eb6 0x198e31d86630ebd 0x252e3af894b0985 0x163a371c6ff0dc5) (w 0x1c1c3b08bb98e4e 0x2eee49187008e0f 0x2ef61d880250759 0x13125dfc6410c7d))))) (q (q (q (q (w 0x129c2614bb7976e 0x249c2fa4bc18b1a 0x2434366858c924f 0x2ef41974bc3877a) (w 0xef4263432f875a 0x2f1e1de8590978b 0x131a5e4c41309e1 0x272c2634bcb879a)) (q (w 0x1cbc37d84c8979b 0x25a431d472d8e5a 0x1c0c3a786b68e5f 0x143c27846b785e6) (w 0x140c0dd86108e07 0x68c28149698a46 0xbca5e8c523179f 0x2e3422f46bb8d76))) (q (q (w 0x16343258614971b 0x140c013832a8c97 0x25842854bd38a02 0x99c15c49618a02) (w 0x146c322860897ab 0x2f6601183b297af 0x2f6e32085d10c5d 0x131a5d7c4ab175d)) (q (w 0x15fc31f4bdd8dea 0x2f86300827a97bf 0x1d7e3af876117b9 0x14b2016c02d014d) (w 0x48c52d40a7837e 0x2f76053827c8ec3 0x164a35ec6bd05e5 0x1bf637e86ff0e62)))) (q (q (q (w 0x16da5f1c4b70c75 0x9742f24be5899a 0x14625f3c5b70b7a 0x146627884f70366) (w 0x18ea5f4c5751769 0x190c31f494b9296 0xe6c52484c697d7 0x2fbe1df806917db)) (q (w 0x132236cc6d905e5 0x1bfc3774bf19386 0x2fce12389328ddf 0x11e25fac5750c7d) (w 0x2eec2624bf7824e 0x1514029837097f3 0x29443854bfb8a8e 0x12043af8be28e17))) (q (q (w 0x18ec5b784608ebf 0x150e2a183b494a3 0x18d25b7c3110731 0x146c2cd4be38c86) (w 0x2ffe034814a97fb 0xb72600c3090739 0x1441b84c03850a 0x135a602c549057a)) (q (w 0x2e412d44d785e2 0x13fe17584fe84b7 0x6b226ac17909a9 0x5cc0d841ad82e6) (w 0xfee17783fa8363 0x178a2f0c4e90bc1 0x5e426c45e389d2 0xcae175832a89b3)))))))) (q (q (q (q (q (q (q (w 0xffa126c1770499 0x5d40f443ff85de 0xdc6176837083d3 0xff21fcc2ef07f1) (w 0xbbc20043fd85de 0x13e627284f88803 0x177a196c2eb0659 0x13a44cd45df89d2)) (q (w 0x179627485e49337 0x15ba1bac2ed06e9 0xbb41b9456f89ce 0xdbe176836e86e7) (w 0x14aa1c3c2ed070d 0x1394296452b89ca 0x14c627285308a5b 0x15b22b9c4e70ae5))) (q (q (w 0x1394297456d89ce 0x277e4ef89908a5f 0x2c1258bc089162d 0x5e45a34b0585de) (w 0x2d6e1758b5a968f 0x2d225bcc4e916f1 0x137428b4b49882a 0xd6e172835a8a2f)) (q (w 0x173a0eac16d03a9 0x5bc11d45cf89c2 0x6660b581988477 0x74a1f3c2e707cd) (w 0xb8c18b41d382da 0x13460b884d0862f 0x298a4f3c9e714c5 0x161c53849e393c6)))) (q (q (q (w 0x202640487e494e3 0x2e2259dc0871675 0xc741a14b898956 0x269617589a48687) (w 0x2c7a4ccc2cb1331 0x5d40ec4b1f9466 0x261e4c3899283b3 0x19fa343c7e10d0d)) (q (w 0xb945ba467f82da 0x2dd62578b9c9327 0x2e3a554c2e71551 0x5fc5094b8f8956) (w 0x1d7e258875e9427 0x2329c6530001 0x193400046558caa 0x193e32780008c9b))) (q (q (w 0x2d2000c6510001 0x1a040bd40b58cd6 0x19ae341817a8ca3 0xbca0bdc68502f5) (w 0x1b2c1c242f38d72 0x18ee3b5863a870b 0x2d233ac7570ce9 0x1ad433440b58dfe)) (q (w 0x19c635a86708cd3 0x19ba33bc6b50ced 0x1d44363466f8e9e 0x19363a8864c8d03) (w 0xbca328c7510ca1 0x1d0c32742f38ea2 0x19ae3a1866a8c9f 0x2341c7430d75))))) (q (q (q (q (w 0x1bcc32940018e4a 0x1a1637986bc8ca7 0x1a72346c6a70d19 0x1a9c32a469d8d4e) (w 0x5ce0b980148cab 0x520c0c1810029 0x5a400a417982f2 0x5d60ba801482d3)) (q (w 0x520bbc1770029 0x203400a417f82fe 0x1ad640f80148d4f 0x5235cc7e10029) (w 0x20ac00a46bb904a 0x1b1e41480148d7b 0x52365c7bd0029 0x209c00a46f3905a))) (q (q (w 0x563ba80148dff 0x63a003c007031d 0x440c7400d801a 0x63e407818e8023) (w 0x134626d82e909a1 0x1362392c2f109a9 0x6fc27c44d989c6 0x1d0e2718b4689f3)) (q (w 0x2d223a7c40b16f1 0xbc40bc475189d2 0x5a6405816882f3 0x1ad2353c2e10d4d) (w 0x21f40c746b590f6 0x1d5e4f289e6831f 0x1ae23b5c5811675 0x220435d46b98fd2)))) (q (q (q (w 0x1af644686bc8d77 0x1b2a363c8890d8d 0x224437946cb8f8a 0x1bfe44286fe8de7) (w 0x2dba00ac77d0029 0x1ba4367477586a6 0x1ef653c858e8efb 0x9fa3f0c01f035d)) (q (w 0x1c0bb480b8046 0x2484495480d801a 0x207e1a98b70901f 0x1682412c5790761) (w 0x2fc2dc48278722 0x248416d482987f6 0x20b650386169057 0xb2243dc04f03d1))) (q (q (w 0x6ec155492b83e6 0x2cee0f981e893cf 0x2f45a3c2bd0572 0xc241d74b498016) (w 0x2ab64a18aac96df 0xe7a197c35d065d 0x10245b14b7193f6 0x16e420585bc96c7)) (q (w 0x19ee33d814a96f3 0x292c2324b9d873e 0x301e2bb863e9497 0xecc1d6804d06e9) (w 0x168c0fd8aa086eb 0x15443314aa18b36 0x18cc0fe856e8cc7 0x1ca641687289813)))))) (q (q (q (q (q (w 0x1632416c9cf08c5 0xf6c5f2472f8e5e 0x259e4b382de939f 0x2d125f2c82b0de1) (w 0x271c30d4b45948e 0x1ca639485909817 0x3400880071009 0x303e1ed85ba981b)) (q (w 0x1a41e0867b0735 0x19ee28d8b7e80d3 0x302a5bfc5511815 0x302e28d859b0a9e) (w 0x10a407d83db08e5 0x304e1fa84389823 0x1b4260ac3290871 0x30662d48c178e72))) (q (q (w 0xc5603283150739 0x117a60dc3e51325 0x305c1cd477d8efa 0x24cc4a14c178b56) (w 0x15441a986e6983b 0x117c377870e8dcf 0x307e1a9831109e2 0xb7a610c5790c7d)) (q (w 0x1d763ae8c239242 0x1534612c1f70ae5 0x8c0b94c278a8a 0x170424482a89853) (w 0x30b603d81569857 0x133c49e8a850f41 0x48c23a4a858b82 0x156c2ac89d6985f)))) (q (q (q (w 0x3026604862e9863 0x309a619c28105b1 0xf6c2194c2786ce 0x1ace35982dc986b) (w 0x2d5261bc31109e1 0x11824e3c639138e 0x99c2f04b558912 0x30ee39c86ea9873)) (q (w 0x2ab261ec0250871 0x30e431a4c3f8b82 0x21046064c398c5e 0x203e4078722981b) (w 0x252a1f3c6d907cd 0x6d428b46d9877a 0x127424f83068a2f 0x25044de8bc4893b))) (q (q (w 0x30e42078b529297 0x31062a8861496a7 0xc7c2bb851d0a01 0x310e26985448a3b) (w 0x16da622c3bd129d 0x16e22ebc5d707d6 0xdec1cc45d98bb2 0x145c2f94c4786fe)) (q (w 0xef426445178bde 0x190c2ba89aa9893 0x2e9e5d386189357 0x9fa620c5c11881) (w 0xdb423a4c4b8356 0xdb423b4c4d824e 0x96c07b4477824e 0x142c19d8502989f))))) (q (q (q (q (w 0xaf416281e898a3 0x31564cd827a98a7 0x134c621838917f5 0x310e194843697f7) (w 0xaf415d82590499 0x316602982ba98af 0x9ea62dc1150575 0x154430b4c5d8176)) (q (w 0x3186188842698bf 0x2d222f5c5eb0c31 0xdcc23a4b49817e 0xff400580bd18c7) (w 0xf042c94c6596ee 0x31a6123827898cf 0xc1a635c2c51819 0x309224ac499092a))) (q (q (w 0x12662a2854d0722 0x186414085bf0c15 0x1bdc4908a0705b2 0x302c1db84c70e02) (w 0x54a605c6450a36 0x43e0878c2582ba 0x11d41ed834d15e5 0x15dc33d4af388e6)) (q (w 0x15f431f467b8c8a 0x10dc0318c0098db 0x101c1c34c6f82b2 0x114c227830698e3) (w 0x31ce2908500889f 0x31d6280833917a5 0x244263bc415165d 0x2cba488c40f071a)))) (q (q (q (w 0x31e632282fd0a4a 0x182a089c11308e5 0x31ee32085dd0536 0x16a263ec57d09ad) (w 0x9fa63fc7650e72 0x2cd42c64c81848a 0x281c37d8a790c2a 0xa6c3064b358dee)) (q (w 0x321613385e29907 0x1842643c281134d 0x322e2918c89853e 0x149c2ce81c10c21) (w 0x3236320855d0aea 0x323e29681850bc5 0x201260dc3df1835 0x272c2314c91848a))) (q (q (w 0xf846304c93898a 0x16e23b4c76918c3 0x17546414be197c2 0x32561fb85bc9907) (w 0x2f0264bca0117b5 0xc1a5e0c3bd0aa2 0x91c15c4c99871a 0x175412185ba9937)) (q (w 0x1ade35b84d0993b 0x31aa64fc5690c61 0x20a42db4c6b84be 0x160c19185009053) (w 0x328e19284369943 0x329617e85db1671 0x329e2df82810c1d 0xec2654c4a70b21))))))) (q (q (q (q (q (q (w 0x15fc1b5854d0096 0x32b62e08ba69957 0x13121d0c3a108dd 0xf6c21c47498e92) (w 0x32c617e84a2995f 0x173a659cb1702b1 0x24ba2e7c6850e82 0xfd4219474186ba)) (q (w 0xfdc0928478996b 0x32e61af83ac996f 0x2a8255ec3cf1579 0x15e418383d30a4a) (w 0xf4c5924aa18c8a 0x32ee2df85ba964b 0x16ea65ec24b0579 0x17d265fc24718aa))) (q (q (w 0x1a6c11d4945928a 0x330611b85b88d37 0x11c621c83a708e1 0xffa089c3f70225) (w 0xc8c21b4cc3880e 0x331e05e896a998b 0x3326280834512c1 0x1cfa665c6e30e79)) (q (w 0x333e2d48ccd9056 0x190c18085671871 0x160c18d8c7299a3 0x31ce1c783068637) (w 0x2f7614f8bdd0c15 0x2612669c3010add 0x10a266ac3cd0dfa 0xf84213442987c2)))) (q (q (q (w 0x33664cb82b899af 0x8ec34ec69d0d7d 0x33762ee860c99b7 0x337e31789110c11) (w 0x18ba670c6d50e41 0x7ec3184ce38bfa 0x2ede2488bb699cb 0x2612673c4110bc5)) (q (w 0x2e9a654c3cd1952 0x281c5614ce98922 0x14542c94ceb8dee 0x110441c4ced878e) (w 0x33c620680ce99df 0x217a679ca090be1 0x10ec6514cf59276 0x33de52284cb10aa))) (q (q (w 0x215450184ad0989 0x33dc1db83b3064a 0x191442c88690922 0x307267bc63d0c86) (w 0x143c42f8327132a 0x1bec53c85930a1a 0x3260ec4c90dea 0x88457e82590372)) (q (w 0x78415d82bd044a 0x21a267cc63d1266 0x57432187c10922 0xefc1de877910c6) (w 0x55467c8853129e 0x11ec23a804d06d2 0x26fa67dc11f10ba 0x33ec08f885d19f2))))) (q (q (q (q (w 0x33fe16689be99fb 0x27dc67d8cfd1372 0xb344dc8cf899f7 0x261267cc9f710ba) (w 0x1d43bc8cfd929a 0x2ebc434864310c6 0x215c4fb811f19f2 0x5743bc4d0199f6)) (q (w 0x1bd424189850f82 0x34040aa8943137e 0x2ebc434864310c6 0x47c67d885719f2) (w 0x4840ac415593ee 0x2024255885719f3 0x15242ca822099f7 0x27dc67d81549a03))) (q (q (w 0x33ee0f082ba82ab 0x27da681c11f13ed 0x2182682c0490212 0x18f42a785510a92) (w 0x106c50181549a0f 0x56c68281529a13 0xe6c1a68d069a0b 0x342e53c86d30b22)) (q (w 0x11ec240847510ad 0x20ac25c863a9a1b 0x2344298831059a 0xb344b84d0f811e) (w 0x344e42c84ad1a23 0x218268ac6411405 0x342c2c881e30aa2 0x124426386fb14f2)))) (q (q (q (w 0x11043ce8d050f82 0x19144318859079a 0x343c4da84b900c6 0x344c41880810ef2) (w 0x215a68bc41b1406 0x17044c98865196e 0x2b442d88070b96 0x16c04e4d19869a)) (q (w 0x6d414786490ca2 0x17bc2f987130e2a 0xc441898d190a2e 0x24941ce839b0616) (w 0x1bd437c8669148e 0xefc2c584c90e02 0x213c43388590c8e 0x12e4056885b100e))) (q (q (w 0x78c430405b8c26 0x1bec2a88d0b036b 0x21641e689851952 0x345c02d864510c6) (w 0x26e44da84b900c6 0x20c404087791a1e 0xa3c2f9405b9a26 0x19240bd8a0d0b9a)) (q (w 0xe0c00c81b70ca6 0x33b42c9803903de 0x27404f839d0736 0x19a45238a79124a) (w 0x1c0437a86fb0df2 0x21641e689851952 0x190c68a886710c6 0x1de402d88690c82)))))) (q (q (q (q (q (w 0x26d404080ad0972 0x213c68988311372 0x106c031885b100e 0x28d44b840199a1e) (w 0x26c02dc099072e 0x5ee0058203000a 0xfcc21c83a708f1 0x12ac42b811d03df)) (q (w 0x80c04d809902f6 0x6442a800b000a 0xc4e14a886682f7 0x5743e0849119fd) (w 0x20c55b8a190707 0x31120bdc17b0ef2 0x145e1668853156e 0x28022e6c2cd19f9))) (q (q (w 0x11c421984390672 0x12ac42b811d07e6 0x145c04187790b9a 0x5ec434864310c6) (w 0x6442a885d10a2 0x14101805a82f7 0xfcc42b84ab0016 0x6442a843b0866)) (q (w 0x252c431405b82f6 0x112c24188670c8a 0x574429879d0f82 0x16c166808302be) (w 0xfcc0a988570956 0x5ec21d8433017a 0x16e42c801910aa 0x20ac3808d0d098d)))) (q (q (q (w 0x10ec637417b859a 0x218c2f68155148e 0x21a4320864310ce 0x6442a82cd02f6) (w 0xefc024804d1012 0x1de442c808910a6 0x55602d89f700ea 0x1324380892113a1)) (q (w 0x10ec02d880902f7 0x9400c8855086e 0x21640478853077e 0x16e0aa807b0ef2) (w 0x27120aac3bf02f5 0x215c21c84830612 0x42408e80bd0f82 0x26d41df84af00c6))) (q (q (w 0x2043bc801910aa 0x16c418808d1372 0x10ec1848bf08213 0x5ee25784330872) (w 0x2184238c1e30579 0x1bd4523839b06a6 0x12bc24184c70a2f 0x215c25785168b9b)) (q (w 0xefc0bd80bf07e6 0x18c4da80810ef2 0x20c404689b90212 0x145e00c885500b6) (w 0x1c4e433864110d1 0x1324263844b0902 0x1f04682879d0a2e 0x2fc1f988570b9a))))) (q (q (q (q (w 0x12bc1df810902f6 0x2043bc89b500c6 0x16c418808d1372 0x1b5a00cc01910aa) (w 0x6442c405b9846 0x13245ca885e8033 0x10cc21c843b0652 0x6a453c8cf48213)) (q (w 0x3c426480290df6 0x3da078c43b085e 0x8d40c281c119e2 0x84112822303e2) (w 0x18f40788437004e 0x640ab88630212 0x291c600843681e3 0x1ac0aa85ed0876))) (q (q (w 0x340c07888311266 0x219c431885902ce 0x640ab86410c86 0x215a078c11b0136) (w 0xf6c23081098246 0x9ac003415581f6 0x75c15885bf045a 0x191c11282230566)) (q (w 0x3cc07789d919d2 0x20c40b38d0308ae 0x10cc0bd843b00d6 0x131c37a89c902aa) (w 0x18f442e88590922 0x46c04d801902ae 0x43407888690f82 0x46c00b8d0881df)))) (q (q (q (w 0x2e3c1aa837d1552 0x1f0442b848308c6 0x164c28a810d0246 0x1bd437d89c914f2) (w 0x218c42c84c91952 0x19043218d1510ce 0x215407d885b100e 0x78c560854881e3)) (q (w 0xc2c1ce806b1062 0xd4c1a788611552 0x118c230834d06aa 0x1bdc52389c9140e) (w 0x18f442d88070dea 0x291442c41558912 0x215c00b848902aa 0x48c08f89f70f82))) (q (q (w 0x215407d811b021a 0x3c607780f110d2 0x1c4a0aac48310b1 0x1324263844b0922) (w 0x10dc20389648617 0x18f41a7cb27064a 0x11844e5830a8a2b 0x218c42983db077a)) (q (w 0x215432285150866 0x10ec225844110ce 0x1e7407d885d10a2 0x216408d8d0302be) (w 0x55c0ae87c102aa 0xb7a185c7790032 0x6d46834517852a 0xe0c30d88310aa2))))))))) (q (q (q (q (q (q (q (q (w 0x1914320886310d2 0x118c1a6851710ce 0x1bdc49089c9140e 0xc2c26287010dea) (w 0x57c3ce80fb02aa 0x1de442c815d0f82 0x556084801902ae 0x2adc256851510a9)) (q (w 0x216408d8d0302aa 0x55600c885d10a2 0x215408e85151a05 0x2adc25584ad10ae) (w 0x6d600c885d10a2 0xefc4318cf710a5 0x280a185c4c7079a 0x218c42986450a2a))) (q (q (w 0x217442883cd077e 0x145407788528707 0x55400c885d10a2 0xe42ac8aa88a2f) (w 0x2e2430d84610262 0x1bdc33b89c9140e 0x201c18587010dea 0x1f02185c01710b6)) (q (w 0x218c1858559821a 0x345421e864510d2 0xe0c28b88551406 0x6d40aa80fb0032) (w 0x214a185c11b1a06 0x218c1e68c1d01e2 0x554320864310ce 0x192433680ca81e3)))) (q (q (q (w 0xf8c1ee8ce904aa 0x4c402c812f171e 0x21a426287010cee 0x1f040b380e701e2) (w 0x201c4278855021a 0x6d40aa809b01f6 0xc2c08d8d03002e 0x214c1df80ee80b3)) (q (w 0x217442880590a2a 0x340c0da81550032 0x120c2ac40598236 0x640ab810900b2) (w 0x24cc16d405990b2 0x6402c81588197 0x3c60f382bc81df 0x426225829517f1))) (q (q (w 0x4c616c82530c31 0xaf20dac12308f1 0x27da129c2bb04b2 0x95642e8011001a) (w 0xaea16cc3bf0ef1 0x120c5c7430b8232 0x95600382548707 0x88a1eec2c70575)) (q (w 0x78c15d43e380fa 0x156608e81588a2f 0x173666b83e11499 0x17b623a80bd08dd) (w 0x2dd2324c64517f9 0x2dc4630466d877e 0x292c63046d78622 0x46c4fb470187c2))))) (q (q (q (q (w 0xe2c1b84713823e 0x28ea38ac54d0a8e 0x29241cd4809869a 0x95642e825490b7) (w 0x249a42ec2cf1281 0x254427a49278a1e 0x252e14a850f0bea 0x175612185d50b71)) (q (w 0x55c4a8c025086d 0x273e4e787a0938b 0xada4e8c19f043d 0x1682525c2bb0176) (w 0x20416c45a183f2 0xd2a16cc831136a 0x11e41b983a70746 0x26d62398a01092e))) (q (q (w 0x293607e84b70295 0x181e13e8607086d 0x16bc46d84b10ff9 0x8dc16b86a91522) (w 0x29a413e827f0502 0xf6c0ca854d0fca 0x34423c87e309ae 0x207402580490116)) (q (w 0x6444c886390c7a 0xc8c53283a7064a 0x264216bca6315b6 0x2c9c40e4aa9824a) (w 0x11b4235836915ee 0x2dc6531899115b6 0x15243fd81cd12f5 0x136428683cf071e)))) (q (q (q (w 0x14243b887e3060e 0xfc41f4899d0a16 0x2c9c011807f0122 0xed40318049103a) (w 0x160c663874b0646 0x2b6c5318a6b0c72 0x25ee25887e91322 0x2d942a2899d18e5)) (q (w 0x249c3ff4b958afe 0x18fc13e86070502 0x1fec10481950fca 0x24418387e3079e) (w 0xed44ce80630046 0x10ec5328639177a 0x2c9c1f4897b086e 0x264425887e9064a))) (q (q (w 0x181e5358a6315b6 0x108a5fecb290fc9 0x29e41304c019242 0x16a456f8800983b) (w 0x2b7e399873f04c2 0xedc488838f1802 0xc9421b87e914d6 0x1fec31e87fd07b6)) (q (w 0x15fc5348af90af2 0x298c4c88b2707e2 0x311656d858314ca 0x15c56f86690139) (w 0x1f9202bc3cd072a 0x6545fe409d84fe 0x198454882090b5e 0xe5631c87330e4e)))))) (q (q (q (q (q (w 0x20042a78a0100ad 0xf341ca82610b22 0x2c8c031807f0ee2 0x29ac17d8c45075e) (w 0xf6c19287f10fd2 0x15e43fd863d0ffa 0x29a457c85870fc6 0x264459383f10afe)) (q (w 0x2b6c2c18a6514c6 0x1dc41ca8ad480af 0xebc591806300fe 0x24bc3ff89290a1e) (w 0x1f8c5348057089e 0x161c2bf87fb14ca 0x1fa453585790b06 0xf6c19284370fe2))) (q (q (w 0x2c9c1f887fd07d2 0x15e531899115b6 0x200428786410ffd 0x29a4130859315be) (w 0x19845ca872715f2 0x1fec53284d71262 0xf3c1c7897b0c0e 0x2674488830708ea)) (q (w 0x1ff402b8bbd076e 0x10dc1ed83f107d2 0x298c5358325164e 0x1fc43f4899115b6) (w 0xf3e093881c80af 0xf641c684750bda 0x15c4c88a63133a 0x2cba2f6c09b0b16)))) (q (q (q (w 0x143c10487ff05ae 0x1ccc4d086610a1a 0x10bc40082610aa2 0x11e457c84091402) (w 0x2c0248cab08ea 0xc2418c8063012a 0x135c2f683ad0762 0x298c535863909d6)) (q (w 0x15c3f4899115b6 0x1fc41e6809b0406 0x2e0c1ec45ed8b4e 0x298c3a5897b133a) (w 0xec2303c99115b6 0x11e458f8b8b012a 0xe3c1ec409588de 0x29a46558545133a))) (q (q (w 0x20743fe84d70bda 0x299404a83f307e2 0x298c535809b0c0e 0x15c3f8899115b6) (w 0xe8204ac58b0406 0x1d621d0c439163e 0x2b6a2f6cb1b183a 0x29ac18383e90742)) (q (w 0xf544c88a630fd2 0x26821e8cadb07a2 0x133c39a89530982 0xf3a1eac7ff0a1e) (w 0x130623c89911552 0x298c56d8b271322 0x1c742868bc88c0f 0x15441ea853b1696))))) (q (q (q (q (w 0x1544ed81cd1002 0x2be4534805f024e 0xc64217857f060e 0x1e41d783b10612) (w 0x29943f887e914d6 0x1fec1e88adb0e96 0x181c1f887fd07d2 0xeba02fca631322)) (q (w 0x81a334c32500fe 0x254e38889298cc2 0x298c4c883f30c0d 0x1e4412805e95bf) (w 0x298c3348adf103a 0xeca02fc3d115b6 0x17a03cc32500fe 0x2804239466996e2))) (q (q (w 0x2b7e2078432904b 0xd741838b8388e6 0xfcc1d983190cd2 0xf442bc8079103a) (w 0x298c56d805f06d2 0x19a653589910fd2 0x2f26183840f08e5 0xfcc33483a70871)) (q (w 0xf442bc8079103a 0x264402f836914c6 0x644104466995b6 0x298c4b18ada97fb) (w 0x2c045578af292c7 0xd2c22787fe95e7 0x30763f4850d0a1e 0x307427981911529)))) (q (q (q (w 0x29945348af30e12 0x1e4018863d0b06 0x119c40e87fd00fe 0x258c1f9846d07e2) (w 0xf445318a6b0632 0x2b6c4c8836906ba 0x1fec02f8add15f2 0x10e453140318cd2)) (q (w 0x2dc65b8847292c7 0xc41838a0107d2 0xd743f48a6314d6 0xc656d899100be) (w 0x16f422783d50ff9 0x15443f480bb0866 0x2a6a1eac3f31002 0xfbc534847308f6))) (q (q (w 0x207418383f307aa 0xc9418c8a6509aa 0x298c53583090646 0xd741a687f10fd2) (w 0x154456d899106d2 0x19a43fd80311002 0xf5602f8add15f2 0x2f9a622c3f30871)) (q (w 0x2a143fe83f107de 0xfbe40087ff0896 0x31be38e841309e5 0xfbc639c44f086d) (w 0x13ac26a8b6115ce 0x1fc43f48a6314d6 0x2b6c4c8835d069a 0x1fec02f8add15f2))))))) (q (q (q (q (q (q (w 0xc61ea80310cd2 0x160c03c8c451039 0xfbe4c88adb14c6 0x2994018846d12c5) (w 0x17c1b483d507de 0xc64c88adb07a2 0xf3402fc9af1635 0xf5663b860887a3)) (q (w 0x2c721f7c5511535 0x1fa4535831906ba 0x298c4b189910c0e 0x26443038b7115b6) (w 0x2cbc6478b388c0f 0x16a454e858c8cd3 0x16363ff87350a1e 0x26be04580911039))) (q (q (w 0x1cd427b84250b51 0x1ff41ed864505ae 0xec418483f114d2 0x20741b084eb134a) (w 0xc6418383f3064a 0x2644531860707d2 0x2b6c2bc87e914d6 0x269656d85790c7e)) (q (w 0x252654887451291 0x328c2d48ae70876 0x20743ff873516c2 0xeb41ae83691542) (w 0x1fa44c88a6314d6 0x269455e8adb0af2 0xf6c3f48adb14d6 0x29a43fe83e907e6)))) (q (q (q (w 0x298c4c8860707e2 0x2a3c65385a8934b 0x1ccc39389211522 0xc1c227834104c2) (w 0x15c40e4a9b879a 0x264456d898f1543 0x1ee424883d0931f 0x10ec02b881d022e)) (q (w 0xe3423a898f0cd2 0x29ac54d82fb06ba 0x1dc43f887e915b6 0xfcc1ed88010062) (w 0x26441f887fd07d2 0x2ff208bc7fb14c6 0x98439983950cc2 0xebc2c380630fc6))) (q (q (w 0x2b6c31c835d075a 0x45c639899107b6 0x163427587e914d6 0x1fc40188771079a) (w 0x1fec57c88010aa2 0xfc43fe8a69134a 0x181c1ed8a631322 0x13dc0c88686822f)) (q (w 0x9843f187271232 0x19a41b0863d012a 0xc64217881d060e 0x163408b8309064a) (w 0x26943fd83cd0aa2 0xfc41f487fd14d2 0x2be430383db07e6 0x264456d8a6314d6))))) (q (q (q (q (w 0xc43b887f10fd2 0x32aa08bc80109d6 0xc6440e8307071e 0x15145318a6b064a) (w 0xd8656e8adb0afe 0xe3c5408b25060d 0x15340fb836116ca 0xfc41f484d70a8a)) (q (w 0x15fc5318a6b07e6 0xf4656e899115b6 0x15fc5b289110861 0xe84531458d92be) (w 0xe86535899115b6 0x263e5c581251039 0xf4459384790742 0x298c08b857f15ba))) (q (q (w 0x13ac3f4899115b6 0x163418c8aee822f 0x135c1b08b948743 0xe841f983f107d2) (w 0x2b6c5318a6b15ba 0x188431f43619322 0x18e432e43a1822e 0x1ffc3208cde8b1b)) (q (w 0xedc3f4858d1276 0x163431582ba8b1b 0xf4c1a087fb0742 0x1244ed8475060e) (w 0xed402b881d0096 0xfcc56d8a6b075a 0x45c531899107d2 0x19ac36440578fd2)))) (q (q (q (w 0x15541d0c35b04a2 0x16a42d781930aa6 0x2a44102853b0a7e 0x1ccc39386610e32) (w 0x31cc3ff43d38c72 0x16ba2a9c7e90a1e 0x19760e6858d9666 0x2b5439383d31522)) (q (w 0x1ff43f987df0aa6 0x11741cb8469092e 0x11d21e9c3f107b6 0xdc1e98553824e) (w 0x161c3fd87e31542 0x2b6c53580570af2 0x2be401887710fe2 0x26441f88a6907e6))) (q (q (w 0x13ac08b836114c6 0x154c40e40578fd2 0x28041f983d3864a 0x2b6c02b8319022e) (w 0x1fa4535899114c6 0xa54225892680af 0x190c32087fb0ffe 0x1aac21145538c72)) (q (w 0x2d84573855315e6 0x11b423383070632 0x1ff4534805706ba 0x298c53583f107d2) (w 0x2be44c887f115b6 0x1fa4275811706c2 0x26445b8846e80af 0x2a066108ada934b)))))) (q (q (q (q (q (w 0x1bea4d2c0571349 0xd1c2658c1d1612 0xc64218843b1222 0x269423d8a01092e) (w 0x29ac54087fb079a 0x1fa44c88adb14c6 0x45c01887710fe2 0x1d0404a49a580ae)) (q (w 0x1fec2a98ae70866 0x29ac4d2863d0c86 0x1fc43f48adb14c6 0x264408b80310ee2) (w 0xc244cf409580ae 0x1f9413e84390322 0x24845478281050e 0xf3428785930e66))) (q (q (w 0x190c32087fb0ffe 0xc43b887f114c6 0x161c31f8057022e 0xc656d80950fc6) (w 0x113c183851d1991 0x29ac56e835d09b2 0x1fdc19185830fd2 0xfa41f88adb0062)) (q (w 0x11d202bc99114c6 0x15c3a5897b1222 0x1fa456d8a6314d6 0x264401887f70fe2) (w 0x1fdc19184370c0e 0xc65318adb0062 0x17042cd864311bd 0x2b5c2f9854f11b2)))) (q (q (q (w 0x1a7c57d87450a72 0xe344c740578d4a 0xc941ae8b6908de 0x45e05d8b82812b) (w 0x11ca2a9cadf14c5 0x20744c885531552 0x2b6c5318963064a 0x109621285aa8aa7)) (q (w 0x26442a9836917ed 0x254183455395b6 0x29ac4b183190aa6 0x2b6c01884b110f2) (w 0x130204aca631322 0x298c21c8b27074a 0x25656d80951322 0x153c2a88b5311bd))) (q (q (w 0x130655885a8874b 0xe542c74553927a 0xe3c1d78b2300c6 0x30e431981fd0ade) (w 0x154c2df85c111be 0xf6c46e891d074a 0xc425888db07d2 0x11b42c5842f0876)) (q (w 0x2be42c387e30c7a 0x2541f8857f14d2 0x160c5328a631322 0x2a243f2460795b6) (w 0xa0412f8007053e 0xe542c7850d0c16 0x15ac1d78b2300c6 0x18bc319854f071e))))) (q (q (q (q (w 0x11b421788db07b6 0x29a42c387e30c7a 0x264404a83f10afe 0x113c56d858314ca) (w 0xc4258887914d6 0x2d234fca630c0e 0x193c06380d30472 0x1b243e686830cd6)) (q (w 0x7440e7835b0232 0x11741cb85390a76 0xf6c40d88d110ee 0x3ec01884b111b6) (w 0x29a457c85870fc6 0x264404a83f10afe 0x2b6c2c18a6514c6 0x2d639d8afb0e7a))) (q (q (w 0x16fc2d48c010e7d 0x29a446d83db0d3e 0x264404a83f10afe 0x12c456d858314ca) (w 0x272069ca630062 0x160c5328191032a 0x27656d85870fc6 0x8dc04e870709e5)) (q (w 0xf6c3de873b0b5e 0x29a401884b111b6 0x264404a83f10afe 0x2b6c2c18a6514c6) (w 0x14ec38d82048cd7 0x27435f8657039e 0x16a411b82510b8e 0x144c28880b50b5e)))) (q (q (q (w 0x34c46f85510cd6 0x113c22b837715ce 0x29ac31c80170c0e 0x206c468887910ee) (w 0xc425888db07b6 0x29a457c85870fc6 0x264404a83f10afe 0x2b6c2c18a6514c6)) (q (w 0x25453183f3079e 0x24ec5c240b59322 0x236c1ed863f072a 0x2544c88a6307e2) (w 0x34e01884b10fc6 0x64c0e881cf0741 0x81c3d085af0b52 0x198438c8a910412))) (q (q (w 0x34c13087330e4e 0x135c5ca8af914d2 0x11741cb863909d6 0x236c1ed881b11a2) (w 0x8c1db806307e2 0xeb419f830706ee 0x207404887e308da 0x2d44b283f30092)) (q (w 0x21e4535899107d2 0x2b6c04a8a63085e 0x24a2069c0310962 0x164c2a48733039a) (w 0x1424285850d09b2 0xe3c3f180d311aa 0x207418380910046 0x18c02483b7067e)))))))) (q (q (q (q (q (q (q (w 0x11b405a8965075a 0x21e456d8a6b0c72 0xfc41f980310962 0x298c217899107d2) (w 0x2b7423a40b5812a 0x1a6410440d39322 0x22c3f1438f8c72 0xd741d683b7071e)) (q (w 0x644011844f103a 0x14042858cc90a1a 0x29ac2c1896500c6 0xc4258887915b6) (w 0x10bc4c883e907e6 0xe3e2c5809514c6 0x29ac2c389af12c9 0xc4258887915b6))) (q (q (w 0x10bc4c883e907e6 0x2b6a1d0c09514c6 0xf3e05a8991142a 0x276c46f839504c1) (w 0xf6c56d833f07b2 0x2be42c587e311b6 0x13641c78a6514d2 0x264404a83f110f2)) (q (w 0xe8405a80d314c6 0x164a303c0310962 0xd74227891d072a 0x2b6c5358607075a) (w 0x1f8c21788db07b6 0x13641c78a6514d2 0x264404a83f110f2 0xe8405a80d314c6)))) (q (q (q (w 0x249a1cac0310962 0x171435f8657052e 0x2b9c46e85530b86 0x251c497844f039e) (w 0xf2c1d6834d06ba 0x1e141ca83b7078a 0xf3c40e802300fe 0x21dc56d8a6b0c72)) (q (w 0xfcc1ed881b11a2 0x1f8c217843b11b6 0x29945348af90742 0x12c443c84d9071e) (w 0x264404a83f10062 0x18c05a80d314c6 0x1fc1d4847480ff 0x1fe05a899115b6))) (q (q (w 0xa429c819118dd 0x20741a3891d074a 0xd741b48307089e 0x1fc4c68475069a) (w 0x13641c78a6514d2 0x29ac05a80d315f2 0xc4258887915b6 0x26441f483f107e6)) (q (w 0x1fe04a8a63085e 0xaec13e81f90461 0x14fc2a781cd0b3e 0x18e440740b58a72) (w 0x24bc573844f11ba 0x21e45358adb06ba 0x298c4c880310962 0x35c02b827281a7))))) (q (q (q (q (w 0x2d43f281950516 0x8c5328a6901a6 0x2b9c28e834511ba 0xc1c227881d00f2) (w 0xe1c57c84d9125e 0x2b741ae836908da 0x236c1f98639069a 0xe843f1843b07e2)) (q (w 0x1fc46c857912ca 0x2b6c535899107d2 0x10bc01884b110f2 0x268a02bc09514c6) (w 0x15e402b83ad164a 0x29ac217807f11b2 0xc4258887915b6 0x2644531809507d2))) (q (q (w 0x15c21b8a6280af 0x2541f98adb07a6 0x245a03cc99114c6 0x29ac02b807906ba) (w 0x2541f4887915b6 0xc42588a631322 0xfc41f98c5680af 0x25402b846914c6)) (q (w 0x1c4203cc1cd1322 0x65427b807f93f2 0xc24031808b0fc6 0x2ef41d683b1103a) (w 0x1d2c53283f30c72 0x25402b846715b6 0x182205aca631322 0x16fc286891d089e)))) (q (q (q (w 0x2abc20985a909e6 0x18c55f86910d26 0x276c5008319075e 0x236c1ed887914d6) (w 0x15e446c846907e2 0x1f8c0ca80310962 0x1d2c53280b50b0e 0x25402b846715b6)) (q (w 0x2dba069ca631322 0x104c10584f700c6 0x14ec391871d0cc2 0x1e406988df0aa2) (w 0x15e446c826d0c72 0x1f8c0ca80310962 0x1d2c53280b50b0e 0x25402b846715b6))) (q (q (w 0x235a03cca631322 0x2b6c05a80790afe 0xf4203cc0310962 0x31cc48e40b586c2) (w 0xc6404a846913b6 0x21e453589911402 0x23645318adb00ae 0x82a069c0310962)) (q (w 0x1c243308aaf0cba 0xf6c31c84f30e22 0x29a402b846911b6 0xc42588879016a) (w 0x298c4c8809507e2 0x8dc04e40d794ca 0xf6c3848aaf0b5e 0x21e405a8a6911b6)))))) (q (q (q (q (q (w 0x298c4c8809507e2 0x27601884b114ca 0x8e4139cccd0b5d 0x73c0e886570c9a) (w 0x206c46888770c72 0x29a457c88db07b6 0x2541f88879016a 0xc4258899114c6)) (q (w 0x74653281970326 0x10401c80c90259 0xd6c17986570cea 0x251c1be85550d22) (w 0x1a040e88a8d040e 0x13c418b86c10d86 0x35c0c98197013a 0x18c46c87e301a6))) (q (q (w 0xeb41d785790b0e 0x126c19883190f9a 0x12ec53586391402 0x234443b845d072e) (w 0x29a457c847b1036 0xc42588879016a 0x2b6c3a58a6507e2 0x264404a805708ce)) (q (w 0x1cec2c6403994c6 0xf6c54687bd039a 0x29a402b846911b6 0xc42588879016a) (w 0x298c4c8809507e2 0x1cfa020c06314ca 0x8dc14085af1246 0x27631c827f04fa)))) (q (q (q (w 0x6bc0c285e317b9 0xf54229809d1646 0x29ac020850d123a 0x1f9446d83e907b6) (w 0x29941f88a6900f2 0xe446f85510b16 0x2b6c3a580b515f2 0x298c4c8805708ce)) (q (w 0xc42588879012a 0x1042bc88d88083 0xc42588adb0c7e 0x31043de87588083) (w 0x236446e891d0aa2 0xc6421785790cd2 0x29ac02083af0762 0x2be423d88db07d2))) (q (q (w 0x1d2c1f88879016a 0x25402b846715b6 0xe446f8a631322 0x18fa01cc0310962) (w 0x2b6c01c80418b0e 0x13dc03f87e28073 0xc2403182d70116 0x2ef41d683b1103a)) (q (w 0x2d453480390c7a 0x2b6c31c874b14ca 0xfcc01884b110f2 0x15c2338a6307e2) (w 0xc1a01cc991012a 0xfa402b838d133a 0x29ac4c88a63012a 0xc4258803910f2))))) (q (q (q (q (w 0xfcc08e84788063 0x24c55380871606 0xc404682030eae 0x2f241c489888073) (w 0x47421984390672 0x1d5c0468b0307e6 0x21c0498aa70406 0xe446988790062)) (q (w 0xc40918aa68073 0x1e612c82c880af 0x1fe018805702b1 0xe451340958072) (w 0x47c4ea409d8062 0x14540ac80b58236 0x21e4469809d1316 0xc431f80950072))) (q (q (w 0x25666184368073 0xc204ec325164e 0x102464c40c982ae 0xcdc069c47908ea) (w 0x4b6150827a81af 0x10da0cbc2a102cd 0x2c9c59f83b318e2 0x290c58141d1864a)) (q (w 0xc40648087011a 0xce419640c9954e 0xa5e21c84330473 0x21c0468b0307e6) (w 0x2b3c55385850062 0x2a9c51382d78b0e 0xe601880390b0e 0xc418bc08d144d)))) (q (q (q (w 0x33e44084337954e 0xc419b82d70ab2 0xb5e01c84af154e 0x5621a3c1e118ad) (w 0x15641128811009e 0x2a9c01c84af0062 0x115c55c435d866e 0x12bc44b8167127e)) (q (w 0x12542394361895a 0x209455d8ab506c2 0x12bc44e8aa715e2 0xfcc21c84330672) (w 0x21c040814f1606 0x12bc44b803106ba 0x3245538039095a 0x2f22064c2d7066e))) (q (q (w 0x10e42198b690672 0xb5a1aec3f305af 0x2bc406483f1113a 0x12b42578897154e) (w 0x47458140c98072 0xd8655380310242 0x5ca1becb691791 0x12bc44b889d06ba)) (q (w 0x2bc45538039095a 0x32619b83610192 0xe1e55c8ae51505 0xcdc1b08a2f0191) (w 0x112c56940c98062 0xd860918030866f 0x21c046835d14c1 0x2a9c44e805702b2))))))) (q (q (q (q (q (q (w 0xc40648ab715e2 0xe425684af112e 0x3260d3827c80af 0xd760ba81730449) (w 0xe3e17582ed167d 0x48c02b8a0b0061 0x24c0e843958062 0x230c51681d18b0e)) (q (w 0xc402b809302b2 0x12b425583951156 0x6fc0d640398072 0x55a02bc5010a16) (w 0xc450c803113be 0x2c9c2038436835b 0x160c5434395864a 0xc41b081528743))) (q (q (w 0x48c0a941ad835a 0x1aec191850a874b 0x278c0bc81731512 0x23c0448063162e) (w 0x35c1d843ad8062 0x25421c40d7876a 0x48c08f8a228797 0xf3e018811b0062)) (q (w 0xf4631c849116fd 0x12ac1e8810d0f95 0x174439588cc87a3 0x4d43c186330b7e) (w 0x4ce255815d0266 0xa1c2dc824710ad 0x233439589270b7e 0x18e404d816708ae)))) (q (q (q (w 0xf4e255843b035a 0x18cc31883910945 0x249a1eac5b9055e 0x57c3d3842f852a) (w 0xc431c83d30f06 0x2334255843b035a 0x27bc09983d50ba2 0x13544648a9707a2)) (q (w 0x2f7c2bc8583118e 0x27b41ff8515069e 0x2c9c1ca80051466 0xf3c19284370876) (w 0x48c25581ad0062 0x20ac3a641338062 0x16fc2e888dd127a 0x48c46a863907aa))) (q (q (w 0x237a1e8c031021a 0x22fc3e683d1138e 0x2364091810d07fe 0x15e42c188d709aa) (w 0x234c28a834f0afe 0x2c9c21b843b0266 0xf3c0028325072a 0xcda099c0311466)) (q (w 0x12ac3d3428b8516 0x12ac41d43378f52 0x328447043cf907a 0xf3a1e8c4e309ca) (w 0x12ac46443cf8072 0x12ac46643d391b2 0x2372233c2870cfa 0x562236c8cd0956))))) (q (q (q (q (w 0x234a099c0310266 0x10da25dc89d095e 0x1c2226ac3450676 0x145627b853f1602) (w 0xc201ac0a30069 0x4cc03f40a3944e 0x1e8c25787a880ff 0x14763158c848267)) (q (w 0x154e46c84af1145 0x2abc29f8a8b0b5d 0x133c55f86911602 0x45c5b48a408b1b) (w 0x96412683f315ee 0x16340e682bd0576 0x1fc0a78063156e 0xe45ac8031035a))) (q (q (w 0x8e208bcaa7156a 0x8e621c8433004a 0x10dc303c45702cd 0x2b0c17d8ab9065a) (w 0x11d423d81410952 0x53c5818075009a 0x6b4018823907d2 0x12a65538abb00fe)) (q (w 0x12a40118c3304f9 0x18e415e82bb048a 0x1cfc4908117029e 0xf6c2d78a910ea6) (w 0x1fc0d680310472 0x12a655a8b11099e 0x64413e8281151d 0x198425481cd0416)))) (q (q (q (w 0x45c2d7873f1242 0xe45ac80630c72 0x133c03f823907b6 0x2cea08bcab51622) (w 0x8dc15e82b90096 0x1fc0a78039022e 0x45e2998031035a 0xe1c22b8c030265)) (q (w 0x1a4c49889250d52 0x10dc55b843b157e 0x2c0c011802504fe 0x8dc15e81cd0096) (w 0x2d640a780630c72 0x2ad41f98b110072 0xc411c83f11576 0x12a6553807f035a))) (q (q (w 0xc3419984cb1135 0x186c618851109ea 0x4cc23a828908f6 0x2fa422b83630aa6) (w 0x136c2e385c9089e 0xe1c137817105d2 0x104c4de85af0b5a 0x2abc50389250cb6)) (q (w 0x2afc34886930d2e 0x18e413f8ab7032a 0x2d64519814f00c6 0xf6c58884bb0072) (w 0x45c5ab8abb156a 0x8c0e684a907e2 0x2c0c01284370876 0x2a9c11c83f30096)))))) (w 0x4ce0d6803100fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1157525170463825974),(22,62870046267194771252543623),(24,1294431),(26,7711639835105849180297),(28,1433695),(32,17181565103),(43,71939609680754869359984774),(44,1157525170463924278),(45,2744376),(47,37783101309056312685559888),(52,279802861550175750018283290641),(60,1135011021960085660),(63,14429569119),(74,8929206034605851328658),(78,8929206034605582467207),(81,14698004575),(83,8855486620552901755047),(90,87421577379936),(96,537329452481481841116341010579),(100,127005942538415),(101,21476327598),(104,1094495120404332698),(105,68916852333301533960061082),(107,589328375552165305186285469838),(119,141299459285046),(120,129204562903179),(132,4464548966684787458073),(135,120407194837137),(137,1094495670428213395),(139,76171255895799439049973855),(150,136901480038553),(152,14020966716625669046325),(153,76170813106382725929328735),(161,121508719665298),(164,423372451913875478),(166,423372451913842702),(170,9482446196440467685392),(180,80273610948643),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,7933045760948538302478),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(203,9187311815254539993232),(204,10846928735012546469894),(214,1310815),(215,1035923583082487942),(216,1035927981531652230),(218,120410617757855),(232,8412683685342639022215),(233,1342097980676988938),(234,1342130966025822218),(236,571997214079711165617330774162),(244,1053937981860438154),(247,8080642292014457708687),(280,833263249520951440),(284,1035946125889749135),(285,1378131176279400466),(294,1089971177462849682),(297,12148097178),(298,819754099772031030),(301,116560246309013),(304,1657393389933256784),(306,71939572733228475556675718),(312,309521584070567438007627341874),(313,517967838720802866),(325,299615645461932318729022152721),(331,1035946125889749126),(339,136351858475160),(340,4612231017760148881464),(363,8412701704141544112282),(364,55011991501149145550733358),(377,14499591248083033849922),(389,120409141100701),(393,1116992766971658265),(394,100949106390483070995275783),(395,120408268595335),(397,1121523315976560841),(405,963883583378350214),(406,1035941177416278150),(407,4827783004283753603052930111963330),(411,119856968753176),(417,7711671379547378729095),(419,8929043883025207804043),(423,71939498950755779808968839),(429,12175256455500821782538),(430,71938244391981243870298246),(432,14698111071),(439,1053962173398221003),(440,981897982156300426),(441,1053955576194228362),(442,71939720325196013834436806),(446,68916852369334729025536154),(449,3579078226249758515226),(450,126941195970631135958482956),(451,931005870544043645283024437303),(455,113812541137055),(458,118211795869831),(464,1040445877024571527),(466,14698152095),(470,589322027769000372678133481527),(485,1089990971021115538),(487,14630510638),(488,125908511481958),(489,131956025983071),(490,5192923329948147162995174566756507),(494,139099630706842),(497,8781442908838572466311),(499,2312442308819152052944432278290450),(503,4612194984015730278474),(508,1089990970954121427),(509,981902380739747986),(510,1089988771796639890),(511,1089990970819895442),(512,1089990970954113170),(521,3449191),(523,121508115734677),(526,1860050425496748082),(529,2621535),(530,1616856045618741298),(532,103367400751576146292432918),(535,4464621029226359275545),(551,9187505488733838868674),(552,118211795427475),(563,1117012560731119671),(566,136354072559711),(568,129204563075226),(571,1058466873409683595),(585,626464461110510858233543999622),(586,8412710713539151020189),(588,76171182144862937690120394),(590,9335079443521531822237),(594,138553297944732),(595,3023201),(596,9298194959275234418739),(605,15369617503),(608,1697920838911410258),(616,194621209395299),(618,15638126793),(619,16242229475),(620,133056612294850),(636,136355079839911),(639,133056142303399),(650,32342566145363964701524006),(651,129205234163866),(652,7302553858654636807934968194465862),(654,1103514964445528253),(655,8892402627246200053929),(661,1117024664621465800),(662,1080992019110232232),(663,1117020816129196200),(664,1117024664621220008),(673,71939757259216007539810446),(681,131955220676703),(684,120407194755214),(694,1135039063399415980),(695,1080994218401956012),(696,9298226494919463903404),(697,1135039063399170220),(710,298112943394403008346163708705078174367758),(720,77380144857966262831521965),(742,284754622187009192525403045914),(743,2434178864865468816033824912195636),(746,136905506963637),(747,1139544311555875029),(748,1139544311555596466),(751,1135043461982863540),(752,1117027414004367540),(753,1135041812513849524),(754,1135043461982617780),(757,14020088512499308765241),(758,563012083009683536),(771,9187455948034801893520),(797,28991799358),(804,9187564047075276284112),(805,37783212016548400826384464),(806,14499438098204019736582),(807,14647012050793696149510),(808,14499591230488700059682),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,34760417784597621097512998),(813,3449143),(815,3514655),(816,3547439),(817,4612194984015461744702),(819,3514641),(822,3579064710502537543697),(823,3186967),(824,3547417),(827,3547421),(828,3383583),(829,623997044324487282064988283088),(831,2170465435547780508135207559380998),(834,14942313105852063088706),(835,62568368273167267495198750),(838,3350827),(839,4464539938042035879950),(842,20334755902),(845,1801469541252227090),(846,11326751267404990971970),(848,463904850170994702),(849,1292586425678266448),(851,80273610948675),(857,508963937866727480),(858,80273610948709),(859,282282369181081207639739269186),(860,711649014735487006),(861,1035908187906162790),(862,1089951383434608754),(863,15052993570294320398402),(866,2028463814962558657141726528421898),(867,1080944184179867760),(869,702641815480746012),(870,3023183),(873,3481935),(874,3514703),(875,2332732148481149351820365128089614),(876,34155733495852522252394558),(877,3383639),(879,1544788004811014232),(881,3514711),(883,309519165923775802721425834063),(884,3416411),(887,3514715),(889,1116972981198831736),(894,194071386456144),(895,1053922586415644778),(896,2332732148481149351820365128089626),(897,13208413754460270772294),(901,2941263),(902,3481959),(905,819742553758810166),(906,71939757254718455763255434),(908,3383659),(911,264948790558054204299589271594),(914,15705358563),(916,563013732679909456),(917,36574286196931022402813969),(918,1661881595122614352),(919,4169450606599028211774),(922,9298275992726473170974),(923,13651153631026661179442),(924,3449203),(929,131406874820783),(931,3121529),(932,1697910392141611096),(933,1040449725382910154),(935,136355885244595),(936,136355885326525),(938,25569247294),(942,3121208),(943,4612122917624391122975),(944,120408201453631),(945,27918057534),(946,28186492990),(947,28454928446),(948,284757342343890301735884415038),(949,1058442130840871051),(954,826976288808761382545797021775),(958,12359741918334014865482),(972,684627416971264024),(976,13356005721448725102666),(1008,1035923583082487945),(1026,783706608773414958),(1028,1071986469458272331),(1029,100617260490887),(1030,68915929865480813025755282),(1032,927821796849270862),(1034,963869287847886934),(1036,981864992377716826),(1039,32342234076958386819817534),(1040,64080595611984007657504902),(1043,77380144857958016494444720),(1044,9003105606939157643476),(1046,14056842373115293548570),(1047,1135006073687965820),(1069,13023824698389683585038),(1070,28723363871),(1085,1053937981860438171),(1098,1134987379708313724),(1158,12322934001327489499206),(1159,196819561537603),(1161,1157538917245329550),(1162,118761685901513),(1164,3383655),(1165,1117024659184681049),(1166,1117019159009239136),(1167,1117019161626460249),(1168,3547457),(1170,3449209),(1171,4464621029226359275576),(1173,1135011022027186332),(1174,129204092665919),(1175,8412692696941886718105),(1176,3383599),(1177,12215238719),(1178,13577312604388730871887),(1179,299615645461932319830211756057),(1180,36574286124868479958515768),(1182,13872496542763753201752),(1184,28723363902),(1185,27716730942),(1186,4464580491881910616120),(1188,1670901989993283609),(1189,36574175471422335722242073),(1190,23690199102),(1191,436900846807679038),(1192,118761685377159),(1193,1616826354240929806),(1194,4464634535077439062072),(1195,544999332492329016),(1196,1914086473058533414),(1197,36574286196931022201487422),(1198,12282380345),(1199,1058466873409683663),(1200,614090803816416130059610947782),(1203,3022904),(1204,77380440005868694613459113),(1205,127008023134415),(1206,8966158066798841749651),(1207,2482238),(1208,770110),(1209,1071985915675852942),(1210,34088014921742),(1211,16308961463),(1212,101167352111239),(1214,133603280740522),(1215,11179150281119902154766),(1216,1071971074416164935),(1217,133603280543891),(1218,12987016787982040104977),(1219,871575682010008341325995057232),(1221,14631485535),(1225,2028466290842674116885172300431366),(1226,9482671416007141482631),(1227,1094481374092542086),(1228,1396182408629731366),(1229,1135043461982617785),(1230,14430118089),(1232,34156139369264188121284678),(1235,6308741176),(1236,1153060609203740843),(1237,1139543212648366288),(1238,8781695141208057634991),(1240,139100167577754),(1241,963850593868234838),(1242,2821362810461798635241289924951682925940785288),(1243,76168193357941247314985006),(1244,55011991514685236757053486),(1245,3121523),(1246,3514721),(1247,436900847076180030),(1248,436900847076114488),(1249,13023824698389683552270),(1250,972895727750733959),(1252,3383643),(1253,2892123),(1254,86322065752154),(1255,896342341883292443312474710090),(1256,8781690607368437842089),(1257,436900847076114494),(1258,80273610948704),(1259,2028448957264014187371642338213922),(1260,118211594215559),(1261,1139531116141191322),(1262,4612231017210393067576),(1263,119856566493279),(1264,5866722219609308266574),(1265,963850594203779167),(1266,14362075215),(1267,1116994424494416024),(1268,117659421892654),(1269,14765744323),(1270,15369715807),(1272,3449175),(1273,1035929630799093894),(1274,21542715454),(1275,819735405792378934),(1277,2810191),(1278,1117010367546572857),(1279,127005875388591),(1280,9335079443522806939842),(1281,1117010367546597430),(1282,2892119),(1283,3416445),(1284,136351656443961),(1285,113811198828698),(1286,14315123807345938333762),(1287,140754468774076),(1288,3407934),(1289,589318098538901358629870739590),(1291,100066161844254),(1292,10738720915),(1293,9445872513350522044600),(1294,133606032556210),(1295,12617924747),(1296,97866870808715),(1298,3506238),(1299,14698143886),(1300,716150965162065966),(1301,873798942822842502),(1302,87421577379930),(1303,96217939001483),(1304,11745353867),(1305,1761475),(1306,819742552953045055),(1307,819735405792378943),(1308,819742553758810175),(1309,1071986469458493615),(1310,12214599743),(1311,1139547611231699122),(1314,1585320401323090000),(1315,3383631),(1316,2892111),(1317,12617859219),(1318,10551947471814895312910),(1319,9445872513350522175704),(1320,3468402267056396288026),(1321,927837191353917486),(1322,990912328639307915),(1323,1044962120432017583),(1324,8781690611216728539278),(1325,11678236735),(1326,130857387450534),(1327,13208413754460270542886),(1328,968374534997622918),(1331,8929278060856559296542),(1334,16309330130),(1335,1071953480082636939),(1336,113811266068619),(1337,5192910949640875522083311016345768),(1338,140754200338616),(1339,12349530259),(1340,3481969),(1341,9150548926544216793134),(1342,1135026963334561885),(1343,1071985917487980717),(1346,309521584070648513799190675530),(1348,3800457151938784780302),(1352,3383667),(1353,87421711761561),(1354,7933032288086968565895),(1355,126458467762271),(1356,3121515),(1358,3039601),(1359,15200662114420902264888),(1361,12416622746),(1362,7896039728446677811286),(1363,14631419999),(1365,136349642858551),(1366,563013731404709950),(1367,3416435),(1369,1697920838911410226),(1370,133054732320863),(1371,113261912252470),(1372,136353267253343),(1373,138552290541663),(1374,8892357580805304344770),(1375,91277699838055891182370830),(1376,208923115102300),(1377,1711436585998639196),(1378,1117005962520502327),(1379,7896138796091527258207),(1380,113810192195719),(1381,1071985919098314891),(1382,1071985919098216587),(1383,14362984543),(1384,129206979223647),(1385,299615645461932318731236999185),(1386,1657386792259428369),(1388,9335137999664885547178),(1391,121510465020114),(1392,7933032294136094507143),(1393,13577348635934461796369),(1394,1117005963661353015),(1396,3473470),(1397,62129655578686),(1398,136352528539703),(1401,8458398706495536325877468148621410),(1402,1153060607593250933),(1405,3481963),(1406,1071960626908471438),(1407,1071952929991499918),(1408,3416427),(1409,927821796849270879),(1410,1103514963975757970),(1411,9335047917222011011216),(1413,7637668204628749254799),(1414,9445872511151029002428),(1415,14698438810),(1416,126457662455903),(1417,1693488158186602552),(1418,9298086821201158496334),(1419,932332543839166510),(1420,1058466323049865370),(1421,1711436585461702748),(1423,1026942225505468625),(1424,936862535503962271),(1427,118211594543239),(1428,12282282035),(1429,1116994424494465176),(1430,37783396492985340583673906),(1432,13872496542762007986201),(1434,7160324490652755601816719784116304),(1435,833265998635532440),(1436,633900564749477809754446954696),(1438,1914089222441615402),(1440,8486326530506415726726),(1441,1035928531555958918),(1442,184175781838928),(1443,1053940181017772170),(1444,128657021845651),(1445,76171514204272862397399252),(1446,720663361889640587),(1447,16308953254),(1448,133602945089690),(1450,104576695506072249255043098),(1451,128656685744223),(1452,113261375381550),(1453,977398780709625990),(1454,133605361385687),(1455,1139539913039519898),(1456,8412683683694915371161),(1457,133605831188693),(1458,8781708645408662216902),(1459,1153058410180837545),(1460,120410617782426),(1461,133605831098551),(1462,37783396492988639521259576),(1465,4612122917624525439038),(1466,3579064711052628934726),(1467,70730278001252019864174786),(1468,133605831123122),(1469,120409141166239),(1470,77380440019383342121746608),(1472,16443154602),(1475,564565645462391544464620978314),(1476,12765709902292852490266),(1477,1071971074416271499),(1478,29319919527921814285729866),(1479,3579082731499056414746),(1480,9482765993800218829005),(1481,87421443252366),(1483,134156727894199),(1484,13577312604388663763017),(1485,716157013416091787),(1486,232756606401022289577106423822),(1487,1094503914349478027),(1488,12987052816779059101721),(1489,6420115509329015726126),(1490,226507784880236),(1491,4612208489316785815640),(1492,6973652939529928794158),(1493,4612208495364099768382),(1494,100616656593031),(1495,563003285842886718),(1496,36574175471427834488602680),(1497,113810125045899),(1498,16712081646),(1499,4612172460519766818845),(1500,226506979508328),(1501,23689936952),(1503,16980582638),(1504,2535581007247940333295042699133007),(1505,34156139369260888311283782),(1506,12987016787982040137807),(1507,1657386792527863887),(1509,12987016787982040137745),(1510,1562802403320496208),(1511,8781695141208057634985),(1512,9187550532427431993513),(1513,589329584920792352575284904130),(1514,134702322565274),(1515,1121530463808970968),(1516,8781587041620982030471),(1517,1139547611231781084),(1519,17181794511),(1520,9187573047676185796786),(1521,1139543212715376828),(1522,2842686),(1523,76171477315282266889027794),(1524,16712081643),(1525,16980517102),(1526,29319919527915766367731726),(1527,29319919527915216276021265),(1528,29319919509901367858216974),(1529,133602676686911),(1530,17181843691),(1531,120410617757835),(1532,3579091739248066805816),(1533,4929214864481350121460823431430338),(1535,86441664446150300890513425),(1538,4827797864400075871018486016131242),(1539,17181843687),(1540,77380587606847830393323724),(1541,5050916750347810714691142700204094),(1542,810743601982406702),(1543,134156727500883),(1544,846817485871376203669716557846),(1545,133605092802707),(1546,127008023134343),(1547,2353044269854780335416785989156878),(1548,1508769654561849426),(1549,2332724719933924086383570313297926),(1551,17780534069267299817583672046115242063),(1552,17181843663),(1553,3547192),(1554,87421711761553),(1555,623994324130717185557332091084),(1556,873790146729861258),(1557,37783396492986990253768733),(1558,87971601719431),(1559,120960977551519),(1560,20771479616325677961960456857401491490),(1562,14497275987),(1563,13208337187768711700559),(1564,77380587624863328548651220),(1565,3039579),(1566,118211594018951),(1567,4612231017210527318078),(1568,114852565094406983399596124),(1569,127008090284167),(1571,12322848430735546228806),(1572,12987016787982040105039),(1573,127005875388551),(1574,129207382007947),(1575,65289816507437976481112200),(1576,1071983720075436198),(1577,76473192018129989156421770),(1578,9298276040561604878514),(1580,111613047947403),(1581,103365502804107),(1582,101167351947411),(1583,1711436585663078507),(1584,846785747288966696202599587919),(1585,70730278001249820706291850),(1586,4908922546521090517159659309727938),(1587,1657386792259280913),(1588,133603012305062),(1589,9334903783343110029358),(1590,17181794535),(1594,589329584920792354225089265858),(1596,76171514204273961640591561),(1597,1139547610493149365),(1598,133056947904739),(1599,4280162592940142247998),(1600,12282282131),(1601,9445854495651665469621),(1603,12415909950),(1604,9445854489604351516841),(1605,9445854489054595702953),(1606,9335174030111171870889),(1608,6752314570977768947758),(1609,29319919527921814285664282),(1610,1094498968963268755),(1611,626472924476854024459007885506),(1613,133603280740506),(1614,136905506832565),(1615,9445872510601608528045),(1617,118761685901447),(1618,633901773859764865120717177045),(1620,4169450602750737580049),(1622,37783396492990289191600216),(1623,14430027859),(1624,995415378108162204),(1625,932332544376061998),(1626,133605160050835),(1627,133605361270931),(1628,8781708639361281138886),(1629,133604757094517),(1630,133602072543379),(1631,9298276039462093471927),(1632,134156727894067),(1633,1089990971155439762),(1634,127008090284239),(1635,1040449725315375251),(1637,3039575),(1638,3039294),(1639,522480785270915134),(1640,9335169527061703000269),(1641,1080994218402029740),(1642,4169432588352228098065),(1643,103367400751576146292432966),(1644,8965991421514980868230),(1645,2028448957264014187372742386802706),(1646,9445872513348709843125),(1648,2974031),(1649,77380587629363629439811801),(1650,9445872510598051668141),(1651,1135041812513890484),(1652,4612208489316785782813),(1653,1589839396059635804),(1655,7895990143215137570841),(1657,113648177448557362780373088),(1661,103365838323851),(1664,636374026755025878766524383374),(1672,770095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d4305863d0931 0x114c5f483630a5a 0x1a4c4928387089e 0x2afc0c2825704ba) (w 0x53c0318ab7049a 0x12ec01c8b591466 0x135c55a83f31622 0xfc408b8b571576)) (q (w 0x1fc0d680310472 0x2ae2126c43b154e 0xa04003829f165a 0x4cc126827d047a) (w 0x8c01284370876 0x73402581df1606 0x2ad41f983db0976 0xfc408b8b571576))) (q (q (w 0x12a4553807f0472 0x10dc21d893c8267 0x2c0c2ba80250aa6 0x11ec2a78c4d0a8e) (w 0x1d143a98ac30c2e 0x2c442e085ad1522 0x135c55a83f307b6 0x2d5c09984a91576)) (q (w 0x2a9c11c83f1022e 0xe442a5424d80fe 0x15ca137c36308ea 0x2d2c2a3828983fa) (w 0x9bc183844f09aa 0xaec1268ab917d2 0x12ec519814f0266 0x45c5ab84d707d2)))) (q (q (q (w 0x6b4018823907e2 0x284208bcaa700fe 0x53c31c849715e6 0x4ce01881ad154e) (w 0x12c23a851d0575 0x18240128b03009a 0xc1c22784d5086e 0xfa425d8a33029e)) (q (w 0xc411c83f107e6 0x1904553807f035a 0x133c099424d822e 0x19041268b5f16ae) (w 0xfc455a8b11029e 0x1fc0d680310472 0x2ada099caa7022e 0x249c0798ae504fa))) (q (q (w 0x9421b843b08b6 0x154c0268b030046 0xbec24b8cd108ea 0xfa4588814f0c72) (w 0xc411c83f107e6 0x2a9c08b807f035a 0x11d2126c1331572 0x941b98b61160e)) (q (w 0x28cc0a7800300f6 0x12ec0d6803100fe 0x9be1268aa7022e 0x275a1b1c639085d) (w 0x7b41c085c30b8a 0x164c2d6819309be 0x8dc104890f0b1e 0x24c448c8a9114f2))))) (q (q (q (q (w 0x73435486af057a 0x143c4ba82db02da 0x53c03186390aa6 0xf6c588803916b2) (w 0x4cc55c83f1156a 0x12ec12683070662 0x28cc553823907d2 0x4ce0d6803100fe)) (q (w 0x24bc11881c301ed 0xb140b385a5001a 0x126c0a1862d04b2 0x12c23a82bd0576) (w 0x9bc5818075009a 0x190c1f9814f0072 0x13544ce81331356 0xfa425d824d060e))) (q (q (w 0x1fc5198aa70472 0x45e08b81ad0062 0x4ce01180250a15 0x1dfa0c9c5c10be1) (w 0x1cda0e1c785095e 0xaf455c83db046e 0x644281851b17ee 0x1aa44988a910412)) (q (w 0x34455a84d90846 0x18c31c804d0096 0xe45ac8a33029e 0x45c2bb8beb1576) (w 0xc40d6807f154e 0x10e41f884d883db 0x8c651980250266 0x10e4219831f06f9)))) (q (q (q (w 0x8c458183f3049b 0x12ec519814f03da 0x1fc55381170aee 0x9320f6c031035a) (w 0x13042f7424d9466 0x142421d84cd0a1a 0x8c0128c430266 0xfcc55a8b030b82)) (q (w 0x53c12683db07e2 0x15dc5f58abb0976 0x7b45f48ab9022e 0xc40d6807f154e) (w 0x281c2e0861484df 0x1aac55a847b0a9e 0x108c06884750a92 0x2ae4137804d0096))) (q (q (w 0x2fac55d81ed17d2 0x6b403f814f0aee 0x7b608b8aa70062 0x1544281850d0b1d) (w 0x10da137cb5709b2 0xe44183844f063e 0x8240c8826f0a92 0x1aa4357893114f2)) (q (w 0x18e430986470846 0x45c25d8a3300c6 0x7b42a980d10096 0xfa423a803916b2) (w 0x2a9c026814f08f2 0xc40d6807f0c7e 0xc7c5b0816684df 0xc7e50084970936)))))) (q (q (q (q (q (w 0x12ec519826f1576 0x53c23a8075022e 0x1345538031035a 0xf044f0426f80fe) (w 0x12ec18f4331879a 0x13408b847500ea 0x1fc5198aa7029e 0x2aea18fc1ad0062)) (q (w 0x15f45ab831f0bda 0x53c23a847b04de 0x13408b8aa7035a 0x2c03a81c30662) (w 0x1fc0f685530006 0x180c32341c38062 0x8c0f6863f0a12 0xfcc5818c43004a))) (q (q (w 0x2a9c0a784bb049a 0xc403f81170386 0x1434575426f835a 0x2d5c26c85510a0e) (w 0x18e455d826f0afa 0x9401183f11466 0x45c12683f31606 0x2a9c0d6814f0976)) (q (w 0x154c03f80310386 0x338c61c41ed83da 0xc1c50084750716 0x136431e850709aa) (w 0x940118a330462 0x135418342319886 0x8c42be8b5f0a12 0x2c0c011802503da)))) (q (q (q (w 0x9341f883e907e6 0x2a9c25d81170386 0xc403f8a33029e 0x7344ba4117835a) (w 0xd7c2b085490387 0x13541f98307079e 0x142c284840702f2 0xc8c4b583d1086e)) (q (w 0x28cc031863909d6 0x45c2bf808f0112 0x14aa0f6c03100fe 0x2d944f6423189aa) (w 0x20c519830707b2 0x10e420381170afe 0x936018807f086e 0x2e444ef83f509ad))) (q (q (w 0x6b403f814f13b6 0x2a5a137c1170062 0xcdc1e9846d06c6 0x9344ce845516ca) (w 0x10e421b843b04de 0x190408b857f17d6 0xcdc21d8362849b 0x277c1f684510866)) (q (w 0x7344a9426f80fe 0x1584266854909e2 0x143c13783071722 0xf3c1e9846d152e) (w 0x28cc031863913da 0xc641848beb0c82 0x18fc0f6824d074e 0x9be03f81170afe))))) (q (q (q (q (w 0x9bc0f7849308e9 0x7b41268319074e 0x28cc0a7857f0c7e 0x45c0478089035a) (w 0xeb20f6c03100fe 0x298437989f7050e 0x45c04780891466 0x1362126c03100fe)) (q (w 0x25ac4b0826f87ea 0x119c544431f8646 0xcc603f83cf00c6 0xa04219843b124d) (w 0x645a1827d017e 0x11b418f8a970662 0x9340f789ed07a6 0x18e431e86430c82))) (q (q (w 0x6b4519814f0072 0xc403f8117011e 0x2d244ef431f83da 0x45c1d584390072) (w 0x276c410433180fe 0x10dc203833103de 0xc7c31f83ab0872 0x2240d68a33029e)) (q (w 0xc403f8117011e 0x11ec145431f83da 0x27dc35d87990de6 0x29844ea80150d8e) (w 0xea419881ef08ea 0x6b40a785790b06 0x45c04780830112 0x932145c03100fe)))) (q (q (q (w 0x114c145837503de 0x267418c8b61086e 0x7b418f82fb05fe 0xc403f8a33029e) (w 0xaf20f6c117035a 0x7bc0bb824d82ea 0x6b4519814f0517 0x1fc08b808f0112)) (q (w 0x10ec21b43198062 0x18c31c86a0863f 0xcde18c807f079e 0x641afc2451685) (w 0xe400cca97066e 0x277c0188117011e 0x191a19bc07f0632 0x180c1838cb90b2e))) (q (q (w 0x3314284840709aa 0x28cc19b832312d6 0x18f418c89ed022e 0x9bc28541ed83da) (w 0x7b400c832312d6 0xe431e831913be 0x1fc08b808f1466 0xa2c19840198062)) (q (w 0x53c00c863f0afe 0x23c04481ad1466 0x66018807f022e 0x53c0e1c1c30579) (w 0x2240b9896b017e 0xc45198117011e 0x18e41e78019035a 0x6c20f6c07f00c6))))))) (q (q (q (q (q (q (w 0x5cc01c81ed06be 0x28cc04780890032 0x7bc03f81170062 0x224047801902e6) (w 0x1fc0a78a33022e 0x27a200cc1ad0062 0x262a03fc0190072 0x3202051c0190146)) (q (w 0x18e44b782090322 0x6c662982b8822f 0x26d423d843b0995 0x22f40d880bf08e6) (w 0x2b54130802b0a1a 0x199c4de8727013e 0x21c445886971262 0xae25688b5079a))) (q (q (w 0x136423c83a70a15 0xaf465e8583017e 0x6440ca81cd1166 0x18e40158209040e) (w 0x70a015c4ad10e2 0xac5688479017e 0x2154044814f0c72 0x28c04789e3022e)) (q (w 0x6b4567898b00fe 0x6425680310072 0xec448980d28057 0x2b3c2bf8ad117be) (w 0xc409188711162 0x289a04fc0191316 0xc401587810106 0x12b400c898b159e)))) (q (q (q (w 0xff420484748057 0x18c0ac40a397ee 0xc4091802b01a7 0x562015c0191316) (w 0x185a08bc06301f6 0x2fc13d41ed8e8e 0x914563815883df 0x262c0188123159e)) (q (w 0x34c4ba426f8032 0x18e413782bd039a 0x262c018812300fe 0x15c46a426f8032) (w 0xe9c46b84d90b1a 0x236c23c83670752 0x8dc4cb80bf039a 0x1fc01c82b90576))) (q (q (w 0x21644c5812310f2 0x2784044806304de 0x27940188acf011e 0xfba145c02b0032) (w 0x189446a88df099e 0x235c26c863f00ae 0xd9c1d483a708f6 0x236c23c8473069a)) (q (w 0x21e401c8997017e 0x224137898b0246 0xc4567808f13c2 0xa2c015801913ca) (w 0x1fc31c80630386 0x644c580310246 0x262c018812302b2 0x12b446c402b8032))))) (q (q (q (q (w 0xae0158019116e 0x9c202bc1590061 0x91446d88591412 0x237415e8cbd046e) (w 0x23c4f0863f0c8a 0x237c4ba81cd13ca 0x15c031857917d6 0x2b3c01584ad0062)) (q (w 0x48c03f86390032 0x15e00c898b0062 0x9be00c83611315 0x136410381cd1979) (w 0x22cc354850b1262 0x1a3c54482dd0322 0x21c431c885513fa 0x9140e142719176))) (q (q (w 0x23c1d389b304e2 0x18e41b4815900c6 0x23c5a489b28387 0x22c406b84790112) (w 0x2b1a06bc1c310e2 0x35c568809f196e 0x18fc322807f0072 0x262c015826f0af2)) (q (w 0x6402b8031159e 0x56c14a87a48073 0x124425f87c912ae 0xe445c85c11586) (w 0x22ec16d86ab140e 0x191402b88ad117a 0xc431c8beb0c7e 0x2b3c0158579035a)))) (q (q (q (w 0x23c1d040198032 0xc60c88b288057 0xe611282b304fd 0x2e5a02bc4cf0b55) (w 0xe2c2a6407f8ba2 0x1bc3b8409f8a8e 0x19c3bf406b80d6 0x25c2033c06b0fd6)) (q (w 0xef43bf406b94a6 0x6b634a820481af 0x13220a6c06f0299 0x2f0a0e1c3bd10b6) (w 0x1fdc3f587f10622 0xaea137c7ed0ff6 0x9c604f85470512 0xd342a78b451219))) (q (q (w 0xa261de854d0a8e 0x18e42418bcd08c5 0x74c329868a8517 0xcc609182bc8633) (w 0x87a19bc08d02ad 0x34003817502e6 0x26f439e4361831e 0xdf621f8b8e86c7)) (q (w 0x30a21c3c58716ed 0xe86110821f0092 0xa2a1d4c3e1171d 0x18d443443ab86a6) (w 0xaea1d6c47b0912 0x292c1d043cf823e 0xd86008836087a3 0x75c1e8c3d10575)))))) (q (q (q (q (q (w 0x1fa43fa836107a7 0xfb61678a1687b3 0x10ec21f84330fd9 0xaa465d87fc87df) (w 0x1fc2154c4891856 0x2f43f782a907de 0x9d415e83a1024a 0x7cc40087b9043e)) (q (w 0xf641b082c50586 0xa7414c8a5b0502 0xfb415087ff0fd2 0x284a154c63d0fea) (w 0x14008842383f2 0x1fe4404839a885f 0x1ca43548551148e 0x17041e0863905be))) (q (q (w 0x4cc18887f688a3 0x152452384d9073a 0x70c4c2834d0dea 0x10e43f687f107de) (w 0x18c31e87e90c72 0x2443f583c1004a 0x11a420483fe8387 0x18dc228880087df)) (q (w 0x1fac0e1874f07de 0x8943fe80630122 0x6943b887fb048e 0x284c1138229056e) (w 0x1ffc14081f103f6 0x18f4154842f0542 0xa6414e87e90fea 0x1ae20e1ca5b07da)))) (q (q (q (w 0x119e3fa8007001a 0x7c40fc81c30575 0x18f4154842f08ce 0xfb414e829914b6) (w 0x119a0e1c7f50fd2 0x2c6a154c7f50022 0x1142217c4890eba 0x114604887eb00c6)) (q (w 0x18d431884150bc1 0x1ff4228880108cf 0xadc0d28247044a 0x1ffc3f482811426) (w 0x89c11487710ff6 0xaa40f881f903f6 0xf142a886b688a3 0x163c19987350b96))) (q (q (w 0x13d427985f10b26 0x1abc48c892514f2 0x184c16f86a90d5a 0x143c0c887f30fce) (w 0x75c10f81a70fee 0x284a1e2c7ff0552 0x20b458d4469858a 0x32fa236c63906a6)) (q (w 0x151c60284d70602 0x1fbc244846d0ff2 0xaf407d8125017a 0xf6416181fd0f72) (w 0x21403b87eb0d72 0x8843f483c50ee2 0x75c10f81a7034a 0xf621e2c8010552))))) (q (q (q (q (w 0xf143fd8a7303fa 0x69c13a81a508d2 0x1fa41408451043e 0xf1615481d70fea) (w 0x1cd4228cab30be1 0x8dc12387fd14ce 0x7b42f844698ffe 0x1cd42dc87fc83db)) (q (w 0x154423481ed0b7e 0x1ffc28787f91002 0x26841e087708927 0x1fb435c831100fa) (w 0xfbc10e82390092 0x18c4319854f03f6 0x114224cc7f70fd6 0x299c24c84a98b7e))) (q (q (w 0x8dc12382750ffa 0xb1415b8a4b0576 0x1fdc3fd850f0926 0x161c2c2857b0e86) (w 0xaa40eb83c50b02 0xa043f487ff0386 0xa74150829914b6 0x8a41d041c387da)) (q (w 0x69413f43c58af6 0x154428781ec8933 0x16e45bc899a83db 0x16fc4168618895b) (w 0xb3c0e144bb8912 0x12fe2bd821e8387 0xa2a260c11b02b1 0x55a265c353077e)))) (q (q (q (w 0x13d621984db81e6 0x6ba288c7490be5 0xae228ec0230126 0x11e2295c2bd03e6) (w 0xd4c5f64533817e 0xcaa2a9c639077e 0xd3460b458d98a2 0x18e42a38549099a)) (q (w 0x17c612f82b68b97 0x194e0e081bb043d 0x2c4a32ec15f1859 0xf841be4667924a) (w 0x19a64ac86ec86fb 0x15ba335cb0d0bc1 0x18c40f483910af6 0x19d631e89a90c66))) (q (q (w 0x7dc2b7857b03d1 0x18f418084150c6a 0x77c5a441f78cea 0x14ac606467d857a) (w 0x9d414e8299059a 0x854260452b9902 0x1d7430c44c1857a 0x1a0e24185528d03)) (q (w 0x1e243c585c103d9 0x1e4c3c787910f1a 0x1a3e2b1854683db 0x14aa348c3bf17e1) (w 0x70c64082750982 0x14ae04681588983 0x1a4e0eb8afd0575 0xc442868a570d75)))))))) (q (q (q (q (q (q (q (w 0x24941ce85f50612 0x132437a86f9148e 0x26cc4ea83bf087e 0x2044379801514c2) (w 0x2340438081162e 0xa0431c815900c6 0x130415082cd0386 0x141c2be84d88d2b)) (q (w 0x24942fa850d0a12 0x310c53d84c90df2 0x1a5e42588350c72 0x20e453d831117e1) (w 0x1a5c42184370c72 0x18c0118025169e 0x120c23a883a8d2f 0x2b0c4db469988f6))) (q (q (w 0xaec1238c6b1092 0xa8442581c3057a 0xa64606880503ba 0x1bdc503829d059a) (w 0x20140268699098e 0x1ddc41e83bf0d2e 0x56c0af80f30f7e 0xa84140863902a6)) (q (w 0x13040e18b17106e 0x70c0ac8695059a 0x18e424189c081e7 0xb340e182d90502) (w 0x72428244c18596 0xc4426c825510be 0x78c0eb8219042a 0x2fc1f982bd10aa)))) (q (q (q (w 0xc241a68479196e 0x214431c839d0736 0x952282caa300c6 0xaf450181d70546) (w 0x11ec23980bf07e6 0x291c37a84c70992 0x130442b8aa30a0a 0x28d416c87c11372)) (q (w 0x54c0ac815b011a 0x24cc16681c30c72 0x3cc42c82cb01e6 0x95c2f840f38596) (w 0x13061ed8b8e85b3 0x2184265804110a5 0x1de402c80fb03c6 0x1c4c4998a3d0cba))) (q (q (w 0x48c42b810d0f82 0x16616580f30386 0x6ec10e450585b2 0xf344e045f18382) (w 0x17c412a83c510c6 0x28f424180590a0a 0x215c3e0865d0ef2 0x48c08d810d011a)) (q (w 0x18e449988510e26 0x3cc16581c30502 0x141633585de80b3 0x177e1df83cd1145) (w 0x7b60f686391382 0x19ae24084830fb9 0x170434041ed83da 0x23343e588cb0922))))) (q (q (q (q (w 0x22fa0f6c1ed119e 0x236446b87cd085e 0x141431881ed11be 0xcdc0ad8123169e) (w 0x161c0fc81fb044e 0x87431e85810b0a 0x240d283c5044a 0x3cc0e18281000a)) (q (w 0x7b602c82a10532 0x204436584cb1459 0x47c08d80150dfe 0x57c05a833781f6) (w 0x16042c3815702b6 0x141613a82b6878b 0x7b41e2822515fa 0x7b60e1805901e6))) (q (q (w 0xcdc1e2c5810a99 0x5e40bf82ed021a 0x204043808d0236 0x7b404680b50126) (w 0x8e205ac1c301e6 0x10ec26081ed982a 0xefc1be86971072 0x2d3c424883d0906)) (q (w 0x1ec01188370eee 0x212c07d8281011e 0x1d8441d80590542 0x1efc08d811f100a) (w 0xb3407981c3021a 0x2e8c2634337816a 0x11844e486f50cba 0x199c2dd44c18c72)))) (q (q (q (w 0x131442486f9048e 0x13d441c8a7b07c2 0x212c140863907b6 0x1d8441d84830542) (w 0x4343df8059107a 0x197616680f30386 0x10ec53d8ca3106d 0x120c32e8b8f0982)) (q (w 0x20143df8337107a 0x20ec08f811b021a 0x3ec16680b50ec2 0x70c02c82a101e6) (w 0x8742bd8234816b 0x47c53081a5044a 0x13d40ab80bd02be 0x2345304337853a))) (q (q (w 0x46c08f83370983 0x239c241837c866f 0x23a43e888d31186 0x30340d28007169e) (w 0x205451584f5859a 0x47c091810d066e 0x2d40c78c0d0236 0xa6407980fb059a)) (q (w 0x70c02c829d0542 0x48c08684f4816b 0x63c08d881502ea 0x2e3a19bc04f01f6) (w 0x197441e848314f6 0x1efc091883b01f6 0xcdc0eb82cd021a 0xa64150829d016a)))))) (q (q (q (q (q (w 0x13d60e180f300b2 0x20dc3bb84cb1079 0x211427a808f00f6 0x77c0eb883b0f7e) (w 0x3ec1668123021a 0xa8414e80b5066e 0x70c07980590532 0x197610a827e89eb)) (q (w 0x13d408d81d71009 0xa6416681c3066e 0x13c02c829d0542 0x10da19bc0f3016a) (w 0x9fc013802309b6 0x13c08d82b302ea 0x2d419b84db9466 0x1660e180f300b2))) (q (q (w 0x132205ac22702cd 0x35e31c898501ae 0x3ce11c81a70131 0x16e20e1c96b0a39) (w 0x112c1c143378e86 0x1f6c225879489eb 0x233422587a68a3b 0x1efc27a879a8ccf)) (q (w 0x59a27ac84b1076 0x18e4348468180b2 0x1a561e689368d23 0x1ddc421883d108e) (w 0x1a4234bc84b0f36 0x10cc21c843b0612 0x1a862c282968d3f 0xe62352c55d0b39)))) (q (q (q (w 0x21c00a46ad86a6 0x55c357c08d0102 0x9c04a46b79432 0xef41d546c193b2) (w 0x55616581548757 0x218a145c3bd0515 0xeb4434886108da 0xb2c42987c110ae)) (q (w 0x18fc2bd86750ada 0x74416c81e302aa 0x6240c6826304be 0x28dc086812301f6) (w 0x5563578159023e 0x218c1a9828b10b1 0x214c3e0885710c2 0x88c0f1857b0596))) (q (q (w 0x7040dd85f103a2 0x1640aa82a5030e 0x28dc086812301f6 0x5563578159023e) (w 0x238c3c582271019 0x23941d588d283a3 0x203444e88c30fa2 0x161c0e88167044e)) (q (w 0x874112857b0b02 0x9fc12b82b30be2 0x5545308a33034a 0x3ec08f8123021a) (w 0x1adc02c86af02b2 0x74610a82bc82ab 0x10ca145c24504fe 0x2da41b940c18182))))) (q (q (q (q (w 0xb2c3bc43ab88f2 0x564040828b075b 0x21820aac1550236 0x26c340428b8596) (w 0x298451c447982aa 0xb2c077456d8236 0x320435bc63f0d03 0x86410a8a3302ea)) (q (w 0x11e4086852b02b2 0xb2c4dc447983c2 0x55c361c203011a 0x55a388ca190e0f) (w 0x286438884c18982 0x1c5223cc1e108f2 0x47c0a947158b02 0x286438884c10e37))) (q (q (w 0x17c416c82a48983 0x1c4602c84790d86 0x2984295810d02cd 0x28c40aa809b0e22) (w 0x2e3a260c0590982 0xb2c42b47118902 0x28d434f8a3c8e47 0x3cc640469f80c6)) (q (w 0x55404d869f000a 0x46c0ac80931462 0x2fc15e41558982 0x130408d81550d3f) (w 0xb34606415588f2 0x20f45d48b8e88f3 0x10dc21d82cd1076 0x29844ec802707b6)))) (q (q (q (w 0x3ec08f81230236 0x24cc13a82bd056e 0xb0c0b344c182aa 0x24cc02c829f08f2) (w 0x112c5d489dc8e67 0x213441d8849107a 0x164140884b0f36 0x1640b382c7059a)) (q (w 0x298403a87338e66 0xffc2038437004a 0x54c12b8c81169e 0x24cc13f82af02b2) (w 0x1ec530474182aa 0xd8c2d6474780ea 0x17041df84c906c7 0x21344248837107a))) (q (q (w 0x10ec166884b0eee 0x29840478025086e 0x11d423c804d053e 0x59c0a082c3058e) (w 0x2d3c31c83db0e82 0x1d1c0a98257046e 0x320413f82af02b2 0x1d060aa893300b2)) (q (w 0x29840268bf70e65 0x1d1c3a08439004a 0x2d3c157815302b2 0x24cc13f82571902) (w 0x1c41ce473382aa 0x306c32783bb0cca 0x291c4e4846306aa 0x120c1f284c50dea))))))) (q (q (q (q (q (q (w 0x20dc3df883d0706 0x20cc401883b1092 0xc241668639107e 0x10cc21c8b270876) (w 0x15d42a64071802e 0x133c1de8845108e 0x1ce437a85af098e 0x120c23086eb1392)) (q (w 0x212441b87bf107a 0x135c16688431076 0x101c1ca8b871886 0xffc17e83050602) (w 0x59c04d807107b6 0x47c091810d14c2 0x18e40ab815901f6 0x8dc6408b4f028e))) (q (q (w 0x24cc02c84c104fe 0x5140b3407182aa 0x298408f804502a6 0x10342048437004a) (w 0xaea022c747080e 0x1141ff43958246 0x941e78a60808b 0x1c41ca80450872)) (q (w 0x13045a78c810e66 0x1160aa893300b2 0x1c6025802514c1 0xacc53089d904fd) (w 0x10e40388159023e 0x70c0ae80f287cb 0x320406081590376 0x2c08d8a19048a)))) (q (q (q (w 0x11e2060c3e5000a 0x24cc122867d1546 0x30408d8c810376 0x1640aa8933008a) (w 0x7d424a814481e7 0x11e40b384530316 0x14220e1c0590556 0x17041b141f58afa)) (q (w 0x2124426884b098a 0x11ec24d82cd125a 0x116c17d8061028a 0x59c0f4843b0c72) (w 0x3340e18183053e 0x1ccc1ff823704ae 0x8c2038b4f04fe 0x1d1c0388a61086e))) (q (q (w 0x28cc0a981590096 0x24cc02280c107b6 0x186079805902aa 0x7a416684f51259) (w 0x1c602c82ab0312 0x2f8423c81df0e49 0x101c1ff80710536 0x6ac0dd8027086e)) (q (w 0x4341598a6104fe 0x18407d811f0246 0x11406083db01e6 0x1160aa80591266) (w 0x18631c877d073d 0x19ac3e58491119d 0x30658a88a480e3 0x3363c985c10f1d))))) (q (q (q (q (w 0x16b2079c6390a21 0x1c920aac6eb0e72 0x20e20e1c5750aee 0x10a2168c85505a2) (w 0x83c16c43638dbe 0x12561c8856e87cb 0x1c52260c3110d21 0xb2c42f44f583c6)) (q (w 0x19ae16582548a23 0x25ca33ec2cb0f81 0x1c1c49946df8b02 0x1c560f1854c8e0f) (w 0x21a2399c5bf181d 0x286438347418596 0x1d2616588648e0f 0x29f23a6c54f1475))) (q (q (w 0x1d343fc475780e2 0x1d662a887f88e9b 0x125631884950c65 0x5d4154819d07c5) (w 0x1de63f481d703c2 0x87c03e807702e5 0x1de63f487790442 0x1df603e80770d71)) (q (w 0x872383c70707d9 0x1e26115819d00fa 0x1d36130874d0b21 0x1ef611682290551) (w 0x12741c68a010945 0x6241ec47e3882a 0x7f40fd85810306 0x16ec25d87ee8fcb)))) (q (q (q (w 0x2f43dc8801024a 0xb0c16280fb0742 0x91c15b82bd03f2 0xd1405344bb8fd2) (w 0x1512053c60b0c1a 0x1fa631e854700a6 0xffa404c4f30fed 0xc041eb480f8ba2)) (q (w 0xb1458d880087af 0x2076287858e9037 0xe6621389fb0731 0x18d2185c2c70615) (w 0x16723f1c6310fc6 0x26fa412c51b0aee 0x269a415c0190596 0x644fa482d850a))) (q (q (w 0x18fa42fc2db10a3 0x10c43f648798af6 0x243e53387f691a3 0x18fa488c35308c5) (w 0xadc15c804f0cea 0xb0432186310aba 0x245e08c84729227 0xffc21b80050659)) (q (w 0x1cbe2a8872e9247 0x140a493c4810fdd 0x181413e49298a46 0x9c63228270925b) (w 0x20f2497c3670761 0x11143d4493194f6 0x110446e47a9887e 0x1e923d4c7a90f6a)))))) (q (q (q (q (q (w 0x1dd23dac8ad0896 0x133c31c83e11832 0x1ea43da88ba8eeb 0x1ed653089b28f53) (w 0x24ee46b84410f5d 0x87a49fc7250b79 0x160431f49478096 0x251e4a3822292a7)) (q (w 0x255e0e281bf0445 0x56408f811b0f69 0x25860438a6e92b3 0x11924b1c2cb10a5) (w 0x18e41a984cf0cd2 0x19a427a88848cd3 0x223435d83e10622 0x21b43898b6b034e))) (q (q (w 0x26cc16582ef071e 0x46c2b6817302f2 0x3ec091811f145a 0x1164304456d8322) (w 0xbfc274830509ca 0x1c4e2b6815888b3 0x2152446c58712c5 0x161431f49638596)) (q (w 0x9c19e803292cb 0x13624b5c43701f2 0xbc43a144d985e2 0xfbe05e83ee8e87) (w 0x28ea2b8c4e70ae1 0x15dc324496f8b02 0x147e2bb851e8c93 0x20324b9c57517d5)))) (q (q (q (w 0x12cc214480d8022 0x25d62c289d08853 0x1a92361c6c31265 0x12f45ff46a58aea) (w 0x262625a8c6092f7 0x21724c5c2ff18f1 0x245b0485d8962 0x263e4f58b76931b)) (q (w 0xf9a4c8ca6d17cd 0xc1465243e785ce 0x173e27085ce933f 0xc623b4c4b50ed1) (w 0x29d4053416d82da 0xc662c08386814f 0x1a2197c2fb065d 0x12bc5e04069897a))) (q (q (w 0x137e26f8c30870f 0xd3a380c4b50e01 0x6434b434f8012 0xe6625c83988d2f) (w 0x3192416c2cb1059 0x28cc16b49a193d6 0x268e25c8c1e85af 0x302a4d2c4af1891)) (q (w 0x63c40649ab8aee 0x1b0e36183ec901b 0x335a352c6430d49 0x114c48a49af8966) (w 0x1a862c386a0922b 0x309a4dac4af1789 0x19044cf49b98afe 0xd1e0058346933f))))) (q (q (q (q (w 0x207a257c4af0db1 0x15f45fd46d9896a 0x173625985cc903f 0x16e236bc4b90dad) (w 0x25c22f2cb790bca 0x161452c49c1859e 0x27461f08382938f 0x1e4a4edc639176d)) (q (w 0x1f1a4eec8a9077e 0xdf23b7c76f077e 0xc4447b437d8902 0x96413d49df9152) (w 0x278e196843693c3 0x33a24f2c46d0ff1 0x281c58d49e98c72 0x27be0d380a693db))) (q (q (w 0xe824fcc24904fd 0x314429849fb809e 0x13043c849fd8a06 0x285604686c68983) (w 0x285e47b850f1215 0x33a2511cc5d02a5 0x16d426b4a2b8b82 0x28de3448198946b)) (q (w 0x5ca51cc4fd0b71 0x324a51dc27d034a 0x99c3054a418906 0x1e141e0889a9487) (w 0x24404586b894a7 0x296628787fe8117 0xc241888a570fed 0x151c04f857294c7)))) (q (q (q (w 0x23cc2878906813f 0x29a60d2827694cb 0x1c00680110de5 0x16342854a6b91d2) (w 0xc1b582648b1b 0x29be2a88ca886d7 0x29ce0048a331365 0x29ee45c85c11179)) (q (w 0x290253ec3530a7d 0x11413d4a418c72 0x88c27c83b29503 0x1af41be889489f3) (w 0x2a0e12384ac86fb 0x872543cc9104f5 0x2a2602485058a0a 0x1c006801102f1))) (q (q (w 0x8f44064a8b89c6 0x2a3e0088172951b 0x2a5e3c783c11149 0x2a6e48285c11201) (w 0x143c2d58a9d0b1d 0xb4c42b4a9d899e 0xf042e542d38fde 0x172e3b887fd0fd6)) (q (w 0x292c15d80510251 0x1fdc5338c369543 0x14cc15c4aa78fda 0x16041e84533824a) (w 0x46423a4aa983c6 0x27b64f686f69563 0x131a559c6391795 0x89c1544ab58c72))))))))) (q (q (q (q (q (q (q (q (w 0x9f411e819b0ef2 0x296c2c38ab784f6 0x2ad41de87eb14ee 0xfb44f68ab30ee2) (w 0x69452d49ed80b2 0x135c2a34ab58d72 0x2ae652d87e5034e 0x2a3404f81a309ad)) (q (w 0x1fd43098ab9048e 0x2ae60f383ed048e 0x1fe455c858114b5 0x16453b8ab50b16) (w 0xfb413e83ed0f2e 0x1fc43cb89ed00b2 0x1e5c02c83ed04f6 0x2ad613d83ec93db))) (q (q (w 0x25bc5534ab980b2 0x1fac026850d08ae 0x8842ce860d034e 0x1ef439a84bf14e2) (w 0x164123823d0ffa 0x16fc52d81e10af6 0x246413d861307da 0x276c4f486f50a9e)) (q (w 0x1641f68639098a 0x2afe02c827a9577 0x3d401982fd04b5 0x1de40cd816501f2) (w 0x2ae411e87bd097e 0x2c0f08abb0876 0x4ac02c83ed0006 0xce52d857b0fe2)))) (q (q (q (w 0x29dc07ac9790d71 0x1c94028896e8ef3 0x91c2dc81a7057a 0x16fc39a87fd04fa) (w 0x184c4ed89e90a9e 0x1e5c02c877903c2 0x5944b5497987da 0x1fb413e8ab70336)) (q (w 0x1ffc4bc843b087e 0x29dc3bc80330c8a 0x27b43fd8a5b0af6 0x1643f883ed0256) (w 0x270c4da40338f2e 0x25ae0cd827c82cb 0xaf415d82c3151a 0x78408a80590fea))) (q (q (w 0xb0c15d497987da 0x8bc11049c3951a 0x1e5a55cc57b13db 0x296c01987b912f2) (w 0x25e64e182bc8067 0x270e15f823d0569 0x1e5c02c877907d9 0x152a019ca5b0066)) (q (w 0xad23bcc54918fa 0x2a0c3fe4abb8222 0x281c29d8c41099a 0x184c37a86f70e32) (w 0x2b1e2a887ff07da 0x684567ca8d04f5 0x2b1e56384c495a3 0x1fd41f68a8d0931))))) (q (q (q (q (w 0x112c5634ad794b6 0x1ae456b829f0ffe 0x18e40e681d703c2 0x296c01987f107da) (w 0x1d0c24987f6958f 0x194c0e08975053e 0x2b5e14083ed0c26 0x39e16c80e70555)) (q (w 0x26d459a843b00bd 0x22c31e87eb077a 0xb642a8850507b2 0x129c130405f87da) (w 0x89c3b883cd098e 0x1d7440d4adb8c72 0xaa40738adb00be 0x2b1c56b828105b2))) (q (q (w 0x296c01987f10ff2 0xef442d89b48067 0x271c031808b0fd6 0x151c1a684bb09ae) (w 0x194c15487e512de 0xcc0f1858105b2 0x296c3f883ed0c72 0x12ec06484d68067)) (q (w 0x1f944b78547069a 0x17e2c081e30c72 0xfb402f87f5159d 0xf340b240e794b6) (w 0x14243b887eb0612 0x71411580630116 0x31a410f822509ae 0x17c04f80e70336)))) (q (q (q (w 0x184c31c81e30b02 0x162c52d87f107da 0xa6c13c40338066 0x39e3fa82a9151a) (w 0xd34285896f09b1 0x18c1ce839b0612 0x75c10f822503f6 0x1fc20b2c6390b0a)) (q (w 0xa6c3de47e5877a 0x191428d85a30c16 0x296c2c287e50ff6 0x9450945a3876e) (w 0x29740eb89c70a12 0x5923f2c1a70b0a 0x1dc42d18c670d9a 0x87c0fc897d044e))) (q (q (w 0x168e0eb81a70b0a 0x1fac366cc810115 0x1fec3f2850d0b46 0x271c10f87bd03f2) (w 0xaa40eb8585034e 0x89240dc29f0536 0x1b360eb85870d9a 0x216e1e0896704c1)) (q (w 0xaac42d8bbf1001 0x1fe413e828100b2 0x284e3f587710a8e 0x75c36681830312) (w 0x2b5e3de8a5a958f 0x168e2d186cd0fd5 0x160448c8437154d 0x135c6338ac70e4e)))))) (q (q (q (q (q (w 0x7ec113897d0ee2 0x1b343f581d703f2 0x1df43b84adb8b46 0x1c3c36a839d0782) (w 0x13543f68aa70622 0x1fdc2868639048a 0x1d0c5cb827f00c6 0x2b6c10f821d0b02)) (q (w 0x1fac29683450676 0x296c0eb86cd0b46 0x168e0c187fb0a1a 0x1fb44de8a450fe1) (w 0x18042d584330e7a 0x18c423d83ef0b7e 0x259c13088010c6a 0x62414080590556))) (q (q (w 0x1ff426782370306 0x130c3f8477d8782 0x16ac21d873d137a 0x1ffc23d85bf0c22) (w 0x143428786350c62 0x18e413085931002 0x130e3fc84cf0ff6 0x18c439a85a30c15)) (q (w 0x1c9c54885ab0b7e 0x133c1e0877d0986 0x1fe43fb87eb046e 0x16142c382b70576) (w 0x1fec0fd863d0b02 0x89c3b8818915ae 0x75c1f6897d0ffa 0x694563496783f2)))) (q (q (q (w 0x2b415d81270d72 0xd4c1ab87ef02da 0x299c18a87a10a76 0x7ec0f586390fce) (w 0xb3452d83c10136 0x7c41f6897d09b2 0x154438c8a4703f2 0x62456b87fb1002)) (q (w 0x69c0b2409b8ff2 0x5b64da87f082cb 0x16ac2df863708f6 0x299c04d82b7046e) (w 0x2a444de81650fee 0x7ec3938731148e 0x62456b87fb0782 0xfb44be87fd14b6))) (q (q (w 0x18c20b2c1f903e2 0x8dc32085ab0b7e 0x164c28782b70ffe 0xf040b28a670136) (w 0x296c0eb897d0ffa 0x151c0fd8a9107da 0x296c0eb897d09ae 0x26e0fd84eb07da)) (q (w 0x296c04d821312cd 0xc440f687ec8137 0x18c024839d0d72 0x13ca0b2c3970c72) (w 0x14140c880a714b2 0x16fc1ed8165043a 0x299c11b85ab0b5e 0x160415b82bb1496))))) (q (q (q (q (w 0x1ff4275858b0c7a 0x2a4404d83d912fa 0x60c0c48a471232 0x296c0eb83ed0782) (w 0xa7c3be80068137 0x8dc02484c30d72 0x86c13f82bb1496 0x153c2c587f50432)) (q (w 0x143463d863d0b22 0x984400807f0ffa 0x1d0c1f685810ff2 0x164c28787ff14b6) (w 0x1c645dc40a78782 0x1544533850f0a76 0xfb20b2c7ff0ff2 0x320435c41ed969e))) (q (q (w 0x2a3413f42138266 0x296c1f681d70fea 0x1fec321859c8987 0x17d42a787350a1e) (w 0x2bec3a2853b0be6 0x16763ff86e10db6 0xeaa398cc8107d9 0x262421387ef07b6)) (q (w 0x78c1f6863914c6 0x1df63f58a5b03c2 0x143c31886430ff5 0x17d42a785bf0e6a) (w 0x2bec3a2853b0be6 0x32bc2d7873b1522 0x88c11b82ad004a 0x73435c81a50932)))) (q (q (q (w 0x296c0f187f903c2 0x29161f687ff0502 0xd341a985330fdd 0x143c48987fa8a67) (w 0xa042f985f50e6a 0x1a722f9c2630ffe 0x16bc2d4823b0b86 0x170e1da87ea8477)) (q (w 0x14fc184834d0a66 0x1d1448c871909ee 0x854154825f0be6 0x91439881910336) (w 0x1fe40eb81cd148a 0x14ce1f68a5b03c6 0xfb429989ad0fed 0x296c0f185a709b2))) (q (q (w 0x69c48c88088a67 0x17d426187450322 0x296c1f6850d0392 0x16e234ec7ff0502) (w 0x69c154872504c6 0xfb412381ed0336 0x7b652d81d703c6 0xaa414d869d0a65)) (q (w 0x1fdc53381d70336 0x296c0f183ed034e 0x2abc11d45338b4e 0x14543f7870906a2) (w 0xc241ed83f309ee 0x10ec22684370866 0xa6c53387ff0a66 0xaa43fb80ad049e))))))) (q (q (q (q (q (q (w 0x6940cd81a70d72 0xb2c3f987e70322 0x1fe40f081d7039a 0x1643cb8a5b03c6) (w 0xc7a11dc3ed0b4e 0x1cc435c8a45004a 0x88c10987f714ce 0xfb40f0823b09b2)) (q (w 0x93e2d38a5b03c6 0x93c18fc29f01cd 0x296c0eb83ed0476 0x9fc159877c8477) (w 0x11140e4808b0b3a 0xc7c3ff84c30e62 0x88c10987f714ce 0x7840eb81cd07da))) (q (q (w 0x1643cb82810ff2 0x296c0f185a709b2 0x170a109c23b0fda 0x14fc1848a63069a) (w 0x1d1448c871909ee 0x1ffc222869d0be6 0xaa43fb829b14ce 0x66c0d3821504ea)) (q (w 0x7341f682130322 0x296c0f187f903ae 0x1fb42d380590f2e 0xfbc31942138476) (w 0x12b40b2423b8e9e 0x75c10b8a8d063e 0x160430987f5039a 0x1fdc2bd87fb0e86)))) (q (q (q (w 0x2e920b2ca5b0b0a 0x93e267853b0e32 0x1fba18fc75d0c2d 0x69435c812716aa) (w 0x1ee43a989c904fe 0x3ec1ed80bd0c2e 0x25f45a88b6b0586 0x15443a18639048e)) (q (w 0x15ec3fd85810ff2 0x1544140831e86a3 0x16043fc857b0ff6 0x216c3b8431f94b6) (w 0x87454486b900fa 0xaec525827512ce 0x15ec3fd8281056e 0x161c3f585810ff2))) (q (q (w 0x276c3f8444d94b6 0x9d42d186090876 0x11b2261c7fb0aa2 0x49435c446d8912) (w 0x69423687ef024e 0x130c15e827f01f6 0x16fc22682c30f72 0xb6424982a9063e)) (q (w 0x1fe43fb87eb02ca 0x1d0c2c285870ff6 0xa0431e857b0b02 0x1fba0b2c61314b6) (w 0x12423686b9024a 0xb0c3dc82bd01f6 0x1fbc09282bc863f 0xc7c3f5808b085e))))) (q (q (q (q (w 0xb0c3dc8a5b03ae 0xd3425d84d6863f 0x7f431c8a7f0a8e 0x75c0fc821f034e) (w 0xc7c5da87fa885f 0x8c13a842f0ff2 0x75c0fc8afd043e 0xa0412f82a90556)) (q (w 0xc7e0b28a5b00b2 0x10be3f285ff1035 0x89c13a8ac70ff5 0xf6415b8ad703f6) (w 0xaac4be842f09ae 0x296c02c818903ae 0x9fa226c31f02ca 0x2a0c3fe8213041a))) (q (q (w 0x296c0f186130e4a 0xa6c52d82b713fe 0xc7c2268a8d0552 0x1ff20b2c7f502ca) (w 0x85c0f6c1ed0426 0x296c15b827f041a 0x89c50987fa8427 0x8f41ec8ad703f6)) (q (w 0x1fd454681d70d9a 0xb14154431f94b6 0x26c39343d984be 0x1ae403e8771014e) (w 0x259c3fd85051512 0x1fdc26b831f0af6 0x75c21787eb0576 0x9d454682ab0d9a)))) (q (q (q (w 0x1fd4123823d048a 0x20041ec8a5b00b2 0x20041ec821302ca 0x7b410f40a782ca) (w 0x29c52d81c10376 0x29c0dd827e82cb 0x299c254867483db 0x8dc12384690ffa)) (q (w 0x160414081e103da 0x1ffc2c287f70a1e 0x5942bd87fb053e 0x2bd20f6c0a714b6) (w 0x8dc2b784510722 0xadc23387fd14ce 0xa040f6849312fa 0x160431e8183030a))) (q (q (w 0x16143fb850f0e86 0x15ec3fd829f0ffe 0x7b60538a5b02ca 0xffc1a9823904dd) (w 0xc041c584750fde 0x1fe42a7856f0c5a 0x1ffc3fb850f0fd6 0xc445d842138ff6)) (q (w 0x26f40b6426f888a 0x8e41ed85af0e7a 0x18bc23d826f0fda 0x299c22885bf0426) (w 0x91c12282af0ffa 0x124c13f821d046e 0x60c02c87970502 0x160431e81c10376)))))) (q (q (q (q (q (w 0x143c2c387eb0e86 0xa7c3ff85850fee 0x296c0b2857b0ff6 0x9fa0b2c1ed014e) (w 0x7b40b2816d855a 0x1782053c0a70376 0x59624a846719a6 0x1c943a183290a11)) (q (w 0x29e05383ec83db 0x1ae2109c46b1541 0x1832137c009001e 0xc7e32085db081e) (w 0x1314184841f11a1 0x1bbc4de84f108c2 0x16ac39d873d0e1a 0xe2e3fe863914ce))) (q (q (w 0xf661f689c714b5 0x14341ec838b0fed 0x8dc1f6897d0c22 0x243c2d5438b814e) (w 0x1fb43f58a910e96 0x13141f083530dea 0xe2c21d83831482 0x18c42df87790ff2)) (q (w 0x4a41c8838d0092 0xc1c3dc82130fde 0x18e43fa849d1402 0xadc11b87fd0c82) (w 0x11ec525826f01f6 0xc7c15d897d07de 0x107218fc0a707da 0x13143bc86f514ce)))) (q (q (q (w 0xaec31c812b0426 0x8dc1f6897d0ffa 0x1fba109c47b056e 0x84c3dc849b0752) (w 0x182c3f685bf0c4e 0x29c21d834508a6 0xfb44be87fd0c82 0xc7c23d82bb01f6)) (q (w 0x6944b38ac6868b 0x1ae41008a5b044e 0x8061f681150272 0x1fb422080f70f2d) (w 0x8043dc82130862 0x16fc31387fb151a 0x1494294833b0692 0x135c1a286110c1a))) (q (q (w 0x292c32087f50fee 0x8f420b897d07de 0x29c1f682bb056e 0x295c52d4201863e) (w 0x84e29086110672 0xfb4053831f0402 0x1faa100c7f10c82 0x29e41d08587126a)) (q (w 0xc7e2d5873b14b6 0x2a343fd8a67038a 0x1fd42b585670ac2 0x9bc11b87fd07da) (w 0xc7a19dc50d0a9e 0x2a340fd856314ce 0xc1c29285290ff6 0x184428687f10676))))) (q (q (q (q (w 0x1ff415d80a70fea 0xadc11b83ed12fa 0x176c2df8a4b04de 0x80431a854f0c66) (w 0x18fa18fc7f70c82 0x292c1378a5b0632 0x1fb458289d10fde 0x1ff452582fb08a6)) (q (w 0xaec07d83ed12fa 0x190421d82010c66 0x123436243198f72 0x131402183bd0906) (w 0x2e6429c853b0992 0x1cf453c8afb137a 0x1fe453385ab0e76 0xddc2b385610ff6))) (q (q (w 0x1f9c3fa8319060e 0x8dc3fe86390fe6 0x16fc525826f056e 0x18d42a786330bb6) (w 0x25f43fb86410402 0xc7c21d87b907da 0x2b4413e40438fe2 0x29c3fa856b0633)) (q (w 0x8c13e431f87da 0xd0419f86108677 0xd1618e83ae867f 0x1c9c054809b0ee1) (w 0x1fc449a81fb03fe 0x14a41a487fb151a 0x153c308850d0a4a 0xc7c183833f0676)))) (q (q (q (w 0x10c15d81150d72 0x1fd415b86350fee 0x18cc2ed8a4b04de 0x29c1f686410402) (w 0x262466585ac8137 0x10ec22787ed07c2 0x9bc3fe87f50136 0xaec08a86b9063e)) (q (w 0x10c18587ef1496 0x18d431985bf0fee 0xadc11b86410402 0x119204dc3ed12fa) (w 0x1fb41a683e102aa 0x26c3f58915068a 0xc7c183833b067e 0xc2c08a87ef0d72))) (q (q (w 0x29c31c87f50086 0x8dc1f6897d0ffa 0x9bc15d80fb056e 0x176c2df86351496) (w 0x10e32082010c66 0x29c3fa8213060d 0x68c13e409b87da 0x26c2b580a9951a)) (q (w 0x18cc31a85db0086 0xadc525826f0402 0x19041f680a70fea 0xaa44b58a5a8087) (w 0xfb402182c1058a 0x9f41f64043814e 0x1cb43a6409b814e 0x1fac112804d077a)))))))) (q (q (q (q (q (w 0x1fc435c86390d0e 0x18f432287fb14b6 0x9e411e8ce70c16 0x20041f680a718d2) (w 0x178a0aac43b0086 0x2bf20ffc247047a 0xd44100c2bd0092 0x200467382a912fa)) (q (w 0x10c20881ff0b7e 0x1ae43058b8107da 0xfb40aa8a5b0336 0x1d644ed4213814e) (w 0x4543dc87570066 0x10c40082bd024e 0xce32287fb0fe2 0x17c3b88a6f0ff1))) (q (q (w 0x1fec0198a8d156e 0x1fc4109863d0c8a 0x1ae40aa8a5b0336 0xfb405386390fea) (w 0xce21d80431002 0x296c0aac1a50449 0x2b4413c42138c7a 0x104467381ff0312)) (q (w 0x25dc19d82130c16 0xfb405387f50066 0x1ef425f40338086 0xc2e053827c8427) (w 0x27ba18fc1151385 0x296c2fe80a710f2 0x26c1f680330c06 0x19145c0860c8067)))) (q (q (q (w 0x13ca04dc0a70066 0x91c3fe8a67084a 0x64413d833f846e 0x26c154821300be) (w 0x1fdc30685bf0a1a 0xcc32286110a36 0x89204dc3ed014e 0x69410e80e712ce)) (q (w 0xd161f680a70676 0xbf415483510bc5 0x183429685bf1702 0x29c31e85850c22) (w 0xd26021880107da 0x18fa100c201056d 0xcc04d83490bee 0x18541bd868486a3))) (q (q (w 0x2bec3a98b990f42 0x1cec548868b14f2 0x299c12785ab03a6 0x136420189ad0fee) (w 0x8dc12381ff0ffa 0x1f9c1a882010fe2 0x1ae401b82030fe6 0x7ac0198349068a)) (q (w 0x29c02f87f90aa2 0x1fec021880107da 0xcfc3fb41d38136 0x14340c881a70402) (w 0x1ae40e9860f0b46 0xcc04d8349068a 0x74e1f680a700be 0x24643b8872715a9))))) (q (q (q (w 0x299c0ffc4f3156e 0x8043f887f7048e 0x168c2868191034e 0x17c0e985bf0c1e) (w 0x1ae43fd83ed014e 0xcc04d8349068a 0x15244f287ea83a7 0x2e2c24885730fde)) (q (w 0xd0407d812700a2 0x14b415e87f105f6 0x10c40080a70c1e 0x1ee43fa8a8d0ff6) (w 0x2e041f682a9063e 0x74c15480e7034e 0x26c1a286b90692 0x1d6204dc03307da))) (q (w 0xc042b987290b96 0x1dc42df85e30782 0x71411587eb0c1e 0x89410f80630116) (w 0x60c01980431002 0x29c13c823718d2 0xfb40cd82130ff6 0x73c09b030a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95),(21,1040445877024710791),(22,62870046267194771252543623),(24,12281339943),(25,75263638923637463940849694),(26,7711639835105849180297),(28,8781474434035964141710),(32,17181565103),(33,9335173991073340448798),(34,118209916428351),(43,13651113095330943262770),(44,12416393279),(45,2744376),(47,581887435804127558175470116894),(48,227808473316528056540720521230),(51,927828394320977935),(52,34155069322977379661070353),(53,927837191353647150),(56,1135026963334570077),(60,1135011021960085660),(63,1139547611231699127),(69,7637740263321761865758),(74,8929206034605851328658),(77,616547036341377193596020056094),(78,8929206034605582467207),(79,76171182144862937689718954),(81,73148092724470731120984203),(83,101715429285918),(84,8523422683936205463724),(90,6530935627146532716696),(96,9298248997517256466510),(100,127005942538415),(101,21476327598),(102,9298248963432396005392),(104,1094495120404332698),(105,10671570959),(107,106393072833226210968010815),(115,616566077107512571941871935518),(119,141299459285046),(120,129204562903179),(121,36574286124867380446748728),(122,55617339998820725739831326),(132,4464548966684787458073),(135,120407194837137),(137,1094495670428213395),(139,10670530575),(150,136901480038553),(152,14020966716625669046325),(153,1071983720074961031),(161,121508719665298),(164,423372451913875478),(166,3468343704315972804630),(170,8781474434036232470663),(178,5192923331157036152180845588152492),(180,80273610948643),(182,103916131147942),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,7933045760948538302478),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,13872514559911175979064),(203,9187311815254539993232),(204,10846928735012546469894),(214,423372452987748390),(215,1035923583082487942),(216,9335106441478050889866),(218,120410617757855),(225,16175194339),(232,801736952147820687),(234,1342130966025822218),(236,571997214079711165617330774162),(244,1053937981860438154),(246,70730720759141332610760839),(247,116010826260627),(250,1058473471284658342),(251,76473376688251951876759690),(255,21741888772971218379125813487072825815324728541214),(265,72844422247871347634192414),(280,1117024664621465815),(284,1035946125889749135),(285,633901773822880373724507693211),(294,7158138426005172338822),(295,37783212025555600282542122),(297,12148097178),(298,819754099772031030),(301,116560246309013),(304,1657393389933256784),(306,71939572733228475556675718),(311,107212988104734),(312,636377351706871717562611482778),(313,517967838720802866),(324,589330491430437365698284609606),(325,128655075131455),(331,1035946125889749126),(339,136351858475160),(340,810742502202261534),(360,963870387493060671),(361,981884784928833599),(363,1026941125993840794),(364,12416622762),(377,14499591248083033849922),(389,824250001877622814),(393,1116992766971658265),(394,100949106390483070995275783),(395,120408268595335),(396,1026921882392559751),(397,1121523315976560841),(399,824258249020907659),(405,963883583378350214),(406,1035941177416278150),(407,589328980015106640997672132802),(408,120408470012063),(411,9003105614084372316335),(413,101167351849095),(417,7711671379547378729095),(419,1089971177127100555),(423,8781677118012179726471),(429,12175256455500821782538),(430,71938244391981243870298246),(431,1035928531287302278),(432,71939498793112749145948328),(433,284755528955165385041084342294),(437,71939757272730655316361355),(439,1053962173398221003),(440,981897982156300426),(441,1053955576194228362),(442,71939720325196013834436806),(446,41875590571869138057092663252206936090),(450,126941195970631135958482956),(451,309519165923820841466545766479),(455,113812541137055),(458,120409141100703),(460,26599578134329822517215302),(464,71938244396500788295458962),(466,14698152095),(468,34760196396652087829258266),(469,8634062630277010899082),(470,100065222320144),(482,1058470170803429546),(485,1089990971021115538),(487,103365502820491),(488,8781523980779362050218),(489,8781523980779362050221),(490,5192923329948147162995174566756507),(491,959381633421082768),(494,139099630706842),(497,8781442908838572466311),(498,1076462027915272367),(499,282280555275775397087943393298),(502,12215107647),(508,1089990970954121427),(509,981902380739747986),(510,1089988771796639890),(511,1089990970819895442),(512,1089990970954113170),(521,3449191),(529,589318098428211883689823805574),(532,12618090910408166268950),(551,9187505488733838868674),(552,36574286205938771480215602),(556,1153058409174188184),(563,77380587624863328548389044),(568,129204563075226),(571,1058466873409683595),(572,810743601982406719),(586,77380587606847830393061548),(588,100617260753031),(594,138553297944732),(595,3023201),(598,9298276039463032791218),(599,4169401060405654708286),(607,1085464278964977830),(608,41208988833452060747970124850833907726),(613,264948488215860274008162517009),(616,194621209395299),(618,15638126793),(619,16242229475),(620,16242262243),(621,64986588923846341399109785),(623,2535581007851665260734022372622370),(634,8670987648019868278922),(636,614090199168935287668270817422),(639,133056142303399),(648,126456051843135),(651,129205234163866),(652,7302553858654636807934968194465862),(654,9150287705671201398812),(655,1085494517078286505),(661,96217939001479),(662,1080992019110232232),(663,1117020816129196200),(664,1117024664621220008),(673,71939757259216007539810446),(681,264948488252807814149484716046),(684,120407194755214),(694,6457112614357691318335),(696,1135037413930541228),(710,71939609680763667063554182),(720,77380144857966262831521965),(742,34760011924706101771681818),(743,297140974714950986839901093940),(746,136905506963637),(747,1139544311555875029),(748,1139544311555596466),(751,1080977166776803345),(752,1117027414004367540),(753,1135041812513849524),(754,9298276039463032750258),(757,14020088512499308765241),(758,563012083009683536),(760,833262149740863630),(771,9187455948034801893520),(797,28991799358),(804,1121528814205984976),(805,37783212016548400826384464),(806,14499438098204019736582),(807,14647012050793696149510),(808,14499591230488700059682),(809,1071958427885191337),(810,15089733908562725388294),(811,15089887040847405711394),(812,34760417784597621097512998),(813,3449143),(814,824256600089125007),(815,3514655),(816,3547439),(817,4612194984015461744702),(819,9150566928848098377817),(820,19109822912278910582534009236425588762),(821,819754099772031039),(822,3579064710502537543697),(823,3186967),(824,3547417),(827,3547421),(828,3383583),(829,623997044324487282064988283088),(830,100066027626524),(831,2170465435547780508135207559380998),(832,141299459285055),(833,264948488215860274008162443278),(834,14942313105852063088706),(838,3350827),(839,9335124487216131580074),(840,29319698108434588064948238),(841,1071952930192703630),(842,299615645461932319828600889361),(843,614090803521011477914552041518),(844,61057174051084099417128989),(845,1801469541252227090),(847,116009886498963),(848,1076478522535829638),(849,1292586425678266448),(850,1139543212648366256),(851,80273610948675),(854,100949253964441708053258310),(855,788217355763310608),(857,508963937866727480),(858,80273610948709),(859,130854098821183),(860,711649014735487006),(861,1035908187906162790),(862,1089951383434608754),(863,15052993570294320398402),(864,8929206034602898112647),(865,100065357193279),(867,1080944184179867760),(869,702641815480746012),(873,3481935),(874,3514703),(875,284757342233196325944452268046),(876,3948017612972844769342),(877,3383639),(879,129204361674894),(881,3514711),(883,309519165923775802721425834063),(884,3416411),(887,3514715),(889,1116972981198831736),(894,194071386456144),(895,1053922586415644778),(896,284757342233196325944452268058),(897,13208413754460270772294),(899,12215124031),(901,2941263),(902,3481959),(904,4612122917624928157722),(905,6457112614356818903103),(906,1071985919098699951),(908,3383659),(909,10738720907),(911,264948790558054204299589271594),(913,119858981978175),(914,15705358563),(916,563013732679909456),(917,36574286196931022402813969),(919,37783101309060161110409278),(921,133602609111123),(922,9298275992726473170974),(923,13651153631026661179442),(924,3449203),(928,138550679928895),(929,16040878255),(931,7932924197847889485967),(932,133053121708095),(935,136355885244595),(936,136355885326525),(938,25569247294),(939,138553096110173),(943,4612122917624391122975),(944,120408201453631),(945,27918057534),(946,28186492990),(947,28454928446),(948,34760417753075723381891134),(949,1058442130840871051),(951,7600761199081552486428),(954,2353044272575195520487022754652223),(956,1090000867967975594),(964,788223404620783751),(972,684627416971264024),(976,13356005721448725102666),(980,136353804386393),(986,824239005419749462),(990,8892141388779454971934),(1008,1035923583082487945),(1009,633901773380095464461989068988),(1012,1157554862378729611),(1026,783706608773414958),(1029,100617260490887),(1030,1026919683100868776),(1031,76473745672675772358877330),(1032,927821796849270862),(1034,963869287847886934),(1036,981864992377716826),(1038,1657391190910009447),(1039,601710194387062244390360170690),(1040,64080595611984007657504902),(1042,9445854494553496412336),(1043,77380144857958016494444720),(1044,9003105606939157643476),(1045,53332488683575),(1046,6308683801),(1047,1135006073687965820),(1064,2629694),(1070,28723388447),(1071,62),(1084,17181843631),(1085,1053937981860438171),(1094,1076460378244366399),(1098,1134987379708313724),(1158,12322934001327489499206),(1160,104576031423286146071388186),(1163,120960977617053),(1164,3383655),(1165,1117024659184681049),(1166,1117019159009239136),(1167,1117019161626460249),(1168,3547457),(1169,4908912642396202648349303235002568),(1170,3449209),(1171,8043492053604476100638),(1172,9187550532427431878822),(1173,1135011022027186332),(1174,1157562009069740198),(1175,8781708645408662216846),(1176,1117010367009726510),(1177,12215238719),(1179,299615645461932319830211756057),(1180,36574286124868479958515768),(1181,1053925882802675799),(1182,13872496542763753201752),(1183,1094503367748239538),(1184,28723363902),(1185,27716730942),(1186,4464580491881910616120),(1187,1071953480082833547),(1188,1670901989993283609),(1189,36574175471422335722242073),(1190,23690199102),(1191,436900846807679038),(1192,118761685377159),(1193,17181794479),(1194,4464634535077439062072),(1195,1071984816164249742),(1196,824246152513765462),(1197,36574286196931022201487422),(1198,12282380345),(1199,1058466873409683663),(1200,1071953480082776203),(1201,117659958689855),(1202,17181761711),(1204,77380440005868694613459113),(1206,8966158066798841749651),(1207,129758144315567),(1208,770110),(1209,16980517099),(1210,1040428282691272873),(1211,16308961463),(1212,8412539549813128274074),(1213,10551893428619366842385),(1214,133603280740522),(1215,11179150281119902154766),(1216,1071971074416164935),(1217,133603280543891),(1218,12987016787982040104977),(1219,871575682010008341325995057232),(1220,103367400792108542938767439),(1221,9298280542513911234761),(1222,8412683683694915035271),(1223,8634067138824709456076),(1224,9298276039463033012434),(1225,2028466290842674116885172300431366),(1226,9482671416007141482631),(1227,1094481374092542086),(1228,1396182408629731366),(1229,1135043461982617785),(1230,14430118089),(1231,9335174029561080512725),(1232,599233709292125307270466224332),(1233,2170475350252355925755882562535503),(1234,1585329197751664719),(1235,6308741176),(1236,1153060609203740843),(1237,616566985867709923647397003326),(1238,8781695141208057634991),(1239,12618090910408166268998),(1240,139100167577754),(1241,963850593868234838),(1242,1585329197751697487),(1243,76168193357941247314985006),(1244,76171182131347190535807180),(1245,3121523),(1246,3514721),(1247,436900847076180030),(1248,770079),(1250,972895727750733959),(1251,1040432130981970062),(1252,3383643),(1253,2892123),(1254,86322065752154),(1255,896342341883292443312474710090),(1256,34760196392146838866862106),(1257,436900847076114494),(1258,80273610948704),(1259,2028448957264014187371642338213922),(1260,118211594215559),(1262,9298086833846011830353),(1263,9298194954321929101383),(1264,103916198355125),(1265,8486475169637231820934),(1267,1116994424494416024),(1268,4612208489316382924829),(1269,14765744323),(1270,8892402596457995182222),(1272,3449175),(1273,1035929630799093894),(1274,21542715454),(1275,819735405792378934),(1276,133602945056915),(1277,71938244396500787288752267),(1278,74962256325246109491724454),(1279,127005875388591),(1280,9335079443522806939842),(1281,1117010367546597430),(1282,2892119),(1283,3416445),(1284,136351656443961),(1285,113811198828698),(1286,14315123807345938333762),(1287,140754468774076),(1288,3407934),(1290,72542006253456163523870832),(1291,9298276032309361516649),(1292,10738720915),(1293,9445872513350522044600),(1294,133606032556210),(1295,12617924747),(1296,97866870808715),(1297,828762947488833683),(1298,3506238),(1299,14698143886),(1300,716150965162065966),(1301,37783396492990289191567389),(1302,87421577379930),(1303,96217939001483),(1304,11745353867),(1305,1761475),(1306,126459072635059),(1307,14462490573459618586630),(1308,9003105614086855344295),(1309,7158165463547801387146),(1310,12214599743),(1311,1139547611231699122),(1312,29319808829433625991946266),(1313,9445854489602539585717),(1315,3383631),(1316,2892111),(1317,12617859219),(1318,10551947471814895312910),(1319,9445872513350522175704),(1320,3468402267056396288026),(1321,927820695659610193),(1322,990912328639307915),(1325,11678236735),(1326,130857387450534),(1327,13208413754460270542886),(1328,968374534997622918),(1330,9150675058121249792105),(1331,8929278060856559296542),(1332,828762948696924295),(1333,1116991675178483832),(1334,16309330130),(1336,113811266068619),(1337,107212182732886),(1338,140754200338616),(1339,12349530259),(1340,3481969),(1341,9298249001915302977622),(1342,13355924648408021327914),(1343,1071985917487980717),(1344,968374537145278527),(1345,9298276039463032791223),(1346,309521584070648513799190675530),(1347,6789226073523697532974),(1349,124806650757288),(1350,1026921332368310440),(1351,564559297457987292910505246854),(1352,3383667),(1353,87421711761561),(1354,7933032288086968565895),(1355,8929151952371149840465),(1356,3121515),(1357,9298249016208954138736),(1358,299616552599090953863553671218),(1359,15200662114420902264888),(1361,12416622746),(1362,7896039728446677811286),(1363,7261701871816959049413068906422302),(1364,1058452577677869231),(1365,136349642858551),(1366,563013731404709950),(1367,3416435),(1368,120960977551517),(1369,12987016787981905682449),(1370,101167016427583),(1372,1085463728873414798),(1373,846774597890318483),(1374,8892357580805304344770),(1375,100617260572735),(1376,208923115102300),(1377,1711436585998639196),(1378,1117005962520502327),(1380,113810192195719),(1381,1071985919098314891),(1382,1071985919098216587),(1383,1026921882392559784),(1384,8412544060559849742471),(1385,299615645461932318731236999185),(1386,1657386792259428369),(1387,8892141388778313343006),(1388,9335137999664885547178),(1391,121510465020114),(1392,7933032294136094507143),(1393,13577348635934461796369),(1396,3473470),(1398,136352528539703),(1405,3481963),(1407,1071952929991499918),(1408,3416427),(1413,7637668204628749254799),(1415,14698438810),(1419,932332543839166510),(1420,1058466323049865370),(1421,1711436585461702748),(1423,1026942225505468625),(1424,936862535503962271),(1427,118211594543239),(1429,1116994424494465176),(1432,13872496542762007986201),(1435,833265998635532440),(1436,633900564749477809754446954696),(1438,1914089222441615402),(1440,8486326530506415726726),(1441,1035928531555958918),(1443,1053940181017772170),(1444,128657021845651),(1446,720663361889640587),(1447,16308953254),(1448,133602945089690),(1453,977398780709625990),(1454,133605361385687),(1456,8412683683694915371161),(1457,133605831188693),(1459,1153058410180837545),(1461,133605831098551),(1462,37783396492988639521259576),(1465,4612122917624525439038),(1466,3579064711052628934726),(1468,133605831123122),(1469,120409141166239),(1470,77380440019383342121746608),(1472,16443154602),(1476,12765709902292852490266),(1477,1071971074416271499),(1478,29319919527921814285729866),(1479,3579082731499056414746),(1481,87421443252366),(1483,134156727894199),(1484,13577312604388663763017),(1485,716157013416091787),(1486,232756606401022289577106423822),(1487,1094503914349478027),(1488,12987052816779059101721),(1491,4612208489316785815640),(1493,4612208495364099768382),(1494,100616656593031),(1495,563003285842886718),(1497,113810125045899),(1498,16712081646),(1501,23689936952),(1507,1657386792527863887),(1511,8781695141208057634985),(1512,9187550532427431993513),(1513,589329584920792352575284904130),(1514,134702322565274),(1515,1121530463808970968),(1516,8781587041620982030471),(1517,1139547611231781084),(1520,9187573047676185796786),(1521,1139543212715376828),(1522,2842686),(1525,16980517102),(1527,29319919527915216276021265),(1529,133602676686911),(1530,17181843691),(1531,120410617757835),(1532,3579091739248066805816),(1539,17181843687),(1540,77380587606847830393323724),(1542,810743601982406702),(1544,846817485871376203669716557846),(1545,133605092802707),(1546,127008023134343),(1552,17181843663),(1553,3547192),(1554,87421711761553),(1557,37783396492986990253768733),(1559,120960977551519),(1562,14497275987),(1565,3039579),(1566,118211594018951),(1567,4612231017210527318078),(1569,127008090284167),(1571,12322848430735546228806),(1573,127005875388551),(1574,129207382007947),(1575,65289816507437976481112200),(1578,9298276040561604878514),(1580,111613047947403),(1581,103365502804107),(1583,1711436585663078507),(1585,70730278001249820706291850),(1588,133603012305062),(1589,9334903783343110029358),(1590,17181794535),(1594,589329584920792354225089265858),(1599,4280162592940142247998),(1600,12282282131),(1601,9445854495651665469621),(1603,12415909950),(1604,9445854489604351516841),(1605,9445854489054595702953),(1606,9335174030111171870889),(1610,1094498968963268755),(1611,626472924476854024459007885506),(1613,133603280740506),(1614,136905506832565),(1615,9445872510601608528045),(1622,37783396492990289191600216),(1623,14430027859),(1624,995415378108162204),(1625,932332544376061998),(1626,133605160050835),(1630,133602072543379),(1632,134156727894067),(1633,1089990971155439762),(1635,1040449725315375251),(1638,3039294),(1639,522480785270915134),(1640,9335169527061703000269),(1642,4169432588352228098065),(1644,8965991421514980868230),(1645,2028448957264014187372742386802706),(1646,9445872513348709843125),(1648,2974031),(1650,9445872510598051668141),(1651,1135041812513890484),(1653,1589839396059635804),(1655,7895990143215137570841),(1657,113648177448557362780373088),(1661,103365838323851),(1664,636374026755025878766524383374),(1672,770095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc39d870d154d 0x178c533840b0b56 0x1fdc3f5850d0b7e 0x161c2c086110c1a) (w 0x8dc073863d0b0a 0x66c63482790ffa 0xfb4053809b030a 0x29dc52d80330086)) (q (w 0x9ea019c3ed014e 0x10e1f68245014e 0xc2a04dc0a71569 0xb1454683ed0336) (w 0x39e04d83ed0fea 0x153c2a887790ff1 0x1dc3b883c10e52 0x10c04587eb009a))) (q (q (w 0x74e19d86b88117 0x1cd440080a70116 0xcc12387fd01ce 0x26c11e82130ff6) (w 0x2a72045c04307da 0x1b7c3fb87f90aa2 0x84c3fd808b138e 0x200411e82370ffe)) (q (w 0x91c3fe80e70e6a 0x22e01983ed0136 0x1d4c56184910fe1 0x1ee453385ab1522) (w 0x2a344bc87f700be 0x1cd4045819b034e 0x29c3fa80e71002 0xabc11b80330ffe)))) (q (q (q (w 0xfb404d82470ffa 0x1ef41e8408b94b6 0x296c2bd808b04de 0x8f415b409b8086) (w 0x26e04d808b07da 0xcc3ff850f0ff6 0x80604582b681cf 0x84e0b281fb08cd)) (q (w 0xc2e04f81fb0a8d 0x66c35c833b0449 0x16041e28a8d00a2 0xfb405387f500be) (w 0x296c04582bb0086 0x743288a3680bf 0x2a7427987030aaa 0x1cec14782930e1a))) (q (q (w 0x1fe453385ab08a2 0x80411b82cd00be 0x135c073809b0ff6 0x9b43f987df09d6) (w 0x25f43fe80330ffe 0x32200ec3ed0116 0x74a04dc3ed014e 0x39e1f680a70092)) (q (w 0x743fb809b14b5 0x1fbc1f089a2803b 0x1ae414b81270fda 0x1fac10e847b034a) (w 0x39c10986330476 0x16fc021863d0b0e 0x1ffc287858b047a 0x135c02f8a670ff2))))) (q (q (q (q (w 0x296c04d87f7056e 0x1ff400e87350576 0x22c01983ed12fa 0x8940c881fe803b) (w 0x299c00e80e70fe2 0x1fdc26b850f00be 0x1ffc0538a5b0136 0x25f415b82bb0086)) (q (w 0x761f6808b0066 0x2b5c52d857b0741 0xaec11e801d0ff6 0x10c137808b056e) (w 0xacc13d401d87da 0xce00e83ed014e 0xcc1f682450571 0x7841f680a701ea))) (q (q (w 0x9ea019c01d14b6 0x741f680a7055a 0x2a413d401d8066 0x10e4dd8ac28067) (w 0x17e23087330c31 0x2a2a045cce70c21 0x2a2a04dc2d90ca6 0xca053c29b053e)) (q (w 0x2a60d185030392 0x2e5a073c2c10571 0x14c06840f597aa 0x24c27c41d3809e) (w 0x44003817483ff 0x3400388108403 0x22fa11dc89d0022 0x2b62137c89b06a6)))) (q (q (q (w 0x120c40c433f8aea 0x27521a0c6cb13aa 0x234c0068011000e 0x4400386ba868b) (w 0x14f21a4c8e1001a 0x6540d64351869a 0xb5e1f882d686ef 0xaf21bdc4bd1739)) (q (w 0x18f40f3854d146a 0x17621c1cbf7024e 0x77c347438b8486 0x2a0c2fd8b96875f) (w 0xfbe0ef897c87b3 0x18f42a385950615 0x104632288248617 0x105e00c8a09134d))) (q (q (w 0x182220ec2cf0039 0x23ba20fc4e909ca 0xe741cd831106a6 0x8ce0e08232884b) (w 0x2642217c287134d 0x10c617882ef05f2 0x10ca226c2470b75 0x29dc51d4451817e)) (q (w 0x27b2233c96108a7 0xc441ce44698102 0x11b60c48b2a88d7 0x24ba249c3c10cc5) (w 0x674111449b8afe 0x12a600c8942893b 0x153c29a85451169 0x12ee1a684cd0c7a)))))) (q (q (q (q (q (w 0x91c2dc85fb04f5 0x153445a44c3899a 0x133431e81cd0a6e 0xddc42a44f3869a) (w 0xb3400c84f30986 0x225c19789b886ef 0x22dc43883b7077a 0xb4400c81ac8987)) (q (w 0x6b642a81950406 0xaaa101c3671155 0x119c0cd82d900b2 0x78c18582d1843e) (w 0xb3420e89631072 0x21c445b864310be 0x13e645a84cd0c7a 0x77c4d98bad159d))) (q (q (w 0x18f445885470fd2 0x188c1e8450594ee 0x143631e81e30a8e 0x27c18581fd07a1) (w 0x27e31e81e30a8e 0x21c404f82cd1071 0x70451d45158b16 0x292c15d8a8d023e)) (q (w 0x151c0fd8623056e 0x107441c81e30a1a 0x217c28a8963059a 0x21c445888b509f2) (w 0xd4227cc4cd0c7a 0x21411083b1039a 0x92c64a40858c7a 0x69402687b486a3)))) (q (q (q (w 0x143631e84bf0442 0x260c15c812307f5 0x187c13385e48a2b 0x91c5b58b790a2a) (w 0x148620e8963172e 0x13e426788b910be 0x6431d44f9899a 0x81401e81d48a53)) (q (w 0x164427782090ab6 0xf7c26f41d58b26 0x1e945b98291051a 0x130c1e385051156) (w 0x163c2c9854f0976 0x13ac31e881310de 0x22e42668281115a 0x191445b89430e4e))) (q (q (w 0x13e400c8641117a 0x225c5c48202851b 0x1534138828901f6 0x13bc10281cd09e6) (w 0x22f4456863d09da 0x190404f8839116e 0x21c426684f90c8a 0x151c0e681ac8407)) (q (w 0x80c2c7828d0a9e 0x18ec4a086610dde 0x6431e89430e4e 0x190404f8839116e) (w 0x21c426684f90c8a 0x7345b581ac84e3 0x153c5b9854707b6 0x80c261858f1156))))) (q (q (q (q (w 0x1c9c33086ef03aa 0x18f44a1863b1282 0x20e41bb88b709d6 0x1c143468871013e) (w 0x6413885a709a2 0x214416e84cd0c8a 0x13e432088bd115a 0x8ac40a41ad916a)) (q (w 0x2c6a042c085044e 0x100c4eb41d58902 0xc7442a83070506 0xcbc1b489b312ee) (w 0xecc0ea88ab06a2 0x8240e780630762 0x17540428839040a 0x13bc28988970f02))) (q (q (w 0xedc1e183bd079a 0x9842c78b990502 0x1d4c3308afb05ba 0x18ec3b386a90e4e) (w 0x22c4457886f1286 0x133431e88711026 0x1544456801909d6 0x191445b8641117a)) (q (w 0x6b426788b909f2 0x123c24586be810b 0x66c0fc8814835b 0x174c13c84670a2a) (w 0x2e5c1238b6b07b2 0x22d426788b90baa 0xb3420e8839013e 0x1914320808512c6)))) (q (q (q (w 0x133431e887109f2 0x73e2df8cc0810b 0x2a20eac1ab04f9 0x18f40d389fd0306) (w 0x140c4ab89fc8153 0x26b40d3892c8407 0x18f44b182cd1072 0x217c04288b3099a)) (q (w 0xb340548838840b 0x22cc26688b112c6 0x162c102885f010a 0x7fc012858c8153) (w 0x16642cb850b0446 0x107441c89ad034e 0x2a445b8963059a 0x214459885f040a))) (q (q (w 0x322042c63d099a 0x26b40d389fd0392 0x4444d940a98c7a 0x81605983e683ff) (w 0x18f456681e50441 0x22ac08987c883cb 0x44e23d84810922 0x2d32104c36d0705)) (q (w 0x6945a7410b8216 0x11c408d811f1366 0x20e44b1841d048e 0x26ca130c85f059a) (w 0x1dac04682719902 0x258c20e81a7138e 0x217c166883903c6 0xc2c32282d08507))))))) (q (q (q (q (q (q (w 0x98414184d7013e 0x107431e887103c6 0x217c166883912c6 0x9860d38b4e813f) (w 0x20e44b185210e4a 0x1ea2141c85f059a 0x16ac2628237157e 0x1d4c3ad8a91137a)) (q (w 0x1432144c6391586 0xaf44bc8245045a 0x1cec57d853f039a 0x11d41ed834d0b52) (w 0x22ac3e48119122e 0xa2423d84810922 0x22ec14188b914f6 0x258c04288b10c8a))) (q (q (w 0x27c45a82cd1072 0x225a141c85f0c26 0x26d41a683b71642 0x1c644de87a1098e) (w 0x21458d87530eb6 0xb3441c841d0c72 0x217c309809f116a 0x2d3a144c283116e)) (q (w 0x7840ac89b30046 0x10741238113057a 0x464166883912c6 0x1f2442f84811156) (w 0x19740ac41138922 0x22e42d78237057a 0x1e8438e81130e72 0x245c23a83db069a)))) (q (q (q (w 0x124445587c90232 0x22dc144847b0902 0x258c20e80850506 0x22d442f82cd1072) (w 0x2164568613013e 0x69404fc2150e25 0x2a9451d411384fe 0x47c16282c10742)) (q (w 0x44c15e82b70236 0x10744b1863d10e2 0x44e42f82cd1072 0x784159852b1365) (w 0x9141668839083a 0xa0e42f89630226 0x194c11280871475 0x11b2144c63d0336))) (q (q (w 0x47c51d828d80b2 0xa2454682c50576 0x20e408982450506 0x19044b182cd083a) (w 0x44e42f88711162 0x21608980851179 0x24a2089c51b0c15 0x12c44d34283833e)) (q (w 0xa4604288788513 0xb462de8b7907f5 0x1e0218ec3bf13a5 0x1ba402f432f877e) (w 0x2b8c3c0405f940e 0xdde2e8863286a3 0xe0e0fa84d90a0d 0x26ca1d8c4ad04f5))))) (q (q (q (q (w 0x5460a88b9b00f6 0xf0e131825f0c61 0x2f3a1e3c4cf0b5d 0x8fc2ec43d98392) (w 0x100e0ad815687bf 0x316a233c2870f81 0x24ac15e448b83c2 0x19cc083448f8572)) (q (w 0x10744b841078c9e 0x12c666685ac895b 0xa2225dc5650a91 0x7e42084289859e) (w 0x27744e944c383fa 0x12ee0ef84ba89a3 0x1e3226fc0910449 0x13b62ef877f077a))) (q (q (w 0x13be2488ceb1565 0x32b2279c41d137d 0xefc44c44f9887e 0x141e2408aac8a0b) (w 0xc4e55583130f39 0x802286c2cd0f35 0x20a2100c18f001a 0x108423045138ba2)) (q (w 0x26fc4a081490dde 0x14560b982788843 0x2012290c2cd1079 0xb344984533859a) (w 0x262442145358836 0x14de41d88371092 0x14ee5e384a71369 0x15561de86fd1369)))) (q (q (q (w 0x2de05b8419019d 0x156e48284811191 0x15863c984810f05 0xaf22b2c9271001) (w 0x1d7a2b5c80d0402 0x1b64441456f877e 0x17ba2b9c2e710e6 0x184226ec4e109ba)) (q (w 0xbac28044e18a36 0xde4231458f85e2 0x11fc3b189d30dd2 0x7fe08a81fe88c7) (w 0x39a2c8ca7b0a0d 0x2032073c00d151a 0x5dc28a459384ba 0x165e0de827c8a2b))) (q (q (w 0x8fe14c823f04f5 0x2c6a14cc1bb0a05 0x19cc08245998ea6 0x2ce05981058c9e) (w 0x167639281ab02f1 0xaa22d1c31109ed 0x228a154c2c3057e 0x1f6a2e1c8a10aa2)) (q (w 0x2b14429446788ce 0x9541438a6a8b97 0x1c00886ca84ab 0xeec4a74287801a) (w 0x44363443d887a 0x1f822e9c00d000e 0x120446345d9837a 0xe2431a45df91fe)))))) (q (q (q (q (q (w 0xc4426786588bdf 0x165e2cb80f88be7 0x11922fbc1fd0a8d 0x802081c10306b2) (w 0x3f4034435983e2 0x10ec21a406986a6 0x10d6627827a81fb 0x4400680071031)) (q (w 0x174e47285d28c2b 0x185e3d1844b114d 0x337230ac8c30c29 0x112c48546238536) (w 0x12044ee46278f6e 0x246a316c4c9098a 0x13142638617077a 0x18e622087ac8c6b))) (q (q (w 0x170e45485c30c35 0x22f445d8a7b0c31 0x5244f88c108ca7 0x28fa06cc0d90eca) (w 0x11ec06c4659901a 0xdaa06cc441137e 0x9c14b436b959a 0x128232ec27d0872)) (q (w 0x2db44804663871a 0xfc0a54673920a 0x18ec32f86610416 0x32ba01fc06d1282) (w 0x19cc481406d8612 0x63c0038a8e8417 0x339424a418f801a 0x10e419c845a8cc3)))) (q (q (q (w 0x9c0d746738866 0x1e342a8881c8ceb 0x15a343c7930f16 0x15e48088f91536) (w 0x23cc47785c118bd 0x2eaa345c8f111ee 0x25fc103468d8aa2 0xa1e3e88286840f)) (q (w 0x253c4ee84910edd 0x2c6c464468f937e 0x1b1649d88b48d3b 0x55a366c1d50a29) (w 0x29b416b46fd8e8e 0x2982382c3f10242 0x55c0248099198e 0x9a405b471d82a6))) (q (q (w 0x9a64468932816f 0x286a1bbc64106ed 0x191408947278c82 0x1ca60078a728227) (w 0x327a396c41b12b1 0x16144d647318c86 0x11a62bd84688e67 0x1ab2235c4b908d5)) (q (w 0x161c26f44b9896a 0x40e25b810289bf 0x3d2085c15d0215 0x1d0c04d40f5847a) (w 0xb7616682dc8137 0x109225bc25f13c1 0xb2c21744258966 0x5460af8150885f))))) (q (q (q (q (w 0xd8a0a6c4bd0299 0x4c39443638956 0x12d625a89108967 0x532255c4ab0a0d) (w 0x28ac44a414d85aa 0xb5635e86cb0de6 0xf5a25ec04d0145 0x15c47843d785fa)) (q (w 0xc0463140579206 0x141e1d583fd0812 0xb8c44589af10dd 0x48c360872c8d5b) (w 0x9404a414f829e 0xea435e4095987a 0x3ec51683411366 0x143c66a4341823e))) (q (q (w 0x288c19d8a608753 0x1b060a981570092 0x1b5a394c55111ad 0x1cee44d88bf04de) (w 0xdc23a5c00b0979 0x1d363bc85470afe 0x1d664a28b6d142d 0x23123adc757187d)) (q (w 0x10ac214875d8622 0x22cc2a8824e8857 0x22f445c88b7116a 0x9140bb424f94f6) (w 0x23dc2e088f28ecf 0x3cc0668a9b15a6 0x285c2e08a648efb 0x1be449c89250bea)))) (q (q (q (w 0x156c1e6c985079a 0x1a6a2adc77d0ac2 0x1d6453240018002 0x17044f4469b928a) (w 0x25c4426883d0f7e 0x16042a346f99092 0x1a6e34d820a8eb3 0x1df646f843f1179)) (q (w 0x28ec0d280870e59 0x2a04022824504fa 0x30d23bfc41b0966 0x744ad47818876) (w 0x1e363fd87ff0fee 0xd4621f83511165 0x1ffc3f883a90ee1 0x1e5e24188cc8f27))) (q (q (w 0xc242d7803109ed 0xc6219843707b6 0x1e323d2c0450d81 0x1ffc3fe8735087e) (w 0x1ef60eb82008f1b 0x1a1e2878ad50d0d 0x1d143d9850f0325 0x112c48f86271236)) (q (w 0x26fa0c9c69b1286 0xa543cc46278eae 0x1a5a34dc69b0f83 0x1a5e28682cd052a) (w 0x1a5c08582cd0df1 0x6ba37cc53314b6 0x1be44b841bd837a 0x1be23f0ca770f52)))))))) (q (q (q (q (q (q (q (w 0xa040c989f31902 0x1f023f0c7a90fc2 0x1f843d4855b1462 0x281c343868a8ab7) (w 0x35c37d86f714f2 0x48c051836906da 0x1f041e6801481af 0x35e2ad87a901ae)) (q (w 0x28c49c836909d9 0x2a6c3d886c7052a 0x1ea42ad812301ae 0x1edc56187b281af) (w 0x4341a0455b852a 0x1a1e3d481590683 0x1a1c091808102b1 0x10743f080d70102))) (q (q (w 0x3341e68a9a81af 0x282c04084ed1272 0x29dc08d828102b2 0x1ea4167801d01ae) (w 0x1f041e640d78fc2 0x1ea404386af0d8e 0xd02343c7e102b2 0x1a1e3d486870246)) (q (w 0x82c49c83cd0199 0x564505808109da 0x1a1c53b811b0502 0x82e3f080d70f52) (w 0xa543db8baf0f4d 0x1eca1e6c7a90326 0x1a2c02b87b7150a 0xa543a98aaf0f5e)))) (q (q (q (w 0x1d8c1a6836d046e 0x28c15e81931286 0xf3434d87a903c2 0x49c34d40578f52) (w 0x15e3d48057079a 0x1eb43d985c11279 0x3643a287b10f6e 0x78c127878d1286)) (q (w 0x1ea41e682bd039a 0x36409283cc81b3 0x35c1058057048a 0x85c5c040578fc2) (w 0xcdc54185e518d2 0x35e21882470e86 0x1c9406cc0f50bc9 0x2d3a07ac247173e))) (q (q (w 0x35c0c9c2471682 0x15c32380d78c7e 0x2a0412286f880af 0x15c2868a5b0896) (w 0x93e3bf841c8417 0x35c4b880570416 0x13bc42440578c8e 0x1ddc3df884d108e)) (q (w 0x54c5cd815b059a 0x14ca105ca5b023e 0x82e02c820b14ee 0x1cac36586af0805) (w 0x1aec44a85c11456 0x16453b8a310d7a 0x1b1a1e6c20b083a 0xb3c00e8a771462))))) (q (q (q (q (w 0x82c1e6840380b2 0x129c1a8420b80ae 0x13b41ca8433130e 0x2240258079081a) (w 0x2e6c0ac815b019e 0x47c0c1859701ee 0x14cc11e81af037a 0x16453b827b04fa)) (q (w 0x211a067ca5b0876 0x33e0678351859a 0x7453b8a310f69 0x82c21f80cf059e) (w 0x286202bc05700b2 0x15c4b840cf82be 0x5e4541851480af 0x35c02b420b8862))) (q (q (w 0x2045c940578c8e 0xf361af853281af 0x129e52d815900ea 0x5643b0811b0681) (w 0xef441b80830e5a 0x143414a8697126e 0x20e166884314b6 0x14ca277ccd50eed)) (q (w 0x296c067815f0e36 0x210c287808309de 0x1a643df4083859a 0x124026815b0aaa) (w 0x1cb43d28a611452 0x112c498850d06be 0xb34421850f0106 0x18ac23a408394b6)))) (q (q (q (w 0x1c940298b9705a2 0x33e5cf82b9057a 0x39a041c1930105 0xd72277c2bb058a) (w 0x20442c3838f871e 0x1a5449b86af077a 0x14563cc87c10d76 0xb1c2aac08102cd)) (q (w 0x46c15c815902a6 0x28c428a8597848a 0x1aec1d480148a2b 0x16453b8a3101ae) (w 0x56167801d0a2a 0x16453b8a311365 0xea63bf843f0f52 0x20c167801d002a))) (q (q (w 0x165c363401580ae 0x211c00e84031462 0x15c00a82cd059e 0x15e12380ce802b) (w 0x20e27781dd01cd 0x25c202bc00b00ad 0xf740b34015802a 0x5640a980750096)) (q (w 0x39e0868152819f 0xaec15c824502e9 0x46c08686ca87bb 0x47608e8a608807) (w 0x13be0f182450579 0x283400d866f01c9 0x1fb42318a4d0292 0x197c45588af0f92)))))) (q (q (q (q (q (w 0x292423540e59282 0x10f41e480728a2b 0x195432786bf0cca 0x212a039c01b01be) (w 0x1ffa1e4c0151a22 0x544b882cf1462 0x204260443d8792 0x5643d488a700c6)) (q (w 0x29dc45d80591416 0x25c416787ff0efe 0x5447a843d0de6 0x1e0423043c98792) (w 0x13064a086ef137e 0x22ea2cbc05701e9 0xb3c24184c10842 0x4943ff87db119a))) (q (q (w 0x1bcc07d811b0222 0x561e48015087a 0xf2608d811f0de5 0x20e42628a050a6d) (w 0x54419744219262 0x26fc21f87a9112e 0x2ecc21082cd13a6 0x2244c041518016)) (q (w 0xedc3e389af0af2 0x25044a787690dc6 0x1f243ec82cd087e 0xcbe24187bf0fa6) (w 0x1e0c0a9815f019d 0x253c5d98899077e 0x20ec45582cd087e 0x165c0a88071065e)))) (q (q (q (w 0xd4c33641519462 0x20e441b87770622 0xb344218931108a 0x11c20c8144865f) (w 0xae412e80478bc2 0x190c16386330576 0x1bd44df862d08f6 0x2ecc518832f1286)) (q (w 0x54454987a90216 0x562085c0150b2e 0x135c0858575159a 0xb72085c0150b2e) (w 0x18520a2c2cd13ea 0x2bfc18f825d8452 0x15ec0f0808712c2 0xc7c0a2883a863f))) (q (q (w 0x2a4c08587a7052a 0xdd2085c01502a2 0x26bc184836b19a2 0x1b8c1db847b0aca) (w 0x15e44a0894f137e 0x1ff421f87690fd6 0x743fb87ef0fda 0x542cb84d70216)) (q (w 0xbf420389e28217 0x64c11c815187fe 0x2c0ac8a2f0112 0x16b44b987348113) (w 0x10cc11b8a6707b6 0x1ce421d8b430062 0x543b289bf0826 0x8e63fe87f7003a))))) (q (q (q (q (w 0x104c39c843b0061 0x745338765137e 0x16540f240318ffa 0x78401885470c7e) (w 0x1fdc00a82390af6 0x614023403189ae 0xb1c04182bb0c66 0x120c2b287b90c86)) (q (w 0x1fd400a803108f6 0x11e08580890fde 0x91c15e81e10325 0x5c42d74047808e) (w 0xc3c35f865502de 0x10a44d780e301be 0x1d4c329408987c2 0x1df4240810b9286))) (q (q (w 0x11e4e0804682df 0x2ae20b8ca5b12e1 0x1d6c467407780ee 0x26fc21f810a830b) (w 0xd7c530410b8eae 0xccc2e28cda83cb 0x109c0568c7f0b5e 0x23dc44a84cf07c2)) (q (w 0x11fc2ef88bd1212 0x2ebc35684dd08fa 0x250437189bf129e 0x2b63b28739124a) (w 0x2b6056843f02dd 0x25c20b7c3e1078d 0xb5211cc047079a 0xb560b3805914ee)))) (q (q (q (w 0x740a981590102 0xefc212430f859e 0x3cc53d80c1019a 0x281c03180810ab6) (w 0x1bdc0ac8a0b148e 0xb3c00e84c50dea 0x277c03186908183 0x282c0ac85611152)) (q (w 0x30424088bd184a 0xb3c00e830f1526 0x2fac167801d0752 0x5411c857b008e) (w 0x3361d4841c8183 0x30611c824f0181 0xaf42a682ed02ed 0x2b2079c4ef03c6))) (q (q (w 0x135c07980c117d6 0x8e42bd826d008e 0x321c53b430f802a 0x3cc060830f14c2) (w 0x5426b82390af6 0x190c06c4047808e 0x15ec0f1863f0e4a 0x11c0c98247057a)) (q (w 0x1a443c14047802a 0x56418880630102 0xea450588ab1132 0xb3400e883b0efe) (w 0x11c4628971059e 0x3060a88296808f 0x6040bb833f0bc9 0x87a06cc17902ea))))))) (q (q (q (q (q (q (w 0x5462bd822d0336 0xf74029800b0145 0xf72029cb0f072a 0x2642ac423999f6) (w 0xdb4051409986ce 0xc7e27780f3061f 0x3ce10480f303c9 0xf6c28689490b51)) (q (w 0x1efc23d89171526 0x133c2e089e9174e 0x2124422884d1086 0x826167801d059a) (w 0x2c051804d02b1 0x2a8c02c89e6865f 0xff41228a7704fe 0x11cc23a83730602))) (q (q (w 0xb52199c32f1416 0x56404083330282 0xe940298209065e 0x25c402382cf003a) (w 0x43c04c853285ab 0x11ec3df8c4d08ea 0x21342e08ba713d2 0x2661668a5b1092)) (q (w 0x25c2087c00b061d 0xb542ba831f0132 0x26602384d7002a 0xb3c00e877f0411) (w 0x8264b88099008e 0x8242ba80f317e9 0x135c02380150132 0xfa40de84348133)))) (q (q (q (w 0x114549843304fa 0xb3452d850d1262 0x11c079c9710876 0x25c20dec0990896) (w 0x26604c81bd019a 0x14ca0dec32f14b5 0x2d82104c1b1048a 0x11d434884970612)) (q (w 0x18c514804d0eee 0x6f40ac84a7019e 0x25cc16688410412 0x2644b88b0f14b6) (w 0x3ca067c015008e 0x33e02380cf0896 0x33c079c57b17d5 0x3da04cc0150132))) (q (q (w 0x82a067c339067a 0x11cc1fb80f581ea 0x11320dec0470132 0x3d415c83f70ea2) (w 0x6f40238099048e 0x6c40e98056837b 0x190c1238b5117ea 0x540238099037a)) (q (w 0x11e00a81bd01e6 0x2eba02bc11f02e1 0x26640c88950a66 0x46c0888a5b0c4d) (w 0xb3408540998132 0x26421f893103fe 0x232a04cc04703ca 0x15c04c410b830a))))) (q (q (q (q (w 0x10743474057808e 0x2174018409984ca 0x1c426289bd0132 0x13c08f811500ee) (w 0x15ec02380510092 0x26ca018c01500ae 0x107203bc81906fa 0x1de07d80770236)) (q (w 0x2b446589cd0309 0x1c4279409980ee 0x264530811b0222 0xc6023826d0062) (w 0x2b6023811f0959 0x9b405684330131 0x266018843b008e 0x33403884c10215))) (q (q (w 0x2f420087b5022a 0x3ec018843f0132 0x30fa018c057008e 0x1af444a8491059e) (w 0x49409386cb0d72 0x11c01881190246 0x10e41d382208063 0x13d405e830b078a)) (q (w 0x794530895303c6 0xf8438840579596 0x206435e88951366 0x1c4088862680e3) (w 0x1c626b8acb01f6 0x1df421f85911155 0x2b2c02b807700e2 0x135c01880150aea)))) (q (q (q (w 0x124427c4057808e 0x298435e88951366 0x15c08c81250d96 0x15d426b80471596) (w 0x1ee2018c0150062 0x1f643e487d30112 0x15e23e84830d5a 0x1bc364835b0a7d)) (q (w 0x37c039864f0cfe 0x5240a5848d01c6 0x1fbc3e588ab099e 0x205c46288cb118e) (w 0x1b8c32f805710e6 0x2c043b287391282 0x26fc4a7837f0ec6 0x18fc2bc80c080af))) (q (q (w 0xa4c147805700e3 0x250c3a284dd134e 0x47c08a841d0c86 0x22201bc0fb006e) (w 0x1bbc39c847d0206 0xf8435c84630dc6 0x10744a08765137e 0x1a9c35d89b30682)) (q (w 0x206453086bd0d6a 0x3ec00a80370dfe 0x5d201bc031008e 0xcfc565854505da) (w 0x5401b85750aba 0xde01884d7008e 0x46c20e895d134d 0xde02380370176)))))) (q (q (q (q (q (w 0x52437780b108c1 0x1fb44a080e50906 0x15e455886f0f92 0x47c08a841d00e2) (w 0x11c07d826d0f6a 0x10fc01880150c86 0xdc22484470896 0x107421980568063)) (q (w 0xc405e811b0222 0x10ec02380fb04da 0x1124223844b087e 0xa0413b4031806e) (w 0x27ac4d3817702e6 0x107421f89bf08f6 0x48c09281270f6a 0x1e0a018c0470062))) (q (q (w 0x15ec5a140378a0a 0x1c6090811c80af 0x2e042f2805717d5 0x2f41fd8a61009e) (w 0x91c5b58b9716f2 0x1c940188047002a 0x2ec05e85bc80af 0x1de0c9803080e7)) (q (w 0x1dc07981270415 0x54392805700e6 0x340202bc031008e 0x15d40288049009e) (w 0x15241d183708113 0x157c0ed82210b3e 0xc04545852f0452 0x98c4cd819b05fa)))) (q (q (q (w 0x1cc13d827f0b76 0x22406c80bb017a 0x1dc4a989730862 0x15c00a8575008e) (w 0x49406c40738062 0x254c07980890862 0xc402b807300ee 0x1faa018c015008e)) (q (w 0x1fbc2b287f9096a 0x15e5b184a0808f 0xe54039c04b02b1 0x226541897680ef) (w 0x88c11281c10f79 0x2b601384368133 0x25204ec0050139 0x24c1c74095800a))) (q (q (w 0xfd42de40b18b0e 0x17c415540cd8492 0x2c09380a281b3 0x37e1b2846e8147) (w 0x2982071c5890c7d 0x56423a83f3009a 0x30aa072c071052e 0x139c2cd4103852a)) (q (w 0x304c0bc410b89ca 0x37c4c7411989b2 0x91c08f8a2081bf 0x1bf438e411d8e5a) (w 0x5261e085ec8243 0x18345b38b370b71 0x61c1528a74830b 0x47c36341b1831a))))) (q (q (q (q (w 0x12d446741bd8236 0xdba0edc8ff1152 0x1a7446341ff8712 0x281c37481db08c2) (w 0x1b643fc42098032 0x1b62105c7ef0fd6 0x27242cc426587b6 0x107436c426d896a)) (q (w 0x216421788dc854b 0x10dc4a8832c859f 0xf5c33142d582b2 0xc3e00c84c68617) (w 0x1e0a18fc5cb0511 0x4243d3431d863a 0xf9a084c8bf119a 0xbf4250432f8202))) (q (q (w 0x994219433385f6 0x281c2f543399152 0x643b189bf0512 0x134c1c880568513) (w 0x4c42e74057903e 0x281c20283b90776 0x12ac5d789d31242 0x4c600c863b0ec6)) (q (w 0x641df86a312f5 0xc7623d831c8683 0x32221adc38d104d 0x6437343658a4e) (w 0x73e0e7861886cf 0xdae19681351389 0x12bc34685e90e5d 0x226a1b6c019077a)))) (q (q (q (w 0x10da1b7c0190c6a 0x2ce216ac2d506d6 0x1d542e1436b883e 0xdd614487ea86e7) (w 0x26fa1bec72911b1 0xef4464437f8032 0xd4c3d0438f9132 0x1c9413289908747)) (q (w 0xc844c6426591fe 0xe9e3218c06874b 0x235c47e8ba10f5d 0x644a086d9137a) (w 0x42600c81088753 0x11ec084847b0751 0xe442eb84a28213 0x32c21e3c81f09a6))) (q (q (w 0x20ac42943cd85f6 0xfa614a8bba87af 0x12821f9c0190989 0x32a17bc2f705f2) (w 0x32e499863b1242 0x91c62a42f98032 0x312c09043f7972e 0x641b941219432)) (q (w 0x2c042df89ce86e7 0xd4c3b1868d0db2 0xe8c54c8b1a87f7 0x2d3c056819287fb) (w 0x100600c8d10815b 0x23fa1fdc01907f5 0x4743da43398672 0x21c02a411d8836))))))))) (q (q (q (q (q (q (q (q (w 0xaec0398174880b 0x19ea039ccb51886 0x103c22d84a10606 0x57418580730666) (w 0x129409a814102b6 0x90c0eb880c80e7 0xae4621899682b7 0x122c66c44078916)) (q (w 0x4d40a084068833 0x147c0034407894a 0x10640eb82430652 0xf5a210c2bb0572) (w 0x5c21ebc89b0c2e 0x101e203801900e6 0xc0c09a81410841 0x101c252840f0942))) (q (q (w 0x1ce00c807302e2 0x12d401d80650165 0x291c4e4839b08be 0xd4c1df84c70dea) (w 0x645f7403b8032 0xf9c08084b480cb 0x111c22486ef0772 0x2ebc42e89d30db2)) (q (w 0xdd445340b38032 0x1f7c01d87708203 0x2ca1bac7f90fce 0x15bc3c587910f0e) (w 0x106c167810106ea 0xae2059c01907da 0x2ca080c2bb02b6 0x39c09585a708f6)))) (q (q (q (w 0x237a0adc4a500e6 0x9841f6815b09a2 0x129403980e708f6 0x42c33d415b8032) (w 0x15dc185815b0c8a 0x11c22382048217 0x11e3ff87f30416 0x11c098c2890261)) (q (w 0x15cc1dc83bb0dd2 0x169c5d789d30ec6 0x6423d83ed082e 0x56e0d483e2808f) (w 0x76c36c8447065d 0x23ac47f88011216 0x11c1dc83bb0dd2 0x169c4df89d30ec6))) (q (q (w 0x6423d83ed082e 0x4440ba83a0808f 0xfd42dd41db822a 0x25d44a382ad02ea) (w 0xa241a24205833e 0x8144178a6b0552 0x11ec13083ed0ea2 0x76c20c82c3057e)) (q (w 0xb0c2b88411040b 0x8bc0ad81db0832 0x1cc07385770216 0xc7445f410b894a) (w 0x8120edc0191132 0x76c117815b1356 0x233c45f80e7083a 0x15dc252847b0216))))) (q (q (q (q (w 0x1342085c01900e6 0x5c20adc0190166 0x265c5a341db81ce 0x8be00c82ce840b) (w 0x8be117831f0fd5 0x1294085807303b5 0x6ac5a740738032 0x13c08881748217)) (q (w 0x12720edc97d1936 0x1064080808d045a 0x15ec08680e70282 0x1fac20e828881cf) (w 0x40644d88a9114e 0x11a130c2a511ad 0xc0c07381010836 0x1c945b184a50942))) (q (q (w 0x1c94044847b00e6 0xea41eb404780e6 0xfdc4998a930203 0x5c2152c725021a) (w 0xf6c15282a98032 0xf5a152c7251322 0xf6c23d8a930212 0x11ec02382a48213)) (q (w 0x1cc3928b63094a 0x11c3228878808f 0xb3e36c88d6854b 0xc2e00c82a50195) (w 0xb5418ec24717c1 0x1c9402383330616 0xa9415484a500e6 0xa963228364808f)))) (q (q (q (w 0x1fbc20e8289117d 0x233c461847b01ce 0x73c4cc40e7919a 0x1d940ca8a070cb6) (w 0xfdc16688570ec6 0x11ec46680e71076 0x6446288cf16c6 0xd6c293825c81cf)) (q (w 0xe34322857b0b36 0x20b43d341cf8722 0x434549425d8032 0x37407081068513) (w 0x1bc01f814d0296 0x197c12e82890fde 0x21cc09581951282 0xfe00c82cd102e))) (q (q (w 0x17fc15b81f10b49 0xa9430a89770586 0x215c1238b9717c2 0xe440e7883b007e) (w 0x19142ea84a1071a 0x11c44c88c501ce 0x1294039872516c6 0x2e5c3a881da807f)) (q (w 0x4440bc40478216 0x376245841900e7 0xfb4059815b11bd 0x38632389648167) (w 0x191c31f84fb086d 0xfec46c40e7807e 0x26fc083c8df11ae 0x103c22d8289045e)))))) (q (q (q (q (q (w 0x11ec49980e70876 0x129401f833301c2 0x4840b840e78032 0x91c08581db0282) (w 0x129401f80e101ce 0xa2408040e78032 0x1b641de88f88203 0x24cc117810713a6)) (q (w 0x11c49981010032 0x39c5b1899107b6 0xfc252847b01c2 0x214c1658372808f) (w 0x235c1fe88d881c3 0x9ac54540e791be 0x4dc0eb86050a46 0xae415b8329132a))) (q (q (w 0x4062d885b501ba 0x76429181ed02f1 0xb0c15e820103c2 0x16d4080813b057e) (w 0x10cc080c4e307ea 0xa145fc410792ca 0x226c42987a30596 0xca44ca41218032)) (q (w 0x5360868404826f 0x8ac03184ed02f5 0x34073897500aa 0x5e416182ad0276) (w 0x92c090813701ba 0x17e430183930b76 0x41c21d8457089e 0x40464e84e3099a)))) (q (q (q (w 0x31a202ac47b12ca 0x15422681a70bf6 0x142a02ac9650202 0x3762c283290352) (w 0x265c0888175056d 0x406245841901cf 0xb0c2b585850505 0xc0c06e81010276)) (q (w 0x1545b185d50942 0x1294023803f03fe 0x1ce08a807280ab 0x305400c81db0195) (w 0xae206ec4a500aa 0x131446b407380e6 0xdf446f41078032 0xd4c29c84c50223))) (q (q (w 0x272457d86f5020e 0x6407d84610dda 0x10ec22b81210572 0x16d4039810b1886) (w 0x11c26680dd07b6 0x1ce23d803f094a 0x91c05381a304f1 0xafc54580cb01bb)) (q (w 0x11c25280730586 0x76a039c01900aa 0x45407340cb8216 0x183c31e829881cf) (w 0x148c21985b3030a 0x183c2d98432820f 0x80429181070546 0xae415d899703ba))))) (q (q (q (q (w 0x310c2ea830301ce 0x644e940e78196 0x322a090c4ed020f 0x8140068bd10c7a) (w 0x310c16185d505f2 0x39e18180e70276 0x1284073831d05f1 0x11c02a807316c6)) (q (w 0x14ec45f4047894a 0x231c464855100ab 0x11ec0238899119e 0x1f40164047807e) (w 0x4ac14480b302c2 0x1ce1f683a8805b 0x1cc03ec10d0a55 0x169c044802d07ae))) (q (q (w 0x4c4130402d8e4a 0x82c1b982650ae6 0x50407a87070212 0x11ec01681010276) (w 0x26441ed83f50b4e 0xe4c1c684a5007e 0x11c3928b630942 0xfc023864701c6)) (q (w 0xa245cb82d2805b 0xe1c32586670b7e 0x143c45f836d077a 0x232446688c50aa2) (w 0xb444c88cf118e 0x1c9401f84a508f6 0x7840ba402d808e 0x26f426288d880e7)))) (q (q (q (w 0x22600c894107f6 0x932059c1e10299 0x2cc0a089971432 0x2ce086807d0202) (w 0x22621d83ed0111 0x237a071c37f11ad 0x38c0448905095e 0x1b62044c3ed0876)) (q (w 0xef43af40e387da 0xb3c10580e311f2 0x224219833907b6 0xe4c0ff80b307da) (w 0x1c945b184a101c2 0x11ec252803f008e 0x1cc15e408985f2 0x91c24c81db0276))) (q (q (w 0xc7439280cd015a 0x1c94252802d0112 0x11ec02a402d808e 0x232446785511132) (w 0xb601f802d118e 0x25ba01fc019085d 0x2b7a023c3910712 0x11c25080558812)) (q (w 0x15042f24089805a 0x2ce15c82bd057e 0x2a2a070c08905f1 0x2d3c22d81a1047e) (w 0x15240f381e5015a 0x4ec4be40e38976 0xe2407180b30a82 0x15425083f70722))))))) (q (q (q (q (q (q (w 0xb402b8333094a 0x105422640b3848e 0x2cc07040e38812 0x29c4bb40898112) (w 0x25f409d8b508167 0x18fc056831d0a82 0x38c2508047094a 0xb4044805701c2)) (q (w 0x151425d80b280af 0x15425083910712 0xb404480570c7a 0x154251402d81c2) (w 0x15e00c814480ab 0xfb2044c0190ec9 0x1b422f40b38d02 0x1bd452389c90972))) (q (q (w 0x641a983bd136a 0x1b4165886280db 0x2cc31f887904d2 0xa2c51e87231266) (w 0x152036c47b10be 0x1b442f8933008e 0x1b64a6863480ab 0x122c310837112dd)) (q (w 0x2ce163849f12a6 0x402036c01900d9 0x217c49983ed00fa 0x1560168055058e) (w 0x562070c01914a1 0x1fc2073c1530aaa 0x235c46c878500d2 0x59a034c8bf0f9a)))) (q (q (q (w 0x2a2c32c40f580f6 0x25dc26d846c8203 0x25f402781e90252 0x3345cb87511936) (w 0x42631f88790386 0x229c3d183e906dd 0x326c027897c8253 0x2ac0908068809f)) (q (w 0x71c14e81630252 0x28e40068c690382 0x13c31582c1058a 0x42c08e87b514b6) (w 0xb423d841b12ca 0xe34181863f048e 0x42407184a30726 0x13c3da406980aa))) (q (q (w 0x16245cb84990ea2 0x91c20d80690e4a 0x1a602a81090c7e 0x33408c84fb052d) (w 0x1a4002800b07ea 0x1ed2034c0550c7e 0x113439283f50216 0x189430e8a1f172e)) (q (w 0x11b2055c2470836 0x25dc18381e9074a 0x25f4507804f0932 0x1a424f82c703b6) (w 0xb412380e30156 0x116c056406980aa 0x33616283ee8157 0x9ec14e80070325))))) (q (q (q (q (w 0xc0c02380ab047e 0x91c1e683c70946 0x1a401680cd01c6 0x1e4c3fd404780aa) (w 0x29403382070fee 0x8cc00f80230876 0x296c0358b4f015a 0x4d409c8977039a)) (q (w 0x76c4be80fb021a 0xb1c05980cb1936 0x1a40668973008e 0x7e00c802d00aa) (w 0xb0416280dd1515 0x1fc0858179009e 0x11e2e8844d07ea 0x1c9406680a704f5))) (q (q (w 0x7c03f8247008e 0x255200fc02d00aa 0x2bb4165801901fa 0x4c5b589f705d6) (w 0x16dc2df8009001e 0x174444882f105de 0xbc417782f70b6e 0x64213400f803e)) (q (w 0x7e00c84c88027 0x1182016c0190295 0x6422f40478032 0x19e00c842c80ab) (w 0xe6a034c01908c9 0x641ce406b8032 0x29600c839e80ff 0x311a055c0190629)))) (q (q (q (w 0x6438f40ad8032 0x32e00c894e8167 0x17a06ec0190925 0x64215405f8032) (w 0xc600c803081c7 0x269a00ac0190029 0x645c640fd8032 0x146c2b4808a8033)) (q (w 0x22e20881130c8a 0x22d2084c02704f9 0x152085c353084a 0x19142704113869a) (w 0x48623d8b1a8233 0x2aea094c4d50a59 0x15dc5be4131848a 0x15a42d041358c8a))) (q (q (w 0x4e62ed8bd6826f 0x4d632481fb0269 0x3c209dc10d1849 0x2c4fd40f1823e) (w 0x7c524807e828b 0x1004424414b877a 0x56e5858158829b 0x58653b8a311475)) (q (w 0x120402a416380b2 0x5ee4058b4282e3 0x11320c2c977029d 0x30ec034419387b6) (w 0xb0c09841958b5e 0x1a4c57f800c8263 0x7cc23c41c783c2 0x326c0d381a3096e)))))) (q (q (q (q (q (w 0x7d20e7cb4f16a2 0x12f40bb41d9804a 0x14c0f982bd048a 0xa7c13d40538246) (w 0x7960d3850a83b7 0x1820f4c1a50e25 0x170459841ed86a6 0x46c0c2827c83e3)) (q (w 0x7fe1f08068830b 0x12d2103c2c50575 0x163a105c7210dde 0x1c02115c51b0aee) (w 0xfe208bc6d7022e 0x2f4a117c5db1246 0x323426c42338b1e 0x149c527857712d2))) (q (q (w 0xc3c23d8be2847f 0x20dc16e86b1137a 0x10441db889b0452 0x8ec2b481350986) (w 0x2f5c2ee8641047e 0x208208cc1190502 0x3400385670636 0x4d43248a8b0022)) (q (w 0x13a42ee8119157a 0x146c2bb858f047e 0x363208bd70272 0x3f2041c11f0105) (w 0x190461041198502 0x4e61f08066826b 0x144a11fc28100ad 0x4dc00781c316c6)))) (q (q (q (w 0x15a43988bdb192e 0x174464185250476 0x22744368641149e 0x10cc44b4137854a) (w 0x8ea0e1c3db07c2 0x1834318829b058a 0x19040e18ccf0b7e 0x18bc2928a008387)) (q (w 0x9ea126c6410c12 0x16fc2d58237047e 0x1ce40e18899049a 0x20dc26782cd0112) (w 0x21b42ba857b1142 0x2294152889f113a 0x4de320863f026e 0x20da0e1c6410c45))) (q (q (w 0x8a41e9405780ae 0x8ec16280570af6 0x15e43682a50386 0x8ec2b487e3026d) (w 0x227443682a50386 0x15c14086110a4a 0xb1409a800d0c82 0x4d415281c30476)) (q (w 0x15e165885e801b 0x289202fc48900bd 0x107442f41358dc6 0x1ae085806a826f) (w 0x192085cb3d15d1 0x97c521406586a6 0x8ee4b1885e8387 0x8fe0c485dd0929))))) (q (q (q (q (w 0xb64551855d10f5 0xd4c085424d8786 0xe8408d80968217 0xd8204bc221028a) (w 0x1cfa0a2c2c3057e 0x161400a425d9846 0x22dc35083d084c3 0x16fc1ed83e10cc2)) (q (w 0x133c39c85ab0b5e 0x232420e88f90112 0x135c0938051078a 0x25f436382371202) (w 0x69c4788a4b056e 0x6944448239037a 0x14410b863e80a3 0x190400a88d880a3))) (q (q (w 0x560d381a500a2 0x5416082c50ba5 0x97c13d40158336 0x66c4728a8d0ba6) (w 0x22608c827a80a3 0x69415781bd083a 0x12241f081ec84cb 0x14c45188c90622)) (q (w 0x56450588b700c6 0x23e442f841d0efe 0x2d4448084d70eb2 0x7cc16187d704ca) (w 0x694444805103fa 0x5448281a711e2 0x6944448238802b 0x6f409b4015802a)))) (q (q (q (w 0x4da00ac1a5002a 0x320450a40519462 0x7e40f9821d00a7 0x97c02880150ba6) (w 0x5402985f0837b 0xd4c08b405380a2 0x6f40b68052822f 0x5413e8015083a)) (q (w 0xd4c267819480a7 0x228c47880fb11f2 0x137c4e381590dbe 0x8dc12286c7011a) (w 0xe5446483e100a2 0x24043bf88b700a6 0x5413f8015169e 0xacc29586c680a7))) (q (q (w 0x14c13f8051048a 0x5642f8015083a 0x1462c28133138d 0x2c0928b490755) (w 0xb1c08682ba8017 0x5b60f383ce80a7 0x65627484e70c6d 0x12fc0dec2291019)) (q (w 0x1c520a8c23d02a2 0x5bc44b41ed8b02 0x226445288a1113e 0x4e618881388453) (w 0x25e211cc1df0ef1 0xb346774265822a 0x2892134c50d0a42 0x102c1ff426b859a)))))))) (q (q (q (q (q (q (q (w 0x13b452988d884f3 0x29d415084588507 0xa260f18758850b 0xa5e0dd8aa30401) (w 0x1efa115c22b1111 0xa6607d810d13a2 0xa7615c82451965 0xa7409182991075)) (q (w 0x16402282691072 0x211c55987768547 0x2724006815f0dea 0x11c21d853504d2) (w 0x61441c83e10532 0x14cc3df8ac90906 0x47c08d810d1076 0x3641b80fb0246))) (q (q (w 0x20dc42482a3053a 0x76c018884a853b 0x5640478b17048a 0x21040ad80590066) (w 0xb041628c0d058e 0x20e4134829882b7 0x3441d8a8100b2 0xa740ad8123055e)) (q (w 0x3641e8849106e 0x23c58b81cf06bd 0x56e006883702b2 0x31ac2bf854312f9) (w 0x6ac01381a10e4a 0x201458b8b4f04f6 0x48c08f811b05a2 0x341238a8102b6)))) (q (q (q (w 0xd34520400d906e 0x15fc1da852104d2 0x6ac01380590e4a 0x2d3c4bb8a8105a2) (w 0xa0416f415b848e 0xa66418827b039f 0x21142bf8ac10a8d 0x8dc15985af099e)) (q (w 0x248439c87530532 0x11c37886eb1392 0x122404e883907c2 0x135c4218849109a) (w 0x2c5c08687bf02b6 0x46c41d811f100a 0x7441880fb0246 0xd0c0e48034813b))) (q (q (w 0x142401483b500b2 0xac19386cd0356 0x2c5c04e81570b06 0x20c408f811b100a) (w 0x3202014c01d106a 0x76c42580310346 0xaf40f980110a42 0x2c5c1ee8245096e)) (q (w 0x21045d98159011e 0x340148831106a 0xb2c00e8831106e 0x102008c2cd001b) (w 0xb2c00e885301de 0x7a436f40298022 0x282c0f480388057 0x4400e80930b0e))))) (q (q (q (q (w 0x69401c40358052 0xa4436811b06ba 0x56401a801d0022 0x7440084041803a) (w 0x204408d824504fe 0x7401a8041011a 0x2042020c0290022 0x23e046821b1902)) (q (w 0x9fc11b825d0451 0x46c40881a5169e 0xa0404781590246 0x1042c0858508a6) (w 0x4400e877f10da 0x7451880350052 0x51c20e40118022 0x19d45ec40118022))) (q (q (w 0x44044401d835e 0xc8c6094029848e 0x1065458a1c806b 0x91c5a881f3052e) (w 0x2daa047c25f0376 0x2760ba817905de 0x9ec13f808f1935 0xa7c13e408f848e)) (q (w 0x8020e8c1a102b7 0x3442f40418082 0x7a608f8402801b 0x42100c00506bd) (w 0x1a0c008421b8996 0x18603080108453 0x37a12ec6910021 0xbec1d240df94aa)))) (q (q (q (w 0x43e091810e8533 0x98211fc641047d 0x163c63a42618af6 0xa8e3ba8010853b) (w 0x1072152c5530021 0x62412642a98ada 0xab63348010849b 0x71a03bc11f00ed)) (q (w 0x17f411741c7823e 0x78c2c08220845f 0xc62f380308443 0x22a14cc2ff0531) (w 0x614360408b8312 0x626321824c830b 0x53a126c1270e95 0x21c0e3414f8236))) (q (q (w 0xafe16686b2838f 0xea117c5d1045d 0xb04545403b80ca 0x3c3174065858a) (w 0xb1e27484e711ce 0x1ac03f875d1155 0x26d41de86f5148e 0xfd412585bc80d7)) (q (w 0x235c088810a8497 0x33ca085c8bf1136 0x44646c88dd123a 0xb3e1bb81fd17b5) (w 0xb4e53e8ce10149 0x4a0dec22d0379 0x1c2c52f422d8622 0x281411642d580fe)))))) (q (q (q (q (q (w 0xeec0d642d9934a 0x24fa00fc3f3003e 0xd612483f5006a 0x10720d6c01110bd) (w 0x2f9425a4249808a 0xc44267870285bb 0xbee2e88b6685ef 0xda183c41d1449)) (q (w 0xdfc065876f0906 0xa5614a8794806f 0xc2e1bc83810a71 0xbec20f825f0201) (w 0x40632083770e4e 0x97e03c81fd0a95 0x9f2080c2cf0201 0xe5c0d642cf8542))) (q (q (w 0x2be0578000835b 0x10fc00942fb84a2 0x9fc0e48a8c862b 0x11b418dc4e504fa) (w 0x2f4047431d84fa 0x2f61238b6b05a2 0x122a168c675086d 0xbf419e84350586)) (q (w 0x63c0de8a71065a 0x66c0d2827b047a 0xb0e175845304fa 0x62c47480310689) (w 0x69413d823d0586 0xb0e21b827d0336 0x4f409f8c591561 0x103421a83ff022a)))) (q (q (q (w 0x3dc0d084330f6a 0xb0c2ec82d101f2 0x91c13e8a770836 0x46c24740f984f6) (w 0xa6c07e841d048a 0x5843df41158502 0x1f14166841d0cfa 0xecc3e3413d90be)) (q (w 0x11c403c8516827f 0x1efc14d81c682c3 0x75c04681548343 0xa7c143811502fe) (w 0x107433e87bf0536 0x190431e87c5059a 0x46409e4115827a 0x19f40d0811482ab))) (q (q (w 0x18f43e882cd083a 0x71a08ac155027a 0xc31e81e904a6 0xb3420e87bf03c2) (w 0x10cc042413d8fa2 0x4f609e885e82ab 0x45414081ef08cd 0x4cc0d482028343)) (q (w 0xedc1de813e8267 0x9f4233413f8c7a 0x10e20f7c1150502 0x552143c3f512da) (w 0x19f20aac43b087e 0x68407e841d1502 0x68609e86cb08a2 0x1efc359824f0cf9))))) (q (q (q (q (w 0x143c1de81ef057e 0x93e3e381150fb6 0x3f433e805901f1 0x1f4c12787d703de) (w 0x6846218027064a 0x14740428155086e 0x10ec08a87db087e 0x2a8c24740f98f9a)) (q (w 0x69401c815882ab 0x68631e8039811a 0x91464082970579 0x11b40d086cb03d2) (w 0xb3420e87bf08a6 0x4543e287d10cfa 0x114c33e41ef827a 0x7bc16680590f7e))) (q (q (w 0x3f40f7c13d0f8a 0x4f43e28452849f 0x454127828108ce 0x190c00f87dc857f) (w 0x4fc00e87d70f8e 0x9ac06589bd076e 0x7bc07c863d0f86 0x75413e8bad0212)) (q (w 0xc640f586570f7e 0xa5409e8a770d96 0x119c14082bf0fa2 0xa3c3dd87cf0526) (w 0x93c3e681150fb6 0xcec53b86ca803b 0x74127828108ce 0x15200ec13d022a)))) (q (q (q (w 0x18e446a401f9396 0x1e6c081884a81f3 0x16140f241038f7e 0x1d4c561884a822b) (w 0x15442389c90a36 0x1efc1a9848906ce 0xe42c6413d908a 0x259209fc585034e)) (q (w 0xb2c20e893301de 0x69c5a784d883ab 0x87c211809a83cb 0x9f436f81e3011a) (w 0x10742c281a703ca 0x2ca0f2c2f103aa 0x123c0e682670326 0x1074027811f16a2))) (q (q (w 0x2ce0088353048e 0x2cc402811b0409 0x134c4228b4f0356 0x7943df88490912) (w 0x184c20e82f1099a 0x2f2059c1d5059a 0xb3442482471502 0x32612480c88327)) (q (w 0x88c4ff825706b1 0x424028802507b2 0x1ccc27280c90b1a 0x64c2c281a7022a) (w 0x107422e81d50166 0x4fa028c011072e 0x2ce00883970192 0x140c18e86050c7d))))))) (q (q (w 0xd9c42340c980b2 0x4562be8577108a 0x211c4c587a90205 0x4f41b3829d0466) (w 0x4542d38397108a 0x1efc244883907c2 0x46c0aa41038c26 0x40c0aac0f1100a)) (w 0x16406481ab04ea 0x122441c83e1022a 0x107402880b30f7e 0x32600882cd0c26)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163424407602926079720237907974),(3,1026919682631073927),(5,1053962723153789075),(6,95662746484766),(7,1094496220117393614),(8,639039),(9,1540279456911474758),(10,131953677688944),(12,3579082731499056414794),(14,17248256028),(15,1589821252104241226),(20,16308953166),(21,8670793969593236963391),(22,1288063580369010702),(24,1035928528602734689),(25,1040456870597681324),(26,8966171580347039801491),(27,65894057930196371574030398),(28,1071957328373473415),(29,2170458015767001613514229202255889),(31,991287),(32,8965928365623847772328),(33,1670904189352304732),(34,118209916428351),(35,1558296054712647706),(39,133603280740491),(40,8523098392322810535999),(41,139099630723229),(42,1558296054712647754),(43,55),(44,12416393279),(45,2744376),(47,126039482614154373561032730),(48,27808651527893742229381134),(50,139103456174248),(51,1540278906820018198),(52,1558295504352788506),(53,4746653365566915038551038489124878),(54,74962256181087482048905278),(56,8080642278820653785222),(57,873794546454118534),(59,120409141010571),(60,1135011021960085660),(62,96217939026055),(63,1504246261309030414),(65,9335079422628663124107),(66,17248731222),(68,12282380350),(69,75264561580636857687212205),(71,16308953242),(74,1089990971020664967),(75,4827723575604679431019568661921926),(76,71939498815632946306007182),(77,1022418831984132266),(78,8965941872572694085766),(79,6457130633154515746879),(81,1089991520709853323),(82,1504245711217672206),(83,1121521114201645228),(84,77682634576291403742503087),(85,12322888955985366491143),(86,1504253408134668358),(87,163424407602926079720573452294),(88,7637740263871517638790),(89,8523413676186657873983),(90,6530935627146532716696),(91,134700644655253),(94,1094498968896454839),(96,73148498570861901555843206),(100,4685796232025650328750504937218111),(101,53332220182590),(102,1139544312159592621),(103,905332938857717908),(104,1094495120404332698),(105,10671570959),(107,96217938993297),(108,74960226922158432969752718),(110,4612194984014454964241),(111,1053963273782313099),(112,414381199000584218),(113,846820508149126327687409426454),(114,569518917071996022524854132870),(115,788217356434489496),(119,141299459285046),(120,129204562944139),(121,16980517039),(122,5940567749847336214663),(124,1035911484024758359),(126,507960),(128,1139547611231650008),(129,2609501646690149602129261449690917206581960750),(130,163418362162067680691423887366),(131,53332488618046),(132,109413756493959),(133,623994323983066660770618523690),(135,8929282597998740889739),(136,113648177709826068980858976),(137,1558357077675171922),(138,4848067876163784330646391941095470),(139,393699693058132000575842869327),(140,1515582),(142,8966085994358712189062),(144,1711489362825191531),(148,1080992019110355112),(150,136901480038553),(152,824253850974396563),(153,74962256325246109491781767),(154,2809918),(155,158),(156,103367400792108542871592982),(157,10671595665),(158,318543013889043106206443305157201284948014),(159,69823804974949733793915039),(161,121508719665298),(162,71939498833645145792250013),(164,4612194984015327518737),(165,4169401058206027399182),(166,16241770610),(167,73147945010887312012468379),(168,72846193171336169176514726),(170,5111749107858072057344506649952302),(173,136901479964838),(176,9298217455280857514138),(177,7158160955549053820991),(178,5192923331157036152180845588152492),(180,80273610948643),(182,129205234032779),(183,111829881547431942942285874),(184,12765709902292852555850),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,1035928531555958927),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(194,968375087236636827),(196,1139543209292505262),(199,1026919682631073959),(201,68312352412897085727064127),(202,139103590645948),(203,9187311815254539993232),(204,10846928735012546469894),(208,1157525721293512839),(214,207),(215,1035923583082487942),(216,1153058409173926040),(218,120410617757855),(222,8892357563211104788655),(225,1153058409375310005),(227,8781677098768578896011),(231,2621625),(232,136901479964807),(233,1094495120404078731),(234,15503638591),(236,8671014676761773465735),(237,136901480038569),(244,87421577379868),(246,129207784521903),(248,113643639274792352479641625),(250,1058473471284658342),(251,76473376688251951876759690),(255,12765664862997775466522),(256,126456119541907),(257,614090803816416128956676489358),(259,139099832139930),(260,8458388799046729633446774136520730),(261,13392818133256905547802),(265,5192923331157036152180845588152497),(269,32342344752903832729763857),(272,129204428857486),(276,32342344752903832729690126),(277,136904701403248),(278,12618036865563303231567),(279,5132066197918740406717715165331656),(280,1117024664621465815),(281,71939646596776410226475208),(284,1090000867967975597),(285,14362787926),(287,9335174029561348718773),(292,14429921343),(293,133605831139475),(294,1089991520709369995),(297,12148097178),(298,9150404814659709632569),(301,116560246309013),(302,3579064705553996587022),(303,623992812530572170370481471644),(304,9150661521487938240609),(306,8412539549813128274059),(308,963865987970179135),(309,3506223),(310,37783101309053563839307802),(311,981897975645864011),(312,7896030713548224118870),(313,517967838720802866),(316,1103514964244193426),(321,131955220938833),(322,1153058409174188215),(323,1094501717473943699),(324,129758144512175),(325,128655075131455),(326,136351858401343),(328,132505513877590),(331,8412548558112096051354),(332,118210990121095),(337,287236849679589296934451019839),(338,32342344757422827801550862),(339,136351858475160),(340,788221754413727807),(342,2332742054721546701964535277076506),(355,77380587539281740079677554),(359,136901479940249),(361,264948790447315183715521740814),(362,299615645461855750389538013198),(363,1094500068475199642),(364,34155954870290006558785615),(366,3948017612972643303450),(377,14499591248083033849922),(379,886401642377635721902182555727),(380,1491118),(381,289697918461280687942646448134),(387,3506334),(389,1630361895557537869),(391,193520556802128),(393,136351656902713),(394,12618117935304398225478),(395,120408268595335),(397,128105386967206),(405,963883583378350214),(408,120408470012063),(411,9003105614084372316335),(413,101167351849095),(415,1139543212648317098),(416,29319845682382777547440145),(419,1089971177127100555),(420,1035926881885814886),(423,8781677118012179726471),(424,131953073193023),(433,34760196396652087829258262),(437,77380440032895240448442568),(445,23879015370797896071069710),(447,53332488683582),(449,1089998668676251814),(450,126941195970631135958482956),(453,139104530219189),(455,8855419053355559501905),(458,120409141100703),(460,26599578134329822517215302),(464,71938244396500788295458962),(465,109412398870107956041179215),(467,16980517095),(469,8634062630277010899082),(470,100065222320144),(471,1139541563380875437),(472,9298276039463032774834),(481,1153060608666968245),(484,1116980129165262968),(485,1089990971021115538),(490,5192923329948147162995174566756507),(492,8781690634856899731625),(495,1139544311555612853),(498,1076462027915272367),(505,193520556802136),(511,1089990970819895442),(521,3449191),(523,136351656443966),(526,1294399),(553,873799495061987466),(564,1085463728873529489),(565,12322888959833724805134),(568,129204563075226),(571,1058466873409683595),(572,810743601982406719),(583,1135006074090520730),(586,77380587606847830393061548),(588,100617260753031),(589,1058466322915647630),(596,3383358),(600,522480784197009458),(601,1597526),(602,12765628834750780792858),(619,16242229475),(620,16242262243),(631,1058446529491320979),(634,8670987648019868278922),(639,133056142303399),(643,599233709255209296722970951818),(646,95667712679960),(648,126456051843135),(649,76473745663672971553325268),(650,13023865234634687766542),(651,129205234163866),(652,7302553858654636807934968194465862),(656,11677728831),(660,3539006),(661,96217939001479),(664,1117024664621220008),(665,783706608773414975),(667,6937183316949163745137512682283054),(710,71939609680763667063554182),(711,130857454854339),(713,1103507265045233832),(718,8634098644228005576842),(721,13208332681419566997542),(742,34760011924706101771681818),(748,126455515504777),(753,1135041812513849524),(759,9445872506201146220732),(760,833262149740863630),(761,284758551601733291994249576486),(763,8781708649255677567146),(771,9187455948034801893520),(806,14499438098204019736582),(808,14499591230488700059682),(814,8486470663288825249975),(821,819754099772031039),(824,3547417),(825,1117010919316668568),(827,3547421),(828,3383583),(830,100066027626524),(834,14942313105852063088706),(847,116009886498963),(848,1076478522535829638),(850,1139543212648366256),(851,80273610948675),(855,788217355763310608),(859,130854098821183),(861,1035908187906162790),(862,1089951383434608754),(865,100065357193279),(866,1053959970750283865),(870,8523269561548874596490),(873,3481935),(874,3514703),(877,3383639),(879,129204361674894),(881,3514711),(884,3416411),(887,3514715),(889,1116972981198831736),(895,1053922586415644778),(897,13208413754460270772294),(898,1094495120403980427),(899,12215124031),(902,3481959),(908,3383659),(913,119858981978175),(914,15705358563),(918,968374535870070918),(921,1044962122311065775),(923,13651153631026661179442),(924,3449203),(925,4422075359652815110169665919967246),(928,138550679928895),(929,16040878255),(931,7932924197847889485967),(932,133053121708095),(934,599234314308468964192217809034),(935,136355885244595),(939,138553096110173),(947,873798945037435014),(949,1058442130840871051),(956,1090000867967975594),(959,968374536943951935),(964,788223404620783751),(971,9150566911255912357917),(972,684627416971264024),(976,13356005721448725102666),(978,968374535937318975),(980,136353804386393),(1026,783706608773414958),(1030,1026919683100868776),(1031,76473745672675772358877330),(1032,927821796849270862),(1034,963869287847886934),(1036,981864992377716826),(1047,1135006073687965820),(1071,62),(1084,17181843631),(1098,1134987379708313724),(1158,12322934001327489499206),(1164,3383655),(1168,3547457),(1174,1157562009069740198),(1177,12215238719),(1189,36574175471422335722242073),(1193,17181794479),(1199,1058466873409683663),(1202,17181761711),(1211,16308961463),(1225,2028466290842674116885172300431366),(1230,14430118089),(1231,9335174029561080512725),(1232,599233709292125307270466224332),(1234,1585329197751664719),(1236,1153060609203740843),(1239,12618090910408166268998),(1240,139100167577754),(1241,963850593868234838),(1243,76168193357941247314985006),(1251,1040432130981970062),(1252,3383643),(1253,2892123),(1256,34760196392146838866862106),(1258,80273610948704),(1260,118211594215559),(1272,3449175),(1275,819735405792378934),(1276,133602945056915),(1278,74962256325246109491724454),(1279,127005875388591),(1280,9335079443522806939842),(1281,1117010367546597430),(1283,3416445),(1287,140754468774076),(1288,3407934),(1292,10738720915),(1298,3506238),(1299,14698143886),(1302,87421577379930),(1303,96217939001483),(1304,11745353867),(1305,1761475),(1309,7158165463547801387146),(1310,12214599743),(1311,1139547611231699122),(1312,29319808829433625991946266),(1315,3383631),(1322,990912328639307915),(1326,130857387450534),(1328,968374534997622918),(1332,828762948696924295),(1339,12349530259),(1342,13355924648408021327914),(1343,1071985917487980717),(1344,968374537145278527),(1347,6789226073523697532974),(1349,124806650757288),(1350,1026921332368310440),(1352,3383667),(1353,87421711761561),(1354,7933032288086968565895),(1355,8929151952371149840465),(1359,15200662114420902264888),(1361,12416622746),(1364,1058452577677869231),(1372,1085463728873414798),(1375,100617260572735),(1382,1071985919098216587),(1384,8412544060559849742471),(1392,7933032294136094507143),(1405,3481963),(1408,3416427),(1415,14698438810),(1419,932332543839166510),(1420,1058466323049865370),(1423,1026942225505468625),(1427,118211594543239),(1441,1035928531555958918),(1447,16308953254),(1448,133602945089690),(1453,977398780709625990),(1454,133605361385687),(1465,4612122917624525439038),(1466,3579064711052628934726),(1469,120409141166239),(1472,16443154602),(1477,1071971074416271499),(1479,3579082731499056414746),(1483,134156727894199),(1498,16712081646),(1522,2842686),(1529,133602676686911),(1540,77380587606847830393323724),(1542,810743601982406702),(1559,120960977551519),(1588,133603012305062),(1589,9334903783343110029358),(1590,17181794535),(1600,12282282131),(1626,133605160050835),(1630,133602072543379),(1633,1089990971155439762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5b40f385f71519 0x68c0d58a8701e2 0x4242c640f19082 0x42600883970a16) (w 0x2afc17e825b019d 0x4f408182330a02 0x454064810901e2 0x441cb883907c2)) (q (w 0x14405987bf0912 0x20f2064c2cd083a 0xb343df8489054a 0x21142be80f08207) (w 0x18c3a387770206 0x29dc13e81ab0e5a 0x107405980c90492 0x13fc1e540c9859a))) (q (q (w 0x3c61248a7704fa 0x1cf453f86ef0225 0x8dc54385af02da 0x9f413d80330356) (w 0x9d40aa41038afa 0x426166841d0356 0x212c2a78239014d 0x1540f8861b069a)) (q (w 0x2a4437787450ea6 0x9fc11b85af0e7a 0xa0402c879b0212 0x122427184cd0206) (w 0x20e41f084d90f7e 0x10742d380c901e2 0x144166845d0c26 0x3204046817881e3)))) (q (q (q (w 0x3c40d3876b0dbe 0x169c20e80c909b2 0x2182028c1d500a2 0xeb44a984810076) (w 0x201c427815d147a 0x1c1c499803b81de 0x4ac165841d0022 0x136405940c980a2)) (q (w 0x1b7c04681768167 0x3c623884ef0ed6 0x4340788b4f0165 0x40e2c281a714ba) (w 0x35406d83550209 0xf841b18019171e 0x60c0ee82648033 0x92453b80330d9a))) (q (q (w 0x1484134801881b7 0x51c008808f1092 0x1e6c40188330256 0xb3441c810d1526) (w 0x20d442080db020b 0x144166841d0206 0x40c29040db8192 0x14406480db0902)) (q (w 0x14541874051883a 0x3260088481077e 0x63a06dc10d145d 0x76c14d82150262) (w 0x91453b8c810f52 0x22b446d88d30e76 0x23403189d511ae 0x6622080188207))))) (q (q (q (q (w 0x1e3c3b687730ef6 0x10740a380110192 0xa4445b40c98902 0x4ac24080c900d6) (w 0x18c09d8a930efe 0x23c26b84f502b2 0x107402880db021a 0x40c008839708ba)) (q (w 0x23c0ac84d709ea 0x36c3bf8011072e 0x434549845d00a2 0x27c15e406b883a) (w 0x4401d8706813f 0xee20e812b0596 0x120400c808f11e5 0x10740a3801111aa))) (q (q (w 0x144411887f1166 0x1dfc0358a930f5a 0x1074095810d0076 0x34c030401980a2) (w 0x104c1d185188077 0x1b3c36887171602 0x110c22280a50d0a 0x133c0ac811700c6)) (q (w 0xf8401d8485090e 0x107400883530622 0x9fc0d282a880c3 0x1cf4377805480d7) (w 0x1bfc0b783e106a6 0x91435d89b30d7a 0x8540ac40c9846e 0x123c551827701a7)))) (q (q (q (w 0x135c27a80c9057a 0x441cb845d011e 0x1aa06dc41d0efe 0x5e45a784f50192) (w 0x117406d811b0552 0x640288011072e 0x1224309841d0efe 0x1aac1f082088193)) (q (w 0x9b416f88b511f6 0x15ec13e80150502 0x3ec03582b3044a 0x1dfc008839708ba) (w 0xac0d28b4f0912 0x184c20e80c9011a 0x1074064808d02b2 0x11743ab803a8193))) (q (q (w 0xf841888613083a 0x13d43ea801106a6 0x117404784d70fb2 0x1dfc3e48a31072e) (w 0x36e00887d3083a 0x16bc01e85c9015d 0x29453e80670b52 0x1b4c57d89f10e72)) (q (w 0x133c03486ed0dd6 0x1f643ea83e106a6 0x6940468b4f0056 0x36c07d81e9002e) (w 0x1eec3e187c90622 0x1dfc51880c90fa6 0x144165841d0022 0x21e443140af8032)))))) (q (q (q (q (q (w 0x3ec4a9886104da 0x107416580ef0022 0x64057867d0912 0x1b0c10c8cbc8193) (w 0xb2c07781590c7e 0x8a442c40db883a 0x5640318081075a 0x36c26b84f510c2)) (q (w 0x441cb845d0192 0x19f420e82cb00a2 0x10745188019015e 0x4bc07480668033) (w 0x1bc4375867713e2 0x2be1f085cd008e 0x55c08f833b1009 0xbe420e8a1902a6))) (q (q (w 0x32600c82cd00b2 0xf6c1f0865d1071 0x1fa06dc011072e 0x264c0ac830d00c6) (w 0x11c02a80fb01fe 0x2ac30c85c701b6 0x1bdc52389c9140e 0x1ddc1df830f0dea)) (q (w 0x2124064815f0a42 0x1074008805912ee 0x20fc028884305f2 0xb343df84891006) (w 0x5b4422407f8032 0x60c41c82c90be6 0x6440d788050182 0x80419d8237047a)))) (q (q (q (w 0x56406d827b04fa 0x441cb841d08ba 0x169c166884305f2 0x12c12f816c8157) (w 0x32407a88048193 0xec030834d108a 0x92441c831107c2 0x5640a980ab02f6)) (q (w 0x442d384d70402 0x14442182f9083a 0x12243098833107e 0xb343df807f0f36) (w 0x23c424403b8032 0xec030c2cd05f2 0x1c242d1403b8032 0x2a0402f81911072))) (q (q (w 0x64c5f98b4f099a 0x210c008845d1092 0xec07d87bf00a2 0xb3400c82f9083a) (w 0x4418880ae80bf 0x20e412481848157 0xec07d805f0156 0x1efc244807f0f36)) (q (w 0xb3442182f9083a 0x56201dc01900a2 0x20e410080c1012a 0xb3417c8011072e) (w 0x148202fc0610b4e 0x106c08280190902 0xbe401d810d00be 0x107422e80510032))))) (q (q (q (q (w 0x235c16e889a8033 0xa0402d846a8077 0x1dfc53b88f31172 0x217c16588650166) (w 0x20445286bd152e 0x18c049808d010e 0x10740a6847102b2 0x23404386bc80a3)) (q (w 0x1fe122815900c3 0xb34165884910ca 0x1a028c41d00a2 0x84c16781d1016a) (w 0x24240158157043a 0x8f400c81a50342 0x219446586bd00c2 0x48c086811f1092))) (q (q (w 0xabc20e82cd0596 0x162c47380bb0566 0x1ac432409580a2 0x14416682cb1092) (w 0xc446d4051812a 0x5645da808d120e 0x21942bd84710166 0x144480841d0596)) (q (w 0x82a04ac2cd1092 0x153c29e80ab88f6 0x98c1e183530c66 0x26447d81cd0562) (w 0x684484802b044a 0x1af400c81a514d2 0x47c08d88cb00c2 0x15ec04a80fb0246)))) (q (q (q (w 0xb34165884910ca 0x240420e801111ce 0x6940a8406180a2 0xb34165884910ca) (w 0x47c08d82b30d7a 0x144480841d11ce 0x1fc20e405180c2 0x1463a4805100c2)) (q (w 0x14602882cd1091 0x14416d40618a52 0x56a028c0611242 0x2e0454681650336) (w 0x7d2030c495056e 0x11d203fc1c50372 0x2563d0834d0242 0x2be17882ed03d9))) (q (q (w 0x14205ac4e90b25 0x163c44040bb8b7a 0x244474834e8193 0x15c43340918b0e) (w 0x4da074cb5101b7 0x91406d40f58a56 0x237206dc0f50de6 0xd1c20e81c704c2)) (q (w 0x3a406d80f504a6 0x36e15e885f11d2 0x3202074c08d0791 0xb2c43380db042a) (w 0x23404380e90de6 0xcc206dc85f083a 0x141a05fc3ab017e 0xfc402840e9849a))))))) (q (q (q (q (q (q (w 0x3fe121805081eb 0x142081c5b900a1 0x169c2f1410589a6 0x44e2d384d88213) (w 0x14208ac5a707fd 0x16cc028412187d6 0x4be12380508257 0x135a068c0d100a1)) (q (w 0x2fcc02841318b4e 0x4f65a780508277 0x1420a6c5a71341 0x169c1a34153996a) (w 0x56e1ea805082ab 0x1420aeca3f00a1 0x2d74028415f866e 0x5ee4bb805082cb))) (q (q (w 0x1420c2cb9700a1 0x74c028419398d2 0x68616b80508337 0x1de20dcc38b00a1) (w 0xf7c02841c78b4e 0x74e1d8805083a3 0x1d320eac5a70a6d 0x1c1402841db8b4e)) (q (w 0x7a62d3824c83cb 0x3020a7c5a7029d 0x169c05140c18b4e 0x3e00780508147) (w 0x142027c04f00a1 0x47402840cd819a 0x43e2d3810e823b 0xe0a045c5a70115)))) (q (q (q (w 0x2d4402841eb8b4e 0x7be289805083db 0x142014c02900a1 0x27402840418082) (w 0x23e0478050813b 0x9e2102c5a71985 0xd402842098b4e 0x82e1258050806b)) (q (w 0x2ca109c28700a1 0x40402840b38b4e 0x2f605e80508203 0x182028c9f900a1) (w 0x169c07440618b4e 0x1ba451e8a1081d3 0x22fc46b826f00d2 0xada114c12301f6))) (q (q (w 0xb1c095818f058a 0x1d0c31e81b902b6 0x48609082170b0e 0x1d5c5c7872306fd) (w 0x3ec03e82290242 0x6740d285810b0e 0x276410283db0876 0x10dc2958123000a)) (q (w 0x643a04121804e 0x283c030412b8e46 0x3de08c80f680c3 0x10dc1b58021016e) (w 0x59c09584570532 0x18f4046815700fa 0x15ec29581230b0a 0x267c407836a82b7))))) (q (q (q (q (w 0x140b384570532 0x55c295812300fa 0x16142bd863d011a 0x8a61678166842f) (w 0x484114821702b5 0x56e03e808d02ae 0x1f40ad86070865 0x3da0adc08d02ae)) (q (w 0xdc21d84370042 0x1d142df80b70222 0x4540af40218952 0x18cc60482af0602) (w 0x842c0857b0c7a 0x161c2bd8009000a 0x863ab847b0b0a 0x10cc21d80cb082d))) (q (q (w 0x161c2bd82830042 0x41c01d88be8043 0xa0c2c080fb0042 0x1c8a010c5870af6) (w 0x19f451e83ad0436 0x160407d80210516 0xde3bf81188043 0x59c010803b84fa)) (q (w 0x2340ab807d02b6 0x86090852b0246 0x126412b82b301b1 0x125409540b784fa) (w 0x1e2411380b501fa 0x32e15782b3043a 0x3f409582c10cd5 0x87415b8789044e)))) (q (q (q (w 0x6e4104867281b3 0x4ac335849503ee 0x4540dc40f78c7a 0x283c0fb80070ce6) (w 0x44631e80050006 0x4443ab806d0215 0x734002800301ee 0x1b401781ca80db)) (q (w 0x36410781d70562 0x2dc15383130196 0x1d0c31e807d0462 0x16042c385850af6) (w 0x35c090852b0246 0x10ca036c08d0042 0x10ca05bc5fd045e 0x2dc10481cb0c02))) (q (q (w 0x2de002849502ba 0xe3c21983db01c1 0x42c1bf81070876 0x15ec3ab812b0197) (w 0x2da06cc5870b02 0x1c21c802f0642 0x12540ae823f0412 0x83c0eb82b101b2)) (q (w 0x18f407d8005039a 0x16142c0857b0e86 0x70c003402f8b0e 0xadc3c482270252) (w 0x48c03e802f043a 0x4842c2857b0a56 0x35c036808d0362 0x182a017c63d0042)))))) (q (q (q (q (q (w 0x4a405a800707ca 0xacc10e8789044e 0x18f429581b1005e 0x35c09085850af6) (w 0xec036808d0042 0x8601c80078242 0x8d40508a950195 0x32a017c1cd0256)) (q (w 0x7340eb802f15c2 0x3ec11282230dbe 0x1f43ab864502ae 0x1c31f86410256) (w 0x14ac0918021011a 0xdfc07088be805f 0x10ec1ed812b0073 0xbc013843713b2))) (q (q (w 0x3ec03e86410eae 0x18fc010852b0246 0x6e4020402f800e 0xe8439281d70566) (w 0x187c081403b8442 0xe2020c2b700ca 0x3bc07d83db0596 0x1c31f843b0042)) (q (w 0x10dc295812313b2 0x7ec31b4039804e 0x3fc3a78195101a 0xec1068041055e) (w 0x81401c847b0eae 0x9c0ce843713b2 0x1f400480050352 0x1c31f852b0246)))) (q (q (q (w 0x2372013c02f011a 0x7600e803f0f2e 0x24447e84b5114d 0x289401f86ef119a) (w 0x1b7c165801d01f6 0x18fc077802f004e 0x234295812300fa 0x21a2003c021000e)) (q (w 0x1a200ec8570032 0x2ec33583db17ca 0x20441a980fb023a 0x2c427a86ff145a) (w 0x6040bb81790246 0x47c003817f02fa 0x2c406040218236 0x46c08f80210246))) (q (q (w 0x19044fe4021800e 0x3cc010858512ca 0x6040bc810d0592 0x1c0bf817302fa) (w 0x5dc15b811b023e 0x47c003811b00e6 0x1a7c35040219466 0x29844fb40278432)) (q (w 0x1c013863e805f 0x86077802102b2 0xbc010803714ed 0x1e518800700ae) (w 0x20ea010c5850405 0x9e426885f0032 0x2fa017c3bd16e9 0x94400040378432))))) (q (q (q (q (w 0xe61f084b08003 0xee17f84e50465 0x32201fc0430e6d 0x271a020c2f50a62) (w 0x552021c9ff0566 0x1b7c089406d823e 0x1f60bc858c80e7 0xea048c9cb061d)) (q (w 0x6a4112403b89c6 0x48c41d40a1811a 0x18c36d8159135e 0x344d2814b0dea) (w 0x1114184883d028e 0x68c0e4884b03d6 0xe9c4238839053e 0x217c02c850d05f2))) (q (q (w 0x9fc0d585328163 0x2a340418aa30236 0x210442f80b1181a 0xbe4420803305f2) (w 0x26c08d8a3a8163 0x44c0f180f10ed6 0x18fc52e86410152 0x2a62c283a7034e)) (q (w 0x1b7c0508b1700f9 0x5f203ec58503c6 0x1f408989fd0266 0x1632050c58514ba) (w 0x862c280210126 0x39c195809b019d 0x24c05c806500fe 0x11c428b821f00a6)))) (q (q (q (w 0x8408981e30dbe 0x1b405080050236 0x18fc32080f30152 0x3f2002c0b10b0a) (w 0xb2c320825304aa 0x46c069811b01de 0x8402081728043 0x1904002819f0352)) (q (w 0x161427580f30c7e 0x1605880a900da 0x7fc37f83531021 0x8607d811b145a) (w 0x170401c404197ca 0x1044db80e91032 0x78c089858c8073 0xbf4084860e80a7))) (q (q (w 0x1fc5ad832b0c8e 0x94c54581bd038a 0x254c08d809b08e2 0xec2c6811302f2) (w 0x87c043808d035a 0x161402980050b0a 0xe2029c08d035a 0x10415a82370482)) (q (w 0x1b60578aa88073 0x5cc37f80dd0455 0x9044db86af1022 0x10401c82b501b6) (w 0x2341ca812b00da 0x8ec1088215010e 0x1041294039834e 0x964198812b0476)))))))) (q (q (q (q (q (q (q (w 0x2bc04b81608083 0x63c01c81450082 0x69c10a82110076 0x21c0408053033e) (w 0x140d68585011a 0x161435b885e8073 0x69c039813e8077 0xee0d680390076)) (q (w 0x2c020c0e902b1 0x48c0a3800d072e 0x2e002803b004e 0x7d4640802502f1) (w 0x11e40d183d90392 0x217c01981591546 0x43c17c857d1082 0xec01381230016))) (q (q (w 0x110416c4005800a 0x58c07987ab11ca 0x1ccc1a4801110fa 0x6141f088d309ca) (w 0x1dfc40a84e309d2 0x23b40c3818d0316 0x252005c8c30032 0x20bc4728719140e)) (q (w 0x190432286f50dee 0x23a4220828507e6 0x58c018847b0f56 0x2c0918317029a) (w 0x21f4182830311a6 0x1dfc40a8011072e 0x139c14488e3099e 0x1ccc1a484e9030a)))) (q (q (q (w 0x61c0c584e309ca 0x19ac23c841d031a 0x217c0c5818d030e 0x3600f830e8017) (w 0x280200fc00b163d 0x2c54640318016 0x14e0058ad08077 0x682019c00b0065)) (q (w 0x2c04c406d8016 0x1fe005808280e7 0x542040c00b031d 0x2c14b40838016) (w 0xb9c17281708017 0x25609a80128127 0x25e17382e30629 0xb3417382e30129))) (q (q (w 0x4b444740959066 0x266220843f0f3e 0x15c427812f012a 0xef404c8398812b) (w 0x213c17382e505c6 0xa404cc86f00ae 0x21dc02b884f025e 0x10ec017409b910e)) (q (w 0x21dc17282e302ca 0xfca050c8870136 0x54c33c843b0dea 0x2e2c03186a7005a) (w 0x1c43f3801f0936 0x2c64593847b01f6 0x15c427857f12be 0x4404d80f510ee))))) (q (q (q (q (w 0x342016c0a110d6 0x2c9c3538369024e 0x284435802d006a 0x15c427809b01ea) (w 0x34400f8b8a805b 0xb42bc836914aa 0x2ae4419401f81ea 0xd043bd837b00de)) (q (w 0xb9417180fb0092 0x21dc3f3802d083a 0x7c435819b00da 0x11ec23b80de803f) (w 0x7e07a81e5003e 0x4f201ac12500d9 0x15c42786a713b2 0x7e01a801f01ea))) (q (q (w 0x15c4278123011d 0x21dc43c8094806b 0xb4322801f10de 0x25c3718306805b) (w 0x21dc01a801f10de 0x7c016888e803f 0x24c2408090803f 0xb9c172800c805b)) (q (w 0xb9c1728b72801b 0x1f0c09789b0806b 0x154034848301f6 0xb9c172826b0dde) (w 0x21e4419801f10e6 0x21dc02b884f0c86 0x224c00c80348093 0x21dc00f88730092)))) (q (q (q (w 0x12040808892806b 0xef45ba800d0876 0xb94171800f10ee 0xe5c01a888710e6) (w 0x7c02b884f0052 0xef42208b74801b 0x221c17282e310ee 0x64c150879f006a)) (q (w 0x21bc05e872509fa 0x213c014801f001a 0x4bc044400d80ae 0x342c08833059a) (w 0xb2006c057109e 0x190443b8893077a 0x7c43980290c7e 0x15c4278035110e))) (q (q (w 0x414441400d801a 0x2bec38187a110fe 0x3ec03486ed0e1a 0xb94171808f03a6) (w 0xd444382e705d2 0x223c02b884f025e 0x7c4398893001a 0x7e04c8876801f)) (q (w 0x19402782130b39 0x4bc13d81bb020a 0xb14027402d827a 0x82c0e886a70102) (w 0x6ec00781ab005a 0x213c09e812f04f6 0x243443b400f80ae 0x21fc381870f0daa)))))) (q (q (q (q (q (w 0xba417282e3001e 0xd4443800d111e 0x4bc01a8887003e 0x213c0148057109e) (w 0x58c3cf400d80ae 0xb3441982e10882 0x220a007c057109e 0x11a40e681e30a7e)) (q (w 0x1b84443877b15f6 0xe64009802f077e 0x20cc3bf886f001e 0xb941718011059a) (w 0x15c42782e705d2 0xb9c1748272801f 0x21dc0078237001a 0x15c427800f0112))) (q (q (w 0x140a006c13710ee 0x562007c63d125a 0x541a8401380f6 0x7e02d80a4802b) (w 0xa6051804d144d 0x914366807f004e 0x20d420e80050306 0x1f2016c27b059a)) (q (w 0x29dc0d380b30ed6 0x5ec166841d005a 0x22c01f884a805b 0x71c4228149002a) (w 0x7e40fe83db08f6 0x1dc0da8c2f0eee 0x9c426804d0e8e 0x7740a7807f02b2)))) (q (q (q (w 0x8dc09d86cd0306 0x29dc259803304fa 0x106c3d28a81000e 0xb3420e8011005a) (w 0x2674067834a805b 0x1e4018816708aa 0x60c0df81430282 0x20140d780e500ee)) (q (w 0x56402f80230e8e 0x9f40bd814f0bb2 0x2a040038a770966 0x441cb841b0f4a) (w 0x8e01682cd083a 0x212a014c0290839 0xf04314860b05aa 0x2b343bb81c70c7a))) (q (q (w 0x440318075009a 0x10740b681e7059a 0x79c19f801502b2 0x20ec1f085f3108a) (w 0x8c41c83110052 0x4c400882cd1086 0x2d0c11b841d023e 0x9a018c003005a)) (q (w 0x8c16680310052 0xb400181af037e 0x289c20e40038322 0x76c2f781c68053) (w 0x77c1d785630c7a 0xb141f085f3108a 0x8dc01480271076 0x14cc13d833b00a6))))) (q (q (q (q (w 0x20e400881910006 0x4c416688430046 0x1482001c27d005a 0x48c020402984ba) (w 0xc620e8011072e 0xb4100800302f5 0x17cc1f088748007 0x4bc37f82a90756)) (q (w 0x22040578191046e 0x9ec00482ef10e2 0xe5c518845304fa 0x29dc011802d0022) (w 0x2001c41d0006 0x16a400d803d01aa 0x29453e806702de 0x1b4c57d89f10e72))) (q (q (w 0xd4c26786ed0dd6 0x1e6437f802107c2 0xb2c1cb8a2d02d2 0xc4420e811b023e) (w 0xbea000c00d0022 0x5bc05285a9007a 0xb2c1a984cf14fa 0x341f080110622)) (q (w 0x107402286c48013 0x2200dc00300b2 0x1bac3698afb0e72 0xab40ff816b0dda) (w 0xf84008831106a6 0x6c4e888d68013 0x43407d80090faa 0x4c427a8001002e)))) (q (q (q (w 0x1074091811f09d6 0xc02c8011072e 0x1f5424188d68013 0x1ba4034804706a6) (w 0xf8400481390dba 0x4c427a810d01f6 0x1074091811f09d6 0xe12004c011072e)) (q (w 0xd5c056830b0aae 0x1934179865100ba 0x30c19a81990d12 0x13c40db80c5018e) (w 0x2bec07680eb09ee 0x27c433886d30e1a 0xb2c07186e50dc2 0x4418884eb059a))) (q (q (w 0x22fa00dc00d099e 0xc02c87a70882 0xa010c41d0246 0xf429f4023839e) (w 0x1a243268357014a 0x13dc27881b30332 0x1aa452389190e32 0x8400d80d50046)) (q (w 0x1f2c3d388c7099e 0x5c00488171182 0xe5c09884f50002 0x16414082cd0596) (w 0x434091811f0006 0x4418884eb083a 0x4bc0354001801a 0x11144a540018002))))))) (q (q (q (q (q (q (w 0x29c0c4884b002a 0x6ec39280cd1516 0x11409e80bd0322 0x4418884eb083a) (w 0x9c00180590a1a 0x274441e4009859a 0x114134400d859a 0x5e0018059083a)) (q (w 0x1efc004800d801a 0x3ec16680011076 0x620e810d0246 0xb3441d800d0f7d) (w 0x1074086812301f6 0xd4c52088d48013 0x10c47788c50fa6 0x3ec008808d0056))) (q (q (w 0x3620e810d0246 0xe5c0bc813f0d75 0x47c00180450022 0x3e200dc41d0236) (w 0x6c046800d0086 0xc02c841d0012 0x6ac42140098002 0x2f40bc813d00d6)) (q (w 0xb340008009025e 0x48c08f8003008a 0x29f2000c41d0236 0x98c0e686330156) (w 0x4403982250582 0xaac11381968013 0xabc2f8821d00c2 0x55c035823d0566)))) (q (q (q (w 0x22cc26780090af6 0x10c09e88bd116a 0x2340d280190056 0x21441c89b31156) (w 0x48c08d810d0002 0x11416680fb023e 0x60018059083a 0x26000852b0839)) (q (w 0x3620e800102b1 0x24006808704e1 0xc02282cd1072 0x415e401b883a) (w 0x21c400680870ece 0x11416688390012 0x6a010c41d0006 0x20e40068021042a))) (q (q (w 0x10740018045059a 0x24028809c8037 0xd4c169402183c2 0xc441d588190047) (w 0x1bfc35d82ef099e 0x4008839702ea 0x42015c1cd0036 0x320401540238046)) (q (w 0x11416680630072 0x75c004841d0006 0x56401081e303c2 0xbda010c001083a) (w 0x17d404787451232 0xc14080110a1e 0xae00d84450002 0x1a9436d8a9f0029))))) (q (q (q (q (w 0x441cb802703aa 0x210c00d80030502 0x52c41e402d859a 0x6d2019c2cd0022) (w 0x294116834d07b6 0x7c43a28a470db6 0xcc00a86a5109a 0x7040e4884b005a)) (q (w 0x10740ef8479053e 0xc02c850d0502 0x210c1888001011e 0xce008801b059a) (w 0x8c64080e91075 0x1141cb8845099e 0x23c03181cd0006 0x84166841d001a))) (q (q (w 0x4400d83110002 0x111414f884a8047 0x8c0ef803308f2 0x164286801b1086) (w 0xb3400680630006 0x17fc0f540238042 0x9c012800f1352 0x77c07481750226)) (q (w 0xe5c0028c81051a 0x20d400180450022 0x1074006804b011e 0x360008021059a) (w 0xc0068aa30045 0xa43bb400d8002 0x289c3b380630026 0x212c222802d021e)))) (q (q (q (w 0x11e418d829f0382 0x20d40f6841d008a 0x210c18880590a1a 0x2a8c008801b059a) (w 0xc000800d057a 0xd34031801e801f 0x3c0fe81c702b2 0xc140841d0576)) (q (w 0xc44000800d03da 0x4400d82cd1086 0x20ec00b8116801f 0x114008839701d2) (w 0x6c000841d0006 0x10740ac82cd108a 0x34640800103da 0x3e166800f1086))) (q (q (w 0x31b43b3892d03b1 0x81c01380e903d2 0x3c002828d02b2 0xe5c41a82bd048a) (w 0x107402282cd0022 0xc000800d03da 0x9140788030800b 0xc0228331161e)) (q (w 0x400681ed083a 0xa7c01d400f800a 0x225401582c51122 0x221409f80190d76) (w 0x1e640bc8819015e 0x20c51880150ece 0xe5c15e82bb048a 0x16420e80450022)))))) (q (q (q (w 0x24000800d0006 0x27a002c00f000a 0x1413a841d0012 0xae2004c0010006) (w 0x6ec00082cd18d6 0x24001800504ea 0x2dec0f9800a801b 0x2415e800d004e)) (q (w 0xc000800504ea 0x1b0a000c2cd083a 0xe5c5188a27006e 0x18fc4a981230022) (w 0xb2c00080ef1266 0xb2c5014003883a 0x10740008933000e 0xc440178a3c800b))) (q (q (w 0x218c2c283530a22 0x254c079863f0516 0x1c11d80ef0022 0x7442b841d1266) (w 0x2616580010006 0x1643064005800a 0x1104151879d0b7e 0x267c0f78a3d077a)) (q (w 0x218c3a185850a22 0x254c079863f0516 0x1c11d80ef0022 0x7442b841d1266) (w 0x1416580010006 0x42f80090876 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h64 h75 h93 h95 h111 h112 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3980,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,Z2116,Z3113⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,Z1394,Z2332,Z3489⟩,⟨⟨Z631,Z4162,Z631,Z631⟩,(R u98 Z1739 98),(R Z2641 u123 123),Z3764⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),(R u127 Z2847 127),Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1179 u95 95),Z2174,Z3217⟩,⟨⟨Z396,Z4109,Z396,Z396⟩,Z1430,(R Z2376 u112 112),Z3574⟩,⟨Z659,Z1781,Z2681,Z3808⟩,⟨Z951,Z1985,Z2909,Z3927⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u93 Z1267 93),Z2230,(R u127 Z3291 127)⟩,⟨⟨(R Z455 u75 75),Z4125,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u93 Z1533 93),Z2440,Z3644⟩,⟨Z713,(R u98 Z1837 98),Z2739,Z3848⟩,⟨(R u82 Z1007 82),Z2021,Z2966,Z3944⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3339⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,Z1659,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨Z814,Z1882,Z2787,Z3881⟩,⟨(R u93 Z1063 93),Z2076,Z3015,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1154 u24 24) u55 55),(R u98 Z2148 98),(R Z3118 u123 123)⟩,⟨⟨Z341,Z4096,Z341,Z341⟩,Z1402,Z2339,Z3500⟩,⟨⟨Z645,Z4166,Z645,Z645⟩,Z1746,(R Z2645 u123 123),Z3786⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2855,Z3912⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4010,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1212,(R Z2193 u59 59),Z3221⟩,⟨⟨Z402,Z4113,Z402,Z402⟩,(R Z1445 u96 96),(R Z2381 u112 112),Z3614⟩,⟨Z666,Z1792,Z2693,Z3827⟩,⟨Z962,Z2000,(R (R Z2933 u59 59) u61 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1277,Z2240,Z3317⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,(R Z1552 u96 96),(R (R Z2460 u16 16) u64 64),Z3665⟩,⟨(R Z747 u16 16),(R u98 Z1841 98),(R Z2750 u125 125),Z3860⟩,⟨(R u82 Z1011 82),Z2029,Z2972,Z3950⟩⟩,⟨⟨⟨Z309,Z4049,Z309,Z309⟩,(R u82 Z1334 82),Z2309,Z3399⟩,⟨⟨Z569,Z4150,Z569,Z569⟩,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3735⟩,⟨Z830,Z1893,Z2794,Z3885⟩,⟨Z1072,Z2091,Z3085,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u98 Z2157 98),(R Z3122 u123 123)⟩,⟨⟨Z345,Z4100,Z345,Z345⟩,(R u32 Z1411 32),Z2345,Z3538⟩,⟨(R u93 Z650 93),Z1763,Z2653,Z3792⟩,⟨Z917,(R u98 Z1948 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3916⟩⟩,⟨⟨⟨Z174,Z4017,Z174,Z174⟩,(R Z1229 u96 96),(R (R Z2217 u111 111) u123 123),(R Z3225 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u93 Z1481 93),(R u63 Z2392 63),Z3618⟩,⟨(R (R Z695 u16 16) u30 30),Z1799,Z2699,Z3831⟩,⟨Z969,(R Z2008 u111 111),Z2946,Z3936⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4037,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),Z2253,Z3323⟩,⟨⟨(R Z511 u66 66),(R Z4133 u112 112),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u63 Z1571 63),Z2513,Z3683⟩,⟨(R (R Z771 u75 75) u95 95),Z1860,Z2755,Z3868⟩,⟨Z1039,Z2041,Z2992,Z3954⟩⟩,⟨⟨⟨Z321,Z4082,Z321,Z321⟩,(R Z1364 u59 59),(R Z2324 u111 111),Z3439⟩,⟨⟨Z609,Z4154,Z609,Z609⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u18 (R u1 Z840 1) 18),Z1900,Z2804,Z3897⟩,⟨(R u82 Z1103 82),Z2102,(R (R Z3093 u59 59) u64 64),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1171,(R u98 Z2163 98),(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨⟨Z349,Z4104,Z349,Z349⟩,Z1423,Z2364,Z3543⟩,⟨(R u93 Z654 93),Z1777,Z2673,Z3801⟩,⟨Z938,(R Z1979 u55 55),Z2903,Z3921⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4023,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1245,(R (R (R Z2222 u75 75) u111 111) u123 123),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z440 65),Z4121,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u63 Z2399 63),Z3633⟩,⟨Z706,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u82 Z997 82),Z2013,(R (R Z2960 u123 123) u125 125),Z3940⟩⟩,⟨⟨⟨Z249,(R Z4041 u112 112),Z249,Z249⟩,(R u82 Z1319 82),(R Z2271 u112 112),Z3331⟩,⟨⟨Z519,(R Z4137 u112 112),Z519,Z519⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z2539,Z3697⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1872,Z2767,Z3877⟩,⟨Z1052,(R Z2063 u112 112),Z2998,Z3958⟩⟩,⟨⟨⟨Z330,(R Z4086 u112 112),Z330,Z330⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3460⟩,⟨⟨(R Z616 u75 75),Z4158,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u98 Z1732 98),Z2630,Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u127 Z2840 127),Z3901⟩,⟨(R u82 Z1113 82),Z2111,Z3109,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3981,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,Z2117,Z3114⟩,⟨⟨Z335,Z4093,Z335,Z335⟩,(R u32 Z1395 32),Z2333,Z3491⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,(R u98 Z1740 98),(R Z2642 u123 123),Z3765⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),(R u127 Z2849 127),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1180 u95 95),Z2177,Z3218⟩,⟨⟨Z397,Z4110,Z397,Z397⟩,Z1440,(R Z2377 u112 112),Z3575⟩,⟨(R u93 Z660 93),Z1789,Z2682,Z3809⟩,⟨Z952,Z1988,Z2910,Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u93 Z1268 93),Z2232,(R u127 Z3292 127)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u93 Z1534 93),(R Z2456 u64 64),Z3651⟩,⟨Z716,(R u98 Z1838 98),Z2745,Z3854⟩,⟨(R u82 Z1008 82),Z2025,Z2968,Z3947⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3341⟩,⟨⟨Z530,Z4144,Z530,Z530⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨(R (R Z826 u96 96) u112 112),Z1886,Z2788,Z3882⟩,⟨(R u93 Z1064 93),Z2077,Z3016,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1155 u55 55),(R u98 Z2151 98),(R Z3119 u123 123)⟩,⟨⟨Z342,Z4097,Z342,Z342⟩,Z1404,Z2341,Z3524⟩,⟨⟨Z646,Z4167,Z646,Z646⟩,Z1751,(R Z2646 u123 123),Z3787⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z2859,Z3913⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,Z1214,(R Z2195 u59 59),Z3222⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R Z1446 u96 96),(R u63 Z2385 63),Z3615⟩,⟨Z671,Z1794,Z2694,Z3828⟩,⟨Z963,Z2003,(R (R Z2934 u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1280 93),Z2242,Z3318⟩,⟨⟨(R Z483 u2 2),Z4130,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2461 u16 16) u64 64),Z3674⟩,⟨(R Z748 u16 16),Z1850,(R Z2751 u125 125),Z3861⟩,⟨Z1021,Z2030,Z2977,Z3951⟩⟩,⟨⟨⟨Z310,Z4079,Z310,Z310⟩,Z1337,Z2311,Z3408⟩,⟨⟨(R Z588 u16 16),Z4151,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u98 (R u65 Z1689 65) 98),Z2594,Z3737⟩,⟨(R u18 (R u1 Z833 1) 18),Z1894,Z2799,Z3886⟩,⟨Z1076,Z2093,Z3087,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1162,(R u98 Z2158 98),Z3177⟩,⟨⟨Z346,Z4101,Z346,Z346⟩,(R u32 Z1412 32),Z2361,Z3539⟩,⟨Z651,Z1764,Z2654,Z3793⟩,⟨Z924,(R u98 Z1949 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4020,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1230 u96 96),(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3226 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4118,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u93 Z1490 93),(R u63 Z2394 63),Z3619⟩,⟨Z700,(R u34 Z1800 34),Z2700,Z3832⟩,⟨(R u18 Z974 18),(R Z2009 u111 111),Z2948,Z3937⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2257,Z3325⟩,⟨⟨Z513,(R Z4134 u112 112),Z513,Z513⟩,(R u63 Z1572 63),Z2525,Z3684⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1866,Z2756,Z3873⟩,⟨(R Z1044 u29 29),Z2043,Z2994,Z3955⟩⟩,⟨⟨⟨Z323,Z4083,Z323,Z323⟩,(R Z1366 u59 59),(R (R Z2325 u111 111) u125 125),Z3445⟩,⟨⟨Z610,Z4155,Z610,Z610⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u82 (R u65 Z859 65) 82),Z1901,Z2805,Z3898⟩,⟨(R u82 Z1107 82),Z2103,(R (R Z3094 u59 59) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3999 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1174,Z2170,(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨⟨Z353,(R Z4105 u112 112),Z353,Z353⟩,Z1424,Z2365,Z3559⟩,⟨(R u93 Z656 93),Z1778,Z2678,Z3803⟩,⟨Z948,(R Z1982 u55 55),Z2906,Z3922⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1256 u29 29),Z2223,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),(R u63 Z2401 63),Z3635⟩,⟨Z707,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨(R u82 Z998 82),Z2016,(R (R Z2961 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨Z250,Z4042,Z250,Z250⟩,(R u82 Z1322 82),(R Z2275 u112 112),Z3333⟩,⟨⟨Z521,(R Z4138 u112 112),Z521,Z521⟩,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨Z804,Z1874,Z2768,Z3878⟩,⟨Z1053,Z2064,Z3003,Z3959⟩⟩,⟨⟨⟨Z331,Z4089,Z331,Z331⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2329,Z3464⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R u98 Z1735 98),Z2632,Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u127 Z2841 127),Z3904⟩,⟨(R u82 Z1115 82),Z2112,Z3110,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u24 24) u55 55),(R u34 Z2131 34),Z3115⟩,⟨⟨Z336,Z4094,Z336,Z336⟩,(R u32 Z1400 32),Z2335,Z3495⟩,⟨⟨(R Z639 u29 29),Z4164,(R Z639 u29 29),(R Z639 u29 29)⟩,(R u98 Z1742 98),Z2643,Z3774⟩,⟨(R u82 Z907 82),Z1929,(R u127 Z2850 127),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1181 u95 95),Z2183,Z3219⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,(R Z1441 u96 96),(R Z2378 u112 112),Z3577⟩,⟨(R u93 Z663 93),Z1790,Z2690,Z3823⟩,⟨Z960,Z1996,Z2911,Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4029,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1273 93),Z2233,(R u127 Z3295 127)⟩,⟨⟨Z471,Z4127,Z471,Z471⟩,(R u93 Z1535 93),(R (R Z2458 u16 16) u64 64),Z3661⟩,⟨Z722,(R u98 Z1839 98),(R Z2747 u125 125),Z3858⟩,⟨(R u82 Z1009 82),Z2027,Z2969,Z3948⟩⟩,⟨⟨⟨Z307,Z4047,Z307,Z307⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3385⟩,⟨⟨Z536,Z4146,Z536,Z536⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3724⟩,⟨(R (R Z827 u96 96) u112 112),Z1887,Z2789,Z3883⟩,⟨Z1065,Z2083,Z3017,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3991,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,(R u98 Z2152 98),(R Z3120 u123 123)⟩,⟨⟨Z343,Z4098,Z343,Z343⟩,(R u32 Z1406 32),Z2342,Z3525⟩,⟨(R u93 Z647 93),Z1752,Z2647,Z3789⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),(R (R Z2880 u55 55) u64 64),Z3914⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,Z1215,(R Z2196 u59 59),Z3223⟩,⟨⟨Z406,(R Z4115 u112 112),Z406,Z406⟩,(R u93 Z1478 93),(R u63 Z2388 63),Z3616⟩,⟨(R Z693 u16 16),Z1795,Z2696,Z3829⟩,⟨Z964,(R Z2005 u111 111),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1285,Z2243,Z3319⟩,⟨⟨(R Z509 u66 66),Z4131,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u63 (R u32 Z1562 32) 63),Z2488,Z3680⟩,⟨(R Z749 u16 16),Z1852,(R Z2752 u125 125),Z3864⟩,⟨Z1023,Z2031,Z2981,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z314,Z4080,Z314,Z314⟩,Z1341,Z2320,Z3412⟩,⟨⟨(R Z590 u16 16),Z4152,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),Z2597,Z3738⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,Z2801,Z3895⟩,⟨(R u18 Z1083 18),Z2094,Z3091,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3996,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1167,(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z347,Z4102,Z347,Z347⟩,(R u32 Z1413 32),Z2362,Z3540⟩,⟨(R u93 Z652 93),Z1765,Z2664,Z3794⟩,⟨Z935,Z1955,Z2900,Z3918⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4021,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1234 u96 96),(R (R Z2220 u75 75) u123 123),(R Z3227 u125 125)⟩,⟨⟨Z429,Z4119,Z429,Z429⟩,(R (R u93 Z1494 93) u95 95),(R u63 Z2396 63),Z3620⟩,⟨Z701,(R u34 Z1815 34),Z2706,Z3833⟩,⟨(R u18 Z985 18),(R Z2010 u111 111),Z2958,Z3938⟩⟩,⟨⟨⟨Z244,Z4039,Z244,Z244⟩,(R u18 Z1308 18),Z2258,Z3327⟩,⟨⟨Z516,(R Z4135 u112 112),Z516,Z516⟩,(R u63 Z1573 63),Z2537,Z3686⟩,⟨(R (R Z774 u95 95) u111 111),Z1867,Z2757,Z3874⟩,⟨(R Z1048 u29 29),Z2044,Z2995,Z3956⟩⟩,⟨⟨⟨Z328,Z4084,Z328,Z328⟩,Z1369,(R (R Z2326 u111 111) u125 125),Z3452⟩,⟨⟨(R Z614 u75 75),Z4156,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u82 (R u65 Z862 65) 82),Z1903,(R u127 Z2834 127),Z3899⟩,⟨(R u82 Z1108 82),Z2106,(R (R Z3096 u59 59) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4000 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),Z2171,Z3215⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4107,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1428,Z2374,Z3561⟩,⟨Z657,Z1779,Z2679,Z3805⟩,⟨Z949,(R Z1983 u55 55),Z2907,Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4025 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u93 Z1262 93),Z2228,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u63 Z2402 63),Z3639⟩,⟨Z709,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R u82 Z999 82),Z2019,(R (R Z2964 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨Z255,Z4043,Z255,Z255⟩,(R u82 Z1323 82),Z2276,Z3335⟩,⟨⟨Z524,(R Z4139 u112 112),Z524,Z524⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨Z805,Z1880,Z2781,Z3879⟩,⟨(R u93 Z1057 93),Z2065,Z3004,Z3960⟩⟩,⟨⟨⟨Z332,Z4090,Z332,Z332⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2330,Z3465⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,(R u98 Z1736 98),Z2633,Z3762⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R u127 Z2843 127),Z3905⟩,⟨(R u82 Z1120 82),Z2114,Z3111,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1153 u24 24) u55 55),(R u98 Z2145 98),Z3116⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,(R u32 Z1401 32),Z2337,Z3496⟩,⟨⟨(R Z643 u29 29),Z4165,(R Z643 u29 29),(R Z643 u29 29)⟩,(R u98 (R Z1745 u66 66) 98),(R Z2644 u123 123),Z3784⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R u127 Z2852 127),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,(R Z2191 u59 59),Z3220⟩,⟨⟨Z401,Z4112,Z401,Z401⟩,(R Z1443 u96 96),(R Z2379 u112 112),Z3613⟩,⟨(R u93 Z664 93),Z1791,Z2691,Z3826⟩,⟨Z961,Z1997,Z2912,Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1274 93),Z2235,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R u93 Z1536 93),(R (R Z2459 u16 16) u64 64),Z3663⟩,⟨Z724,(R u98 Z1840 98),(R Z2748 u125 125),Z3859⟩,⟨(R u82 Z1010 82),Z2028,Z2971,Z3949⟩⟩,⟨⟨⟨Z308,Z4048,Z308,Z308⟩,(R u82 Z1332 82),Z2307,Z3397⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3733⟩,⟨(R (R Z829 u96 96) u112 112),Z1892,Z2793,Z3884⟩,⟨(R u93 Z1069 93),Z2088,Z3071,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1159,(R u98 Z2154 98),(R Z3121 u123 123)⟩,⟨⟨Z344,Z4099,Z344,Z344⟩,(R u32 Z1407 32),Z2343,Z3536⟩,⟨Z648,Z1754,Z2652,Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3915⟩⟩,⟨⟨⟨Z173,Z4016,Z173,Z173⟩,Z1218,Z2198,(R Z3224 u125 125)⟩,⟨⟨(R u1 Z420 1),Z4116,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u93 Z1479 93),(R u63 Z2390 63),Z3617⟩,⟨(R (R Z694 u16 16) u30 30),Z1796,Z2697,Z3830⟩,⟨Z966,(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,Z2252,Z3321⟩,⟨⟨(R Z510 u66 66),Z4132,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u63 (R u32 Z1563 32) 63),Z2499,Z3682⟩,⟨Z752,Z1854,Z2753,Z3866⟩,⟨Z1027,Z2040,Z2989,Z3953⟩⟩,⟨⟨⟨Z320,Z4081,Z320,Z320⟩,(R Z1363 u59 59),(R (R Z2323 u111 111) u125 125),Z3422⟩,⟨⟨Z604,Z4153,Z604,Z604⟩,(R u98 (R u65 Z1694 65) 98),Z2598,Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),Z1899,Z2802,Z3896⟩,⟨(R u18 Z1095 18),Z2096,(R (R Z3092 u59 59) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z1168,(R u98 Z2161 98),(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨Z348,Z4103,Z348,Z348⟩,Z1414,Z2363,Z3542⟩,⟨Z653,Z1768,Z2670,Z3799⟩,⟨Z936,Z1958,Z2902,Z3919⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,Z1235,(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3228 u125 125)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u63 Z2398 63),Z3632⟩,⟨Z704,(R u98 Z1826 98),Z2719,Z3835⟩,⟨(R u18 Z986 18),Z2011,(R (R Z2959 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R u82 Z1316 82),Z2259,Z3328⟩,⟨⟨Z518,(R Z4136 u112 112),Z518,Z518⟩,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z2538,Z3688⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1868,Z2763,Z3875⟩,⟨(R u93 Z1051 93),(R Z2059 u112 112),Z2997,Z3957⟩⟩,⟨⟨⟨Z329,(R Z4085 u112 112),Z329,Z329⟩,(R (R Z1388 u75 75) u95 95),(R Z2327 u125 125),Z3458⟩,⟨⟨(R Z615 u75 75),Z4157,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u127 Z2837 127),Z3900⟩,⟨(R u82 Z1109 82),Z2109,Z3108,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1177 u95 95),Z2172,Z3216⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4108,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1429,Z2375,Z3572⟩,⟨(R u93 Z658 93),Z1780,Z2680,Z3806⟩,⟨Z950,(R Z1984 u55 55),Z2908,Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,Z2229,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u65 Z452 65),(R Z4124 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u93 Z1532 93),Z2436,Z3641⟩,⟨Z710,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨(R u82 Z1000 82),Z2020,Z2965,Z3943⟩⟩,⟨⟨⟨Z277,Z4044,Z277,Z277⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3337⟩,⟨⟨Z525,(R Z4140 u112 112),Z525,Z525⟩,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨Z808,Z1881,Z2783,Z3880⟩,⟨(R u93 Z1058 93),Z2070,Z3013,Z3961⟩⟩,⟨⟨⟨Z333,Z4091,Z333,Z333⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2331,Z3488⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R u98 Z1737 98),Z2636,Z3763⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R u127 Z2846 127),Z3906⟩,⟨(R u82 Z1121 82),Z2115,Z3112,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
