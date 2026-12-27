import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 57349) (lf 57349)) (lf 999903581619536014) (lf 4228341815) (lf 12913288357932669026382)) (node (node (lf 6198790635083801870468) (lf 3522875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338427527) (lf 1044953874766020804) (lf 1892455)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (lf 11879702671) (lf 6107603027) (lf 1007667)) (node (node (lf 119309428007063) (lf 139648446742556) (lf 119309428007063) (lf 119309428007063)) (lf 105015642742935) (lf 1777817) (lf 1144052860663316666))) (node (node (node (lf 10000343173) (lf 3473689) (lf 10000343173) (lf 10000343173)) (lf 15100813457) (lf 4228358193) (lf 17114587351)) (node (node (lf 13892706439) (lf 3260743) (lf 13892706439) (lf 13892706439)) (lf 10920940892388331913224) (lf 6241787981) (lf 131407143297191)) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (lf 11215841098488869093392) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 14698127515) (lf 126455917625396) (lf 14698127515) (lf 14698127515)) (lf 12416524441) (lf 1810525) (lf 9445872513900345131196))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (lf 10773348923201055662084) (lf 15369674949) (lf 141302345474209)) (node (node (lf 7674638247921714299016) (lf 3490133) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532077) (lf 15906480269) (lf 1908965)) (node (node (lf 47832446984199) (lf 83572547584016) (lf 47832446984199) (lf 47832446984199)) (lf 12148170899) (lf 1540282755446358038) (lf 2023655)) (node (node (lf 103914386186389) (lf 1736788) (lf 103914386186389) (lf 103914386186389)) (lf 16845856923) (lf 105181121531399715726917660) (lf 141304358887615))) (node (node (node (lf 9739988966106397196292) (lf 3309873) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 30239724216359) (lf 14430036103) (lf 57731139018789)) (node (node (lf 12013756563) (lf 3440993) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 16040714383) (lf 1957999)) (node (node (lf 14429642887) (lf 123155503644696) (lf 14429642887) (lf 14429642887)) (lf 103915996881045) (lf 119311441764505) (lf 1153056760108089528)) (node (node (lf 12819112087) (lf 138553766936676) (lf 12819112087) (lf 12819112087)) (lf 68723570810925) (lf 139103053717661) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 8523341871) (lf 15101321435)) (node (node (lf 9887797121270329483268) (lf 3408193) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652230) (lf 1044953874766020744) (lf 61029808365639)) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 6107586579) (lf 1666398938913718322)) (node (node (lf 7969714099905612644488) (lf 117659019165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076626847213796245654) (lf 6376087579) (lf 1711436586065690684))) (node (node (node (lf 11074117765) (lf 3195163) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 175926021685280) (lf 53332690051153)) (node (node (lf 26939175837705) (lf 3195211) (lf 26939175837705) (lf 26939175837705)) (lf 128104447402121) (lf 7315497029) (lf 9076843046387410583718)) (node (node (lf 6641530511650192507012) (lf 3375485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318457409680) (lf 121510330785941) (lf 9224480056518695862450)) (node (node (lf 981886983818403986) (lf 116560447045686) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124059) (lf 68725718605909) (lf 9445872510601273245884))) (node (node (node (lf 11208351879) (lf 3408169) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 117111747289221) (lf 9445746397716005191840)) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 6376005711) (lf 1941613)) (node (node (lf 100615582834835) (lf 116557896908816) (lf 100615582834835) (lf 100615582834835)) (lf 837769598330101906) (lf 119311441748119) (lf 17114783959)) (node (node (lf 88521223348365) (lf 125358687682646) (lf 88521223348365) (lf 88521223348365)) (lf 4094124061) (lf 123709890977949) (lf 9445881521099734106334))) (node (node (node (lf 92919001325703) (lf 3424565) (lf 92919001325703) (lf 92919001325703)) (lf 56627600613383) (lf 127007486173319) (lf 13134550210374361710628)) (node (node (lf 15944596496403) (lf 3309923) (lf 15944596496403) (lf 15944596496403)) (lf 15906218125) (lf 53331750395921) (lf 1648378493358686254)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 9002839869819446395028) (lf 1777879) (lf 8389615707)) (node (node (lf 12819062935) (lf 139653412798566) (lf 12819062935) (lf 12819062935)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 3391763) (lf 872488965) (lf 872488965)) (lf 53328528744465) (lf 12819325111) (lf 140202833862863)) (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663433) (lf 745551) (lf 13208364209916567371814)) (node (node (lf 117108525670547) (lf 3309935) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 14698602707) (lf 2007251)) (node (node (lf 7969822190145161560200) (lf 1376296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 16846135515) (lf 141304224768237))) (node (node (node (lf 13221798021) (lf 3326235) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 1613893) (lf 1585320401457348640)) (node (node (lf 114908697059469) (lf 3342667) (lf 114908697059469) (lf 114908697059469)) (lf 8560081976655523119240) (lf 14027432133) (lf 57731273498665)) (node (node (lf 7822230220957885309060) (lf 3506557) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691421747) (lf 9003002018649834406036) (lf 2007221)) (node (node (lf 51129237069845) (lf 126456051843126) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 1720444884832075838))) (node (node (node (lf 13356032135) (lf 3162411) (lf 13356032135) (lf 13356032135)) (lf 125906229502117) (lf 56630687948871) (lf 6913040483)) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094009381) (lf 7449862223) (lf 1639378441399271468)) (node (node (lf 14429659287) (lf 138548129792016) (lf 14429659287) (lf 14429659287)) (lf 1387141674136125476) (lf 8191327264458147414166) (lf 16577650871)) (node (node (lf 121508719730837) (lf 139652339056726) (lf 121508719730837) (lf 121508719730837)) (lf 68723570860061) (lf 123709890928845) (lf 9445881518900173848766))) (node (node (node (lf 9731907717) (lf 3359031) (lf 9731907717) (lf 9731907717)) (lf 10847144907794660253702) (lf 14564253893) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3424613) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 18143619751945) (lf 100066027552796) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036711974) (lf 15101272277) (lf 8255135803)) (node (lf 14966841499) (lf 139100905971869) (lf 53332690034775) (lf 3350935)))) (node (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (lf 10805813393) (lf 140200551833775) (lf 14967070935)) (node (node (lf 113809185431687) (lf 3293509) (lf 113809185431687) (lf 113809185431687)) (lf 10920688686960707141640) (lf 1794255) (lf 128108608413863)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 1744981) (lf 2023635)) (node (node (lf 1270064576834273307) (lf 116560312827956) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 12416639129) (lf 14967070875) (lf 141304224653533))) (node (node (node (lf 4764803079) (lf 3522845) (lf 4764803079) (lf 4764803079)) (lf 55528894341157) (lf 1459221259950268420) (lf 141302345490653)) (node (node (lf 114910844559501) (lf 3375445) (lf 114910844559501) (lf 114910844559501)) (lf 385069) (lf 15906480325) (lf 128108608659625)) (node (node (lf 30238247673863) (lf 3408255) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 1761367) (lf 16443547861)) (node (node (lf 85837127663781805736280084) (lf 117661971955796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325107) (lf 68725718556749) (lf 141304358985967))) (node (node (node (lf 22541129293831) (lf 3309867) (lf 22541129293831) (lf 22541129293831)) (lf 1026915284316102788) (lf 14430101703) (lf 1876069)) (node (node (lf 14161191059) (lf 3293535) (lf 14161191059) (lf 14161191059)) (lf 11879686309) (lf 14966972615) (lf 139104127393965)) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (lf 101716973740181) (lf 9076798001593970114710) (lf 1153056760913527000)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094009373) (lf 123709890863261) (lf 17249067233))) (node (node (node (lf 92919001391241) (lf 3506487) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707719) (lf 15637995657) (lf 9003074085041039229092)) (node (node (lf 29138736029701) (lf 3359079) (lf 29138736029701) (lf 29138736029701)) (lf 4228243471) (lf 15101206673) (lf 131407076245678)) (node (node (lf 1261025489527685128) (lf 125354795368476) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437260579116744491030) (lf 14564368537) (lf 16980598971)) (node (lf 855771900466610318) (lf 1135011022429913244) (lf 69825498701903) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (lf 999903581216882830) (lf 8523341883) (lf 12913288357382577635406)) (node (node (lf 1155085) (lf 3277119) (lf 1155085) (lf 1155085)) (lf 127005875298439) (lf 972891882010476680) (lf 61029942616135)) (node (node (lf 46732801122309) (lf 3539303) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 5704933395) (lf 811091)) (node (node (lf 101715631349909) (lf 98967321215016) (lf 101715631349909) (lf 101715631349909)) (lf 7010591510958326464662) (lf 1794139) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3490073) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 4228358177) (lf 17114587343)) (node (node (lf 13892968591) (lf 3293511) (lf 13892968591) (lf 13892968591)) (lf 101716168335525) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 97318524493969) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 120407060603027) (lf 1474612) (lf 120407060603027) (lf 120407060603027)) (lf 833265998702641304) (lf 53332555817045) (lf 9445872513900345000124))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 14295801989) (lf 141302345375905)) (node (node (lf 7674638256168252850316) (lf 3539285) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 8707854109071898083468) (lf 15638241449)) (node (node (lf 10256632912558071889926) (lf 85771570872336) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12550856883) (lf 1540278906820018198) (lf 2023639)) (node (node (lf 103914386186381) (lf 138552693194836) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 105181121517887267174711324) (lf 141304358756543))) (node (node (node (lf 9740061023700435124228) (lf 3227955) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56628003282983) (lf 15503777927) (lf 59930162274341)) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (lf 11611185293) (lf 8781650092566125265038) (lf 69826438291535)) (node (node (lf 14429905047) (lf 125354526933016) (lf 14429905047) (lf 14429905047)) (lf 6936804533563976614036) (lf 15101272279) (lf 1153055660596461752)) (node (node (lf 14966595735) (lf 139653278580836) (lf 14966595735) (lf 14966595735)) (lf 68723570810909) (lf 139103053652125) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (lf 2214830097) (lf 69823216705591) (lf 123710025162959)) (node (node (lf 86321394720901) (lf 3440961) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 1044953874766004360) (lf 56631493189671)) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 14430150867) (lf 2023669)) (node (node (lf 7969822190145161576596) (lf 123156577386536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651826838) (lf 104576584825608357357961242) (lf 1711436586065559612))) (node (node (node (lf 13221601413) (lf 3244315) (lf 13221601413) (lf 13221601413)) (lf 1008894837687255184) (lf 1441185969645944864) (lf 53332690051105)) (node (node (lf 44533509398537) (lf 3244363) (lf 44533509398537) (lf 44533509398537)) (lf 101716168319113) (lf 5167947789) (lf 9076870068535266164902)) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318457376912) (lf 121510330671253) (lf 2072821)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (lf 4228341811) (lf 68725718605853) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3424553) (lf 13355835527) (lf 13355835527)) (lf 125906229469349) (lf 125908377182341) (lf 9445746397715736690848)) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 7449747535) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 123154966773776) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 122610110881991) (lf 17114783927)) (node (node (lf 121506840682645) (lf 126458199326806) (lf 121506840682645) (lf 121506840682645)) (lf 8389107771) (lf 139103053766869) (lf 9445881521099734106302))) (node (node (node (lf 10268778631) (lf 3473717) (lf 10268778631) (lf 10268778631)) (lf 56628540203047) (lf 127008023044231) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3342691) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 1513254010252525584) (lf 1648386740299874350)) (node (node (lf 18143619768341) (lf 139648178307096) (lf 18143619768341) (lf 18143619768341)) (lf 9002857884217955877012) (lf 14564384921) (lf 8389615675)) (node (node (lf 14966546583) (lf 2064508) (lf 14966546583) (lf 14966546583)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3260675)))) (node (node (node (node (lf 1409359877) (lf 3522835) (lf 1409359877) (lf 1409359877)) (lf 6509830169) (lf 140200551866551) (lf 15101321423)) (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727649128487) (lf 181425459019852) (lf 13208337187768711561254)) (node (node (lf 117110136283283) (lf 3342703) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 14430134419) (lf 2007219)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 14832853147) (lf 141304224768221))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (lf 29139809902597) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 97316510998665) (lf 3211601) (lf 97316510998665) (lf 97316510998665)) (lf 8560118005452542083208) (lf 14832771277) (lf 197919140266024)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 9002984002601856041108) (lf 16980549861)) (node (node (lf 51129505521685) (lf 1490998) (lf 51129505521685) (lf 51129505521685)) (lf 12819341499) (lf 68725987057741) (lf 1720444884831944766))) (node (node (node (lf 7305658333200028598407) (lf 3195179) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692565637) (lf 56630687883271) (lf 194620404039779)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 14027448519) (lf 139104127590605)) (node (node (lf 100615582834823) (lf 139647641436176) (lf 100615582834823) (lf 100615582834823)) (lf 1387141674136125460) (lf 9076798002144061571222) (lf 17248985273)) (node (node (lf 121508719730829) (lf 125359358771296) (lf 121508719730829) (lf 121508719730829)) (lf 4094074925) (lf 139103322218709) (lf 9408965512754617893054))) (node (node (node (lf 92919001325701) (lf 3408183) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 13356277897) (lf 128108474179749)) (node (node (lf 15944596496389) (lf 3457381) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 15101206733) (lf 140203773255855)) (node (node (lf 10330320810210796666888) (lf 116558702215196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711958) (lf 123709622493337) (lf 13946306041455445753914)) (node (lf 12819030159) (lf 139100905906333) (lf 69825498701915) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (lf 15100813469) (lf 17114325175) (lf 17114587355)) (node (node (lf 11745239183) (lf 3342661) (lf 11745239183) (lf 11745239183)) (lf 10920940892388331929636) (lf 14631420108) (lf 131407143526599)) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 51132995510293) (lf 2023603)) (node (node (lf 1270064576834265106) (lf 117659824472116) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 101716973658265) (lf 14698569883) (lf 141304224653501))) (node (node (node (lf 2617434119) (lf 3178789) (lf 2617434119) (lf 2617434119)) (lf 55528357404677) (lf 14295867589) (lf 141302345490649)) (node (node (lf 114910844690577) (lf 3391829) (lf 114910844690577) (lf 114910844690577)) (lf 483373) (lf 13758931085) (lf 1908967)) (node (node (lf 47830433718279) (lf 3441023) (lf 47830433718279) (lf 47830433718279)) (lf 11289668611578937106450) (lf 47834326425623) (lf 16443547829)) (node (node (lf 85837127663781805736280076) (lf 123159530176596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325083) (lf 51132995575837) (lf 141304358985919))) (node (node (node (lf 22541666164743) (lf 3326251) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682362613892) (lf 15503843527) (lf 59930162520101)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 16040714439) (lf 138554371768524)) (node (node (lf 14429642899) (lf 100065759117336) (lf 14429642899) (lf 14429642899)) (lf 103916265447589) (lf 123709622509781) (lf 1153056760913526968)) (node (node (lf 8117414157133615939724) (lf 139653010145376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8389107757) (lf 139103322218653) (lf 17249050849))) (node (node (node (lf 10268844169) (lf 3522871) (lf 10268844169) (lf 10268844169)) (lf 127005875314855) (lf 14564335813) (lf 8707908163813707907236)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 1008921229322190992) (lf 139654017433774)) (node (node (lf 1261025489527668744) (lf 126454307012636) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107957927) (lf 1843417) (lf 17114816731)) (node (lf 999887088542466190) (lf 1135011022429847708) (lf 69825364451415) (lf 3383707))))) (node (node (node (node (node (lf 141838207991812) (lf 3178765) (lf 141838207991812) (lf 141838207991812)) (lf 1318945) (lf 4228309039) (lf 123710025195735)) (node (node (lf 15944059559941) (lf 3350935) (lf 15944059559941) (lf 15944059559941)) (lf 819750800968704134) (lf 1044949476048404616) (lf 61029942616103)) (node (node (lf 83417800140907063963435012) (lf 3211625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 6107619411) (lf 811059)) (node (node (lf 101715094446217) (lf 100066832859176) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925158) (lf 6376104027) (lf 68727732019293))) (node (node (node (lf 13221568645) (lf 3522841) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 1441185969645944864) (lf 9371954918371161194702)) (node (node (lf 927837190414786694) (lf 3342663) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716705222823) (lf 5436448781) (lf 9076870068535266394278)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 12550627475) (lf 138550545711156) (lf 12550627475) (lf 12550627475)) (lf 1531963) (lf 68725987057755) (lf 9445872513899808129212))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 15369543813) (lf 9445746397716005191888)) (node (node (lf 7674638256168252850312) (lf 3359063) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12483674284) (lf 1695823) (lf 15638241449)) (node (node (lf 10256777044238822162438) (lf 92368640737296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12282388627) (lf 1540282755446259734) (lf 2023607)) (node (node (lf 121506572230797) (lf 139652204838996) (lf 121506572230797) (lf 121506572230797)) (lf 1548349) (lf 123709890978005) (lf 140204578824383))) (node (node (node (lf 84122371432583) (lf 3375413) (lf 84122371432583) (lf 84122371432583)) (lf 30239321546759) (lf 127008023109831) (lf 13134568226422340206660)) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 1712209) (lf 69826438291503)) (node (node (lf 118209782145159) (lf 126454038577176) (lf 118209782145159) (lf 118209782145159)) (lf 9002857885867424759972) (lf 15101272279) (lf 2056315)) (node (node (lf 14966841505) (lf 1884262) (lf 14966841505) (lf 14966841505)) (lf 68723570745373) (lf 8265136760400524181660) (lf 3219847)))) (node (node (node (node (lf 9798992004) (lf 3522833) (lf 9798992004) (lf 9798992004)) (lf 6509830173) (lf 69823216672815) (lf 140202833862871)) (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 647245) (lf 61029808136231)) (node (node (lf 117108257235091) (lf 3211631) (lf 117108257235091) (lf 117108257235091)) (lf 16040452239) (lf 14698586323) (lf 2056437)) (node (node (lf 7969822186296669536392) (lf 125355600674856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653868811560468630) (lf 14967087323) (lf 14020088513050138345532))) (node (node (node (lf 11074183301) (lf 3277083) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 175926021586976) (lf 1585320401457348688)) (node (node (lf 82209907429036952849072140) (lf 3260747) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 6789194545579406164104) (lf 7315628109) (lf 9076870067985174806694)) (node (node (lf 7822230220957885309074) (lf 3416479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 97318323159184) (lf 9003002018649834406084) (lf 2007269)) (node (node (lf 18143888236565) (lf 123157516910646) (lf 18143888236565) (lf 18143888236565)) (lf 4228341787) (lf 53332555767885) (lf 69827243532351))) (node (node (node (lf 11208417415) (lf 3457321) (lf 11208417415) (lf 11208417415)) (lf 125905424130181) (lf 1026937276964839556) (lf 9445746396616225063072)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (lf 3288702989) (lf 6375989319) (lf 68726792429613)) (node (node (lf 10268893319) (lf 125353990062096) (lf 10268893319) (lf 10268893319)) (lf 29140480991253) (lf 118211661586583) (lf 16577781975)) (node (node (lf 103914386137229) (lf 1753174) (lf 103914386137229) (lf 103914386137229)) (lf 33539064504349) (lf 121510733455517) (lf 9445881521099733975230))) (node (node (node (lf 11342520455) (lf 3506485) (lf 11342520455) (lf 11342520455)) (lf 56628540137479) (lf 1035945575865442438) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 3375461) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 15101206735) (lf 140203773452495)) (node (node (lf 13745439023113) (lf 92369446043676) (lf 13745439023113) (lf 13745439023113)) (lf 9002857885867424645268) (lf 14564384921) (lf 8523833435)) (node (node (lf 12819062927) (lf 2080894) (lf 12819062927) (lf 12819062927)) (lf 103915996946589) (lf 9298167940976408625308) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (lf 6509830161) (lf 17114325179) (lf 17114603743)) (node (node (lf 1216014783430647814) (lf 3227973) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26940786647049) (lf 1695949) (lf 13208364209916567142438)) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (lf 26941189333009) (lf 14698569875) (lf 2056439)) (node (node (lf 1270046982634954770) (lf 139649252048936) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 101717107875993) (lf 14967070931) (lf 141304224768189))) (node (node (node (lf 1543577607) (lf 3440925) (lf 1543577607) (lf 1543577607)) (lf 55528894308389) (lf 55531042021381) (lf 1585320401457250336)) (node (node (lf 114908697043081) (lf 3244369) (lf 114908697043081) (lf 114908697043081)) (lf 8560118009301034123400) (lf 15906513101) (lf 15638257893)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 9003002017000365523092) (lf 16980549845)) (node (node (lf 51131384569877) (lf 138550679928886) (lf 51131384569877) (lf 51131384569877)) (lf 12685107379) (lf 53332555702301) (lf 1720444884026638398))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 1468220762757849094) (lf 15504023779)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 14966989007) (lf 139104127590573)) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 17248886969)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094074909) (lf 123709890928797) (lf 17249067261))) (node (node (node (lf 10268778629) (lf 3424567) (lf 10268778629) (lf 10268778629)) (lf 96218610196615) (lf 15638143175) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 3506533) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 14027432081) (lf 139654017630414)) (node (node (lf 1261025489527685140) (lf 117658213859356) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396146124410372118) (lf 1777877) (lf 17114833147)) (node (lf 14966513807) (lf 851282596235411612) (lf 53332690001999) (lf 3449251)))) (node (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (lf 10805780625) (lf 17114325167) (lf 140202699579599)) (node (node (lf 13892722831) (lf 3211591) (lf 13892722831) (lf 13892722831)) (lf 10920940888539839889416) (lf 1679437) (lf 131407143526567)) (node (node (lf 117108257235077) (lf 3539315) (lf 117108257235077) (lf 117108257235077)) (lf 3288702993) (lf 1531274456545771588) (lf 2056419)) (node (node (lf 10537361555) (lf 123157382692916) (lf 10537361555) (lf 10537361555)) (lf 12416622761) (lf 16846119067) (lf 141304224522429))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (lf 55528894275589) (lf 15369609413) (lf 141302345490641)) (node (node (lf 6493974569610265067656) (lf 3424597) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 163831125229612) (lf 15906611405) (lf 15638257833)) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 52232641372183) (lf 16443416757)) (node (node (lf 85837127663781805736230924) (lf 125358553464916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845889723) (lf 68725718556701) (lf 141304358953199))) (node (node (node (lf 22541666164741) (lf 3178801) (lf 22541666164741) (lf 22541666164741)) (lf 1026919682631049348) (lf 13893165191) (lf 55531981545509)) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (lf 11879686285) (lf 13893165199) (lf 130307430383788)) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 14564384981) (lf 1153056760913395896)) (node (node (lf 8117414155484147122316) (lf 126459138850916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389107741) (lf 139103053717709) (lf 141304291885280))) (node (node (node (lf 11342585993) (lf 3359035) (lf 11342585993) (lf 11342585993)) (lf 127004935774343) (lf 14564237449) (lf 9003056068993060733092)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 1728595) (lf 1007715)) (node (node (lf 101715094462613) (lf 1277980) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 15101272217) (lf 17114816699)) (node (lf 999903581619568790) (lf 1135011022027194524) (lf 69825364418639) (lf 3178761))))) (node (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (lf 2214830105) (lf 8523341879) (lf 140202833862875)) (node (node (lf 42333143965709) (lf 3375425) (lf 42333143965709) (lf 42333143965709)) (lf 1035923583082487942) (lf 1044953874094915720) (lf 57731273252903)) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745419407) (lf 5839151123) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 116559507521576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925142) (lf 6376087635) (lf 1711436586065690716))) (node (node (node (lf 10000375941) (lf 3162395) (lf 10000375941) (lf 10000375941)) (lf 123705863938193) (lf 175926021685296) (lf 1843297)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 6241755205) (lf 8781695141208057757862)) (node (node (lf 117110136283269) (lf 3309947) (lf 117110136283269) (lf 117110136283269)) (lf 97318457409704) (lf 121510330785989) (lf 1728691)) (node (node (lf 14698111123) (lf 139650057355316) (lf 14698111123) (lf 14698111123)) (lf 4228358203) (lf 53332555816989) (lf 9335178535360133824700))) (node (node (node (lf 13355786375) (lf 3375401) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 125908377247941) (lf 8302034753247350751392)) (node (node (lf 7674638256168252833928) (lf 3408215) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 5436465223) (lf 1908905)) (node (node (lf 10268893331) (lf 100065222246416) (lf 10268893331) (lf 10268893331)) (lf 12550824083) (lf 122610110882003) (lf 17114783975)) (node (node (lf 121508719730843) (lf 123159664394326) (lf 121508719730843) (lf 121508719730843)) (lf 4094124085) (lf 139103322218715) (lf 140203773386943))) (node (node (node (lf 9731907719) (lf 3391797) (lf 9731907719) (lf 9731907719)) (lf 56628540153895) (lf 118211393151111) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 53331750412305) (lf 69826438094895)) (node (node (lf 7896026202252887867526) (lf 1245208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9002857885867424759956) (lf 123709622509721) (lf 8523849851)) (node (node (lf 10403111055) (lf 138553901154406) (lf 10403111055) (lf 10403111055)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3227907)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (lf 2214797329) (lf 11732696719070832541742) (lf 15101321431)) (node (node (lf 112710479126669) (lf 3522881) (lf 112710479126669) (lf 112710479126669)) (lf 22542605918217) (lf 745549) (lf 13208364209916567371846)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715618958) (lf 14295916691) (lf 2007267)) (node (node (lf 7969822190145161576584) (lf 126455112319016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 14832853203) (lf 1711436585126035516))) (node (node (node (lf 13221666949) (lf 3293467) (lf 13221666949) (lf 13221666949)) (lf 29140078370853) (lf 175925887369248) (lf 12986944728738600452128)) (node (node (lf 82209907429036952849055752) (lf 3293515) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8560118009301034123428) (lf 7315496973) (lf 1908841)) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1466419) (lf 8117540287063797563540) (lf 2007253)) (node (node (lf 51129505521691) (lf 125356540198966) (lf 51129505521691) (lf 51129505521691)) (lf 8254906427) (lf 68725987057749) (lf 1720444884832075870))) (node (node (node (lf 13355901063) (lf 3522857) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 1630279) (lf 1859683)) (node (node (lf 5570224147) (lf 3539287) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 7449731143) (lf 1639370194458083372)) (node (node (lf 12282175639) (lf 1179664) (lf 12282175639) (lf 12282175639)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860085) (lf 139103053766813) (lf 9445881521099197104318))) (node (node (node (lf 84122371432581) (lf 3522869) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012546469894) (lf 14027382981) (lf 130307766132933)) (node (node (lf 29139004465171) (lf 3391845) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 14027448465) (lf 140203773452463)) (node (node (lf 18143619768329) (lf 98966515908636) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 15101272277) (lf 8523833403)) (node (node (lf 14966546575) (lf 139654889193596) (lf 14966546575) (lf 14966546575)) (lf 139100905971885) (lf 1826911) (lf 3326211)))) (node (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (lf 10805813401) (lf 12819292335) (lf 140202699612375)) (node (node (lf 9731956871) (lf 3260741) (lf 9731956871) (lf 9731956871)) (lf 57727649128457) (lf 1794253) (lf 13208364209366475784230)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 3288719377) (lf 981902380739747986) (lf 2023651)) (node (node (lf 1270064574820999186) (lf 100067638165556) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 12416639145) (lf 16846151899) (lf 141304224719037))) (node (node (node (lf 2617319431) (lf 3490077) (lf 2617319431) (lf 2617319431)) (lf 55528088969221) (lf 1459212463857246212) (lf 1585320401323032608)) (node (node (lf 114909770817677) (lf 3342673) (lf 114909770817677) (lf 114909770817677)) (lf 8560118009301034107016) (lf 14832738501) (lf 15638257893)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 9003002018649834291348) (lf 16980549813)) (node (node (lf 85837127537679366701088780) (lf 139650191573046) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16845873339) (lf 68725987057693) (lf 14093884496544365527102))) (node (node (node (lf 13745036271623) (lf 3260715) (lf 13745036271623) (lf 13745036271623)) (lf 810742502202318980) (lf 1468229558850871302) (lf 15436906723)) (node (node (lf 12013707411) (lf 3211615) (lf 12013707411) (lf 12013707411)) (lf 7315234829) (lf 16040730831) (lf 130307497500845)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136010772) (lf 9076798002144061472918) (lf 17248755897)) (node (node (lf 8117288054694580748428) (lf 1835104) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107765) (lf 139103322218701) (lf 141304359002337))) (node (node (node (lf 11342520453) (lf 3473719) (lf 11342520453) (lf 11342520453)) (lf 127005338443943) (lf 14564253833) (lf 9003074085041039229124)) (node (node (lf 46731190542357) (lf 3539301) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 123709085556881) (lf 139654017630382)) (node (node (lf 1261021641035644936) (lf 123155772080156) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036613654) (lf 14564368537) (lf 16980599003)) (node (lf 14966841495) (lf 1135011022429913260) (lf 69825498701911) (lf 3514795)))) (node (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (lf 15100813465) (lf 1144019321196298414) (lf 14967038159)) (node (node (lf 113811198713999) (lf 3227975) (lf 113811198713999) (lf 113811198713999)) (lf 10920940892388331929608) (lf 5436448837) (lf 127008828350631)) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (lf 3288670225) (lf 1531274456545771540) (lf 2056403)) (node (node (lf 12550643867) (lf 125356405981236) (lf 12550643867) (lf 12550643867)) (lf 12416622745) (lf 9224371956933029675162) (lf 9445872513900345131228))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (lf 10773132750418941878276) (lf 13758931077) (lf 141302345490593)) (node (node (lf 7674566190327676371080) (lf 3473749) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433773) (lf 14832738445) (lf 15638257833)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 1540282755446358086) (lf 2089207)) (node (node (lf 86322065875085) (lf 126458065109076) (lf 86322065875085) (lf 86322065875085)) (lf 12550824091) (lf 68725718491165) (lf 141304358887647))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 15503909063) (lf 59930430971973)) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 16040845519) (lf 138554371571884)) (node (node (lf 12282159239) (lf 117657945423896) (lf 12282159239) (lf 12282159239)) (lf 101716973625493) (lf 14564384981) (lf 1108019664322756792)) (node (node (lf 8117414157133615890572) (lf 1867876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33538661785629) (lf 121510330736797) (lf 3162371))) (node (node (node (lf 11342651529) (lf 3391803) (lf 11342651529) (lf 11342651529)) (lf 127005875364007) (lf 15637979273) (lf 9003074085041038983332)) (node (node (lf 29139004465157) (lf 3457383) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 5839167571) (lf 1007699)) (node (node (lf 101715094462601) (lf 138548935098396) (lf 101715094462601) (lf 101715094462601)) (lf 101717107859607) (lf 15101272217) (lf 16846119099)) (node (lf 999903581619568782) (lf 1564735) (lf 12913153249393756520526) (lf 3211529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27c622885f50a7d 0xe0e1c1871b0715 0xe2e40f892111c1 0xd8e1b1871306d9) (w 0xdb6090824f07da 0xd8a4f9c33d070d 0x1eca4fac1210492 0x13fc2a049f78ece)) (q (w 0xb8417181d493f3 0x27f637f87b293f7 0x184c100804f09c5 0x12124ffc2ff0606) (w 0x1d40064a018d7e 0x24b44774a0380d6 0x1fec4628544940b 0x28260bc8a079036))) (q (q (w 0x1e963d4870d0f49 0xcc43d4c0fd06a5 0x1d2430e854e9417 0x283e49b88c4941b) (w 0x206c508c93710e1 0xcc40ba83731427 0x24b44954a1581fa 0x1e1c50cc8df142f)) (q (w 0x286e36585b30c62 0x287602d805d0009 0x19ee33d870f0cfd 0xaf4206826106e1) (w 0x1fa441d88550482 0x143ef87e70fc2 0x287e18680a48cff 0x12fc510c58d0935)))) (q (q (q (w 0x1a92511c1d503b2 0x5d2512c71b0e4a 0x1c7c3e44a27827a 0x283c40d4a298e32) (w 0xdca516c5411457 0x21e4517c7b30e02 0x23343fa87f71276 0x182424d4a319192)) (q (w 0x150251ac6131467 0x4440064a378e0e 0x14b4298802f1473 0x14dc388852e9477) (w 0x14de38f85308a5f 0xdca51ec7350f3e 0x1dd43cf4a3f8662 0x147a521c7351483))) (q (q (w 0x1d242a94a4589fe 0x24d2524c151148f 0x29364948a4b926e 0x32527c78b0f66) (w 0x294e0a38a51829a 0x15462a887190aad 0x5ca52ac60b08b2 0x14ca52bc20701ee)) (q (w 0x296e0938a598886 0xf5452ec0f506a5 0x1f545204a5f8e0e 0x87c0c74a418e56) (w 0x298e2ba899894c3 0x29962c0857512b9 0x299e2c0857b12c1 0x14c2419c92d1065))))) (q (q (q (q (w 0x24dc45c4a69823e 0x248441a4a6b918a 0xd3c0de8a6d90d2 0x29be4968888869f) (w 0x29c63ae873f13d9 0x1d8e3b1870b0ec1 0x1e8a539c9251151 0x24dc46e4a758eea)) (q (w 0x18d453cc93514ef 0x1fec48b870894f7 0x29f63978758922f 0x1f5c3ba83ef0f45) (w 0x2a063ea875894ff 0x276c4ec87410d76 0x24844344a8393aa 0x15f42b589c6950b))) (q (q (w 0x23fc48a88ca950f 0x2a2e50888649513 0x1d8a546c41b0705 0x106c1c34a8f8d8e) (w 0x24b445d4a918e96 0x258a54ac8df1527 0x1b1433b4a978d82 0x2a6e53b88c49533)) (q (w 0x117c3544a9d8a7e 0x2a8647288e2953f 0x10ac31a8aa3911a 0x2a9653788668857) (w 0x1d72553c45f0aa9 0x248445e4aa98e56 0x6f429188351557 0x2abe3078552955b)))) (q (q (q (w 0x24f2558c6ff0f5d 0x10ec2964ab38fee 0x2ade3ba87a0956b 0x1d2431084610aad) (w 0x29a639e8a688aaf 0x154255cc2430589 0x101c3d94abb88c2 0x2afe1ce8a8e957b)) (q (w 0x29d2560c937110d 0x24944144ac38fae 0x50e40b81429053 0xdc440bca11110d) (w 0x85c0fc4ac5885a 0x222c5428356958f 0xd9a565c4251593 0x10ec2974acd8e36))) (q (q (w 0x2b464388370959f 0x2742569c33106a9 0x269256ac73f0e86 0x1d7a56bc7310e56) (w 0x2b6656b86c70e8a 0x270256dc7f7106d 0x22ba56ec9a3023e 0xaf4249885911b6)) (q (w 0x2b863a2875c95bf 0x44c571c34106cd 0x2b9e089800c95cb 0x32574c6c70ebd) (w 0xffc1c34aeb88c2 0x1fd445e852495db 0x6de2d881b7106a 0x216e15e87f110b5)))))) (q (q (q (q (q (w 0xe1a577c7110aa9 0x27f429f4af18e96 0x2bd6382866895e7 0x2bde1f887370f45) (w 0x14c2524c6211491 0x126a57cc5e10e6a 0x122257dc5cd0bbe 0xb1257ec4870962)) (q (w 0x24b44334aff85b2 0x2c0e38887a29603 0x2304582c8e510d9 0x1484584c355160f) (w 0x22fa586c3311617 0x1484587c8f3122a 0x2a5431b4b118cd2 0x2c5623085549627))) (q (q (w 0x10ec2ef81110a5d 0x2c661f88366962f 0xb1258dc2730705 0x2b0449a4b1d8826) (w 0x2c7e552842e926b 0x2302590cb130a49 0x1f543ad4b2391ca 0xe743ad4b258e7e)) (q (w 0x2ca636487a4964f 0x23e2595c60f0aa1 0x1db43d94b2d926e 0x1c643938388965f) (w 0x2cce3bb859e9663 0x148259ac5cf0935 0x216415e4b378e0e 0x2ce639f875c90b3)))) (q (q (q (w 0x192259dc6150c95 0x9f415a4b3d8b26 0x176c57b4b3f8d7e 0x14540d1859e9683) (w 0x2d0e4fe85408347 0x219c1b987f310e5 0x2d1e2db81bc968b 0x2c625a4c7510711)) (q (w 0x3258cc33d0e6e 0x26dc5a5c1530292 0x2d3e2038376969b 0xdd25a8c8170851) (w 0x24ba5a9c7fb10e2 0x1e2c1a98b55950a 0x2d5e07a85b707c6 0x24ba51dcafb1475))) (q (q (w 0x2d543c54b599242 0x2b9a5aec35716b7 0x16dc3c54ae7824e 0x122c011836a96bf) (w 0x14bc2ee84b307f6 0x143c24d800d0876 0x1ca25b0c7270a1a 0x126c1a08b638b22)) (q (w 0x14c4221843b001a 0x2d865738b610a66 0x177c21d81230a5d 0x1434287849b001a) (w 0x177c5674b659476 0x2da6286849b16cf 0x10ec24584b30a5d 0x1434287849b1406))))) (q (q (q (q (w 0x16443e987dc96d7 0x10ec24d858d0b96 0x2dae5b585330a62 0x2db608e810d0019) (w 0x1ec0c44b6b96d6 0x1d9c497878a96df 0x1f2c43489d10fea 0xcc418283d706a2)) (q (w 0x26244d58285046a 0x1c341d083990ea6 0x1cb44e487311336 0x26e439589cf0b5e) (w 0x28444944b718e5e 0x292438f87d296e7 0x2dcc1b84b758c42 0x2dce3b384070f16))) (q (q (w 0x2dde4ac839312b5 0x2ddc1cc839f132d 0x25741cc89a896ef 0x2dee3c9872896f3) (w 0x325bec40706e1 0x2e0608a8b7f8212 0x2e0e2038b5106e1 0x10a4537ca6f1255)) (q (w 0x2e1e08a8190970b 0x5260a48b4b1406 0x63c0c581091405 0x248444541498292) (w 0x12e436f4b899096 0x2e362cc86249717 0x2e3e10081f909b2 0x1a64028845b16d5)))) (q (q (q (w 0x110433e4b6b8d42 0x2e4e286849a9723 0x2da25cac77f0e51 0xb0c5b08a3b024a) (w 0xd4251dc285057e 0xe4c51d4b6196b6 0x1cbc2ba875f073a 0x2da638383529477)) (q (w 0x1ba42498a731219 0x24ec4668af2972f 0x21d443c87f50fee 0x2bce20385f706e2) (w 0x24ec5ccc9211191 0x1c1c55e8b9b8a7e 0x2bce2fb8af30e02 0x21d25cec7750f91))) (q (q (w 0xdc443ac93b1242 0x247c3f34b9f8f66 0x2e8e00288551743 0x19dc33e82e50dbd) (w 0x2e9e1f782c4974b 0x2e9a425c9211095 0x2e844554ba787d2 0x2ea624980051743)) (q (w 0x143f187e50285 0x1f9639087d28287 0xd1439487bb070d 0x2eae50c878a8f77) (w 0xda253bca7710e1 0x112c5d24bad9572 0x2ec61988350975f 0x124a5d9c91f1155))))))) (q (q (q (q (q (q (w 0xcf41b44ba19742 0x2ede2fb853e976b 0x2b12568c7fb15a1 0x173c2cf4ac5880e) (w 0x2b4446e4bb98342 0x2ef636986769777 0xdc25dfc4070859 0xcc41b84bc18e0a)) (q (w 0xfac1f982c49787 0x2f162f18b3487d7 0x1eca5e3c2350cd1 0xeec20f4bc994f2) (w 0x1fba1ddc20103f6 0xd0407247ef8fe2 0x19f416f8b8a8fe3 0xe741258679056e))) (q (q (w 0x147438186649797 0x23be3f988bb11de 0xd9c20882e10589 0x2f3619e89f306d2) (w 0x4845e7c10f0019 0x2f4e1a1872897a3 0x24a25eac8df0c61 0x23944664bd7941e)) (q (w 0x2b8a5edc87917b3 0x27d40068ae3821e 0x2f7e0878b1897bb 0xb125f0c2350535) (w 0x48458c4be38686 0x1e2c21189f697cb 0x2374494893b0c62 0x231446487fb0fea)))) (q (q (q (w 0x16bc3b384ff0a7e 0x2fa62038bc297cf 0x18942ca87770e51 0x16c4080851e8c4b) (w 0x126c36c82c497d7 0x1e943d187770ef2 0x18da5f6cbc507d6 0x2a8c2144a199432)) (q (w 0x2a743184bef8c62 0x266c10984ff153b 0x1d643ad854b073a 0x2fc62f785af089e) (w 0x23343fb887906ed 0x266c27f813d0a7e 0x18841ff85ef089e 0x1d045f88731132e))) (q (q (w 0xc14142869904be 0xf5c5054bf180a2 0xdc443887fb10ca 0x2fd654a863097e7) (w 0x1fcc46f82130c61 0x26aa5fbc5af1176 0x147c38384ff17e6 0xffc2f785af17ee)) (q (w 0x97c5f8862101fa 0x2fce1eb835297e3 0x27345fbc4ff0a7d 0x18c446e87fb118a) (w 0x1c343ac854b0426 0x113c2f78bf10f96 0x259c35086990e82 0x2e143c54bf18b5e))))) (q (q (q (q (w 0x268c10983d717f3 0x2a942144bfb8b5e 0x266a5ffc35317fb 0xe745fd4c0188be) (w 0xffc182875b050a 0x1f243e8870d0eca 0x1a64028874117e2 0x18c25f8c9670d42)) (q (w 0x84c1eb8bab9756 0x1f2c2f787651346 0x16bc1be83930fa2 0x300e54d863097f7) (w 0x1d6c386841b0f95 0x1a643a08bf117f6 0x1f225f8c9670d42 0x1d6c3b1870d0a96))) (q (q (w 0x2fee2ba87588a97 0x15d44e04c058e5e 0x1d6439789c0980f 0xa941424c09980e) (w 0x1d046044c0b85fa 0x2fc65f88c098d32 0x1e22606c77d0589 0x2f6c1ba4c0f94de)) (q (w 0x4f419885451823 0x305657989b29827 0x154a412c7f91049 0x117c4d54c178c32) (w 0x268a60cc51f09fe 0x3dc4b74c1b8e62 0x307e1ce89a2983b 0x24ba593c731164d)))) (q (q (q (w 0x1e1c2928c219556 0x19e433e86c90862 0x1e2c37f851e9847 0x1fdc49788c1184b) (w 0x21a6434886d0fea 0x3f42d783d71416 0x1a643a08b271346 0x24c45918c18984f)) (q (w 0x26dc3b383d70f16 0x3f413d85af184e 0x1d0434c8b271346 0x1fa43f380049833) (w 0x278c3968c22984f 0xd5c380822d046a 0x16bc1eb886906a6 0x1fd445e851e9847))) (q (q (w 0xd4c4978707117b 0x19da614c8690f16 0x308c4ca4c2b8e5a 0x2fc460c869f0d32) (w 0x308e604896701fa 0x13fc28f8a6b176d 0x30be383851e985b 0x30c643388bb06aa)) (q (w 0x16bc619c3d71851 0x1d9c604896701fa 0x67c0fe4c239846 0x197c331829c986b) (w 0x1474318878702e2 0x211c45c88dd1252 0x30b45db88c50ff6 0x1d9c4cd84ff0bee)))))) (q (q (q (q (q (w 0x260c4d3899f08be 0x97c22787310e5a 0x17dc5f341718b5e 0x113c22f899b1307) (w 0x30de57989cc97cf 0x97c4d9845f089e 0x1d6c5f383931873 0x30643a08c2302e2)) (q (w 0x1a644b38bf11812 0x5e20b8cbf113da 0x4cc1bb4be780be 0x302607e8c3297e3) (w 0x5d2489c85b1225 0x12a43c34c198266 0x9fc5f183869847 0x30ee19e83649867))) (q (q (w 0x21ea427c7f9109d 0xd04006487b8ff2 0x30fe1b389f5187b 0x2b4a620c2770589) (w 0x1fe44374ad381fa 0x2e8e5d182bc8ff3 0x30c25dac3931769 0x10c433e4c4381fa)) (q (w 0x22ec6218525045a 0x21a41a94c4381fa 0x3f4623c701188b 0x16bc604cc0907ae) (w 0x16bc60489669893 0x215642a82bc9897 0x1992626cc210a3d 0x22ac2494c4f8dfa)))) (q (q (q (w 0xfb41f382c498a3 0x30fe1ce8c3f07db 0x2eb2629ca6f0f1d 0x1e2a5d6c721076e) (w 0x24ac28e8c558dfe 0x1f4a62bc7f31176 0x1f544f14c59860a 0x1f544f54c5b93c2)) (q (w 0x167a62fc9ed18bb 0x1dec30d8c618342 0x219c496881c98c7 0x319e07b897c98cb) (w 0xd9a634c02d06cd 0x3f41aa4c6b85c2 0x307607e8c1c98db 0x30ea070c0e10691))) (q (q (w 0x222c2164c6f8726 0x31ce0cf83c298e3 0x19e263ac39313e5 0x1c043d94c778daa) (w 0x5e263dcb7d18f3 0x207263ec3771426 0x32062908c7f9526 0x12641c5ad0a39)) (q (w 0x2f72642c7e10fbe 0x22ec28f4bdd873a 0x22242174c878fe6 0xd9c0168bce9913) (w 0xcf41c983ed18de 0x322e6168c5e979f 0x2192646c0df0e51 0x24544264c8f941e))))) (q (q (q (q (w 0x150a648c821109b 0x13fc09e8a271456 0x233455987ae9927 0x18d43808bb70996) (w 0x8d42fa8c6d18be 0x224c45584390926 0x1f7c3f387e10fd2 0x16c02e8137000a)) (q (w 0x23740bd81750a42 0x13fc40d88651172 0x168c2d6821301fa 0x32562d886309567) (w 0xcc464bcc110a85 0x4cc2a24c99827a 0x327620d87d29937 0x327e3988c491345))) (q (q (w 0x1e1c3c582d515bd 0x127c3808337080a 0xdd41bb85f50be2 0x21e428e86310c6e) (w 0x1fdc45c88dd1252 0x150c46288cd0ff6 0x84c27f85af027a 0x113c12f89b31943)) (q (w 0x36406987ba9947 0x31bc1b3802d001a 0x31d23ddc33d0726 0x5d4214813307fe) (w 0x22ec3f9881d1112 0xe4c5484ca58a3e 0x165428b4ca7867a 0x303439487d301be)))) (q (q (q (w 0x2ed41708ca70702 0x1eec1e28ca501ce 0x9fc4d18519067a 0x1a8402887411946) (w 0x16bc27f8c9f0d3e 0xf7465247bb8426 0x9fc5e7898101ee 0x32843dd89a7136e)) (q (w 0x97c3a0844f0426 0x13fc64f85af00a2 0x2f3e63f81748f77 0x260c3dd4c9f8a3e) (w 0x186c3e947bb889e 0x31243dd4ca18ef6 0x328e31387dc8f77 0x27ac0b887bb1399))) (q (q (w 0x2f520b8c96708be 0xa123ddc7f30bde 0x4e40bc4bd5987e 0x30c411a89c8987f) (w 0x2732618c0fd1886 0x317c07e844f185a 0x1e0c62f4c2d8f06 0x18c27384929887)) (q (w 0x1fa43fe88ab1566 0x143ef87e70fc2 0x18d409b813b002e 0x23740ba817b0a42) (w 0x23143fd881b1172 0x13fc62185f7176e 0x3f41098783089e 0x2ace61685a30b5a)))))))) (q (q (q (q (q (q (q (w 0x222c40fc921103d 0x2732652c175185b 0x2f940064ab39566 0x1441c9897d17be) (w 0x25c4579898097bf 0x30562278c14994f 0x7fc5c7819d02cd 0xcbc4a986250432)) (q (w 0x21e40bc837500be 0x23343fd87f71036 0x4f422d8543118a 0x113c60a89b7132a) (w 0xc14312c2130c4e 0xfc45ee8285060e 0x97c2278bdf194e 0x2acc4d1869f00a2))) (q (q (w 0x117c0b8872b0faa 0x254e27f874112ce 0x2ace2fb8c03176d 0x322a5eec4ff193d) (w 0x113c4a985b101ee 0x254e4b381710f06 0x27325efc22d0531 0x1f2a4a9c45f12a6)) (q (w 0x4f44d94c038eea 0x117c4b389cd1917 0x32ae27f8bb69953 0x300c22789cd13da) (w 0x1d6c3508ca906fa 0x1d040b8872b12a6 0x32a6462845f0d32 0x16c440e892d1861)))) (q (q (q (w 0x266c60e897502ea 0x9fc1c9898917da 0x1cac3a0875b04f6 0x30c45a789aa9863) (w 0x1a6412f844f1956 0xdda5a7c2130d3e 0x300c4d58cad87fe 0x97c3a089d11862)) (q (w 0x30c427f85429863 0x21c44628ca9169e 0x116c34f86a1089e 0x117c34c817112a6) (w 0x26025a7c9670426 0x13fc5f68c3197d6 0xdf460189d1134e 0x1cac3a0827f0726))) (q (q (w 0x18c42d889709953 0x2e7418285ef17da 0x1d6c65489b71806 0x1892654c72b0e82) (w 0x2fb4183830504ee 0x13fc55985b1194e 0x14412f844f1356 0x32be3d582130d3e)) (q (w 0x132c63687010f5d 0x22ac21c8493046a 0x1f843f4893b1126 0x168c3ef87e70fea) (w 0x148446486350b5a 0x2acc09b805d143a 0x25b427f8cab0bee 0x1f7e60e897512de))))) (q (q (q (q (w 0x17dc4cd8a5f17d5 0x5ec3ef85b10c62 0xe4c5f68c1d02ea 0x32a4657827b04fe) (w 0x116c3ad86a1089e 0x1d040b8872b12a6 0x259c109845f0d32 0x237445c88651036)) (q (w 0x25d23efcb4f0ff6 0x17bc5f686310b62 0x27446018b9d060a 0x2f5418386248fc3) (w 0x300c4d38ca7164e 0x1fdc43c837707fe 0x150c07380f7119a 0x13fc09e8a271932))) (q (q (w 0x84c22d869f0fc2 0xdbc61b88dd1036 0x1fec3ef86a100a2 0x1a643a08953169e) (w 0x259c22f81710e56 0x244a0b8c44f04be 0x1ecc17d86e90806 0x5c460346258f5e)) (q (w 0x1cac34c87590dd3 0x2b0446247df8e82 0x1fa619883748fc3 0x14c23fac1711381) (w 0x5d431b80e70b42 0x27323fbc81b11ba 0x126a464c5f708be 0x1ca43bb8793156a)))) (q (q (q (w 0x244e272848a8f27 0x14bc46e80210c6a 0x23142d0843b0ff6 0x2edc559849b001a) (w 0x1e4c27e850d0a1e 0x116c4e6844f0426 0x1ba43af837b08be 0x1a7c34c80510e82)) (q (w 0x1f7c3fa88c90e56 0x30544e646e992ce 0x317c3748c388f27 0x28ea374c7df0f06) (w 0x1a7c34c874108b6 0x15d43af47df80a2 0x254e46e86309193 0x266e2a1870706e9))) (q (q (w 0x150a51dc44b0cf9 0x23144cd4ac18e0e 0x30b40bc499b90e2 0x101c5fc4b4f885e) (w 0x5c43ef89c097ab 0x1f7e3b38bd482e3 0xe1a5eac3d70f11 0x5ea5f6c7130ea6)) (q (w 0x2d445e14c1581f2 0x4cc2f78552986f 0x6740ec4c398c62 0x1442ba8b64994f) (w 0x1eac6514b658e5e 0x1c043c54ca98dd2 0x24ac658c353195f 0x2ffa495c7f310ce)))))) (q (q (q (q (q (w 0x1ca43e9832f07fe 0x10a2659c50d0ef6 0x1fcc1ff8cb59112 0xd4c3b288670fa6) (w 0x3d41eb821316ae 0x32dc3dd8866996f 0x3d41eb821306a6 0x248c41347bb8b6e)) (q (w 0x30de1eb8c36904f 0x1fd465bc45b16c9 0x1fdc314878a9973 0x266c2ba87fb1252) (w 0x304c09e84fd0dfe 0x18a6397844f1932 0x97c314845f12e9 0x259c10989b30fea))) (q (q (w 0xdd2314ccb907ae 0x237c2af850b1872 0x1fec3f989d110e2 0x1bfc43288671932) (w 0x16dc3dd8b5706a6 0x113c1eb862901ea 0x1fd4350825f0e82 0x84c4d983311952)) (q (w 0x2c141a9462992ce 0x1fce0ba87bb9046 0x219452f8cb712fd 0x326409e899b0ff6) (w 0x113c314845f139e 0x1fd4374896704be 0xcbc1c346299366 0x1ba637489ea8fef)))) (q (q (q (w 0x26523fdc1330401 0x1ca2433c9890bee 0x392438c50f068a 0x2c1608889d1833a) (w 0x1f4a61cc50f068a 0x18a44d14ca9882a 0x1a643a08c0502e2 0x5c44d146298fea)) (q (w 0x24c44368cb082e3 0x219c5d08a1c996f 0x122c21d849b1966 0x129427285ef0bea) (w 0x18c402a81370b12 0x5d40dc81bd0c6e 0x208c41b88e302f6 0x16dc4e68cb711ca))) (q (q (w 0x117c350869f01ea 0x259c1098629072e 0x15d43af845b07ae 0x1fd439786990e82) (w 0x116c5b2897d02e2 0x30020b8c6e90fea 0x26943ea89a715e6 0x113c12f8b77073e)) (q (w 0x1d7a2c4c17102d2 0x1d042c486298b02 0x162656b81710d32 0x162434fc5810eb1) (w 0x2b5c0b886990e82 0x15e4397875e8b13 0x16c410b897e8dd3 0x8144e784ff1566))))) (q (q (q (q (w 0x25fc45c8bea8feb 0x1fd44628149126e 0x273c27f8c5f1956 0x1d7c3b1872b1386) (w 0x1624227845f0b02 0x1a640b883990dd2 0xf544be47f58e82 0x219e49b8846906f)) (q (w 0x76250ec5e10a61 0x1e4c62f4ad78342 0x1a643a085810eb2 0x97c0b887f508be) (w 0x16c45898bea8f27 0x21e45f44b1389fe 0x2d9665588cd11ca 0xe843b14b7793de))) (q (q (w 0x1f2c18282850b02 0x97c4e78b6513de 0x1a64028844f0e82 0x1c342c481710d42) (w 0x1cbc4e187f5136a 0x2d9622f87930e56 0x117c4e78c5d16ed 0x1cbc4da89c316ca)) (q (w 0x16243fa87930e56 0x62a2c4c44f04be 0x4046224793842e 0x3540fd47f587c6) (w 0x2d965fe83509387 0x2dde2c487831945 0x154a5d0c3a10dd1 0xc145b54bfd8a16)))) (q (q (q (w 0xefc3944c01850a 0x239465b43c18782 0xe640a44c459182 0x124c53988d68293) (w 0x32a2659c60314e7 0x1cc0064ca98efa 0x4cc0fd8187033a 0x251c1d08331192e)) (q (w 0x97c182841b050a 0x32e60288b81089e 0x24dc18387fb1335 0xe844948947050a) (w 0x1d943af878b0732 0x1fee12f87d30e1a 0x1fec18280a51971 0x2961eb8051089e))) (q (q (w 0x16041d0807f0321 0x5262c081488ff7 0x288c0c4819d1405 0xb0c64b83f70266) (w 0x251c1428331057e 0x160405287fb0292 0x97c4a18b8108b6 0x1a64028844f0e82)) (q (w 0x16243c181710d42 0x85410682050696 0x13d4650849a814b 0xbf41838305018a) (w 0x1fec14243f780f6 0x266e0288b810292 0x1fec0c883990509 0x311428f4a238b02))))))) (q (q (q (q (q (q (w 0x1ec1fb8a2301ce 0x1a84028874108b6 0xfde2c485af02e2 0x273427f85af014a) (w 0x8142c483d716ee 0x87427f83f6814b 0xf5c5bb89cd02e2 0xc7c21743f78b12)) (q (w 0x22343fd89911447 0x25f44728b81042e 0x2c4e31b8b1311c6 0x85c4cd85ef18b1) (w 0x2fac3b2897d0a7e 0x24c445d88c50f16 0x2374472892d126e 0x16bc22788e311be))) (q (q (w 0x2f0c4d948bb89fe 0x1d943e983ff0836 0xf5c43c89310f16 0xcc40a08c96918b) (w 0x1410b81491366 0x2fac00d80f112fa 0x2394460851d0a3e 0x22ac48f87e7118a)) (q (w 0x18c42f785f10926 0x2c4c27484e71176 0x144227825f129e 0xfdc1eb84ff0b5e) (w 0x2ddc4e686a1014a 0x2963a081710b12 0xde40a4cbdb0a85 0xfde37489c086f3)))) (q (q (q (w 0xc143f3cb6b1381 0xe843ab8753050a 0x5c431380510e82 0x1d041fb836f014a) (w 0x22ae05281710d32 0x53c20d87e51521 0x1a643a086e91352 0x2de23f2c1710d42)) (q (w 0xe843ab87531802 0x1d0445587e50732 0x5c40b4862700a2 0x1f9a3f2c0a516ee) (w 0x29431387410ea6 0x1f942c08b770f86 0x1d0405283f702e2 0x2922052c1710d32))) (q (q (w 0x2dd21fbc56d0e22 0xe641d08285060a 0x1442b683f70ebe 0x1a643a08b77014a) (w 0x1d7a052c1710d42 0x268a1fbc39f0e62 0x2944d147c3873e 0x1f9617083fa814b)) (q (w 0x1d04052858107ed 0xff2052c1710d32 0x1d821fcc3f90582 0xa141d083fd8b02) (w 0x5c434c80510e82 0x53c1c347e7814a 0x1d041cc83fc9157 0x22ee05281710d32))))) (q (q (q (q (w 0x17dc460c7671579 0x27042bc8a7c918b 0x1f2c386869e91c7 0x260c22f8b709337) (w 0x113c2c087630eb2 0x5c4052805111c6 0x16243a086990d42 0x1f9c182899b13da)) (q (w 0x1d040b880a51176 0xa12052c6a10d32 0xc141fe83990742 0x5c602889ed1336) (w 0x1d641fec57b13ad 0xc142c4c7cb0e1a 0x27023f3c051050a 0x27342b88c9909fe))) (q (q (w 0x259c4eb89a31366 0x113c12f870d0eb2 0x238e54583529177 0x266e216881706ed) (w 0x2c9c45d86150f91 0x1d0434c80a50fce 0x304c4ce4b138d42 0x2c4c4b089ad138e)) (q (w 0x97c45d87c90bde 0x2943f38b27089e 0x1f9e3a086990d42 0x1c343ac856513ad) (w 0x1d043f386210f92 0x1f9e05286a10d32 0x1d043f3837d0b11 0x162605286a10d32)))) (q (q (q (w 0x267420d8c131359 0x17bc2bd8a67138e 0x1c3439887cb0f92 0x16243ad87610a96) (w 0x1a64227874104be 0x1d6a2a5c0a50d42 0x1d622c4c7310726 0x152c4f647618af6)) (q (w 0x1a8434c874102e2 0x152e25c867882e3 0x14ba34cc57f07ed 0x81c64947e78862) (w 0x213c14d48bb81ee 0x2dae1eb842e9627 0x275a5b8cca5085d 0x5c44f68b758fb2))) (q (q (w 0x81c2174171814a 0x16f43fa4b7787ba 0x2de610b87fa8feb 0x30a2455c3991155) (w 0x199a5edc3e30b7a 0x23c4600c3550e0a 0x24bc448892110de 0x1cbc464486f9266)) (q (w 0x1a3c37e87b69193 0x311607b89708f6f 0x147a051c0a303fd 0x248449d4c598b7a) (w 0x1cbc2b8875c9933 0x1ad432a86a8994b 0x2d644784cb98e82 0x2d66305854e91e3)))))) (q (q (q (q (q (w 0x31a619e8c6918dd 0x32ee28886050a9d 0x3265ec5130aa9 0x29ac28f4cbf82ba) (w 0x18543e64a6b93f2 0x15ec360875e9983 0x16f4626878a9987 0x33165448542989b)) (q (w 0x331e02780510711 0x1bea664c5eb0c89 0x1b9456f4ccb89b6 0x1c0c3494ccd8dc6) (w 0x334632a86a4999f 0x15ec669c6bb0ebd 0x335e182828699ab 0x335a66cc045031d))) (q (q (w 0x15541c48387198e 0x8c1b44cd782ae 0x1a4a66dc11b0322 0x233438288e51202) (w 0x19321bcc54306f2 0x24062eb88cd89e6 0x1b2c2918c210f19 0x23c433345238866)) (q (w 0x1e3636682310f1a 0x1e82587cb0f0cc9 0x326447e4c218d92 0x23fe48a88fe9933) (w 0x1e3266ec60f0c95 0x219c47c43e587ca 0x219e03a8b868f1b 0x62a479c91511e5)))) (q (q (q (w 0x1d7a47cc18f0042 0x1d0435a89158e5a 0xd9c1d987e499bf 0x26c18747e586d2) (w 0x97c22786a899c3 0x339613f838499c7 0x2ff2667cccf0a85 0x8c1b14bfd8ab6)) (q (w 0x1341424ce78042 0x2bfe17f8afe99d3 0x14ca675c0470d51 0x1c941b24ced823e) (w 0x1d1c3544cef8e1e 0x1c3c392836899e3 0x1fbe3f7800499e7 0xe2267ac6050aa1))) (q (q (w 0x25c0624cf78506 0x2c7620c8b1c99f3 0xfea67dc5bd0f15 0x9541b44cfd8586) (w 0xc241c24cff8e76 0x1dd420c87cb1a03 0xc141c44d038e96 0x1ed2682c33d13e6)) (q (w 0x34141624d07926a 0x1a42684c7150ef2 0x1d3c6724d0b8ca2 0x34363a789f299cb) (w 0xda2687c4630911 0x18345234c6b98d6 0x344e18f894e9a23 0x223a68ac6410321))))) (q (q (q (q (w 0xc1c100488f9122 0x27ca68bc4170706 0x34145e64d19963a 0x34663a58d18979b) (w 0x138a68dc7670f15 0x340c5d34d1d813a 0x110412c4d1f867a 0x11402480bc9a43)) (q (w 0x349606c87289a47 0x349e00580070255 0x1ed2694c04d0709 0x248447e4d2b9932) (w 0x24862e9853091fb 0x3162696c5ef0c91 0x13fc5354d2f8202 0x34c616f867894d7))) (q (q (w 0x34b2699c14f0315 0x1d9c3d84d2d8b42 0x124c5d988949a6b 0x53c5484bb38872) (w 0x10543e64d37867a 0x1f4269ccc0d058a 0x27aa3e7c7cf0e2a 0x9623e8c97d18b2)) (q (w 0x287a69dc02905c6 0x158c52a4a1f89c2 0x31be3988c6e94ab 0x2ed263ac74518e9) (w 0xefc0704bb58e62 0xefe3a2858881c3 0x29fa2c4c3911a6d 0x5842ab4a7f8e6e)))) (q (q (q (w 0x2cfe0368b3e8aaf 0x31da5c8c7391721 0xe4c6344c778e66 0x22ae3a288aa98d3) (w 0x2fb251dc7391475 0x1d0466a4bed8e8a 0x33b639e8cec99ab 0x30ca56cc39715b1)) (q (w 0x1c345d64c338e9e 0x2f6e0808bda975b 0x2eba291c5b90a45 0xc044ff4baf8e72) (w 0x2f2e3988bca93ff 0x123f6c7ed0009 0x1fac00247e38fc6 0x1fae40780d0800b))) (q (q (w 0x342407c81101a1 0x214415e40d19026 0x204e42982bc9023 0xcea15ec8570579) (w 0x21f41d8433b90c6 0x214e43f83b090a3 0x124a1d8c8810761 0x22a42494857914e)) (q (w 0x21f6456849290c7 0x124a43fc8af0925 0x23442c544939162 0x220647586528b17) (w 0x1c22329c8e90ca5 0x247438448a79232 0x1c2648d87089153 0x1faa3b9c9270ee5))))))))) (q (q (q (q (q (q (q (q (w 0x24dc42847eb926e 0x162e49b858a90a3 0x214a407c92d101d 0x24b44534853925a) (w 0x208e4728822914f 0x203241cc8911071 0x2244068480d9122 0xec644883b081a3)) (q (w 0x215a408c9231021 0x24943f148579246 0x204e49288128fc7 0x2002431c92510c5) (w 0x247c41e4801923e 0x224648f8894907b 0xcea44ac91f113d 0x243c44b433b923e))) (q (q (w 0x227e48788a0912f 0xaf2002c90f0009 0x243c43e42bd921e 0x201e46d880690fb) (w 0x20ba405c8db1015 0x236c44c482f91b6 0x228646d88a29133 0x1fb2451c8db11b1)) (q (w 0x236c43f47ed91b6 0x20c6442883090ff 0x200a422c8851089 0x22144044803910a) (w 0x22163988c689013 0x2f2a456cc330705 0x1d4466b48af8d86 0x234611a8c009163)))) (q (q (q (w 0x236611a8af506a1 0x143c46dc4430019 0xf541eb897e91cb 0xcd41998ba291d3) (w 0x31ac011825891d7 0x281446c490f86d2 0x1d3c35448d99602 0xdca48dc27b1233)) (q (w 0x247e49f891d90f6 0x126a491c7e50709 0x1e8a492c6070c22 0x24b636e892785ce) (w 0x14c429784b90e3e 0x24de2e98a3d0e6a 0x2cfc15982d904b9 0xd9a57ac27d0d7e))) (q (q (w 0x1c843be8c6b07f6 0x2f2e1a0836887f7 0x2c745784c018496 0x31a621885329867) (w 0x19a416784a915bd 0x9241b44cd78cce 0xfee38683fa9a6f 0x25be1eb83dd12dd)) (q (w 0x32496c92d0f3d 0x28c44fc4d3d8a1e 0x21ac47986669a7f 0x2c7e58f83509a83) (w 0xd926a1c76f1579 0x224c21b4d45805a 0x140c2808ba89a8f 0x16c407b8b209a93))))) (q (q (q (q (w 0x352e63f85249643 0x35362d880f702f6 0xd4a6a7c2e50db9 0x2cde5808a93166e) (w 0x2e8a614cc471851 0x1f32623c26304d2 0x4d46134d518eea 0x2cbe2f98b2e9aa7)) (q (w 0xdac36e87210f4d 0x77c69d808d011e 0x1c7c2aa4d558e6e 0x3566079817a9aaf) (w 0x5126adc2671a15 0x31ca0a2c0051032 0x14445dc4819867e 0x3925dcc7770c32))) (q (q (w 0xd046aec51302b6 0x147a6afc10f033a 0x147a6b0c5b101ee 0x4e43f74d638c56) (w 0x5ec0bc80fb01da 0x4d407681749acb 0x17402d87ee9acf 0x18c26b2cd671aca)) (q (w 0x17cc5978d6794f2 0xce41b94d698b46 0x14726b6c1351ad7 0x17cc3184d6f8b46) (w 0x18846a84d718b46 0x1d246a84d738e92 0x35de2d08b289aeb 0x2a4c52589fd0a3d)))) (q (q (q (w 0x35e631888df11ba 0xdca6bdc6170935 0x93c1b54d7d8e0e 0x56c006424f8242) (w 0x3606310854e9aff 0x360e09a80e902e9 0x120a6c2c2670d25 0x4942984d8788ba)) (q (w 0x1e8a6c4c7370bc2 0x11645064d8b897a 0x363e2ee8ab49b1b 0x126a6c8c1270a61) (w 0x365630f8d938c32 0xdc26cbc0e90fd9 0x9941ba4d998e02 0x22c03880c69b37))) (q (q (w 0x33e60338cf89b3b 0x2aea6a9c1391aa5 0x292c5174abb82c2 0x239c46e887b145f) (w 0x36862d786369b3f 0x32ce3c587691965 0x154258ac1611629 0x1dac3c54da38c3e)) (q (w 0x321e8c3d11b4b 0x296a67ccd9d19f2 0x5840064a5b8e7a 0x32fa6d4c15b1b4f) (w 0xbcc3d84cbf82ca 0x35942494dab85e2 0x218c4594dad9366 0x58c2aa4daf89d6)))))) (q (q (q (q (q (w 0x215c48386d09b63 0x36aa6d9c2cf10af 0x36d617882ef1b32 0x36de3a6845f0a9d) (w 0x126a6dcc2cf0da1 0x1fbc44d4dbb88b2 0x154a44dc01b086e 0x36fe2858dbd8aba)) (q (w 0x3542670c41719c1 0xcec42a4dc18836 0xbc41b8433b8756 0x370e165878e8757) (w 0x1e1a6d2c3cb1b49 0x313e365849f189e 0x342a6e2c03d0d25 0x5ea6e3c2f305de))) (q (q (w 0x35226e4c05d01f6 0x372e28f85250866 0x373626684d10d1d 0x27ba6e2c03b1b89) (w 0x19443324dcf8c42 0x124424784ea9ba3 0x129c256866c9ba7 0x3b407485c28cdb)) (q (w 0x314443e8c2711a6 0xdac39087a29bab 0x36ce2568db29baf 0x37666dc885b1215) (w 0x376e201876f0f65 0x375a6eec4ad0cc9 0x117c3514dd78e6e 0x3786364879e9bbf)))) (q (q (q (w 0x17e431a84cb0f5d 0x379620184289bc7 0x379e3c2865b122d 0xe326f4c0310019) (w 0x16c61f4deb84fe 0x37b600c829c987f 0x33e07680cf0a3d 0x2a9a6e1c2cf1b85)) (q (w 0x5d26f7c50b0aba 0x49c0064df19046 0x2084426829e9be7 0x5ec64882a09beb) (w 0x37e637e8de29bef 0xe326fdc3ff0f65 0x17bc2a84dfd82c6 0x309c45a4dff8266))) (q (q (w 0x17c6e584eb01da 0x128c47748b580b6 0x202445b48ef893e 0x2026252808909d6) (w 0x17a2700c76f0f61 0x1b3a701c533096e 0x3142702c87f1212 0x13942444e07912a)) (q (w 0x382e1ed8ba29c13 0x3792706c4a315bd 0xc6442c4de58796 0x292c3d94e0f8626) (w 0x86467c4e11910e 0x180c4518e0e99f3 0x20e421481bb075a 0x12943c78933111e))))) (q (q (q (q (w 0xf74264848f0d96 0x24bc6d28812891f 0x22d42758aab1166 0x103a275c05d00be) (w 0x2e2414f440f9106 0x3cc0dc4603885a 0x1da441787ed0336 0x360c6d2878b1c1e)) (q (w 0x209441c8a17187e 0x220e1ee88e711be 0x281450b8c4f1965 0x228e264842f1112) (w 0x1d4423081650aa9 0x22d644784289167 0xf245c4ce110851 0x360e6ed8ade9967))) (q (q (w 0x376e40f888b0851 0x10b2708cc2d02f5 0x1de43d34d079a0e 0x36bc53d8d829c27) (w 0x385618f83130632 0x28ba695cd2b1ab5 0x28be21688871422 0x199270bc78d053d)) (q (w 0x1b2c24f878711e2 0x356c26786929c33 0x386e13386510d62 0x36de2ae850b1b6d) (w 0x115270ec6e10f5d 0x359470d8693114a 0x239c46e8825165a 0x1a4a70fc2670ca2)))) (q (q (q (w 0x36bc22a88ef11f6 0x22dc6e988a50ca2 0x20745498dca916f 0x22dc3f78d6501da) (w 0x387c4128c3e916f 0x2e1468d48ef91ce 0x359e6b389f6970b 0x22de13386b1116d)) (q (w 0x35b26e9c4c90c61 0x124c6138d651426 0x221412c4d6598a2 0x387e1c987311876) (w 0x2eaa708ce110859 0x1c743524e218ece 0x389643d89029c47 0xf745fc4e2786e2))) (q (q (w 0x303c2144bf98b6e 0x17e42f9887e981f 0x284e50983769c53 0x38ae2fc85f318a1) (w 0x38b63b78337173d 0x38be21a84331ac9 0x38c62d880f71af1 0x211a6b7c5011add)) (q (w 0x292c63d4e3395a2 0x157c2984c7b9422 0x24fc3da4e358a16 0x38e637087b49c6f) (w 0x1a4a551caa30c61 0x1ac432882671c2e 0x38f641181729c77 0x2ada71fc1631521))))))) (q (q (q (q (q (q (w 0xcf471f4e418faa 0xa7c64881789c7f 0x18c42d68d649923 0x16bc3184e439ae2) (w 0x391e27486369c8b 0x18d2724c5b70c61 0x26d2725c17b0716 0x34ec0ea4e4d8b5e)) (q (w 0x28441b94e4f86d6 0x1efc3554e51910e 0x296a729c45f1b6e 0x10fc2454e558a16) (w 0x39546bf4e5789ea 0x30fc45b4e599b7e 0x18dc48184c9104a 0x23bc13386930c62))) (q (q (w 0x117c4f286b10ca2 0x13bc24d48b7889e 0x122457e85111cb7 0x3c03888b70a9e) (w 0x31742d78d5f001a 0x277c4e0897d129e 0x15a42ab86210e86 0x244e21889129cbb)) (q (w 0x26ca72fcc53085d 0x39641c987551cba 0x1d0c2b486210aae 0x5ec63f8c589cbb) (w 0x123c6d784eb0a02 0x220c31886370992 0x3dc2d783130632 0x2a4c27e87d0891f)))) (q (q (q (w 0x10bc0998889148e 0x3dc1ee848f16e2 0x1eac4ef89c118ba 0x10ba275c1ab0faa) (w 0x117c2a8488394de 0x39642758e5c9cc3 0x1d0c31085571366 0x153a275c3930ad2)) (q (w 0x36ea72ec4590c3e 0x36fc2aa85990876 0x44c0ad80e50a66 0x32731c50b0682) (w 0x142c72a8e63162a 0x399e03384889ccb 0x126c22c84ef0911 0x4846aa85e31cd3))) (q (q (w 0x121a6aac3f100e2 0x26ca735cafd089a 0x35fc2aa4e6d8726 0x398c72a800c9cdf) (w 0x398e39887430ad2 0x398a737c7431cdd 0x1d0c2b4850b162a 0x1a8c18482849cc7)) (q (w 0x207c6384e718d52 0x8645dc8d5498e3 0x39ce30c854e9aab 0x395a73ac5110935) (w 0x35544be4e5780e2 0x3556006894f0516 0x328c6aa8d5f12f9 0x253a651c7550ad2))))) (q (q (q (q (w 0x1c2308e6b00ce 0x144c7374d558ad2 0x2c844e04e6f801a 0x122424384e50862) (w 0x2c862b48e6f00e2 0x10c424584f50935 0x2a4c0bd852500aa 0x18c447388df104a)) (q (w 0x18644e085b101ee 0x144c0ad85530bde 0x16c445b4e6f801a 0x39bc00789c113be) (w 0x328c4a78b2108b2 0x13ac7368e631aaa 0x13ae3aa85690e86 0x2c862448afd09f5))) (q (q (w 0x328e59084d50911 0x12026aac0811cd5 0x1202737c489004a 0x101c5174e77889a) (w 0x99c3588602945f 0x16bc62e4e79880e 0x5e440f88e10c6e 0x355473784e51382)) (q (w 0x4cc0b4828b014e 0x238602f85690aa2 0x17c73dce3b13c9 0x117c73fc9df1cfb) (w 0x18842ab88e1089e 0x18d2470c31f0ad2 0x207c55081791bfe 0x101c216888b111a)))) (q (q (q (w 0x355473784e513da 0x27926aac28b02d2 0x11435489ed1cf2 0x1c58a8e6b0e46) (w 0xc7c02f80a71aaa 0x39ec4ef40a793be 0x2384053844f08be 0x17c7318e6d063e)) (q (w 0x15a43a1875509d6 0x13ae5088376814f 0x180a470c1130a65 0x29c71f4d5584ce) (w 0x2a5654a851e9bff 0xfc40954e3f8c62 0x39e63988bb51876 0x126c09585e30f4d))) (q (q (w 0x9641708c6b05ca 0x1c7c288861f1cf2 0x2c00388b30aa2 0x34141c4828700a2) (w 0xcf46ff87dd02c6 0x1aec145862702d2 0x1d0c39880a70ebe 0xd9a6ffce630ad2)) (q (w 0x8646ce4d459a8a 0xc7c689848f12fa 0x18dc27288a30622 0x27942d788ef0c62) (w 0x277c4e089b318ba 0x346a283c50f56 0x1abc2a787270a26 0x1d0c398875f0d76)))))) (q (q (q (q (q (w 0x123e2b485570c42 0x16bc45b831f1cfd 0x277c4e089b318ba 0x228e006800f089e) (w 0x188435d8a4702b6 0x398c6ff848f0aae 0x1d0c39880a70ebe 0x144c4514e798ad2)) (q (w 0x1d7c35d848f1cf2 0x398c3a18731014e 0x123e2b485571bfe 0x154c4be85ef1c61) (w 0x101c289815b1abe 0x132c40d8dac9147 0x18d463d8d2b093a 0x14442f7861f0936))) (q (q (w 0x11840b08b150aa2 0x35a413389df001a 0x26cc4f689c1080e 0x16b43718e149b5b) (w 0x4cc3188d2b145e 0x35a42a785550bde 0xcbc6a24e15880e 0x21ec2148b7d078a)) (q (w 0x25f273cc407111e 0x13f46a283f11ac2 0x1a4c2278e150e4e 0x36b473c88c31206) (w 0x99c32888ef1146 0x27044d989ed13ca 0x1f7435d86af13be 0x398c6ff848f0c4e)))) (q (q (q (w 0x1d0c39880a70ebe 0xb943d340a78ad2 0x18842ab8e58891f 0x1be26b0c7430ad2) (w 0x35d45ce8dff8616 0x362e6c58e409cb3 0x1cc43a18e6d0eb9 0x291a731c0a70ad2)) (q (w 0x15a431085571afe 0x22dc18f8e7c9cdb 0x16bc310854f089e 0x1aec4ef89c113d6) (w 0x15a439887430eb2 0x3c73180a71ac2 0x2fc42a84e6d9cda 0x1be4481845910f6))) (q (q (w 0x1b8418583ff1ab6 0x99c3108a290f9a 0x39b438f89df13ca 0x1d0c3ac86bb0d5e) (w 0x398c05385690e62 0x36343108e5897e3 0x1cc43a187590d76 0x93c2f24e6d8ad2)) (q (w 0x12545d38d39125a 0x35d472c800d083a 0x1dd431386210aae 0x39b428885130e4e) (w 0x1cc43a187590d76 0x13d4241424f8ad2 0x93a21fc071087e 0x93e0538bf11ac2))))) (q (q (q (q (w 0xdda2f2c3c51841 0x113c09986931c4a 0x99c2038e150aa6 0x38bc3344bf18ca2) (w 0x21cc02d8295140a 0x22da14ac37718fa 0x4e42a88d650b5a 0x34aa14ac2950266)) (q (w 0xa5245bc5f90dc6 0x2a4c6414295863e 0x16c4448e2f1aca 0x13f414a8603085a) (w 0x23bc328826717e2 0xa5620388b71ad2 0x31ec721881b187d 0x3c45b82950bde))) (q (q (w 0x99c47788a31b5a 0x27044f689e5080e 0x398c73286af13be 0x1d741c986bb049e) (w 0x1d0c2b480a70eb2 0x5942a840a78e62 0x144c006416588c2 0x18c453c87ae849f)) (q (w 0x228e3b387ae852b 0x29a45bc62b0f0d 0x347c70f40a78426 0xfb41b348ef8726) (w 0x27325f8c12514f3 0xb9463740a7814e 0x1dd468f88ef0f42 0x23be1c987310faa)))) (q (q (q (w 0x232409287190a61 0x31ee26b86fa9843 0x18d2641cdc70859 0x22644844d2b9b9a) (w 0x14726b0c6cf0872 0x1bfc6b2c8f51646 0x127c3658e190cca 0x36b66e986369aeb)) (q (w 0x3736202826b06e1 0x1a3a6e9c26d06e9 0x34ac265c4cb098e 0x31400f80c29a57) (w 0x385618e842e803f 0x153a70cc2730709 0x3ec2924e2f8c2e 0x1b843484e43886a))) (q (q (w 0x1a8c0b886a49cc7 0x39b639f87ab1ccb 0x179a73cc0df0a2d 0x32522f3c5ed092e) (w 0x13b432545ed841a 0x24e273dc613192b 0x1f6c5544e7d914e 0x2ce63ec8b389553)) (q (w 0x9c25f81cf0125 0x9e05f80c505ba 0x14ca25fc4d908d9 0x46c0c844d98e5e) (w 0x1d2c6014e7f80ea 0x3a0e28b87289d03 0x2aa2742c5ef0a7d 0x14ba743c57f0e8a)))))))) (q (q (q (q (q (q (q (w 0x19bc4964e898ba6 0x33de3a78cf69d17 0x3a365ec893d0f61 0x3a3e2b38151155d) (w 0x632675c04519d5 0x264a748c389008a 0x1bfc2a04e938b6e 0x18c454d85409d2b)) (q (w 0x3a5e0ab85529537 0x155274cc06f0321 0x32598c1571662 0x1b0448a4e9b80d6) (w 0x3a7e0a6818e9d3b 0x32750c065043a 0x168454d4ea3828e 0xc433982589d4b))) (q (q (w 0x62c02181908ce7 0x34862218d209d4f 0x3aa664288930871 0x96250cca190f1d) (w 0x1d6a755c36918d6 0x2943524ead8e82 0x105c4554eaf8d46 0x1ad432a8c2a9d63)) (q (w 0x26c17e80bc9d67 0x34061858d009d6b 0x56475bc15f0019 0x3aee28585549d73) (w 0x3af62ba8d210a5d 0x31d275fc2831971 0x34a619e87451a52 0x18c2760c04d050d)))) (q (q (q (w 0x19547574bc99792 0x1a3a761c7410d6a 0x1a4a762c5451512 0x117c2404ec79512) (w 0x142c2964ec98ad2 0x3b362b4875e9d97 0x1cfc6a84ecf8d82 0x334e2b48cd29da3)) (q (w 0x15bc769c4410a59 0x3b5e17e82869dab 0x293a76cc5d30f49 0x293e3b385bd07c6) (w 0x148264ccc990f61 0x48467f4b0f961e 0x3b760af83889db7 0x78e0f181eb03ad))) (q (q (w 0x17c476fc5051535 0x370c2174ee18b4a 0x147a772c3db1dc7 0x150a2c3c5850b0e) (w 0x19543944ee7827a 0xcc41a94ee98e5a 0x37c66f8886c9dd7 0x3bb6296802f0a61)) (q (w 0x8246a64eef8e5e 0x16c46a581749a9b 0x1f7a6a5c0f70412 0x1cc5c34ef1840e) (w 0x3bce1048636970f 0x37a277ac82502e9 0x3bde1b183670682 0x5d277cc0f502e9))))) (q (q (q (q (w 0x16c42924efb8426 0x101c5184efd81ee 0x1b847614eff8bee 0x17b62fb85ec9e03) (w 0x14ba781cb0706a5 0x191a782c1230886 0x116c3514f0789f2 0x2922784c7470dda)) (q (w 0x1f3a785c50b0ac2 0x11042994f0d8c22 0x3c4608083529e1f 0x1552600c73b1801) (w 0xb9412b4f138e9a 0x2a9e3a68aa69e2b 0x121a78bc6750a69 0x17843d34f1988be))) (q (q (w 0x39bc73b4f1b8e6a 0x3c763ba8b409cef 0x19f248ec91d119d 0xe845744f1f8d8a) (w 0x2c4e58988f69e43 0x3302791c0750311 0x1f6c39f8775083a 0x2d063ed8b409e4b)) (q (w 0x1552793c7f911ed 0x1d0c6de4f2988b2 0x2dbe10e8b6e9b7b 0x324a795c39f06cd) (w 0x21941a94f2d81ee 0x15945574f2f922e 0x87403c8186955f 0x3b463ea8ed09e63)))) (q (q (q (w 0x1aec799c7410eb1 0x22245498efc9e6b 0x1cac2b889209e6f 0x14c425b85329243) (w 0x380e70185309e73 0xf5c79dce510851 0x3cfe18f842c9e7b 0x3d0622f86bb15f9)) (q (w 0x1d62795c7311e55 0x1ec27a1c72d0d82 0x1ad47994f45880e 0x3d2635d87589e8f) (w 0x1d827a5c57b0ec5 0x192a7a6c7d90e7e 0x13c2a94f4f8442 0x1d0c58a4f518a9e))) (q (q (w 0x1b727a9c55f0a16 0x157c7a84f558972 0x39d27abc7430a16 0x2bf42aa855109aa) (w 0x1343a185690912 0x155273ac6a9008a 0x8943244f59809a 0x1d043958f489eb7)) (q (w 0x3d7663d84889e93 0xdca7afc21b0c91 0x19127b0c331080e 0x19bc3ac4f638c26) (w 0x3a2651e8e890e32 0x37fe3e48dff0f99 0x21ec5be4f658e7e 0x99c5794f679206)))))) (q (q (q (q (q (w 0x3da620387b495e7 0x3c3a790c5811e41 0x1cd46c74f0f8e72 0x3dae285855d1b1f) (w 0x287639a81191439 0x14c2581c71f1605 0x2aea7b6c59b0b26 0x27fc0624f6f8c3e)) (q (w 0x195413e8cf093ff 0x81c2144cf188c6 0x183c2b18aba9ee3 0x2cf62cc8b3c9ee7) (w 0x14ba7bac4f30c8d 0x87c3264f778882 0x3dee28785309ef3 0x167a7bec2e90dbd))) (q (q (w 0x143c7874f7f8b8e 0x3e0e32a867c9f03 0x191a7c2c20702e9 0x8144804f878c26) (w 0x3c0e78185209f13 0x191a7c5c08f03b5 0x3d827c6c5d90436 0x18547a74f8f827a)) (q (w 0x3e4617386de9e9f 0x1e3a7c9c6bd0ebd 0xffc0fe4f9587ae 0x38de43d8e369f2f) (w 0x39c27ccc513154d 0x1aec22f87431cea 0x29ee53d87b49ceb 0x243a7cdc6551ce9)))) (q (q (q (w 0x23c0634f9d80fe 0x3e8622084809f3f 0x12227d1c22d0cf5 0x8342144fa588b6) (w 0x3ea613e82b29f4f 0x305a765c4411d95 0xe6448a4c178a22 0x3eb628885529f57)) (q (w 0x1c8c33e8f150ced 0x9ec1594f158e22 0x3ec60868f809f5f 0x54c7d9c06b031d) (w 0x3a460a98e909f6b 0x32727dbc41b0719 0x1f543ae4c9d8e96 0x15e43ae4fb98e56))) (q (q (w 0x16846f04fbb8e5e 0x1cd429646658cca 0x9ec1c44fbd8ba6 0x47c39e83689f7f) (w 0x3f0e10f818a9f83 0x3f16012802f0319 0x1d4402280471661 0x1d141cc86e89663)) (q (w 0x330e3968cc29f8f 0x16043a286c11f55 0xcf439d83689f93 0x3f3603f818e9f97) (w 0x95a7cecf9d0319 0x1d2c7db4fcf85c6 0x3f461c783669f6f 0x3f4e1c7824b1f95))))) (q (q (q (q (w 0x3f5635f80770565 0x120a7ebc3d70851 0x12e42264fd980e2 0x289a7edc4811cde) (w 0x28dc1ba4fdd81fa 0x206620a88189fbf 0x15442a9846b049d 0x32c5d1424f8e9a)) (q (w 0xdc46e683750802 0x3f8e18186fa9fc3 0x3f96125833f06c9 0xe127f3c4511955) (w 0x1cac3af4fe98e9e 0x124a7f5c7410b02 0x37ba7f6c4ad0b0a 0x1d3c5e94def8e9a))) (q (q (w 0x102c2068ade97a7 0x29f62b88a7c9fdf 0x9ba7f8c03104ad 0x9be347869305ee) (w 0x246a347c397151d 0x13bc68e4ff38caa 0x16bc3b382949a3b 0xb141f58e129feb)) (q (w 0x3c408187ee9c27 0x3fe62d78c569fef 0x3fee28781130fe1 0x126a4e1c0d31385) (w 0x3a027fec4ed09e6 0x28dc1b94e81963a 0x3ffe5078a11027a 0x1e7c17383b30589)))) (q (q (q (w 0x17844e050018f46 0x400e07a80fd12fa 0xd6606b83590691 0x3fb2802c87b1185) (w 0xd4c3c480190fde 0xab2803c3510f16 0xd4a156c02d0042 0x1ce476548eb91d6)) (q (w 0x1d242888e2e9d97 0x1d9c1f18b5e9c5f 0x402603d818696bf 0x2ad27f9c6b91fe5) (w 0x366c1204ab58ba2 0x21543f6883d0282 0xb4c3c7483d90b2 0xc3427086f8a017))) (q (q (w 0xf848058350a01b 0x115a805ca171602 0x17dc5a1500f898e 0x221c2135011880e) (w 0x16bc54d50139422 0x405e2ba8530a02b 0x40662db83dd1755 0x2aa280dc3bd1a49)) (q (w 0x376c0ba501d8af6 0xab616d82ac9bb7 0x3842662ccc50d25 0x302708c05f063e) (w 0x2ce20e4c0c50392 0x49c69b501f8afe 0x157472a50218e7a 0x408e03f82b69cab))))))) (q (q (q (q (q (q (w 0x409613984170705 0x3342813c57714b5 0x2ac42a04cd184fe 0x40a602f817a9563) (w 0x1d8a815c72706d1 0x40be363902d8b02 0x3c3a818c25118ed 0x377a819c50b0aba)) (q (w 0x21d43d84ddf8caa 0x159459c5035880e 0x1cfc3ec875aa06f 0x1d9c2fb87aea073) (w 0x29162d78a44a077 0x40f613e84630d51 0x19dc81fc4b50915 0x410e25a8676a083))) (q (q (w 0x1d7a822c57f0ec5 0x1202823c745072e 0x4126218844f09ca 0x1d141cb86c70eb5) (w 0x41363a28f20a097 0x1e8a743c3991d0d 0x28445f4504f8bb6 0x39c3f3505190ca)) (q (w 0x3eae3a28faa8fcf 0x1922829c7f91205 0x135432650558c2a 0x131c37f8bb6a0af) (w 0x1d3c66850599bc6 0x416e1a18c7299a3 0x1e2a82ecb070a3d 0x121a82fc7671266)))) (q (q (q (w 0x39c6345061889e 0x418e039819098d3 0x3df27ccc14b1f31 0x1cac7204f7d8982) (w 0x38d63978e349c83 0x36f2694c3931a51 0x1cfc7dc4dbd8a16 0x3b2e2ae8eca9f73)) (q (w 0x3e627d8c5771f61 0x1d047574f998ad6 0x334e3a08cd29d5f 0x3d0276ac7391da9) (w 0x1d0c5574f418ad2 0x3ba63a08ee8955f 0x3faa6c8c73d1b21 0x1cec7f24feb8d76))) (q (q (w 0xfee3ba83fa9fcb 0x2bd26c5c7751b15 0x8345fc4af5800e 0x2fc639e8bf097f3) (w 0x394a72cc7491cb1 0x83c7084e538e9a 0x35d62dc8d749c23 0xcb2718c2091c61)) (q (w 0x4c2195c32b057e 0x1aaa096c12d0012 0x356a098c6a70e2e 0x1f546c5432d8d62) (w 0x1aae0368af48d4f 0x39aa57ac4a1189d 0x32f2627c487005e 0x16b42494cbd81a6))))) (q (q (q (q (w 0x19445e34d5b8b46 0x3ce0798d96978f 0x1e946eb871f1e2d 0x4941f885e10f46) (w 0xb947aa85349b17 0x2bdc6eb87a50e3e 0x1cd42f0812507e2 0x32c6e28ba29b2f)) (q (w 0xd541a882f1074e 0x1fe45e183750536 0x99c198887b109e 0xa6c16583509e2f) (w 0xcc442787f91e2e 0x38cc14d42cb84ce 0x99c3588dc705f6 0x32c3f64dc7865a))) (q (q (w 0x19a41ba801b1b8a 0x2c045028a1106aa 0x19441988849108e 0x38ce13386b1046a) (w 0x1fe4165801306a9 0x140c45442cb8662 0x36e43f684370ed2 0x199c66b80170952)) (q (w 0xe416588f70cd2 0x241c719829d0536 0x386c42c88111132 0x194413386b10d26) (w 0x335e11a83311b8e 0x14263b885091151 0x1dac21b8d491151 0x12a462888571122)))) (q (q (q (w 0x32142808d469123 0x22443b885091152 0x199c25482cf19ae 0x386c16588f70cd2) (w 0x1a4c14e80390536 0xb2e32882670d62 0xd52280c881122d 0x16c14e4509847a)) (q (w 0x1f5c5ce426984d2 0x1d141cb875a9103 0x22a658383569123 0x1e842d083c50a3e) (w 0x86c0ef4d478f3e 0x173c57b4d3b9a76 0x12e43d24db98eee 0x2b861c98ae09b8f))) (q (q (w 0x386e5088a0f1fbd 0x38ce1aa8f270cd1 0x27e26e0c74b1b81 0x3c5e0ba8a2b9456) (w 0x27ba5e0cbc10d21 0x26944b489b50b12 0x3f7e09b8540934b 0x41960aa814b0019)) (q (w 0x4dc833c4511751 0x1802834c9f90a7e 0x6a2300c86311ae 0x6a61008203042e) (w 0x3aa424985a90a39 0xce41ba48d78fde 0x308c28e506b827e 0x308e50b8a930b72)))))) (q (q (q (q (q (w 0x14743c5801b1c15 0x382e50b8a930a3e 0x41664288150209 0x62a74cc11b1d31) (w 0x1ca2836c14b0216 0x1f4a3dec7bd0f72 0x1b84187506f8dde 0x415e82b8648a0e3)) (q (w 0x412839c7d51739 0x41609e813f0282 0x3f4283aca0511a1 0x83c70a4fd1867a) (w 0x28e20e80a29c2b 0x101c1988e51084d 0x3eee3ee8fba9ca3 0x41de02680510aa1))) (q (q (w 0x32ee3a6845f1975 0x1eba7ecc4431fb1 0x115a83cc76d0bf6 0x17f456f48a5914a) (w 0xccc3d4507b8bf6 0x13dc278849a8f53 0x41fe3eb8dc0a0fb 0x420649686d50f3d)) (q (w 0x128631a84a10c61 0x411a557c163155d 0x1b8c4f250838d86 0x421e2218486a10b) (w 0x42263f6884304e1 0x377a43ec87d11a5 0x1b1c8234ddf8d6e 0x36bc18e8adea117)))) (q (q (q (w 0x423607e8bfe863b 0x1a92847c3991fd5 0x424632a827b0d72 0x37bc22f837f0261) (w 0x37be39786bb19a6 0x24fa811c6c72045 0x12a436848b5916a 0x8d43288bc70cce)) (q (w 0x1c841398388a127 0x42563d38e130e2a 0x1de41c482730589 0x1ff284bc7150e42) (w 0x426603187fd990a 0x22443ad873f136d 0x427639f9072a137 0x2aa284fc5fd0f69))) (q (q (w 0x17dc6bc50a18aca 0x17c42d18e3ea147 0x1cfc3a089e8a14b 0x42a609e8f16a14f) (w 0x32c01e84c71751 0x27e4316801b0866 0x2a8428f851d0a7e 0x24ec49e8a931732)) (q (w 0x32e2fb84ff1272 0x10a421784011c1d 0x39261068e48a157 0x30f61b28ce71879) (w 0x2cb41ba87050d21 0x154a857c87b215b 0x42c6289875102ba 0xd526e3c4b71b8d))))) (q (q (q (q (w 0x12cc24150b3846a 0x10ec79c8eed0042 0xad401182aea16b 0x3f407a8972a16f) (w 0x1c6c35f86a4a173 0xb9c0ef50bb8e4a 0xe4468250bd85d2 0xafc16183f4a17f)) (q (w 0xaf615e840ea183 0x1aa2207c38f1875 0x430e3a6827d08d6 0x43162fa85f118a1) (w 0xe1c5f1c27317c5 0x431e1cb87450706 0x2f8e1c18be31865 0x2c042de81011961))) (q (q (w 0xe4467f4c33942e 0x2c743e94cb18236 0x3c461ea8f10a193 0x14ba7dfc74f1f7d) (w 0x432e221811d0aee 0x110c29780210905 0xcc409e8372a19b 0x43463a79090a19f)) (q (w 0x434e628889508ad 0x43560c780d30321 0x5da86bc2671785 0x1cb476750d9904a) (w 0x1b047a54ecf8e86 0x102c16a8cd69e97 0x2c0419890d706a2 0x199c4238b2d1422)))) (q (q (q (w 0x194411a8849140a 0x3b041c348478d62 0x2c4c3334ec1870a 0x436e09e8e1a9627) (w 0x229286ec13d0a89 0x113c64d48a58fde 0x1c1c7734c9b871a 0x3fc433b50df86ea)) (q (w 0x13466c4ff18cf2 0x147400d810499b3 0x13c02583baa1c3 0xbc06a800ca1c7) (w 0x84c09e8a2e805f 0x3bfc2a24a2f8bee 0x2e040c450e58bee 0x35f477350e78446))) (q (q (w 0xe540a783829afb 0x43a6027846c872b 0x8fa875c07d0915 0xf4c42d50ed8032) (w 0x2a9421350ef878e 0x1b8c7fb8feca1e3 0xd4c3c48d1b04da 0x285c5e187b1157a)) (q (w 0x22245088a4b1602 0x101c1988427110e 0xe1255ec3d70ece 0xcd462350f38e26) (w 0x309c71550f58666 0x1ff63fe8060a1ef 0x333e2298141199d 0x330287cc2130859)))))))))) (q (q (q (q (q (q (w 0x1c6c1b250fb8836 0x3c40a150fd8e16 0x3d660288f58a1ff 0x1e365f0878d1a15) (w 0x1ed25a8cb51219d 0x101c77f8a37123e 0x41a25f0c5f7027a 0x440e2909101886a)) (q (w 0x439451b868d173d 0x101c5f085f71dfe 0x16946665105827a 0x44261988b64a20f) (w 0x10ba885c4ff0a39 0x28dc48f4aa39546 0x101c09e88c11462 0x54447c824e923f))) (q (q (w 0x8d41a8424f843e 0x35562038d549463 0x433a34ace250d29 0xf141a9510d87fe) (w 0x43762fb90dca21f 0x8fa888c33706e1 0x1fb4707423f907e 0x8c418c82a0907f)) (q (w 0xd140ac8b048463 0x10d43344b058a1e 0x17f42495113846e 0x377e3a68ddea22b) (w 0x309a88bc5b90f0d 0x1fba88cc85504ca 0x27ca88dc1370276 0x84c7eb511d871e)))) (q (q (q (w 0x447e09e8a6a9faf 0x437a890c56f0c8d 0x437e09e8039006e 0xce43f583ad0331) (w 0x9c44098840875b 0x1d440b18bfc8fd7 0x1024201885897fb 0x449627f8c22a247)) (q (w 0x19ea893c0250321 0x1a42894c47908e6 0x16cc723512b8dfa 0x44b60a08c269c8f) (w 0xa36213828d1785 0x1a42667c26d199d 0x632348c2f505f6 0xd144e8512f823a))) (q (q (w 0x44ce2b58fcca263 0x2faa79fc2151e7d 0x1fe45498f110e0e 0x16c09d8176a26b) (w 0x41fe30a907ea26f 0xd8a67dc3dd19f5 0x1f5c6a8513987da 0x44f62298542a277)) (q (w 0x27a289fd11b0fde 0x27544bd89e71e3a 0x10cc6ee851c9e3b 0x450643e85c09bbb) (w 0x17f429f84cf1145 0x18e1078062a287 0x1e228a2d00f0a7d 0x446c6ad51478d9a))))) (q (q (q (q (w 0x452e01f829ca293 0x2eca8a6c4a71d51 0x150c0bb84cd002e 0x148425389f90b0e) (w 0xd5a8a7c4ff0a3e 0x1ed28a8c23507aa 0x3f44d151538d1a 0x1d9c8928492a2ab)) (q (w 0x328abc5fb0bfa 0x8e41ab5159888a 0x108c63c515b87a6 0x18e01c8062a2bb) (w 0x300a8a3c3db228d 0x457e3a386ef083a 0x4586100900d0fa5 0x458e08b83911631))) (q (q (w 0xe1a8b2c2830d51 0x37ee38a87651bf6 0x21526f6c0131bd9 0xf4c1ab4315862a) (w 0x40c87f5167845e 0x133c3b68492a1ff 0x1b42267c7b50f66 0x8d4468835705aa)) (q (w 0xcc4117867e85ab 0x25c029467f846a 0x1dbc1d387b28da3 0x45a62638634874f) (w 0x26bc4e9907f13c5 0x234c44b8438a2d7 0xe3244bc4a70b82 0x15f40c5516d8e96)))) (q (q (q (w 0x16e42d48c50a2df 0xc5618d8314a2e3 0xc6e4d685db12e1 0xc5417787fd0539) (w 0x311c14d8c2710aa 0x21543b88916862b 0x147c8a685208ee3 0x25617c80948ffb)) (q (w 0xbe61b883af122d 0x452a1d7c90b05a9 0xd414e514b8072 0xa768a585430076) (w 0x109a014c0291f9d 0xbec3754fcf87a6 0x99c3d6850085f7 0x1702280c37506e6))) (q (q (w 0x19da2e0c66d0b0a 0x87c8b7466d8e3a 0x1eb448b514b829e 0x1d1c37788808f5b) (w 0x35ae09f8d6a922f 0x95a3d6c3390f5a 0x6cc214514d8daa 0x1bb424d41b5836a)) (q (w 0xbe619b82f8a2e7 0x62a8bac4cd21a5 0x57c1c151779d46 0x45ee2028858a2f3) (w 0x1b728becd012191 0x29fc322879f09e6 0x29fe39b87d70eea 0x45fe10f8e7b0935)))))) (q (q (q (q (w 0x126a8c0cffd0c8d 0x24b28c1c5c70bae 0x1c743e45185896a 0x462635f8480a30f) (w 0x126a8c5c44f0a85 0x106c5f1518d8b92 0x199a8c7c14f17c7 0x107416251918ca2)) (q (w 0x2b363858acca327 0xd428cac0390a85 0x33cc78f51978e02 0x3e0e35c8f829e3f) (w 0x46661e383d310b1 0x328cdc3dd12d9 0x3f44ce519d82b2 0x465c3c5519f92c2))) (q (q (w 0x341f689f4a32f 0xe140af815904e6 0xcf43a5841b1522 0x32b466051a192fe) (w 0x46961078942a347 0x3c7a8d3c4f90c95 0x1d2c8be4f1f8496 0x45544b3517d8eea)) (q (w 0x25540808958a2ab 0x3f44b14c1d983a 0x23c36e51a9933e 0x46ae0ef87a7011a) (w 0x4cc0c090610a85 0x1d1c20e906e8303 0x24042e3849aa0df 0x4044be51ad8c92)))) (q (q (q (w 0x85c10f8976a35f 0x46ce10b897ca363 0x46d610b821d1285 0x3f44635917d174d) (w 0x29827e8c737067a 0x4cc548517d8afa 0x16bc2dc8600a36f 0x15c0bc46018b0a)) (q (w 0x46ee07e8966a373 0x6a637c84990351 0x103a8dec57d1e0d 0xb128dfc73b0496) (w 0x103a8e0c4170822 0x31144ad51c38486 0x1cdc5d387a2988b 0x471e5e88954a38b))) (q (q (w 0x186c8e4c6230935 0x473621a8c26a397 0xd428e7c01d0ff9 0x126a8e8c3d30472) (w 0x181c24d51d38c36 0x475e19e8fbea3ab 0x1afc7df87251235 0x476e17a8270a3b3)) (w 0x128488d84c70925 0x5ac07d86351ae2 0x11dd8bee 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(15,7674638256168252850309),(19,66800826099900788803485832),(20,98967322140813),(23,108312298430598),(49,79791723712386121001410564),(74,1216014784571498502),(81,9408839390520346411162),(82,127006949040225),(83,8412530502476195242009),(101,948300457214053257685785829461),(103,12544200348019135275027),(104,130869245464505973024653331),(112,100067639189659),(121,1823973793681547270),(130,26296165952668867930267652),(150,954862087519273109),(152,1071984270166769830),(161,1992356458997280194564),(162,3173083187703512612868),(164,1400667318371532822),(178,999917878961954951),(184,127006949040254),(192,6937158547871290846995380471259218),(209,9224371956933029240979),(212,39715351877986009869311786612503494798),(218,1441203012210237461),(219,240186059803931909357631078412),(228,62870636581021727692275848),(241,8228238735114278961292),(280,10920940921525658525704),(287,14905203422929881440260),(295,69823768117495883099472025),(308,89464348038143194538647559),(311,7261830578286269596025549368918022),(326,792375319181330021054232731685),(330,38387896273767753061204000),(334,846840451219166216171825692679),(342,57128534157826009028796549),(350,4648863265240792809516),(357,59488956659663841706005026728650768388),(362,60487095108641116949374121985440030740),(380,124833028297934009629335590),(381,1648386740299874367),(394,402911604487568148167359253387199425593348),(397,9335047896876683018268),(398,27203819665191653647720494),(405,11879645328),(406,13208364209366676987945),(413,19042574141505591390339090),(423,1866130252360779871084523250941964),(428,837771247731761301),(433,846777897163456660),(438,828761848849604741),(444,2109625640725028670359478737354774),(449,855785096552431766),(453,2892057),(458,855784545857093785),(467,1720444882952626235),(469,11437229051170506792998),(470,68627115144758504084926608653307510803),(471,67797849085458154250345060816981925908),(472,130870721258093759498174490),(477,76774980719648480066453646),(479,140753059111093),(480,9076897086833086128283),(488,1711436584052023325),(498,2535603289261842429467073706270749),(501,139100905914525),(502,103915996954781),(507,1108013066178961561),(508,138551150149788),(509,9408969982265559056532),(510,1777760),(519,9002857885317668872356),(533,29319919473862673959354400),(543,972890232742617221),(583,76473782561661418051313829),(585,224306412503116),(592,1585320401457225760),(607,1035950524204638342),(613,13208337187768711651407),(615,123324527485173324740878398),(620,972894631594852500),(629,1860020734655774742),(640,562214267069036816479660004715971211501590),(644,11363649242107861958661),(657,309521885785468468857410125844),(663,990910679573102740),(667,9261364524272049627284),(677,73753035317191154129739940),(680,999917878962077846),(683,140202229817479),(707,1531276106215890964),(708,140200014946457),(709,124826092304153396034289690),(736,59157704398011392666285937046048768028),(754,9445872513900344090685),(755,1135030266232471708),(758,12987079838376353505309),(768,4649142508761272459342),(769,31434358922440823179313160),(786,115457101795687044351639596),(788,1108019664322494617),(809,222108194734179),(818,59155838735760517916455815964602900548),(822,9261364533069216522436),(825,1049447026616762533),(829,1062977070777794724),(831,51510160846302823079829717666335080452),(839,140751985369257),(840,13208337187768711503919),(842,11474370266987869290534),(844,1108013066782941337),(847,1153056760913526937),(851,1148557009576632508),(853,8523422683936004055175),(872,7305658333200229924999),(884,1108013065977659545),(900,1927607717301207090),(944,1153056760913527009),(945,140753059381432),(952,1022658159721837666451467911212),(953,14905536733288342437946),(966,272378244514577812723161440294),(969,7969822188495894134932),(978,1153060608667254972),(980,11363577188362718978073),(982,8377402727519507583353374466564115),(987,7748766872050519959116362566647870),(989,1265544484197122068),(990,77682892848727232232439986),(993,12416393268),(999,1153061708313116862),(1000,12544920962996204355604),(1007,4686035995257209282592),(1008,2810177),(1009,216055242866692),(1010,623995531322313148935049543828),(1011,990910679572062229),(1012,1396146124611698710),(1013,30829748429675369062522886),(1014,222652312633348),(1015,224851335888900),(1016,7748447747163028619411),(1017,18135842874288826065534996),(1018,562996686222671901),(1019,9076653869361651695667),(1020,3547445),(1021,92919471218836),(1022,841829452995864751357164568580),(1024,3252489),(1025,3350793),(1027,3318029),(1028,2988723844902211919876),(1029,3318031),(1030,3547409),(1031,126033542186047456325828627),(1032,213858904293420),(1033,216057927548972),(1035,2629943),(1036,9408965480865357799581),(1039,3449113),(1041,3514649),(1042,3547417),(1043,3186971),(1044,3219739),(1047,3318043),(1048,3350811),(1049,3416349),(1051,10469482549),(1052,3547421),(1054,421966752096624259329823143097241952206852),(1055,2140043011473245519876),(1058,3350823),(1059,89767428043307229095829545),(1061,3449129),(1062,3481897),(1063,3547433),(1064,124826092160020613624643610),(1065,126035017979635242799349786),(1066,217707194990636),(1067,4575283472122610548780),(1068,222105241501740),(1069,224854020571180),(1073,216060075294796),(1075,7969822190145430036613),(1076,11400650838089163833364),(1079,115154169283443240294711316),(1080,75566940623001156706558099),(1082,3137847),(1085,3547447),(1086,191870819483724),(1087,222657145061452),(1088,9408979023553500029150),(1089,209460992016416),(1090,103366375415941),(1095,3547457),(1096,1153055660596191401),(1098,3252551),(1099,307039356430458420304583819268),(1100,3318085),(1101,3099395315889445421062),(1103,3285319),(1104,3318087),(1105,1720444885033402462),(1106,3763487110841554223108),(1107,1878068121400131634),(1108,1535760461839237140),(1109,104465887019161),(1110,8523251547150365327510),(1111,9298190461721243885704),(1112,4665489063924366747346849066451097),(1113,972895731106373767),(1114,210560637960224),(1115,114852565098906733662429217),(1117,3210116313280386670617),(1118,1896066026362781716),(1120,1720444885033271351),(1122,14093884498192760496183),(1124,135255501217976),(1126,9445746396616225038496),(1128,881506399244266231986032812052),(1131,56494725369673081613575009960063975428),(1132,126034354072493372836585513),(1133,117111210000518),(1136,73752444949314404689027219),(1137,1400652473018236948),(1138,117112149942406),(1140,138548934582325),(1141,762589200042650530362150666244),(1143,9408979013654204031144),(1144,3121509),(1145,3481957),(1148,7969822190145161576581),(1150,3449191),(1151,3481959),(1152,9445872500154570481824),(1159,604183654732200676539210301577),(1161,1044953869933224005),(1162,1108013067051663544),(1163,9408979015306290380975),(1164,8560329705973257527462),(1165,8560329705973257527465),(1166,1544768760739938326),(1167,4686035996358532849689),(1168,1139534415078768788),(1169,41875671944157704818685640893382492308),(1170,140202833862860),(1171,77380587633871627382128813),(1173,15385147558008749203476),(1174,77380587633871626778149068),(1178,3137857),(1179,77380587534781988810170516),(1193,1855536379099578400),(1207,98966516506685),(1217,4686035998007800537158),(1229,2287643989510319243286),(1234,9297726534876007923736),(1249,999887088206897294),(1256,7748434238013413949587),(1272,12618036870511105556559),(1273,9076653869361651949718),(1274,6936804533563372576901),(1275,1720444885033271358),(1276,1540282755446382614),(1277,6383316631413488566420),(1278,1720444882952806462),(1279,4564057206446336809721012212007047),(1280,8523332619641111781512),(1281,10268852361),(1282,3416421),(1283,1265563178176659478),(1284,28412966809682178847457288),(1285,11363577188362450542617),(1286,9408812373322977894598),(1287,3383639),(1288,3383607),(1289,1265545583842869270),(1290,25691961310803128658108438),(1291,3416445),(1292,37782916796576829731733536),(1293,37783433323428041827393568),(1294,9335025395928627650713),(1295,131401304367238),(1296,122610379243724),(1297,1441184868859117585),(1298,1071984270166614182),(1299,10330568524683647590420),(1300,1153061708313116883),(1301,1265563178176782358),(1302,1265563178176757782),(1303,4685909891718528237593),(1304,11363649245956354228265),(1305,123710025089228),(1306,15101321420),(1307,1540282755446104086),(1308,959353042293014660),(1309,8560320698775009263749),(1310,77380587570808037050065044),(1311,1396149973036736534),(1312,140204713017564),(1313,9445881522748330311893),(1314,12544348973408069525524),(1315,9408839395470833500310),(1316,1148536666665402521),(1317,3383679),(1318,3137917),(1319,38388006882168002063015965),(1320,84122774159492),(1321,10268893316),(1322,123709488226454),(1323,10330559503190271901704),(1324,9002984002601855647877),(1325,972894631594729605),(1326,11363464594523139842073),(1327,1387154318519672857),(1328,8302007711854148894856),(1329,119309091897396),(1330,14563311640),(1331,14563409944),(1332,8117540287063797440665),(1333,3468402264857574031380),(1334,2531613),(1335,3121473),(1336,1153055659522457726),(1337,192970331111500),(1338,9445881522748867182780),(1339,2892087),(1340,73751264213560905539231892),(1341,38387453493361538668937248),(1342,1153056760108163285),(1343,631425893006363295082123821237),(1344,9408979023553902739672),(1345,73752740110684198603112544),(1346,3449141),(1347,119307280056406),(1348,2941271),(1349,2548021),(1350,1148519072331514006),(1351,140751985377449),(1352,1148519072331612310),(1353,3416405),(1354,1589821251701587988),(1355,128103306002456),(1356,9003074083391570215081),(1357,29319919527919614859411478),(1358,29319919527919614859722784),(1359,9076843046387410722982),(1360,3514721),(1361,3579091739246187642912),(1362,2629941),(1363,1040450275608510614),(1364,1139545960756215992),(1365,3449173),(1366,1866192158128120523177374324523020),(1367,123709488251063),(1368,115465033918161135642271766),(1369,38386973855493775927328800),(1370,9003024536647971258573),(1371,9445881522748867313852),(1372,837769048171552933),(1373,122060287959175),(1374,38388006922700398239588400),(1375,140751985352873),(1376,1540278906014556182),(1377,9408979022453115945148),(1378,4685720720192743718944),(1379,7010469897823791005838),(1380,1445688469291827220),(1381,18740564052032768300023828),(1382,1112492474403037332),(1383,990910679573176468),(1384,1860020734655873062),(1385,11363577185613537116185),(1386,16576921686),(1387,8117553784115428565140),(1388,972878136168382516),(1389,3514653),(1390,84122639433780),(1391,3320765255823988736044),(1392,1153055659522449589),(1393,9002857885867424587923),(1394,9002970478057333629075),(1395,117110136283270),(1396,1108019663248752809),(1397,118210855846020),(1398,9076626847213796114495),(1399,9076901584935490994326),(1400,9408695262688423854230),(1401,38387195238940657773371433),(1402,114861087508177387602452557),(1403,9445872513898734067869),(1404,9335025395928627650708),(1405,121510330744989),(1406,1044953874564694152),(1407,105015844151461),(1408,3416373),(1409,1153060607593439420),(1410,117110270566547),(1411,2793781),(1412,1535756613347213332),(1413,25692699239112873404039188),(1414,25692699239113973116993556),(1415,267426484283635822124312592404),(1416,257522057164249056065618214932),(1417,267426484283635801780595769380),(1418,1108004270019068039),(1419,972894631258988691),(1420,9334881264245931221140),(1421,7010591510958125162646),(1422,140200551833772),(1423,2213848007116409045024),(1424,70125962651884296510505096),(1425,3514709),(1426,1148557009576853688),(1427,1153056760107802793),(1428,1153060607593250925),(1429,1013428677844189334),(1430,3383655),(1431,1720444883154198590),(1432,65289927187904617560219783),(1433,9335052421375286984858),(1434,1139532215585702045),(1435,15384967400829514850324),(1436,1148552060499329208),(1437,9445881507353825247392),(1438,9445746396066468855963),(1439,1040432680804884615),(1440,1139548159779184797),(1441,115465033918152339079282710),(1442,1391646373409341462),(1443,703187724824897537175839735820),(1444,7932928714643804045462),(1445,100615582834820),(1446,9371635123209427206198),(1447,2213825479221123923976),(1448,26296424243129542303285273),(1449,1860016886029533206),(1450,3121461),(1451,37783433305389451108917273),(1452,74357239914028594649227462),(1453,1391681012522254396),(1454,37783433282875301464145940),(1455,14020097521897922011165),(1456,37783433282875301464260644),(1457,74357940935342691024781490),(1458,2287666510258040504352),(1459,972894631258988692),(1460,1387154318989631508),(1461,1441220603792457760),(1462,117108257235078),(1463,972861642219094161),(1464,2213825479221123923988),(1465,38388006873147058443141158),(1466,17249067104),(1467,1441220603456757785),(1468,92919269892244),(1469,636377653827673173427274530994),(1470,1396185707164614694),(1471,707149264137011332),(1472,86321931657350),(1473,4685743240939793858592),(1474,4686035995257343541280),(1475,65288783422205409042309253),(1476,4686022485557973057568),(1477,138554371514540),(1478,9371954918370892693659),(1479,628941247698974383220416757902),(1480,1044961022799683748),(1481,117112150016204),(1482,74357940935341590908985522),(1483,4095636601008770613294),(1484,3449175),(1485,1724930340168548422),(1486,9445881522749001547998),(1487,38387896201690914952200230),(1488,1108013065977536665),(1489,2140029502323630850052),(1490,76171329691790631067287748),(1491,139100905971886),(1492,3320765255821304053764),(1493,37783433305411993916112928),(1494,75867068878839691840135316),(1495,76170886956420413016080517),(1496,1387141674270367780),(1497,3689754181594427990020),(1498,100617461989524),(1499,12618144956902162448454),(1500,139102919516317),(1501,1589804757013643302),(1502,76473561146694288360972484),(1503,1441221703438303264),(1504,886458763938104537795170590758),(1505,1396149973036736550),(1506,139103053660317),(1507,107598235332395619655786537),(1508,38387896215219308503482400),(1509,9002839869818506739859),(1510,74357940746170613403664532),(1511,1535745066797285396),(1512,99516339626118),(1513,75566866777478066511241399),(1514,1711436586065690677),(1515,3121495),(1516,3514711),(1517,563017029335293981),(1518,27808503967428858670661652),(1519,10921215611965601529864),(1520,4685968444013389733913),(1521,9408668240540165546134),(1522,9334881264245931221125),(1523,10330361346455935041553),(1524,1396185707164639270),(1525,12544222866021097578525),(1526,1157559807160803478),(1527,3579091739246321958944),(1528,7859141737249454276765),(1529,1387177408264028180),(1530,1535780805556273184),(1531,1540282755446382662),(1532,563017030140674077),(1533,1153056760913526997),(1534,1013431976379195575),(1535,2287666510258040471572),(1536,8449437547607555735699),(1537,9445881522749001547966),(1538,140753999036629),(1539,1777748),(1540,563000536660877337),(1541,833265998501306502),(1542,140204578291884),(1543,4612235516959716245536),(1544,1544764912113598486),(1545,28412966809694825110355993),(1546,10330415389651463372805),(1547,1108005919353659542),(1548,1261090910939324436),(1549,2007092),(1550,810733705034899477),(1551,12416524340),(1552,604184864986343509704958189725),(1553,15385147574503101579341),(1554,114860497212360430753120276),(1555,218254266122244),(1556,4612100396326377136148),(1557,1062977070778040516),(1558,2629913),(1559,1531274456545517588),(1560,841875999259555773766445973557),(1561,15385147554160458506269),(1562,8191210155471317213334),(1563,4611965271844411719712),(1564,959367336481177747),(1565,9002857885867559002276),(1566,73751411801025942693945478),(1567,10330424401798990340103),(1568,1040433780048076967),(1569,17249050750),(1570,6715317487940734992405),(1571,31131979875570177766735876),(1572,563003285439946777),(1573,684615869347307573),(1574,37783433251362199170162708),(1575,70126110225840184721842312),(1576,217709342736460),(1577,1445724207111176252),(1578,1711436584052219964),(1579,15385147558010427047996),(1580,12544348966810663755796),(1581,1157550457016516708),(1582,17249067132),(1583,17248010364),(1584,9224371956933029675165),(1585,1148538865957093533),(1586,2531609),(1587,85767611424789),(1588,9002984002601855000597),(1589,9002839869819446468756),(1590,11363577184513824161817),(1591,103366375415972),(1592,154485544845344),(1593,9224227824150620029085),(1594,104465887043734),(1595,9335097462319832473764),(1596,1720444882952634419),(1597,139654017458350),(1598,18740379517029239962648584),(1599,2793753),(1600,1265558230038773780),(1601,886461786031288140784453672992),(1602,213856219611140),(1603,1878051627853299732),(1604,228702445502496),(1605,100061396803607),(1606,75566940623001154357485715),(1607,2810165),(1608,257506036793998641153001570312),(1609,26297272838392927807021076),(1610,9445746397715736682656),(1611,26297162157928486757777430),(1612,1616862093402554430),(1613,6937193211099269804917620864696407),(1614,1148555359906676919),(1615,27808430166941764950343700),(1616,1148553160883396798),(1617,70125962683414991460237448),(1618,1153056759638302904),(1619,8117414157133615890579),(1620,1148553160883421371),(1621,12618144956902162473030),(1622,1396220891536605206),(1623,1711436584052031539),(1624,8449433044008532385925),(1625,38387896201690915220488221),(1626,228702579818528),(1627,15790975927630359339028),(1628,127008962560166),(1629,1040455223679320279),(1630,9076770979995400183955),(1631,118209782145156),(1632,9445881521099733999806),(1633,135255299989688),(1634,257522661627167870579594543126),(1635,9076694401758298259591),(1636,42540407589477549259031706479166587036),(1637,139654017376430),(1638,38387490413869084560539692),(1639,108211478896886720403791879),(1640,8781695141208258961583),(1641,134155922497720),(1642,134155922579640),(1643,886396201694690895436865437737),(1644,7969822193993922060423),(1645,604180027954741832651149353093),(1646,9445746394417134698656),(1647,127008962707640),(1648,8781474434586324025489),(1649,9076843046387409543207),(1650,8523251547150365376687),(1651,846777897163235461),(1652,819750800968704151),(1653,9076843046387410083975),(1654,7969952822025031950489),(1655,1022420481855627428),(1656,9408884439714383601799),(1657,1022418282630906004),(1658,8302021240249378193558),(1659,8523224525002509566087),(1660,936845490053595281),(1661,1711436586065502237),(1662,1135011021691650204),(1663,8449437547608159715461),(1664,9076874545743393079471),(1665,77380661434325732129390767),(1666,9076626847213997645974),(1667,4685968442362444513312),(1668,76473819184913246393303190),(1669,13208364209916567396390),(1670,8523251547150365401238),(1671,8560329700476370092167),(1672,9408852906269715611798),(1673,9664077865),(1674,636369190424472543453699539080),(1675,8191183131675536392342),(1676,9408668240540769550486),(1677,1711437685778513980),(1678,1071978770998018193),(1679,77380661434328480975610037),(1680,959375034069352613),(1681,6494006103054195196039),(1682,75566940623001154357469331),(1683,954848893111279751),(1684,104465887043719),(1685,886471457437845056170932953120),(1686,9445746394413442785373),(1687,12544348966810663952413),(1688,73753035317191152250495140),(1689,7969822202790015082644),(1690,1720444885033402430),(1691,73751264213560905203613829),(1692,9445881518899099713708),(1693,564568668108900889777277214868),(1694,117112149426308),(1695,38386863152510234679238678),(1696,11400574283493642354724),(1697,1720444882952609847),(1698,9002857885867424759941),(1699,42540427933790804630471768255534235668),(1700,3136320334185749331972),(1701,3579051193653321211926),(1702,3579051193653321211912),(1703,130307430383781),(1704,9445881522749001416894),(1705,1787959290313760772),(1706,314468205850073573737623715848),(1707,9261373529272213880982),(1708,10330320812410021150725),(1709,1837521980522930254),(1710,968371786755506323),(1711,118209647976595),(1712,4021840609817492029444),(1713,102762273763482478850613268),(1714,1607835650211070020),(1715,38388006895683750760792096),(1716,4685909893919564873760),(1717,1396163717401862163),(1718,1396149973036507155),(1719,1531277205727518788),(1720,12987079838376621940768),(1721,1153061709319692478),(1722,37782769240641937435402317),(1723,1153060605445120093),(1724,314466089898014508338383159316),(1725,1148540514956067020),(1726,846844681832268996679970267158),(1727,118207634522244),(1728,9408947481861890392262),(1729,945824576877196547209141010476),(1730,108202698242201285109932073),(1731,7969930302377627287687),(1732,9335025395928627847325),(1733,77380587606841781669765277),(1734,1148536666665402575),(1735,1139529467276443853),(1736,8117540287063797440645),(1737,122609976590540),(1738,14967038156),(1739,9445872501803636400285),(1740,1396183508611162150),(1741,11437229051169969717255),(1742,7674638256169058181253),(1743,13023973324872827199510),(1744,12987070831176964505632),(1745,972895730905170070),(1746,208915598639163),(1747,118207634620548),(1748,14429642884),(1749,1720444884831576111),(1750,1585320401323024416),(1751,405368501919383568),(1752,9076770979996205891767),(1753,4575283473772683313201),(1754,14094708658021262041135),(1755,127008492937429),(1756,1153060607526084765),(1757,119861197504711),(1758,122060220833942),(1759,1108007568553975958),(1760,1153061709319749815),(1761,1711436584051941421),(1762,13208337187768711176199),(1763,1153060606586691772),(1764,10330559509787811454981),(1765,841829755485587614731245502468),(1766,1396172513025081391),(1767,1135029716073300092),(1768,13134568226422474448964),(1769,11437445226701466550279),(1770,2515249074903823188992562502352900),(1771,77380587498732848476881044),(1772,37480722140567033904218156),(1773,2287666498711490576404),(1774,881516070503235683983752314957),(1775,130857387729111),(1776,9445872513900345000045),(1777,115465402853049207104331808),(1778,1441221708136013856),(1779,1022576255403432186992226877477),(1780,108312969494662),(1781,74357461157846294518423702),(1782,10920940888539839766533),(1783,1071983719337337015),(1784,1391629878721429524),(1785,959366236432646278),(1786,10367538570177045381128),(1787,257506036793989633953746812936),(1788,115465402853036562720612384),(1789,945862056898437423727169757278),(1790,9076766462650871070886),(1791,77380661420849021262217422),(1792,1720444884026376251),(1793,5111771402567281864138860839272596),(1794,4021840617514677665836),(1795,179776191578188),(1796,1044953874094424145),(1797,69288544883574374349713679558920781830),(1798,32946549363266367393218604),(1799,222105241526313),(1800,279245718563225617),(1801,76473561164703735578198173),(1802,1441184869127495697),(1803,13245230645675735433224),(1804,74355948497810652570968233),(1805,15237433991081509568534),(1806,1720506457818873950),(1807,8412562074958963245224),(1808,38388006895683750760775712),(1809,9261373541367982907558),(1810,2941239),(1811,1616826354777866278),(1812,1824027674583752780),(1813,1783495277937418316),(1814,4685896367176019271718),(1815,1148538315999994054),(1816,38386973864499874327928857),(1817,257522057164172478927826354196),(1818,120960709206164),(1819,1400689310483333182),(1820,1720506457818644542),(1821,31133566412661804285370376),(1822,15827450544176243048456),(1823,29319919527918515347783700),(1824,140204713017532),(1825,12544240884268098854917),(1826,12987070831177568526368),(1827,12987070831176427241489),(1828,1585335794821480477),(1829,29319919473846178935898120),(1830,9297978721614351212598),(1831,40546078726349731936860903593536077972),(1832,4685743240939995267094),(1833,77682892794679637919309990),(1834,118211795656837),(1835,1044953874564259973),(1836,77380661434351023514378446),(1837,119860794851473),(1838,1108004270019068111),(1839,4612172457768705720352),(1840,1040453574210543766),(1841,13208945174268498165798),(1842,9076870068535266394238),(1843,8560262142083242008711),(1844,70125741290960360200872072),(1845,70126110225840184721735812),(1846,1148548762434330850),(1847,1044953874766020741),(1848,609136625549358428175966994566),(1849,9076784491345179459782),(1850,1040455773166420136),(1851,70126110225840185393381574),(1852,981902380739747991),(1853,1153045214162182304),(1854,1724945734069534770),(1855,7969822201690503454853),(1856,9445881522748464226476),(1857,5071211541165059919798140304507026),(1858,1540353673946349638),(1859,139103321907353),(1860,42540427918930990282003340103442391188),(1861,5192923331761572835453108523466949),(1862,1544804499364626494),(1863,1108009217821393049),(1864,609131788111892360949530787975),(1865,9297915671219567656989),(1866,1540298698834763798),(1867,74357129233564152391721113),(1868,65288783476248604302254213),(1869,84122438541444),(1870,135255299915960),(1871,7969822190145161461895),(1872,972878684850626695),(1873,84122774061188),(1874,66796730625444760787353622),(1875,7969822190145161560199),(1876,3689691126247949647876),(1877,604183654732200676539210301572),(1878,1153055660596584632),(1879,1071984270166999137),(1880,100617260753049),(1881,129757876101316),(1882,6457112614906776092808),(1883,100615448576132),(1884,12282159236),(1885,9076770979996407218326),(1886,8117526753722108256404),(1887,1040457421293019271),(1888,609136019573626447386241253544),(1889,130857387728993),(1890,272378244514564324466885181462),(1891,12654934865557425012774),(1892,1044962121573073092),(1893,125908847091925),(1894,1108019664322748600),(1895,15369691320),(1896,140204712902846),(1897,9003042553245705347282),(1898,1031448024491663570),(1899,1035925232349929606),(1900,9445872506202488479932),(1901,8449437547608159789189),(1902,9076626847213796245639),(1903,29319919527921814218211350),(1904,4612122917624860639254),(1905,114859759342597480693211168),(1906,14020966716625668907040),(1907,12617964804669589348377),(1908,1126026915805282482),(1909,1387141674270367764),(1910,9003002018649834406021),(1911,990910679573217413),(1912,38388006873147058442969113),(1913,12986944727638283100185),(1914,1950076232515371028),(1915,73751743860435318383739014),(1916,10330415389651731947542),(1917,1261061223655587860),(1918,12544222866020157857817),(1919,12655038445049581330454),(1920,127008961847393),(1921,25692699239116721896177684),(1922,990910679572783237),(1923,8302034753247350358161),(1924,1148545463832297679),(1925,140202162692249),(1926,9445881514501254799550),(1927,1031443076219551892),(1928,1387155418031472669),(1929,8523368657784919343254),(1930,70126147096801536703266948),(1931,28412966877236173258014740),(1932,8560329700476840345736),(1933,9335178530960543547549),(1934,633894820027031418338370387996),(1935,73752924488084832814178452),(1936,135256306163865),(1937,7969714099905612644485),(1938,140204712927407),(1939,2924853),(1940,9076770979996205965462),(1941,846776247694598292),(1942,26297272838392927807053849),(1943,36875853429412795251048468),(1944,6789163011584847675537),(1945,1153055660596584664),(1946,140753864810712),(1947,11843246591219194896409),(1948,9002984002601856114836),(1949,2287666511357552099350),(1950,37781219506949421613187094),(1951,1441205211233591313),(1952,127008023093384),(1953,140753999012056),(1954,1720444884832075831),(1955,1153055660529459416),(1956,140754468790488),(1957,140752858128568),(1958,140204109005025),(1959,9445881507353825247377),(1960,9076798002144061571207),(1961,14430150791),(1962,130307430326444),(1963,122060220833927),(1964,9076770979996205637767),(1965,77379554490089514531528857),(1966,76775608134150059854250120),(1967,9445746397716005191837),(1968,1396185707164639254),(1969,9445746396616225063119),(1970,9445881521098660233422),(1971,1616862088905768998),(1972,1720444884026638391),(1973,139102651064525),(1974,9002997515050206584980),(1975,118761685901447),(1976,1441185969645789209),(1977,15101255815),(1978,8302034753247350726816),(1979,1031445275444158612),(1980,9445746396616225063065),(1981,9003002018649833898131),(1982,16913375373),(1983,76473782476094126723580058),(1984,1031443076219043987),(1985,9003051565391419875492),(1986,1261023840260243476),(1987,8302025743848535875744),(1988,9445872500154570481697),(1989,66498484090639526938230929),(1990,8302034751047790600349),(1991,11437553330685045284889),(1992,138554371571901),(1993,9076897089582267826345),(1994,1711436585126035509),(1995,999887088542466111),(1996,127008022667411),(1997,1040457422433861800),(1998,4949472509237705193106983221379220),(1999,62871706577752443885592712),(2000,8560320693277451485382),(2001,1062977070777794597),(2002,8560329700476370673800),(2003,1441205211233746973),(2004,70126220762165797121491079),(2005,1044961022128349337),(2006,9076798003793396162710),(2007,70126220762173494038659208),(2008,125908376821907),(2009,7969822190145161576583),(2010,7969822202790015082631),(2011,1148518522240155798),(2012,140204712853688),(2013,76776087812550770139005081),(2014,9335065929974743187652),(2015,8523224525002509721750),(2016,7859141737249454194841),(2017,8302007711854148894868),(2018,7969880750134456926341),(2019,127557644509337),(2020,15369429145),(2021,8449437548707872800916),(2022,7969822195093433688214),(2023,1441185969176182829),(2024,631425892784817697169792639124),(2025,1031424932129874068),(2026,8523224517305122979973),(2027,11806479210458009477145),(2028,7969952820925654245509),(2029,71637415128356456358346950),(2030,84628017489329076144701465),(2031,12617996332616565071891),(2032,6287802009404685512048074960191492),(2033,139654017433777),(2034,8449455565305607004329),(2035,103367843513969610435764303),(2036,8523251547150365376678),(2037,139103724568729),(2038,1837528577726980174),(2039,38386715538020300621275180),(2040,604186074354943536044875022504),(2041,1040457421293019305),(2042,38388006954232195318456352),(2043,1842018980395655174),(2044,15385147560759206117436),(2045,959366236768223379),(2046,15101280465),(2047,15237433991081979469849),(2048,77380587633871626241040558),(2049,1139532205316579349),(2050,2793783),(2051,517280375533267470266346813816649917022214),(2052,6789122479188201341073),(2053,15385147558008279416877),(2054,16040902799),(2055,1468229559052197894),(2056,115465033918153988346667030),(2057,170978219360304),(2058,309514329740850469241991987222),(2059,1098999269653364884),(2060,4612235510914549547037),(2061,609140252142192199291855085715),(2062,139104731537592),(2063,1148552060499067033),(2064,7859141737249454235781),(2065,828759099802157209),(2066,828762948495548566),(2067,959382181498790021),(2068,10330361346455935025169),(2069,9002961468658854166676),(2070,140753059119257),(2071,140749837770905),(2072,9335097462319832539309),(2073,125908511531156),(2074,1400689311288770615),(2075,1148552060499321016),(2076,1148552060969164984),(2077,14093884498193632993367),(2078,9076843046387410346119),(2079,8744801644812892143752),(2080,604184865318429940678680674440),(2081,73753035317191154398240964),(2082,1153049063056670873),(2083,1099005866924236969),(2084,1044953866242154565),(2085,140753864417449),(2086,134152700895385),(2087,77380587633871626576560285),(2088,1391682107537268774),(2089,2941237),(2090,9445881507354093748384),(2091,9445746396616225054880),(2092,7748752081750438496603893685411872),(2093,9224227824150620070045),(2094,1391662868097286164),(2095,1945624866401779772),(2096,1044953873960206407),(2097,65288783422205408773832837),(2098,118207768879236),(2099,255042852133805447216663412740),(2100,465523393665058907057361380230751223595012),(2101,1396163716931960851),(2102,65289927187903518518485139),(2103,1148555359436914863),(2104,7010555477762455486575),(2105,1148557009711120606),(2106,1032535084037082625523725967380),(2107,999917878961823879),(2108,1720444884026613847),(2109,38386900045993434027507756),(2110,123709689569425),(2111,140204712927415),(2112,77380587633871626241147053),(2113,1099004217656795305),(2114,126452360929359),(2115,8560262144832021004421),(2116,30829305680793252013326340),(2117,134154915602601),(2118,25691961333321128002977817),(2119,139103724560537),(2120,9076870067985376010409),(2121,7383678546517717019819654160678953),(2122,344406301565054581864441204168792376320150),(2123,76473819184913245789298838),(2124,1475820599486753849348),(2125,77380255511380517404524598),(2126,140204713033950),(2127,14093884489945752133694),(2128,1139545960756207800),(2129,314466089824205014045408100372),(2130,29319808824936074953621524),(2131,16576921702),(2132,28412966877248818111520788),(2133,14906410396427116421152),(2134,1022632168259496368033604354070),(2135,1072180899670766655730818007062),(2136,999917878961954963),(2137,11363649242107862130708),(2138,73752444949314405293146245),(2139,8560118009301034123397),(2140,954848886466486293),(2141,1071983716921057446),(2142,8744747577974843482260),(2143,9076622342514455814294),(2144,103915929854108),(2145,8560329705974398263431),(2146,1783478785128718412),(2147,855784546058444950),(2148,77078245480485829779841196),(2149,120960574496901),(2150,8117540287063663362181),(2151,11437373172956055117849),(2152,1071983720276615337),(2153,3763541157889266212870),(2154,7969822190145161552008),(2155,11437445230550093045801),(2156,1950072384023330824),(2157,15237433991081509568537),(2158,103367843486942513972305945),(2159,103374594950219900188172295),(2160,56494056017969720086927536568496480277),(2161,76774980796214072717869191),(2162,4685909891719534927894),(2163,65287787225962336325009542),(2164,1035945575865442455),(2165,8560262142083107987601),(2166,10773132750418941878293),(2167,224854221955118),(2168,169878707732528),(2169,9076901570639759335590),(2170,31131795439656287464644612),(2171,38386973868998523199995908),(2172,1441205211233648665),(2173,9445881521099733999799),(2174,1112492474403037348),(2175,25691666153874806527926278),(2176,3813567642067318199992365231652444036218953734),(2177,31243388764844918664180614128823929340817318248454),(2178,38387896242242555199545369),(2179,2576175538225075449395465706487852),(2180,2287666511357753458720),(2181,1531274456680013892),(2182,11437841561061196996633),(2183,1387212592636117012),(2184,1396149973305188390),(2185,107598235323386772274356229),(2186,15053115173532513001548),(2187,14020088513050138288205),(2188,143617668984422448746939432964),(2189,1842020078028251140),(2190,9076653868811761819798),(2191,28413151353713248679698452),(2192,8302034753247149424800),(2193,222109872152620),(2194,15385147574503235821645),(2195,65289263105105319632732293),(2196,1062975419496824969),(2197,13208422760010325221414),(2198,14647106637931078631428),(2199,65289853400911829846261893),(2200,7748456756011550802067),(2201,7932928706946014584982),(2202,15976758422209103831069),(2203,10330568516986596392967),(2204,6789217066326187810964),(2205,9408979023552627589310),(2206,12618036865013211381767),(2207,1012738319093439253095324467204),(2208,37480242601799905253621788),(2209,115465033918169381509677135),(2210,846849518089057877544720277510),(2211,1711436586065633325),(2212,240188478356786131135161884676),(2213,1013411083510292628),(2214,76473302878739515617616004),(2215,6937425968304082457275573987360788),(2216,11363649242107258052628),(2217,115457101710114251841454119),(2218,98966247743509),(2219,126045569810015116986081365),(2220,125907303022726),(2221,1387164214124453908),(2222,14093884481147914051617),(2223,1153061709319823535),(2224,631424986976103888759909777558),(2225,1139511323186667673),(2226,74357498236005667501957255),(2227,1387137825308483604),(2228,12986944728737727963168),(2229,9335079391288017813558),(2230,9408695262138332397718),(2231,8301863583471933505684),(2232,1783494178157273166),(2233,1148549312122929356),(2234,3763563682484472832006),(2235,65288783381669163501142148),(2236,855785096552431751),(2237,1819488887966720044),(2238,1013411081497002120),(2239,9445746395516713402521),(2240,8302034753247485034656),(2241,139103322218702),(2242,633901773896676371514936492241),(2243,9445881518900173889758),(2244,8523368653935823323305),(2245,1540340479806816278),(2246,1013431426019328157),(2247,9408668240540165546137),(2248,13134568226422474448932),(2249,140200551858348),(2250,12617964804666367746055),(2251,114859316620739711664037924),(2252,222105442885678),(2253,756690507694317608),(2254,100615448477828),(2255,8264952076524132671509),(2256,631425589151405739210628366364),(2257,6288180879510377426603067996160022),(2258,702640708921819161),(2259,9445746397715736297617),(2260,8412526029114077519893),(2261,42041906573282533458586650241534165137),(2262,77380587521269540660560032),(2263,85767611654165),(2264,88520954478620),(2265,10805780508),(2266,88520953921552),(2267,1148519072331612183),(2268,10330320810210796642311),(2269,83568588398613),(2270,8302034753243592204433),(2271,1031427681043259561),(2272,12819292332),(2273,9002857885317668905129),(2274,9445872513898734067886),(2275,6678405983748827086872),(2276,140202699604172),(2277,17114587340),(2278,14647169704821623242758),(2279,6896266878942124263804720187064326),(2280,1387164214124494893),(2281,140202699505868),(2282,1148541615004565708),(2283,8523224525002711048342),(2284,8523287575947384266902),(2285,10847144917140509089798),(2286,7139722646575027717787842446024725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e28efc27b1fd1 0x5340c3517984f2 0xbdc13851e180d2 0x478e2be8fb484e3) (w 0xfb48e0870b1c31 0x9244fa836d06d2 0x3ec3f7436d867a 0x4f44b351e581da)) (q (w 0x45f603f917ca3cf 0x281454986511bb9 0x3fcc6659090a3d3 0xb4c1a850918e9e) (w 0x36ae6d5842685a7 0x97685b825d055d 0x1ed28f5cccd0f69 0x3d12138cbc304e2))) (q (q (w 0x53c7e151ed9496 0x248e19e89229f87 0x1cc48f7c14f1799 0x47c68a5899d0e8a) (w 0x31ac1f691c11c31 0xcf43a2873106ce 0x2b348e089f29c33 0x345c1f683630486)) (q (w 0x86c4d1836d1d72 0x1d7a1b6c0e70bde 0x1a9268bc6c70af6 0x1cc468b51f39996) (w 0xdb460e91f58e8a 0xdb607385f723e2 0x258470c80f712ed 0x39c8f8836d133a)))) (q (q (q (w 0x15ec547436d8bee 0x45ba8fbc7d923e3 0x126437c516f844a 0x47e639487d30a2e) (w 0x25aa8fdce191345 0x2d348fec98101ee 0x47fe073836f179a 0x9ec32b8c8d23f1)) (q (w 0x2c7486489231a02 0x47fc1fd8fd11a32 0x1cc45da8c6b0492 0x146419e8fd30e8a) (w 0x32362f780e70a72 0xd143e98a1f0351 0xb04798827b0e42 0x53c1ca8af11636))) (q (q (w 0x1d1420d918f22f2 0x47ec64689a7183a 0x6a607385ef06da 0x25da1b6c0e71c31) (w 0xe5668d85bd0b5e 0x2bc64bf85ed13b1 0x2c6e4bb80f712c1 0x2e9c13984170709)) (q (w 0xdb48fa839515e2 0x231c5078a1711ba 0x2f341e2813313f2 0xcf43a2873106ce) (w 0xdb64d181a901ce 0x42ec1c1830b1995 0x9ec1cad1d91f7e 0x27e48ee853e95e3))))) (q (q (q (q (w 0x323627f8bd91542 0x25ac4ed82132029 0x10644f78b4d23ea 0x9cc68283850266) (w 0x2ed41b3824907da 0x13fc58c87450e62 0x325a6c33d06de 0x3cc632b872901be)) (q (w 0x2c74694838504f6 0x9248ff83fb1a32 0x1d143988bb518d6 0x39c19e8fd3169a) (w 0x6a60d4836d1346 0x470a1b6c4a72281 0xfee20b91c107da 0x13fc2f685b11529))) (q (q (w 0x1d9c1ee8c4c952b 0x84c2d790a2969b 0x43c0908eb6989b 0xfec63a4d199c32) (w 0x4c268cc7311a32 0x38663af82b508ee 0x1cc419e8c6b2381 0x9ec5d68f309fa3)) (q (w 0x34a41c28bad84e6 0x2ed41b382491fa2 0x1cc43a2833d1fa6 0x3f4608d800c9e63) (w 0x470280ac0d302a6 0x25f2156c381055a 0x42ee27f90a3969a 0x25fc54a8d1713b1)))) (q (q (q (w 0x9cc5d390bb231f 0x4ac44282ad070a 0x146479880d3202a 0x1cc43a2833d0352) (w 0x42c0064f319a32 0x25da8e1c11b202b 0x2d344aa8c4d1a2e 0x463a626c74509fe)) (q (w 0x1ca2626cc4d0e8a 0x90c32b80d91a12 0x221463791bf0256 0x2f348e18c4d174e) (w 0x34141c483ff04f2 0x146479891d718ea 0x1cc43a2833d0352 0x1b1c1df4c4d9a32))) (q (q (w 0xcf432b87290f2a 0x38623cac7310e8a 0x340406f87950d7a 0xecc5d38aff001a) (w 0xd9c7e983851246 0x1cc45da8249067a 0x3f4c3a28bad0e8a 0x92419e873106ce)) (q (w 0x1b1c15a4795976a 0x9e402183b315fe 0x2ed41b387951a52 0x3f423cac731067a) (w 0xab4095492381a6 0x32156c0d31246 0xcf41c282ad110a 0x4aa156c0d30e8a)))))) (q (q (q (q (q (w 0x426a491c5191e42 0x2eb63638d170fba 0x32a4596864f1cc5 0x32a62f788b923f2) (w 0x16bc54d8d098a3e 0x14644aa89770426 0x29aa70cc4ff0a72 0x38642de8c591952)) (q (w 0xb6c1628c0d13ca 0x14643638d17056e 0x3422654c4ff0a72 0x16c454d82c5181a) (w 0x345c15b89d905b6 0x46844f382070d8e 0x845d68ca9134a 0xd845d389230236))) (q (q (w 0x1d1419e836f09fe 0x97c06981330e62 0xab41c0827b04e6 0x346462681a90f2a) (w 0x248a0d4c5190a72 0x1cc43a281a9110a 0x6a668c879501a6 0x34c00381530255)) (q (w 0x346428c87950352 0xd9c5d387e48353 0x2e9c20d8bac855b 0x31d43a28d0506de) (w 0x406c00643618e62 0x46fc1218657058a 0xab41b0888518de 0x31d4682838904f2)))) (q (q (q (w 0x346462681a923ae 0x268c19e87450e62 0xab680681fe8353 0x413a1b0c7d514e9) (w 0x16047e643818fb6 0x1f9635e8eac8f2b 0x6a2491c24718ed 0x473429041a9872e)) (q (w 0x114c45391e50672 0x269654984ff0ca2 0x20661628c0d1031 0x1afc83786ef1c45) (w 0x289a53ac2770e8e 0x2eb627f852118fe 0x3162626cec71dcd 0x45025e7c207179e))) (q (q (w 0x81c64f4c598866 0x17dc77f89f898ff 0x208c5ec914e9953 0x342643988791526) (w 0x80268cc32f06c9 0x31dc1624e1985fe 0x398e35f8fa89c47 0x2e9c7f28cef1c45)) (q (w 0x388e15982b705fa 0x3b1e125807f0d8a 0x3cc610384071bb5 0x2986034814d14c1) (w 0x3ea610f91e122ed 0x3f4635e86ef1cd9 0x3240cc3ed1031 0xf744be4fd380d2))))) (q (q (q (q (w 0x124c66787ee9fcb 0x1cc7e9501b93e2 0x19f45c586789fa7 0x413e08b91389717) (w 0xa2289cc44d0915 0xda417e8c4f00a2 0x1fc36390230566 0x3c843a0871b0b02)) (q (w 0x134c89c50238e62 0x1f7289cce6b092a 0x13c0c7873f043e 0x924735913908da) (w 0x1d043b188af2046 0x3c8403f85810e2e 0x6a429c85190d8e 0x15fc554518f8e62))) (q (q (w 0x1e7c25a8f78a343 0x1b747204f79925a 0x359433451cd8d4e 0x475e10f81909acb) (w 0x25f2711c24b1c45 0x13fc55991d98b62 0x1f6c3c189d718be 0x3e740c78117040a)) (q (w 0x44e4227846d009e 0x1d8c81182491cd6 0x16047f5871b1c46 0x463c3638f2100fe) (w 0x1cc40d485390a32 0x15412f82b29567 0x101c09e817706ee 0x3e76412887b12ce)))) (q (q (q (w 0x3b9a8c7c87306e5 0x2f640ba817700c6 0x3592031c13d1046 0x124c8b88d658866) (w 0x3b407d91e5184e 0x436686c88cea3bb 0x478607b82071759 0x1fba7c9c7411f25)) (q (w 0x114c2498a110f5a 0x327c2c285fd1036 0x81c8548a271926 0x10d43d6c13d09fe) (w 0x47e602a8176a3eb 0xde28fdc1a91365 0x47748ffc45304da 0x101c48f85fd0bf6))) (q (q (w 0x194409e84ff13d6 0xcdc73e8e00a403 0x8b49004e018ede 0x39f639880e706d2) (w 0x7040e8859f2301 0x1c6438a90fd06d2 0x9b461341c18e36 0x18c43c83771ada)) (q (w 0x10cc21a8c511002 0x17ec0e0822d1622 0x25f410d85ef0bfa 0x27ac2038b4d123e) (w 0x39f4328813d09fe 0x345c38d857b0516 0x27b48f887db0e62 0x27948fd89df23ee))))))) (q (q (q (q (q (q (w 0x2acc3988cd512ce 0x7460368e628383 0x2802400cab312cd 0x3f8c63d8495089a) (w 0x2cfc23181310606 0x2c9a500c06d04fa 0x27da731c73f0faa 0x292c7058e7d8812)) (q (w 0x237409d81370796 0x391454d8bab11be 0x1d9c2d784ff0426 0x382e4da89ad0bee) (w 0xd9c1b1833f1571 0x21e46b64ab987da 0x275a031c7ef00c6 0x382c8c0c13d1952))) (q (q (w 0x382e40081c10352 0x2b7c613840123fd 0x17d436686cb218a 0x283c596901aa3ef) (w 0x1e3c50c89291aea 0x35d632885af09fe 0xd8c56f822d1ac9 0x35d41e283cb07b6)) (q (w 0x2a6c2fa8ee123ee 0x359632884ff0b5e 0x47fc3f6823f23b9 0x19446b282b9080a) (w 0x3b8407d80ed01ce 0x13fc2d78a9b0bea 0x1f7211fc13d0426 0x35963638b2714ea)))) (q (q (q (w 0x25f26bad0df02f1 0x429c4f28d651572 0x39c07b828b047e 0x16bc54d85ef0e62) (w 0x47ec09e821309fe 0x7044008e0b13ae 0x327a11fc9eb13be 0x2f4455c4d658b5e)) (q (w 0x279c8698a750066 0x18c2008772a14f 0x200c8538453134a 0x10d44bf8c5110fe) (w 0x2eb42d885ad1ab6 0x35944f089ef193e 0x17bc2fa85f1103a 0x8fc8548efb1926))) (q (q (w 0x1cc414584ff0426 0x4f40e08e0b13ae 0x124a11fc80123f6 0x47944ea887323d2) (w 0xcbc0198a0106e6 0xd9c00685fd0bf6 0xfc44fa8ae31a7e 0x274c58d813d080e)) (q (w 0x1cc427f8519135a 0x1dce07387ab0d8e 0x26cc4d2c13d1951 0x280400647738ee6) (w 0x382e1f889f515c6 0x434c01c803f18f9 0x25dc1038f2d0b76 0x1cc428c89d51c16))))) (q (q (q (q (w 0x2c3a2ddc13d0d8e 0x4782705c433095a 0x1944705914123ea 0x1eac3c184ff0b76) (w 0x27522ddc9d3080e 0x343d88a010d1a 0xfc44fa8ae30e02 0x25dc1bb83731dce)) (q (w 0x81c43d8a0f1496 0x147c64f88c31172 0x34fc2fe85fb0b76 0x14644d6813d080e) (w 0x1eac363873109fe 0x28063638a008b77 0x1214422844f04dd 0x34ac21884e51ab6))) (q (q (w 0x23fc46e85210c6a 0x231c4658a0f1526 0x2c3c11d885684df 0x3f9c83484351622) (w 0x42942fb85ad04de 0x8ee328821309fe 0x1b450089b11c7e 0x27d4571800d0066)) (q (w 0x26bc54a897107e2 0x1cc414584ff0a32 0x17dc3d587830d8e 0x17dc10990a90426) (w 0x2c9a242c7730b76 0x26041f88acd18be 0x398c3c180e701ee 0xeb403145bb8d8e)))) (q (q (q (w 0x2b8c0068033184e 0x20c440183f113ea 0x10d46ad8981218a 0x17d440d85b10b5a) (w 0x3bec64f8bad214a 0x4f410985bb2152 0x12144f189b713b6 0x398c398828b09fe)) (q (w 0x704400823f0d8e 0x3e42031cab30352 0x19f40e0c679087a 0x1cc468b871721fa) (w 0x22ba11fc24b0d8e 0x92c78f8cf308fa 0x1c6c36387310ebe 0xeb6125873106d2))) (q (q (w 0x9d41ba83ed1a31 0x3403682b304be 0x2f3c4bb810f0242 0x27644d6813d1a12) (w 0x27aa13ac0e709fe 0x84c4d9813d1aca 0x1cc427f896704ea 0x8fc12586590d8e)) (q (w 0x2acc0d483ad01ce 0x1f6c8f8427580c6 0x17dc2d88bee875b 0x471c203820b12c2) (w 0x30f44a08c01078a 0x92c4ad896b001a 0xf147988976890b 0x30041b280e7021e)))))) (q (q (q (q (q (w 0x276c006813d0682 0x322ddc24b135a 0x43c4b847739802 0x43c4c04801801a) (w 0x200409e8ca9001a 0x21c0428ea89003 0x20e454981bd0a4a 0x2a6c47388df0276)) (q (w 0x26dc4a385f70bda 0x2162d8821309fe 0x2a6c6ed85ef1f2d 0xd941e28085027a) (w 0x3241a080d501a6 0x6ac2d8812b0456 0x13fc28c82131002 0x12142dd877301ce))) (q (q (w 0x1b403b807d075a 0x92c13a8e231cc6 0x6a436380630cb2 0x126a031cab30e62) (w 0x268a042c5c90bb2 0x1cac592406380c6 0x6a6332851c810f 0x18a13ad0df02ed)) (q (w 0xfc1bb4063873a 0x16ee6388178890b 0x268a2f6c6f30fa5 0x1f643ac406380c6) (w 0x1dd466046658e7e 0x20062ed8f5e8ee7 0x2f6447f893d0f6d 0x17f4371853f1196)))) (q (q (q (w 0x407c4f647b788a2 0xd34334483193ae 0x2a4c50288a70a42 0x211611e8b0c869b) (w 0xcd42fe913f1fd9 0x22e411e8de713f2 0x14845888b0f118e 0x19443b384ff069a)) (q (w 0x198c5ea434d81fa 0x1fe450b88af86ae 0x251e1eb88cf118e 0x150c2fe803921a5) (w 0x2074463817713f2 0x22bc59b4a0189fe 0x36aa457cb01142e 0x8f44758ab38812))) (q (q (w 0x230c3fc835722b6 0x148459b88891272 0x45bc7538ea2961f 0x1a474f4b258afe) (w 0x2e1c5928109001a 0x2f6c8d8897d164b 0x2f3e031857f0c4e 0x2f3e5e7876713d9)) (q (w 0x148c59b834d1401 0xd362d484ff0ece 0x21b4243882323f1 0x198c2a18357089e) (w 0x13fc1a68431128e 0xd361eb87671812 0x44fc3db8fed20d1 0x2bc45f689e507fe))))) (q (q (q (q (w 0x27b427f87451a2e 0x10d44a38c8b0fb2 0x4cc09b813b161e 0x16a427f8523069a) (w 0x1d9c2bd86c71812 0x18c1eb87d913da 0x27e489f9114869b 0x427a500c4ff1402)) (q (w 0x124c4f283ff0dca 0x446c578838711d6 0x1d1450081330276 0xd4c4d9832f066a) (w 0x1fe45078a4b1f3a 0x285c116823d0472 0x1e2443789331252 0x148c2d486c7069a))) (q (q (w 0x27b44b387671812 0x1f641a584ff22aa 0x1f645e7806307ae 0x282c54590ce869b) (w 0x27b44b389b3080e 0xd341cb83a110df 0xd363ec806307ae 0x23ae10f90631f51)) (q (w 0x63c8b781091fa5 0x44f25edc2250afe 0x13fc59b8b0f118e 0x134c2364b0f81fa) (w 0x4c2600c4870916 0x11447624c3d8dc2 0xd344f54c718bfa 0x4f468490ce869b)))) (q (q (q (w 0xd344ef4d19880e 0x4cc5a28352869b 0xcc4475917d01ce 0x13c00648eb936a) (w 0x91c69882b0968b 0x36ae51b83529a63 0xd4c3298ccf1fed 0x449447f8bd910fe)) (q (w 0x17ec5809157114e 0x21cc43b88790bfa 0x1d9c20383731a7e 0x194e19883d709fe) (w 0x283c4118b23229d 0x282c667c86510da 0x20740bb4ddb81fa 0x196432989b29bcf))) (q (q (w 0x2942705c13300c6 0x8944338a51a1aa 0x388e2bd83a100fe 0x26047118ddb12d5) (w 0x382c4db83310fea 0x1964099857b208e 0x18c1eb872d0d86 0x382e8e090c69bb7)) (q (w 0x1cb43a283971a2d 0x21bc1d0917c9d8b 0x376c762806307ae 0x34226edc7d9069a) (w 0x25fc711896901fa 0xdcc4398b011e22 0x3b144da8331080e 0x27bc32c80630266)))))))) (q (q (q (q (q (q (q (w 0x23a420388ea9c47 0x15fc7d58bdb136a 0x23ae36180630742 0x3f47628d191369) (w 0x27bc71188eb12d2 0x196403187d91bb6 0x2f5c4fc434d869a 0x23ae2d785f71a36)) (q (w 0x30a44be80e716f1 0xf5c4d983310fea 0x25c25ebc5af00c6 0x2f5c4eb4bdb96f2) (w 0x22f268cc34d029e 0x346c01e892f21fe 0x16bc1eb84ff1306 0xd4432d8788917b))) (q (q (w 0x196e5808a17114e 0x2892497c34d0fb9 0x9ec7df83830f82 0x2a443898f209bb7) (w 0x3f32711c73f0742 0xcc43fa91b114ce 0x2f5c0b48063135a 0xe8468c892f1c46)) (q (w 0xd344eb47f5869a 0x346664c8d0a97af 0xffc8e082c7199a 0xccc1c4838704be) (w 0x27543288f2f065e 0xf5c4ed8af10ece 0x1802711c3970e8a 0x312c0314601899a)))) (q (q (q (w 0xf5c45e88ea9897 0x1fd46258bd6917b 0x23ae10b87948feb 0x376a5ebc1011529) (w 0x3f142454c4b8d7a 0x331c236913909a6 0x3c840c68713189e 0x312c363858100fe)) (q (w 0x14643a2892f029e 0x2d12663c3a10a72 0x2de40698c4f022a 0x2de603f85810d8e) (w 0x2fac583cb071e21 0x14645bc4ddb8662 0x18c4da8ddb12fe 0x376c4bf88eb09fe))) (q (q (w 0x18c27f8cc7136a 0xe843fa834d13b2 0x2de62fb8c5e92ff 0x18c07e81331e2e) (w 0x27644bf89690426 0x440a663c34d0fea 0x207440d8a93141e 0x16b411d805502f6)) (q (w 0x4ec27f90a50516 0x18c07e85f71e2e 0x240a11dce3f0426 0x3c685911b1dea) (w 0xd143e9800d0dc2 0x2a448bc825f0e42 0x17d46ad841b151a 0x3b1603180fd0bde))))) (q (q (q (q (w 0x3c03b826f20d1 0x2a448bc8345001a 0x3b1478b813b0836 0x3f4852828b0b5a) (w 0xdbc109806309fe 0x14f4349426f8ca2 0x237c546863104be 0x147c45c8a93165a)) (q (w 0x1944363826f193e 0x331c4978c4b13ce 0x278427f8745072e 0x25a4109806301fa) (w 0xd343fa89d912fe 0x2c048ad8ade84df 0x1334497c401080a 0x285464f881d094e))) (q (q (w 0x3f745d68c932152 0x278413789b5027a 0x18c27f80fd214a 0x27644bf89690426) (w 0x4132137c34d0fea 0x456433e497f8e5a 0x2a448bc8725068a 0x1f745f182470836)) (q (w 0x25fe4bf826e951b 0xa225f1c73f1e41 0x331e15b82b305fa 0x1cb41a68be30fb9) (w 0x97c1ba4be384de 0x2ecc0078eb89d8b 0x3fca77ac4ff13e2 0x148477a89e72316)))) (q (q (q (w 0x207440d8a93141e 0x4cc64f81750b5a 0x2a3407e865909fe 0x25a407e8213214a) (w 0x18c27f839712fe 0x2764137872d0d86 0x2eca4bfc34d0fea 0x2b4c2d68a8d803a)) (q (w 0x42946678c9f0bea 0x2ece09e8f17175a 0x2f8c4b480fd0426 0x1fd44ec897f136a) (w 0x18c27f826f0cb2 0x3fbc3d8426f869a 0x1fd635c8fae869b 0x25fe2dc85a915bd))) (q (q (w 0x2fd248ac6c31229 0x2f8e5f585b10412 0x194c1b9865b10e5 0xcc43b383d709fe) (w 0x2c1c6974653880e 0x30d2583c3310cb7 0x29344624bf5882a 0x45143164a4d9a36)) (q (w 0x34be1e28a0a986b 0x47c2704c0551c11 0x3c7e1378ef5872e 0x194a742c44f1d09) (w 0x180428f4653827a 0x283c5918ee713f2 0x321a300c86510da 0x2242798c8730b42)))))) (q (q (q (q (q (w 0x2f3a7cbc6c30e5a 0x47c25e7c9670742 0x3ea61378f9d8742 0x192c32484f32319) (w 0x3efe30a821b1cf6 0x2c1c4aa862714ce 0x256c031826f09fe 0x2f3e78f8bcf1f52)) (q (w 0x9bc5e78f9d12d1 0x28448868cc0979f 0x1994432870d1f3b 0x1cfc363857b1416) (w 0x21be0b4886f1366 0x21ba7afc6151ebd 0x21be03183d704de 0x180609e84ff0c01))) (q (q (w 0x21be5e78f1f10dd 0x83c2f791a712a1 0x101c50a8d3f040a 0x3e744324951827a) (w 0x3efc4744f1f9416 0x1cfc332870d1e3e 0x1b1c2bd895113de 0x2f3c4378ef5136a)) (q (w 0x22aa437c26f00c6 0x2a2468549518836 0x17bc370825f13f2 0x1f343e583850266) (w 0x1c4c386841b1522 0xe1413d89649513 0x22f44b5841b1512 0x40bc4488a670e26)))) (q (q (q (w 0x9bc03186c7151e 0x22f63a2839706de 0xe5c45e902f12c5 0x28da45ec26f1f2e) (w 0x251c89f8a0122ae 0x4cc75c8b0f001e 0x302419a85a91c46 0x276c3b385231e5e)) (q (w 0x31241eb80fd09fe 0xe5c544865100c6 0x9bc36388910e8a 0x3ae412291c08a47) (w 0x2bfa4a3c39715e2 0x3ebc15a89470826 0x9ec48d838508ee 0x1c4c29189d50827))) (q (q (w 0x1b1c54788910e1e 0x31243a2839704de 0x18c62489d300c6 0x21bc45e826f1f2e) (w 0x22f61d0902e8a47 0x1cb43ad494792c2 0x22f48aa475b8d86 0xd2c4a385af1852)) (q (w 0x251e03183d704de 0x26b432986011415 0xf5c4a380fd1892 0x148e291886f00c6) (w 0x148c13788bd12d1 0x13fc2fb823a8c03 0x8ee109806301fa 0x21bc4ec8a8913de))))) (q (q (q (q (w 0x1d141cb836f0c02 0x148c363826f1122 0x194c20989e68ca7 0x1a3c448870f0e26) (w 0x1b1c13783970e8a 0x17c449744138a46 0x285440e8433099a 0x3f745d68c932152)) (q (w 0x3f420989b5027a 0x2764300821300c6 0x26d2209c86f0a46 0x104c4f08f971766) (w 0x276430080fd0426 0x18c27f886f0a46 0x11dc15a426f84de 0x26b2209c27b1236))) (q (q (w 0x114c8334523a3e2 0x194e2278c3c8c03 0x1e9c84a871d1245 0x74290486f8e66) (w 0x2c0454983550ffa 0x251e3628cf0925f 0x168c0cc88271075 0x203c1e983c70482)) (q (w 0xd5428f8003027e 0x2c04549892f06a6 0xe27f8ddb0662 0x3c442908c590a3d) (w 0x225a120cb011526 0xd54290851f003a 0x21cc5808a931e22 0x7619884ff06e6)))) (q (q (q (w 0x133a407c4351089 0x24fc28e8cab0b5a 0x21e443d8a9317b2 0x27e2422c4ff10e6) (w 0x9ac3b84897923a 0xdc48e88c350ca2 0x21ec3fc8a0f11be 0xcc446188b91526)) (q (w 0x1ed434682708ee3 0x21045078a4b1956 0x8f443d87e317d2 0x148458688c31172) (w 0x4fc0a0840709fe 0x1dc428f42719952 0x231c8ca81768ee3 0x147a48ec13b103a))) (q (q (w 0x448a4f7c52106da 0x10d48a44a018fda 0x2a2627f85210a3e 0x17ec2038241231d) (w 0x90619884ff0bfa 0x2c361368453192d 0x2e72587c40122f5 0x173c8e5849b0dda)) (q (w 0x101c00e4bb38bc6 0x1b5455b401d8bf6 0x2cdc8e78356979f 0x222461acb011526) (w 0x19b43cf4c3d885e 0x19b639986d3087a 0x282a1b6c4cd06d9 0x225c21188cf0ff2))))))) (q (q (q (q (q (q (w 0xcc407e90a913f2 0x31947ee4423827a 0x316619882071e22 0x2c0442d83d31415) (w 0x20746ad8401080a 0x3bec2fa8a15193e 0x82464f4cf18426 0x1f6c4eb4e238b62)) (q (w 0x7278fc26f1deb 0x90609e801d8482 0x3c7c137878316f1 0x219c528879496f3) (w 0x85c1d0858100fe 0x376c4c08a5192d6 0x259c82689b29f2f 0x3ea61cb8af09f3b))) (q (q (w 0x9bc7cec72b1f39 0x233c43d8f609f7f 0x18c7df8b7913f2 0x4cc475897c9f8b) (w 0x18c78f8bd71f8a 0x321c43948eb8742 0x3b0c49c8e38990f 0x259a71cc963125e)) (q (w 0x13fc7df8f9711d6 0x3c7c13787d500c6 0xe1c1ff8d7891d7 0x31dc43787250b42) (w 0x8ec4ef82470daa 0x382c4f283f30d8e 0x25f41cb87451f52 0x9bc3ea87831366)))) (q (q (q (w 0x4cc21184ff17c6 0x3c7c1098b791e2e 0x317c03188eb01fa 0x192a11dc26f0f06) (w 0x8ec45e486f8afe 0x18c07e88eb92ce 0x1d1468b89d696f3 0x26cc5f1c72b072e)) (q (w 0x3c7c12084229e3f 0x2de43c1806311d6 0xe843f2424184de 0x412c4d947e592ce) (w 0x3c7e11d826f0e56 0x124a7cbc8bd12c9 0x10cc44e8d5b0ee2 0x9c43f187ef184e))) (q (q (w 0x101c2fb84ff101e 0x1dc6654813f0282 0x24e45f4915317ed 0x1dc40018873118e) (w 0x2de414584ff0f6e 0x32a40a084070bee 0x2de678f80630482 0x108c5bc87e51f2d)) (q (w 0x18c12085f71e3e 0x90611d826f0e56 0x1e8a065c0cb099d 0x4044c047e587d6) (w 0x299c363875896f3 0x3e5e3118d3897ef 0x3a0e070819d1d05 0x1e845e286d51f2d))))) (q (q (q (q (w 0x1e863ba83eb0f46 0x188c24d8bc50cd9 0x1e8420e8ed10c36 0x20023d0c73f0e56) (w 0x260421185ef0af6 0x13fc6784bc598b2 0x33c609e842301fa 0x2f166788bc513b5)) (q (w 0x147c2c3836d1dcd 0x21e45498bd90a42 0x35441ff90cf10e6 0x17bc6788bc50e7e) (w 0x23ac07e842318b2 0x18c27f82411e3e 0x8ee11d826f0f06 0x9064c086c7010d))) (q (q (w 0x233c3d187f91a5d 0x13fc53585410b42 0x18ac643426f81fa 0x1f341ff8a15219e) (w 0x1dd439f826f0bde 0xdb607e872b09fe 0x4002475ce1d1d5d 0xb2a643d0cf1e62)) (q (w 0x219421a8d2f965a 0x194442383551c66 0x19fa423c331046a 0x30442a0467f8466) (w 0x2c360a08b0c9823 0x2c8c2a08d2d0a3d 0x13fc432886d141e 0x2c26584851e9a5b)))) (q (q (q (w 0x325a70ecfeb12f5 0x1a94351825f089e 0x1d0435d869e9e3f 0x137c27083ba8d3f) (w 0x2e3c65c4f318de2 0x1bec184830b061a 0x23b44278d2e9f2f 0x194411a866711ee)) (q (w 0x284417c46678662 0x1f2c26f8d5085f3 0x1b043b147cb8eea 0x3cc47cb4d2f8b02) (w 0x2f9e1088be69e63 0x1484147865d1319 0x1fe4549817715a6 0x231c5ec8709104a))) (q (q (w 0x27e46088765119e 0x13fc09e833104de 0x281416a426f81fa 0x84481442d59602) (w 0x19763828b108423 0x3424580823515a5 0x3f409e90cf10e6 0x209414781769f2f)) (q (w 0x333c60888cf15a6 0x13fc09e833113f2 0x43644fc4fa981fa 0x5dc280881a9f7f) (w 0x2b4c117828f10b6 0x333c205840d06ea 0x4f41988f971a12 0x1d82280c0fd09fe)))))) (q (q (q (q (q (w 0x14047d44f978d76 0x2c8c6b18fdc8a03 0x8d4569886d1046 0x4f4137836d13c6) (w 0x9be07e872b09fe 0x22fc3fc88f311a1 0x4f41b64d639186 0x3f1643d8cac9f53)) (q (w 0x1fe450286c911a1 0x168446788c70f4a 0x3f3627f8a6b0a82 0x6627e9c6e11d5d) (w 0x224c1a983a9104e 0x1ff421c833501a2 0x17402d8a930a42 0x16b42d188cf118e))) (q (q (w 0x29ac2a08fbf199e 0x34607e85f709fe 0x233c0ccc7f906ad 0x8d47e689f9078a) (w 0x224e2fd8492904f 0x34e23b0c6c10ec1 0x354420e8ba7179e 0x182459e8f7e979f)) (q (w 0x26147d48994967b 0x3dfe63982c4999f 0x275a7d4c58112ad 0x41742844fcd8bee) (w 0x10d44524fdd8206 0x3fbe1868b8e9fcf 0x407e0a082651821 0x229424684910195)))) (q (q (q (w 0x19f2065c1031fee 0x40be3998677229a 0x412e22282550cf9 0x1ff2826c04d0d51) (w 0x50409f902f001e 0x21b469684311646 0x15f419883531e06 0xd2c27f89d71366)) (q (w 0x1bbc3524d2d8cb2 0x11141268f829e07 0x23fc88982ca9f07 0x21cc43b8a05109a) (w 0x417619882350ca2 0x2342830c44520c1 0x2a4c502851f1aee 0x9fc7bf4d779602))) (q (q (w 0x1aa27bfc74f071a 0xdec51282c51fde 0x42bc45c4fef8686 0xd5a831c51f1186) (w 0x19841ab506798ca 0x233c46387f9166e 0x42560998202a0d3 0x1d1c1628c411e05)) (q (w 0x2ef621e8bbc9e07 0x425e38e8923212d 0x3ab634f83a31d59 0x1e8a267c4cf176d) (w 0x47047bf509f8b9e 0x9841d388589eff 0x24f45f4835123a2 0x233c5ec887b0ff2))))) (q (q (q (q (w 0x1fb458480cb176e 0x407c20382351fba 0x4fc27f83310bee 0x45a454440cb9952) (w 0x283c5918aa1176e 0xd5c78b886510da 0x17dc27f823501fa 0x292c26743a78426)) (q (w 0xd543f78865141e 0x4fc19884ff101e 0x133e2fb84071a7e 0xb12407cc7906a9) (w 0x15ec4ea4fdda0b6 0x3f41098e3ea0b7 0x23cc89f83aea14f 0x230c45f83350ff2))) (q (q (w 0x10cc21a851f1612 0x13fc11a86511622 0x435a1d7c6b101fa 0x101c358905da0ba) (w 0x437e06589b0a1b3 0x1cac4ea838112f5 0x440e54590d6a1ff 0x443619884071e22)) (q (w 0x23cc88ac6b12321 0x351c43586c9227b 0x50a8a2c23506ae 0xcd4507884d053a) (w 0x3cbc432886b086a 0x13fc1ab88271622 0x45361d382350bee 0x5bc1c683ff1595)))) (q (q (q (w 0x6ac2e088270266 0xa6c163825f07ea 0x242c70790930542 0xebc89f87ed11aa) (w 0x23cc48e83350666 0x10d47978a0f109a 0x1de4432886b1602 0xd5c58887210eca)) (q (w 0x8d43588651228a 0x3f41e2878309fe 0xb1e49a8c7882df 0x17062038b830852) (w 0x4ec2d688c72201 0x429c6bb8b11214a 0x13fc07e82131e2e 0x235632886b1046a))) (q (q (w 0x23cc485c8572229 0xd54584886b0b46 0xf4c1e38315066a 0x8d45888433086a) (w 0x445218ac6b10ca2 0x2c2447985a11652 0x45341ab870110d6 0x23ec6e289f1062a)) (q (w 0x35dc4138849118e 0x1ac411a878309fe 0x209e2fb88d50ca2 0x1fb46238e0f1625) (w 0x459c63683c7066a 0x445447b87f906ae 0xebc2d087a50d92 0x194458884350f06))))))))) (q (q (q (q (q (q (q (q (w 0x212411a88c7053a 0xa7635884ff1aee 0x311c3f68e0f0f19 0xf1c09d8137199a) (w 0xe9c78b90a507a6 0x10cc21a85f70426 0x194427f82351622 0x168c42b43af8d62)) (q (w 0x2a4c50288d10a3e 0xf418a88491602 0x10cc3c18bb713e2 0x194427f82351622) (w 0x321218ac3d30d62 0xd544838dc5066a 0x232c3fc82d511fe 0x1ac411a88cf118e))) (q (q (w 0x85403042d58ca2 0x36cc4018231085e 0x44543b68d5b10ae 0x23cc4448f2f1612) (w 0x21ac5808335109a 0xc5401e83570286 0x1e0c16a8bb713e2 0x8d45888433086a)) (q (w 0xebc358865109fe 0x333463888568287 0xd5c8b388d1078e 0x231c2d187f9140a) (w 0x50c4fc8a6b119e 0x1e0c27f8b110866 0x17dc32886b1046a 0x3fc417086788287)))) (q (q (q (w 0x41ac200883c8463 0x8cc43d90d71b9a 0x147c58488c3045e 0xb56133833109fe) (w 0x19e218ac00704ad 0x1e9a1d7cff105b2 0x194a3b6c7770b9e 0x100c666465384be)) (q (w 0x464a3d9c7b30f5e 0x45cc8394415882a 0x3f34401c74113da 0x283c27f853f0bde) (w 0x429c4b5483d9172 0x3f9a42bc9db0d3e 0xcd424d866b098a 0x23cc11a8b090e0a))) (q (q (w 0x258a465c51f117e 0x274c34f88d5a14e 0x215c72086c91196 0x200c2f78a6b007a) (w 0x147c41e86810e56 0x457471f480389fe 0x147c45c8a4b0bee 0x2c244eb885789fe)) (q (w 0x230c3fc823506ae 0x2352465c4ff0a3e 0x23564e9869f0bee 0x1cac27f88031196) (w 0x241e34f896a9007 0x3f448ec69f12cd 0x8d44ef4a6b8e56 0x1fe4589c3571597))))) (q (q (q (q (w 0x147c40188c3078a 0x2792401c4ff14d6 0x27b472086c9222a 0x147c45f88f3046a) (w 0x26bc3118dc0917f 0x9bc45f849b13c6 0xe643ae426f89fe 0x1cfc2c089af1653)) (q (w 0x27744f1896305aa 0x1cac27f826f117e 0xd5c42b8b0884df 0x13fc28f88c30ff2) (w 0x275c1378acb10af 0x9bc1e28b1284df 0x13fc28f88c30ff2 0x199c1cc89b284df))) (q (q (w 0x39042c086c914e2 0x1ac439589ed12ce 0x2b2e3a28b2894e3 0x3f40818a7113c9) (w 0x2c262c08aca94e3 0x26ca589d0df12ca 0x4364584c9671612 0x2c4e07e8b131653)) (q (w 0x299c86c8acb1359 0x2c4e58989d5233e 0x29c607e872b14e2 0x277a6bbc2e903a9) (w 0xffc82e4a7194e2 0x1cac24d8b090f96 0x27944f6873f0d62 0x178c401826f01fa)))) (q (q (q (w 0x1f2a6d9c5a10b9e 0x278c1f5873f083a 0x9bc5388db30936 0x16842e785e31006) (w 0x2c4e07e8b1294e3 0x277a6d9c4ef017d 0x200c1378a711626 0x1cac2d085cf0bc6)) (q (w 0x1cac35389ec84df 0x3a0437783ea94e3 0xcc411a89af13c6 0xf141f9835306ae) (w 0x29c43bb88029627 0x1fe43958b130f46 0x200e27f851f1186 0x200c46584ff11a9))) (q (q (w 0x1dd44f648038e56 0x235639588cb8f46 0x27b4538d15f07d5 0x29c43d148d591aa) (w 0x434c41e8a8894e3 0x4ec340849b098a 0xb148e08dea907b 0x4cc4d9883d0db2)) (q (w 0x1d041098f170846 0x16b42d1891d0bee 0x1ddc3bc89d70e56 0x1cac3d287a30e42) (w 0x275c1d3891c8f4b 0x1e9639587a5078a 0x20945498dc90ff9 0x23aa3fec93f1272)))))) (q (q (q (q (q (w 0x277a41ec71d0eca 0x9bc40188d50f4a 0x230c1e281988f4b 0x66611a851f117e) (w 0x27b43ba914513c9 0x13fc46583c50e56 0x211a401c9df0e56 0x275c4f288270d62)) (q (w 0xf42678b08904f 0x17dc1d38bb713f2 0x14842198865141e 0x8d41ab886d1646) (w 0x209c1e289d709fe 0x1e9440189df0e56 0x7940eb403d84de 0x1e96601907303e2))) (q (q (w 0x1dd43588de10ccd 0x1cac4f689e51612 0xf4535810301fa 0x3a0c563480384de) (w 0x1e943e3900d03c6 0x125424b84c11eca 0x1cfc565879f125a 0x46a44f185810eea)) (q (w 0x1cac29c85191006 0xf4535865701ce 0x2ca44f241e384de 0x277c07e872b04df) (w 0xf601e8a6b03c6 0x1fe411a883706ad 0x25f20f1c9df1186 0x13fc0f189d717d6)))) (q (q (q (w 0xf601e91af007a 0x1cac260c7411f2d 0x2b0c1e291448f4b 0x1f1e4f689e50eea) (w 0xa744d9874502dd 0x279413786b1108e 0x28ca0b7c6270e56 0x2004137ce7b1202)) (q (w 0xf42bd829d8436 0x209e37c8c029007 0x13fc0cc85a10f8d 0x45aa0ccc7a50e56) (w 0x209a3e3c62705aa 0x24b486084952002 0x1cfc3e385a11586 0x6644ee89e30eea))) (q (q (w 0x277a0ccc72b0f4a 0x200c0cc87a502de 0x200c4be403d807a 0x370201ec03d0202) (w 0x13b47b1416f8bde 0xf601e89908333 0x31c05f8301064d 0x3c26291488603)) (q (w 0x3540d0812f0936 0x1b7485e82e903b6 0x3562d081690a32 0x352097d1c11159) (w 0x131454440d58db2 0x3abc49c86fb1526 0x3543d3871d107a 0x16842fb872b057e))))) (q (q (q (q (w 0x1c947f740d593be 0x384a097c12f2382 0x3dfc1c6879104fe 0x14e406a91c1025e) (w 0x16843ea87db0e56 0x18d206ac7410266 0x10244738adf09ce 0x253c1088e11104a)) (q (w 0xf4c1e380d50432 0x277c4d983a7078a 0x84c8528f170846 0x13fc2fb90a70b5a) (w 0x50c4f240d58d76 0x17dc211812f93be 0x407c26740d581aa 0x16b42fb84ff0662))) (q (q (w 0x4ba0a1c23510ae 0x259c0a189b3211e 0x53c0c7412f93be 0x35409741438732) (w 0x17c1078df681ab 0x310c06a89d6825f 0x30c44ed40d58fb6 0x2f5c4be41db83c6)) (q (w 0x13fc06a81db13ae 0x35601e87d50fb6 0x85427391990855 0x2fa44a78d1304c2) (w 0x1fb44228b6f1ab6 0x407c28d81331fee 0xcc406584071952 0x13fc340908f1366)))) (q (q (q (w 0x17dc078810301ce 0xe6469940cb8b02 0x279486c89b303b7 0x25f42c082170196) (w 0x39c3ed89d722aa 0x35462189df0202 0x351a01ec991007a 0x19b436984b71f46)) (q (w 0x32c8e58dc08197 0x21c3ac85810746 0x27b436087750e7e 0x35601e872b09fe) (w 0x2dc409d81371879 0x47047ee41e389fe 0x352193c7a70daa 0x3206ac78318be))) (q (q (w 0x62403a806b13a2 0x418400643a7842e 0x51c0bf814d192e 0x1c6438d83a70266) (w 0x26dc3ac82670662 0x3f24697858113d2 0x25ac4c089070d82 0x1e8460e43a789fe)) (q (w 0x1cac36087590b02 0x178c3cf442b8e7e 0x10ac1d3466d8da6 0x40407e80e70e56) (w 0x1e0c62f80d5007a 0x3b443e591d281ab 0x16848408b1d074f 0x1cfc3ea87750e56))))))) (q (q (q (q (q (q (w 0x10ac0b790a68857 0x262c07e8ccf0196 0x1cfc3ac87611f52 0x265436087750faa) (w 0xf439584ff01aa 0x20f43d989e481ab 0xf4c3d1876502df 0x2eda215c72b078a)) (q (w 0x231c46f8d8322d2 0x78c61a83130632 0x168485287fd0856 0x4ec27f90a70b5a) (w 0x17dc1098f17026e 0x84c3fe816e8857 0x24bc439416f8eca 0x99c80f8bc3027e))) (q (q (w 0x279419884071952 0x17dc27f891d1612 0x1b0432c872b0856 0x1d144d9442b9322) (w 0x19644eb85010ec2 0x1b666e48a008a03 0x1e4609d805b1f7d 0x1c543a2831b0f45)) (q (w 0x1d141d1431b8e56 0x14023d0c7611e96 0xb52280c42b0e56 0x1e8c87f831b0b42) (w 0x1c5439583c507aa 0x275c10f8d2c85ab 0x1c5c3a283a305aa 0x1b043ac8f330ec6)))) (q (q (q (w 0x299c21586590e56 0xf406a842b0a02 0x39ec59e849a85ab 0x1c5438c80cb043e) (w 0x1b042bd87610f42 0x13fc21582d51316 0x32e06a803d0e56 0x2dbc4438f3f129d)) (q (w 0x32a486b81331422 0x2c244f28581080e 0x3f40739155123a 0x192216ac9910e56) (w 0x89433681991466 0x1c544eb897d0bb6 0xc6e39586c10eb2 0xe8a215c67f06a1))) (q (q (w 0x1d643b187450636 0xb54080872b0d82 0x32c07e82d514ce 0x378a065c0d5007a) (w 0x209449788e70e02 0x46643f68dc9103a 0x5bc19382ed1b06 0x168439583c507a6)) (q (w 0x84c3fe90a70b5a 0x1b64214416f8cb2 0x30d418c8889103a 0x429409b816f03c6) (w 0x259c109879101a2 0x17dc32c84ff1f92 0x3465eb897d0d82 0x435c3da8f0113c9))))) (q (q (q (q (w 0x4fc49788731272 0xcc42038ca9203e 0x196427f80d11366 0x3cc476140d18bee) (w 0x346068899082df 0x275a0f1ca9313dd 0x435a068c7db01a2 0x253c4f28f3f102e)) (q (w 0x32a40998b6f02de 0x16044d98217080e 0x26448aa897d1f92 0x40407387ab0a72) (w 0x1f6c4eb80d10fb6 0xf601e80d50196 0x5e2065c2132151 0x9bc32440d180b6))) (q (q (w 0x268a06ace7b2306 0x1f2c413403d807a 0x9be8c2879e82df 0x22aa16ac3311e21) (w 0xbb68e082c50686 0xb1218dc6ef19a1 0x23c261450197ea 0x1b4c21e85e309ea)) (q (w 0x178e8ea86488987 0x2ffa33fd0f106ad 0x166c28b42c7858e 0x2f4c1e180e381c6) (w 0x43c41a943c38686 0x1a9a2cdc331080e 0x158c65d46a78e56 0x1e863a190a08db3)))) (q (q (q (w 0x3d1a3d2c33d1961 0x1ac45e347c78e5a 0x28e31180a28ffb 0x46f2401c73b1b15) (w 0x1cac1c048178452 0x1d8639687608703 0x412a3cac3a10f29 0x1ccc33648278e76)) (q (w 0x20de1678dd88cdb 0x473241ec74b2191 0xe5c62548458e56 0xe6e1cd8ec6908f) (w 0x93a11fc3ad047d 0x1afc209424f8c1e 0x1e36358878c8827 0x199a42bc7211bf5))) (q (q (w 0x102c70046678d62 0xb2e11a82ca8817 0x602193c733064d 0x352446b418182fe) (w 0x1cdc1f88ae2915b 0x19d41728f54917f 0x1c843d387270a6a 0xd8c39b85e106ce)) (q (w 0x1d8a29ac3f1024a 0x1c6429684b91d16 0x1c542e9879f0ae2 0x19d63ed872b194a) (w 0x8fa3cfc8031b2d 0xf8c619423f873a 0x93e2b3824e9007 0x21a193c3eb064d)))))) (q (q (q (q (q (w 0x23564f688cb8d76 0x235246bc2831db9 0x327a46ac03d0726 0x1f6c26048eb8b42) (w 0xe7c7f549018e56 0x4f41098c9e920f 0x16844d9891d13ae 0x13fc1f8838115ee)) (q (w 0xe063ea87750e56 0x275c4be813d1c45 0x1cac27f89b3123a 0x1cac26083810faa) (w 0x4f463f43818faa 0x354448b90008983 0xe061c089ec922f 0xe0248ec8eb2001))) (q (q (w 0x3b021c0c03d11aa 0xe4c3ea8d030836 0xf44f6833d0e8a 0x45c56648d58702) (w 0xc2c48e492f87e2 0x84c2f7909d1aa2 0x1cac27f89d50196 0x4f43ea87750e7e)) (q (w 0x35445088cac923b 0x32c77d85ef1036 0x1b8484e49d1827a 0x447c83189e98bde) (w 0x27be133813d09fe 0x1f5413389d113ad 0x29fa48ec91d0e7e 0x42a42f78c9f0b42)))) (q (q (q (w 0x416c78e8761040e 0x1f5439f84ff0f06 0x277a500c627027a 0x3e248544a338d62) (w 0x15ec53f85ef125a 0x29ae3ea87750e56 0x1d8451989ef0b42 0x1f5439f891d1402)) (q (w 0x13fc71f491d9366 0x1a9c1ad867a93df 0x259a369c6d3087a 0x10d480d491d923a) (w 0x26340d48ddd1ad6 0x28445078b2d07fe 0x35445e78a93140a 0x1a2c343881d1036))) (q (q (w 0x3bec2f785f11926 0x13fc065821313a2 0x23aa0d4c13d0eea 0x1d844b68a6b040e) (w 0x4f40d4898b1682 0x24744c7898512ae 0x1dd439f872b09fe 0xe0446a89ed0faa)) (q (w 0x16047dc41a9807a 0x27b40d48381873e 0x18545e741a9807a 0x235635d83be8d17) (w 0x32ac31a84c71149 0x20945cc8aa11b92 0x17dc49f893b127a 0x16842478e1e91d7))))) (q (q (q (q (w 0x215c3708e3f1d86 0x2e9c61d88eb0f6a 0x4dc6828d0d07fe 0x84c3c88f170266) (w 0x1d141c9872b09fe 0x471a247c5f70d02 0x2a544aa8b1911ae 0x235e19e87450726)) (q (w 0x235c8b18a951c39 0x123e24786810726 0x6a42478ef511a9 0x1284300448f807a) (w 0x2e645508dc91956 0x24ec49e88eb104a 0x145c3948857127e 0x195c70f82e50eda))) (q (q (w 0xffc6b485f70a72 0x2e9c61d821318ea 0x14640b4800b0256 0xa1c003872b179a) (w 0xe4c682833d0712 0x9448e0412b8e8a 0x31d45d38c3b0256 0x3c5c09981371a0a)) (q (w 0xe4c39582130f22 0x25f2095c5f70e8a 0x259c8b1876d952a 0x40744eb412b8256) (w 0x123c09587450726 0x38fa095c1a9007a 0x1214869448f8b62 0x10cc40d85fb1422)))) (q (q (q (w 0x478451390a9099a 0x4f420382071e5a 0x1e4648089d6890b 0x235e4d9813d1952) (w 0x1eb44fc85852281 0x47a45ec851f2226 0x21cc43c8a93140a 0x194435883770f6e)) (q (w 0x13fc4ea89d304ce 0x1eb609e8ca9080e 0x12164ee848512f5 0x101c40085ef1a7d) (w 0x469c4a147b7827a 0x81410782070bde 0x208c5ec8a2713f2 0x1214133837710f2))) (q (q (w 0x1eb42bd87db0f6e 0x121609e84070f06 0x27541338d0906ed 0x196409e8ca9080e) (w 0x250c27c84888f5b 0x83c1038055089e 0x2f6451381771dce 0x99c1bb88791046)) (q (w 0x1d8438a8b4113ca 0x1b043d687db0af6 0x101c27f88d7090a 0x259a242c9b3027a) (w 0xe7c81647ad920e 0x17f40f188728f6f 0x32a469f83730bf6 0x3cac19787930266)))))))) (q (q (q (q (q (q (w 0x259c1cf8581022e 0x13fc3c181ab07e2 0x1db44eb41e3880e 0x45fa46bc1e30f27) (w 0x1c547bc85c70bae 0x1cac46b857b2342 0x1e4a46bc967073e 0x78e0f188d70fb6)) (q (w 0x78c36087b712cd 0x6a409589b3090a 0x24bc3c948d7807a 0x259c1cf858107ee) (w 0x78c36088d70fb6 0x6a409584851366 0x26ca095c991007a 0x1b1c84d41a9872e))) (q (q (w 0x6a4395878318be 0x218c48241e38256 0x2eb411d84330d66 0x17c42fa86810516) (w 0x267a065c2130196 0x32c09e89e306da 0x2cd2065c1e30256 0x1bb41f590010d4e)) (q (w 0x17bc84e8d5114ea 0x3164211877512ee 0x1d04395899d13b6 0x12165e289a686db) (w 0x113c354825f13a2 0x84c0658c930caa 0x1af43a081e306da 0x33c44ed40cb8256)))) (q (q (q (w 0x1ace3ea836d934e 0x1e8a065c1e30196 0x25548af83eb1766 0x25846ed87750faa) (w 0x1d04065895912d6 0xe840f1872b09fe 0x1a1c03140cb8256 0x269c4d0873f13a2)) (q (w 0x1e4e1098c9319e2 0x35441ff841d190d 0x108c39f87750bde 0x13fc3c9899d13b6) (w 0x259c359c6b30e56 0x78c09583a10196 0x1af4043836c8197 0x3d34242436d8d66))) (q (q (w 0x12163ed86c70e56 0x12144b5873f17ed 0xe8406586270fb6 0x32e0f1812b0e56) (w 0x276c6ed8a510481 0x21c4d383ad06da 0x1b1c27f81e30196 0x34940ee40cb8256)) (q (w 0x1dc006819d068a 0xba415782b704f2 0xfcc3d382df05ca 0x2e644f88a8883c7) (w 0x215c49c893b1526 0x13fc32c865703c6 0x4cc57889e50bee 0x425c19341e38f56))))) (q (q (q (q (w 0x382c15f81e313be 0x16843a286c70e56 0x3c5c09984ff214e 0x26cc4be82130bee) (w 0x2f8c4d641e397ae 0x148a0f1c1e30483 0x1cac31387db1122 0xc9c0f189a2864f)) (q (w 0x259a0d4c6c70352 0x6a439587451e42 0x6a6065812b1366 0x4f4654801d0845) (w 0x206c34384ea803b 0x3541028a271926 0x24042bd80631342 0x32a400e899d0fb6))) (q (q (w 0x762038783027a 0x9c4330848d099d 0x32a40a085f70ee2 0x2edc343896481ab) (w 0x21cc4638e391786 0x13fc11d80d50006 0x17dc19884070516 0xe654813f0282)) (q (w 0x4cc00191b30f29 0x259a001cca917ae 0x3bd43b140d58742 0xc53380d503c7) (w 0x32c0d4801d0d8e 0x27b2001c9a30256 0x32e363801d9cc6 0x2a6c2d883fb12f9)))) (q (q (q (w 0x9ec57883850266 0x13fc3a089b3067a 0x3561ce8e630e56 0x1ca436e84971cf1) (w 0xbfc2d087791c26 0xad41c48e3f15fe 0x195c03682791a52 0x103c8df800d0486)) (q (w 0x14645f283f1117e 0xe7439584ff0a72 0x25f20d4c33d0e8a 0x3544d981a9091e) (w 0x90410985f709fe 0x1b1c1ce83270196 0x35609580031f3a 0x32e09580cb0005))) (q (q (w 0x6a61ce83ad2301 0x259c790892f0ed9 0x78a120c39d0e56 0x32c0d4824114ce) (w 0x1b1c001839d01aa 0xe8482240038256 0x35689e886a8197 0x4ae3a283990ebd)) (q (w 0x6a6596884d0595 0x2cda0f1c6010d25 0x1a4a120c939086a 0x1bb468e42719c4a) (w 0x2d4c40d43278c46 0x292c580880e86db 0x178a1f9c8871112 0x184464a43fba0ae)))))) (q (q (q (w 0xb1e1638428881f 0x39c211cb1918cd 0x17dc2d88a9a890b 0x13fc242896b12aa) (w 0x2552242c0e71632 0x2c6c242820d0426 0xe4c5e68b190266 0x1cac00180e70e8a)) (q (w 0x17ec2a04485807a 0x21e48f48bd90c02 0x1ac41bc837710e6 0x1c1464b437984ce) (w 0x32e2246c13d189a 0x27b2247c4630502 0x259c4d9813d1952 0x16ea242c48513ae))) (q (q (w 0xf2267c05f041e 0xe6400180e723de 0x13ae39584850e8a 0x344c6aa86831a0d) (w 0x2bcc02a807b040a 0x4cc4f2818d0316 0x17dc1cf85811952 0x27b44d98991080e)) (w 0xf44eb890701ce 0x121627584850006 0x275c8ef1365 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139094060081172),(2,220453289377796),(14,1139538261221646462),(15,7674638256168252850309),(19,66800826099900788803485832),(20,98967322140813),(23,108312298430598),(30,1139509673046237269),(49,761165517469425716),(66,123709890871453),(67,140204712984760),(74,1216014784571498502),(81,1148531716178313370),(82,127006949040225),(83,8412530502476195242009),(101,1153049063056547993),(103,12544200348019135275027),(104,10330361346455935041543),(106,11400574282943886073892),(112,100067639189659),(113,117661972979867),(121,1823973793681547270),(130,26296165952668867930267652),(149,1099005866924236953),(150,954862087519273109),(151,31433842382078812268691473),(152,1071984270166769830),(161,972878135564640392),(162,3173083187703512612868),(164,1400667318371532822),(178,999917878961954951),(183,77380661434359820144066734),(184,127006949040254),(192,846821111800694683471115378770),(204,1153045214430691535),(209,9224371956933029240979),(212,8621046651157975999391358970568708),(218,1441203012210237461),(219,240186059803931909357631078412),(224,623995532835148849702751412388),(228,62870636581021727692275848),(232,1040432680335081607),(237,972878135564640404),(241,59485062437019035182344139724971720708),(264,10330613552982870097937),(280,604186074354943536045479067816),(285,92915712581717),(287,125909182357673),(288,115758373853242590039801861),(295,1040455223410622617),(302,574473093789347045242760929446),(308,89464348038143194538647559),(311,77380587633871626778149073),(312,11474343244840013709350),(314,6937351691901245574964989965533191),(326,792375319181330021054232731685),(330,38387896273767753061204000),(334,1153060607929024669),(342,8818579617206003564698),(350,4648863265240792809516),(355,38386863039906499495460884),(357,7261835529744121302002566739337220),(361,11363685274753373192237),(362,1387155418165714973),(374,100616992293017),(380,15237452002731508555814),(381,1648386740299874367),(384,62870489056614781230874760),(394,810742502202318983),(397,9408884439714383716527),(398,27203819665191653647720494),(403,1148544912465641617),(405,11879645328),(406,13208364209366676987945),(413,19042574141505591390339090),(422,7748194942241212775846932816257068),(423,1866130252360779871084523250941964),(428,837771247731761301),(432,1148557009576755388),(433,846777897163456660),(438,1265541735216627734),(444,1416237533225134223029137556849612682921394180),(448,140204712566937),(449,855785096552431766),(453,2892057),(458,76775312770053954499559574),(461,1139536611954204825),(467,9445881522749001269438),(469,11437229051170506792998),(470,139103321915561),(471,604186074354943536044875063464),(472,130870721258093759498174490),(477,76774980719648480066453646),(479,140753059111093),(480,9076897086833086128283),(481,41543324348218522390642658449754120375),(488,1711436584052023325),(498,2535603289261842429467073706270749),(501,139100905914525),(502,103915996954781),(505,97020982920441166886633492),(507,1108013066178961561),(508,138551150149788),(509,77380661308244735987122336),(510,1777760),(517,4685968444562810036279),(519,9445881507353825239200),(521,69823804988448438048129193),(522,17114325164),(529,626453277218428255920808206357),(533,422001312835816003955621464240004060561414),(543,972890232742617221),(578,9372085523306754269269),(582,257522661221316976361771155481),(583,127008962371719),(585,224306412503116),(592,1585320401457225760),(607,1035950524204638342),(608,227807264501402406704572997652),(609,1139536613564719249),(613,13208337187768711651407),(615,2287612460463764455441),(620,972894631594852500),(629,9408979013654069706806),(640,77077212138522240829595798),(644,11363649242107861958661),(663,990910679573102740),(666,1139527816062607517),(667,9261364524272049627284),(677,73753035317191154129739940),(680,999917878962077846),(683,140202229817479),(707,1531276106215890964),(708,140200014946457),(709,124826092304153396034289690),(717,4685743240939995267092),(736,4685896366076239069216),(754,9445872513900344090685),(755,1135030266232471708),(758,77078245480477032680243375),(768,31133160660864922755940356),(769,31434358922440823179313160),(786,115457101795687044351639596),(788,1108019664322494617),(809,1044962114592628775),(813,4612068869479248314397),(814,257522056684620191652565516308),(818,1148552060969165016),(819,32644797613767974375989252),(822,9445872513899338244253),(825,1049447026616762533),(826,139103322153144),(829,1062977070777794724),(831,2287666510257906286612),(837,633902378470275654319393743029),(839,140751985369257),(840,13208337187768711503919),(842,11474370266987869290534),(844,1108013066782941337),(847,140753864810649),(851,140204712763580),(853,8523422683936004055175),(872,7305658333200229924999),(873,77078356097894928310804661),(876,127008694296791),(884,1108013065977659545),(900,1927607717301207090),(941,1153056759906500777),(944,140753999012065),(945,140753059381432),(953,9445881522749001441470),(966,33249260523574189116170278),(968,16980435040),(970,92919471218838),(975,1153060607123431581),(976,139103322169528),(978,1031424932129742981),(980,11363577188362718978073),(982,139103724544024),(985,945824577910272770929064509484),(987,140753059094681),(989,1265544484197122068),(990,77682892848727232232439986),(993,12416393268),(995,140752992379096),(997,9445881522749001294014),(999,1153061708313116862),(1000,12544920962996204355604),(1007,4686035995257209282592),(1008,2810177),(1009,216055242866692),(1010,77380587633871626240901277),(1011,990910679572062229),(1012,1396146124611698710),(1013,30829748429675369062522886),(1014,222652312633348),(1015,224851335888900),(1016,7748447747163028619411),(1017,18135842874288826065534996),(1018,69823915520293541906776200),(1019,9076653869361651695667),(1020,3547445),(1021,92919471218836),(1022,13134545706772720951337),(1024,9445872500154973225117),(1025,1878069769794920477),(1027,3318029),(1028,2988723844902211919876),(1029,3318031),(1030,3547409),(1032,213858904293420),(1033,216057927548972),(1035,1013431976714248337),(1036,1148517422460141725),(1039,3449113),(1041,3514649),(1042,3547417),(1043,1044961022799421573),(1044,3219739),(1047,3318043),(1048,1098979474416844896),(1049,3416349),(1051,4575283464424686755886),(1052,3547421),(1054,9408965508355497320620),(1055,2140043011473245519876),(1058,1148557008502751404),(1059,9482774998797564321942),(1061,3449129),(1062,3481897),(1063,3547433),(1064,124826092160020613624643610),(1065,126035017979635242799349786),(1066,217707194990636),(1068,222105241501740),(1069,224854020571180),(1073,216060075294796),(1075,7969822190145430036613),(1076,11400650838089163833364),(1079,9445746397715199426713),(1080,75566940623001156706558099),(1082,3137847),(1085,3547447),(1086,191870819483724),(1087,222657145061452),(1088,9408979023553500029150),(1089,209460992016416),(1090,103366375415941),(1095,3547457),(1096,1153055660596191401),(1097,15053115173532311601228),(1098,3252551),(1099,28412966877252667945926678),(1100,3318085),(1101,3099395315889445421062),(1103,3285319),(1104,3318087),(1105,1720444885033402462),(1106,3763487110841554223108),(1107,1878068121400131634),(1108,1535760461839237140),(1109,104465887019161),(1110,6896328780477671077391603794493444),(1111,1032479776197330570708345331732),(1112,4665489063924366747346849066451097),(1113,972895731106373767),(1114,210560637960224),(1115,114852565098906733662429217),(1117,3210116313280386670617),(1118,17181253785),(1120,1720444885033271351),(1122,14093884498192760496183),(1124,135255501217976),(1125,140204712976568),(1126,9445746396616225038496),(1128,881506399244266231986032812052),(1130,140752992002229),(1132,126034354072493372836585513),(1133,117111210000518),(1136,73752444949314404689027219),(1137,1400652473018236948),(1138,117112149942406),(1140,138548934582325),(1143,9408979013654204031144),(1144,3121509),(1145,3481957),(1148,7969822190145161576581),(1150,3449191),(1151,3481959),(1152,16980435169),(1155,139103724544153),(1157,59153161086265785941850845480564891684),(1159,604183654732200676539210301577),(1161,1044953869933224005),(1162,1108011416911544489),(1163,42540468506039465927905355483297071324),(1164,8560329705973257527462),(1165,8560329705973257527465),(1167,4686035996358532849689),(1168,1139534415078768788),(1169,9335097462319832473769),(1170,140202833862860),(1171,77380587633871627382128813),(1173,15385147558008749203476),(1174,77380587633871626778149068),(1178,3137857),(1179,77380587534781988810170516),(1187,1148544913941799047),(1192,140200014921881),(1193,1855536379099578400),(1207,98966516506685),(1215,37782363340203724858834988),(1217,4686035998007800537158),(1229,2287643989510319243286),(1234,4685909891720541560857),(1249,999887088206897294),(1268,140204711993439),(1271,29319919527919615060738068),(1273,9076653869361651949718),(1274,6936804533563372576901),(1275,1720444885033271358),(1276,1540282755446382614),(1277,6383316631413488566420),(1278,1720444882952806462),(1279,4564057206446336809721012212007047),(1281,10268852361),(1282,3416421),(1283,1265563178176659478),(1284,28412966809682178847457288),(1285,11363577188362450542617),(1286,9408812373322977894598),(1287,3383639),(1288,3383607),(1289,1265545583842869270),(1290,25691961310803128658108438),(1291,3416445),(1292,37782916796576829731733536),(1293,37783433323428041827393568),(1294,9335025395928627650713),(1295,131401304367238),(1296,122610379243724),(1297,1441184868859117585),(1298,1071984270166614182),(1299,10330568524683647590420),(1300,1153061708313116883),(1301,1265563178176782358),(1302,1265563178176757782),(1303,4685909891718528237593),(1304,11363649245956354228265),(1306,15101321420),(1307,1540282755446104086),(1308,959353042293014660),(1309,8560320698775009263749),(1310,77380587570808037050065044),(1311,1396149973036736534),(1312,140204713017564),(1313,9445881522748330311893),(1314,12544348973408069525524),(1315,9408839395470833500310),(1316,1148536666665402521),(1317,3383679),(1318,38388006895682650913603639),(1319,38388006882168002063015965),(1320,1144007224621776920),(1321,10268893316),(1322,123709488226454),(1323,10330559503190271901704),(1324,9002984002601855647877),(1325,972894631594729605),(1326,11363464594523139842073),(1327,1387154318519672857),(1328,8302007711855222661255),(1329,119309091897396),(1330,14563311640),(1332,8117540287063797440665),(1334,2531613),(1335,3121473),(1336,633902378470293668718037401757),(1337,192970331111500),(1338,1148544913472086185),(1339,2892087),(1340,73751264213560905539231892),(1341,38387453493361538668937248),(1342,1153056760108163285),(1344,9408979023553902739672),(1345,73752740110684198603112544),(1346,3449141),(1347,119307280056406),(1349,2548021),(1350,3689754181594427990053),(1351,140751985377449),(1352,1148519072331612310),(1353,3416405),(1355,128103306002456),(1356,9003074083391570215081),(1357,29319919527919614859411478),(1358,29319919527919614859722784),(1359,9076843046387410722982),(1360,3514721),(1361,3579091739246187642912),(1362,2629941),(1363,1040450275608510614),(1364,1139545960756215992),(1365,3449173),(1366,1866192158128120523177374324523020),(1367,123709488251063),(1368,115465033918161135642271766),(1369,14094753694022032130095),(1370,9003024536647971258573),(1371,9445881522748867313852),(1372,73751264213558706180432020),(1373,122060287959175),(1374,38388006922700398239588400),(1375,140751985352873),(1376,1540278906014556182),(1378,4685720720192743718944),(1379,7010469897823791005838),(1380,1445688469291827220),(1381,1153055659522449561),(1382,1112492474403037332),(1383,990910679573176468),(1384,1860020734655873062),(1385,11363577185613537116185),(1386,16576921686),(1387,8117553784115428565140),(1388,972878136168382516),(1389,3514653),(1390,84122639433780),(1391,3320765255823988736044),(1392,1153055659522449589),(1393,9002857885867424587923),(1394,9002970478057333629075),(1395,117110136283270),(1396,1108019663248752809),(1397,118210855846020),(1398,9076626847213796114495),(1399,9076901584935490994326),(1402,114861087508177387602452557),(1404,9335025395928627650708),(1405,121510330744989),(1406,1044953874564694152),(1407,105015844151461),(1408,3416373),(1409,1153060607593439420),(1410,117110270566547),(1411,4612068869479382556701),(1412,140753863360536),(1413,25692699239112873404039188),(1414,3800421137435417001991),(1415,222105577119788),(1416,257522057164249056065618214932),(1418,1108004270019068039),(1419,972894631258988691),(1422,140200551833772),(1423,2213848007116409045024),(1424,70125962651884296510505096),(1425,3514709),(1426,68010047175517984510943385),(1427,1153056760107802793),(1429,1013428677844189334),(1430,3383655),(1431,1720444883154198590),(1432,65289927187904617560219783),(1433,9335052421375286984858),(1434,1139532215585702045),(1435,15384967400829514850324),(1436,1148552060499329208),(1437,9445881507353825247392),(1439,1040432680804884615),(1440,1139548159779184797),(1441,115465033918152339079282710),(1442,109411541598340),(1443,703187724824897537175839735820),(1444,7932928714643804045462),(1445,100615582834820),(1446,4686035991410394767380),(1447,2213825479221123923976),(1448,26296424243129542303285273),(1450,3121461),(1451,37783433305389451108917273),(1452,74357239914028594649227462),(1453,1391681012522254396),(1454,37783433282875301464145940),(1455,14020097521897922011165),(1456,37783433282875301464260644),(1457,74357940935342691024781490),(1458,2287666510258040504352),(1459,972894631258988692),(1460,1387154318989631508),(1461,1441220603792457760),(1462,117108257235078),(1463,972861642219094161),(1465,38388006873147058443141158),(1466,17249067104),(1467,1441220603456757785),(1468,9371648620261259255829),(1469,636377653827673173427274530994),(1470,1396185707164614694),(1471,707149264137011332),(1472,86321931657350),(1473,4685743240939793858592),(1474,4686035995257343541280),(1475,65288783422205409042309253),(1476,4686022485557973057568),(1477,76171329691790631067025572),(1478,9371954918370892693659),(1479,628941247698974383220416757902),(1480,1044961022799683748),(1481,117112150016204),(1482,74357940935341590908985522),(1483,4095636601008770613294),(1484,3449175),(1485,1724930340168548422),(1486,9445881522749001547998),(1487,38387896201690914952200230),(1488,1108013065977536665),(1489,2140029502323630850052),(1490,76171329691790631067287748),(1491,139100905971886),(1492,3320765255821304053764),(1493,37783433305411993916112928),(1495,76170886956420413016080517),(1496,1387141674270367780),(1498,100617461989524),(1499,12618144956902162448454),(1500,139102919516317),(1501,1589804757013643302),(1502,9335151507164830122189),(1503,1441221703438303264),(1504,886458763938104537795170590758),(1505,1396149973036736550),(1508,38387896215219308503482400),(1509,9002839869818506739859),(1510,74357940746170613403664532),(1511,633902378470275654319393718453),(1512,99516339626118),(1513,75566866777478066511241399),(1514,1711436586065690677),(1516,3514711),(1517,6715376035289874481180),(1518,27808503967428858670661652),(1519,10921215611965601529864),(1520,4685968444013389733913),(1523,10330613552982870114321),(1524,1396185707164639270),(1525,12544222866021097578525),(1526,1157559807160803478),(1527,3579091739246321958944),(1528,7859141737249454276765),(1529,1387177408264028180),(1532,563017030140674077),(1533,1153056760913526997),(1534,1013431976379195575),(1535,2287666510258040471572),(1536,70126184012817578937352326),(1537,9445881522749001547966),(1538,140753999036629),(1539,1777748),(1540,563000536660877337),(1541,833265998501306502),(1542,140204578291884),(1543,4612235516959716245536),(1544,28412966863738020437475350),(1545,28412966809694825110355993),(1546,10330415389651463372805),(1547,1108005919353659542),(1548,1261090910939324436),(1549,2007092),(1550,810733705034899477),(1551,12416524340),(1552,604184864986343509704958189725),(1553,15385147574503101579341),(1554,114860497212360430753120276),(1555,218254266122244),(1556,4612100396326377136148),(1557,1062977070778040516),(1558,2629913),(1559,1531274456545517588),(1563,4611965271844411719712),(1564,959367336481177747),(1565,9002857885867559002276),(1567,10330424401798990340103),(1568,1040433780048076967),(1570,6715317487940734992405),(1571,31131979875570177766735876),(1572,563003285439946777),(1575,70126110225840184721842312),(1576,217709342736460),(1577,1445724207111176252),(1578,1711436584052219964),(1579,15385147558010427047996),(1580,3210116305033915244569),(1581,1157550457016516708),(1582,17249067132),(1583,17248010364),(1584,9224371956933029675165),(1585,1148538865957093533),(1586,2531609),(1587,85767611424789),(1588,9002984002601855000597),(1589,9002839869819446468756),(1590,11363577184513824161817),(1591,103366375415972),(1592,314470019275912684101796749334),(1593,9224227824150620029085),(1594,104465887043734),(1595,9335097462319832473764),(1596,1720444882952634419),(1597,139654017458350),(1598,18740379517029239962648584),(1600,1265558230038773780),(1601,886461786031288140784453672992),(1602,213856219611140),(1604,228702445502496),(1605,100061396803607),(1606,1062190940680720776838831611925),(1607,2810165),(1608,257506036793998641153001570312),(1610,9445746397715736682656),(1611,26297162157928486757777430),(1612,1616862093402554430),(1613,6937193211099269804917620864696407),(1614,1148555359906676919),(1615,27808430166941764950343700),(1616,1148553160883396798),(1617,70125962683414991460237448),(1619,8117414157133615890579),(1620,4685909891720541560854),(1623,1711436584052031539),(1625,38387896201690915220488221),(1626,228702579818528),(1627,15790975927630359339028),(1628,127008962560166),(1630,9076770979995400183955),(1631,118209782145156),(1632,9445881521099733999806),(1633,135255299989688),(1634,257522661627167870579594543126),(1635,574473698252265855907775185030),(1636,42540407589477549259031706479166587036),(1637,139654017376430),(1638,38387490413869084560539692),(1640,8781695141208258961583),(1641,134155922497720),(1642,134155922579640),(1643,886396201694690895436865437737),(1644,7969822193993922060423),(1645,604180027954741832651149353093),(1646,9445746394417134698656),(1647,127008962707640),(1648,8781474434586324025489),(1649,9076843046387409543207),(1650,8523251547150365376687),(1651,846777897163235461),(1652,819750800968704151),(1653,9076843046387410083975),(1654,7969952822025031950489),(1655,1022420481855627428),(1657,1022418282630906004),(1658,8302021240249378193558),(1659,8523224525002509566087),(1660,936845490053595281),(1661,1711436586065502237),(1662,1135011021691650204),(1663,8449437547608159715461),(1664,9076874545743393079471),(1666,9076626847213997645974),(1667,4685968442362444513312),(1668,93997672215712058747043860),(1669,13208364209916567396390),(1670,8523251547150365401238),(1671,8560329700476370092167),(1672,9408852906269715611798),(1673,9664077865),(1674,636369190424472543453699539080),(1675,1108019663852732585),(1676,314473646274736963223181312038),(1677,1711437685778513980),(1678,1071978770998018193),(1679,77380661434328480975610037),(1680,959375034069352613),(1681,6494006103054195196039),(1683,954848893111279751),(1684,104465887043719),(1685,886471457437845056170932953120),(1687,140752857792665),(1688,604184865318429917036764512392),(1690,1720444885033402430),(1691,73751264213560905203613829),(1692,9445881518899099713708),(1693,564568668108900889777277214868),(1694,117112149426308),(1695,38386863152510234679238678),(1696,11400574283493642354724),(1697,1720444882952609847),(1698,9002857885867424759941),(1700,3136320334185749331972),(1701,3579051193653321211926),(1702,3579051193653321211912),(1703,130307430383781),(1705,1787959290313760772),(1707,9261373529272213880982),(1708,10330320812410021150725),(1709,1837521980522930254),(1710,968371786755506323),(1711,118209647976595),(1712,4021840609817492029444),(1713,103064911087296948547690516),(1714,309514329408786528776199782420),(1715,38388006895683750760792096),(1716,4685909893919564873760),(1718,1396149973036507155),(1719,1531277205727518788),(1720,12987079838376621940768),(1721,1153061709319692478),(1722,6937351691901245574968838457573383),(1723,71635791567149200395419796),(1724,314466089898014508338383159316),(1725,1148540514956067020),(1726,846844681832268996679970267158),(1727,118207634522244),(1728,9408947481861890392262),(1730,108202698242201285109932073),(1731,7969930302377627287687),(1732,9335025395928627847325),(1734,1148536666665402575),(1735,1139529467276443853),(1736,8117540287063797440645),(1737,122609976590540),(1738,14967038156),(1740,1396183508611162150),(1741,11437229051169969717255),(1742,7674638256169058181253),(1743,13023973324872827199510),(1744,12987070831176964505632),(1745,972895730905170070),(1746,208915598639163),(1747,118207634620548),(1748,14429642884),(1749,846844077627690166491336065044),(1750,1585320401323024416),(1751,405368501919383568),(1752,9076770979996205891767),(1753,7637672702180257267848),(1754,14094708658021262041135),(1755,127008492937429),(1756,1153060607526084765),(1757,119861197504711),(1758,122060220833942),(1759,1108007568553975958),(1760,1153061709319749815),(1761,1711436584051941421),(1763,1153060606586691772),(1764,10330559509787811454981),(1765,841829755485587614731245502468),(1766,1396172513025081391),(1767,1135029716073300092),(1768,13134568226422474448964),(1769,11437445226701466550279),(1770,2515249074903823188992562502352900),(1771,77380587498732848476881044),(1774,881516070503235683983752314957),(1775,130857387729111),(1777,115465402853049207104331808),(1778,1441221708136013856),(1779,1873511190358032392),(1780,108312969494662),(1782,10920940888539839766533),(1783,1071983719337337015),(1784,1391629878721429524),(1785,959366236432646278),(1786,10367538570177045381128),(1787,257506036793989633953746812936),(1788,115465402853036562720612384),(1790,9076766462650871070886),(1791,77380661420849021262217422),(1793,5111771402567281864138860839272596),(1794,4021840617514677665836),(1795,179776191578188),(1796,1044953874093973513),(1798,32946549363266367393218604),(1799,222105241526313),(1800,279245718563225617),(1801,76473561164703735578198173),(1802,1441184869127495697),(1803,13245230645675735433224),(1804,8191151602079091572878),(1805,15237433991081509568534),(1808,38388006895683750760775712),(1810,2941239),(1811,1616826354777866278),(1812,1824027674583752780),(1813,1783495277937418316),(1814,4685896367176019271718),(1815,1148538315999994054),(1816,38386973864499874327928857),(1817,257522057164172478927826354196),(1818,120960709206164),(1819,1400689310483333182),(1821,31133566412661804285370376),(1822,15827450544176243048456),(1823,29319919527918515347783700),(1824,140204713017532),(1825,12544240884268098854917),(1826,12987070831177568526368),(1827,12987070831176427241489),(1828,1585335794821480477),(1829,29319919473846178935898120),(1830,9297978721614351212598),(1831,40546078726349731936860903593536077972),(1832,4685743240939995267094),(1833,77682892794679637919309990),(1834,118211795656837),(1835,1044953874564259973),(1836,77380661434351023514378446),(1837,119860794851473),(1838,1108004270019068111),(1839,4612172457768705720352),(1840,1040453574210543766),(1841,1148557008771129513),(1842,9076870068535266394238),(1843,8560262142083242008711),(1844,70125741290960360200872072),(1845,70126110225840184721735812),(1846,1148548762434330850),(1847,1044953874766020741),(1848,609136625549358428175966994566),(1849,9076784491345179459782),(1850,1040455773166420136),(1851,70126110225840185393381574),(1852,981902380739747991),(1854,1720444885033271343),(1855,7969822201690503454853),(1856,9445881522748464226476),(1858,1540353681462583378),(1859,139103321907353),(1860,42540427918930990282003340103442391188),(1861,5192923331761572835453108523466949),(1862,1544804499364626494),(1863,1108009217821393049),(1864,609131788111892360949530787975),(1865,9297915671219567656989),(1866,1540298698834763798),(1867,74357129233564152391721113),(1868,65288783476248604302254213),(1869,84122438541444),(1870,135255299915960),(1871,7969822190145161461895),(1872,972878684850626695),(1873,84122774061188),(1874,66796730625444760787353622),(1875,7969822190145161560199),(1876,3689691126247949647876),(1877,604183654732200676539210301572),(1878,77380255511406356800635048),(1879,1071984270166999137),(1880,100617260753049),(1881,129757876101316),(1882,6457112614906776092808),(1883,100615448576132),(1884,12282159236),(1885,9076770979996407218326),(1886,8117526753722108256404),(1887,1040457421293019271),(1888,609136019573626447386241253544),(1889,130857387728993),(1890,1396207697397170198),(1892,1044962121573073092),(1893,125908847091925),(1894,1108019664322748600),(1895,15369691320),(1896,140204712902846),(1897,9003042553245705347282),(1898,1031448024491663570),(1899,1035925232349929606),(1900,9445872506202488479932),(1901,8449437547608159789189),(1903,29319919527921814218211350),(1904,4612122917624860639254),(1905,114859759342597480693211168),(1906,14020966716625668907040),(1907,12617964804669589348377),(1908,1126026915805282482),(1909,1387141674270367764),(1910,9003002018649834406021),(1911,990910679573217413),(1912,38388006873147058442969113),(1913,12986944727638283100185),(1915,73751743860435318383739014),(1916,10330415389651731947542),(1917,1261061223655587860),(1918,12544222866020157857817),(1919,12655038445049581330454),(1921,77077581330138582339649705),(1922,990910679572783237),(1923,8302034753247350358161),(1924,1148545463832297679),(1925,140202162692249),(1926,9445881514501254799550),(1927,1031443076219551892),(1928,1387155418031472669),(1929,8523368657784919343254),(1930,70126147096801536703266948),(1931,28412966877236173258014740),(1932,8560329700476840345736),(1933,9335178530960543547549),(1935,40878588658345834222172338505426288662),(1936,135256306163865),(1937,7969714099905612644485),(1938,140204712927407),(1939,2924853),(1940,9076770979996205965462),(1943,36875853429412795251048468),(1945,1153055660596584664),(1946,140753864810712),(1947,11843246591219194896409),(1948,9002984002601856114836),(1949,2287666511357552099350),(1950,37781219506949421613187094),(1951,1441205211233591313),(1952,127008023093384),(1953,140753999012056),(1954,1720444884832075831),(1956,140754468790488),(1959,9445881507353825247377),(1960,9076798002144061571207),(1961,14430150791),(1963,122060220833927),(1964,9076770979996205637767),(1965,77379554490089514531528857),(1966,76775608134150059854250120),(1967,9445881507354093748381),(1968,1396185707164639254),(1970,9445881521098660233422),(1971,1616862088905768998),(1972,1720444884026638391),(1973,139102651064525),(1974,9002997515050206584980),(1975,118761685901447),(1976,1441185969645789209),(1977,15101255815),(1978,8302034753247350726816),(1979,1031445275444158612),(1981,9003002018649833898131),(1982,16913375373),(1984,1031443076219043987),(1985,1099005318040723589),(1986,1261023840260243476),(1987,8302025743848535875744),(1989,66498484090639526938230929),(1990,8302034751047790600349),(1991,11437553330685045284889),(1992,138554371571901),(1993,1099005317168431273),(1994,1711436585126035509),(1996,127008022667411),(1997,1040457422433861800),(1999,62871706577752443885592712),(2000,8560320693277451485382),(2002,8560329700476370673800),(2003,1441205211233746973),(2005,1044961022128349337),(2006,9076798003793396162710),(2007,70126220762173494038659208),(2008,125908376821907),(2009,7969822190145161576583),(2010,7969822202790015082631),(2011,1148518522240155798),(2012,140204712853688),(2013,76776087812550770139005081),(2014,9335065929974743187652),(2016,7859141737249454194841),(2017,8302007711856162185364),(2018,1950163645703176214),(2019,127557644509337),(2020,15369429145),(2021,8449437548707872800916),(2023,1441185969176182829),(2024,1148544913740521641),(2025,1044962122310475873),(2026,8523224517305122979973),(2027,11806479210458009477145),(2028,7969952820925654245509),(2029,71637415128356456358346950),(2031,12617996332616565071891),(2032,6287802009404685512048074960191492),(2033,139654017433777),(2034,10470006845),(2036,8523251547150365376678),(2038,1837528577726980174),(2040,604186074354943536044875022504),(2041,1040457421293019305),(2042,38388006954232195318456352),(2044,15385147560759206117436),(2045,959366236768223379),(2046,15101280465),(2047,15237433991081979469849),(2048,77380587633871626241040558),(2049,1139532205316579349),(2050,2793783),(2051,517280375533267470266346813816649917022214),(2052,6789122479188201341073),(2053,15385147558008279416877),(2054,16040902799),(2055,1468229559052197894),(2056,115465033918153988346667030),(2057,170978219360304),(2058,815235655193903236),(2059,1098999269653364884),(2060,4612235510914549547037),(2062,139104731537592),(2064,7859141737249454235781),(2065,564564737771794554474701553817),(2066,828762948495548566),(2067,959382181498790021),(2068,10330361346455935025169),(2069,9002961468658854166676),(2071,626467786025566774630070681732),(2072,9335097462319832539309),(2073,125908511531156),(2074,1400689311288770615),(2075,1148552060499321016),(2076,1148552060969164984),(2077,14093884498193632993367),(2078,9076843046387410346119),(2079,8744801644812892143752),(2080,604184865318429940678680674440),(2081,73753035317191154398240964),(2083,1099005866924236969),(2084,1044953866242154565),(2086,74357498236005667501695111),(2087,6789217066326187810969),(2088,1391682107537268774),(2089,2941237),(2090,9445881507354093748384),(2092,7748752081750438496603893685411872),(2095,1945624866401779772),(2098,118207768879236),(2099,1265544484197007380),(2100,103669263303120226372460564),(2101,1396163716931960851),(2102,65289927187903518518485139),(2103,1148555359436914863),(2104,7010555477762455486575),(2106,1032535084037082625523725967380),(2107,999917878961823879),(2108,1720444884026613847),(2109,38386900045993434027507756),(2110,123709689569425),(2111,140204712927415),(2113,1099004217656795305),(2114,126452360929359),(2115,8560262144832021004421),(2116,30829305680793252013326340),(2117,134154915602601),(2118,25691961333321128002977817),(2120,9371986446864738533545),(2122,999903581216817175),(2124,1475820599486753849348),(2126,140204713033950),(2127,77380587633871626173907101),(2129,5755956176875237818388),(2133,14906410396427116421152),(2134,1022632168259496368033604354070),(2135,1072180899670766655730818007062),(2136,999917878961954963),(2137,11363649242107862130708),(2138,73752444949314405293146245),(2139,8560118009301034123397),(2140,954848886466486293),(2141,5755956176875372060692),(2143,9076622342514455814294),(2144,103915929854108),(2145,8560329705974398263431),(2146,1783478785128718412),(2147,855784546058444950),(2149,120960574496901),(2150,8117540287063663362181),(2151,11437373172956055117849),(2152,1071983720276615337),(2153,3763541157889266212870),(2154,7969822190145161552008),(2155,11437445230550093045801),(2156,38387195256953955764576297),(2157,15237433991081509568537),(2158,103367843486942513972305945),(2160,56494056017969720086927536568496480277),(2161,76774980796214072717869191),(2162,4685909891719534927894),(2163,65287787225962336325009542),(2164,1035945575865442455),(2165,8560262142083107987601),(2166,10773132750418941878293),(2167,224854221955118),(2168,169878707732528),(2169,9076901570639759335590),(2170,31131795439656287464644612),(2171,38386973868998523199995908),(2172,1441205211233648665),(2173,9445881521099733999799),(2174,1112492474403037348),(2177,11400551742402673942569),(2178,38387896242242555199545369),(2179,2576175538225075449395465706487852),(2180,2287666511357753458720),(2181,1531274456680013892),(2182,38387195184879868917915677),(2183,1387212592636117012),(2184,1396149973305188390),(2185,107598235323386772274356229),(2186,13134568225872583925796),(2187,14020088513050138288205),(2188,143617668984422448746939432964),(2189,1842020078028251140),(2190,9076653868811761819798),(2192,8302034753247149424800),(2193,222109872152620),(2194,15385147574503235821645),(2195,65289263105105319632732293),(2196,1062975419496824969),(2197,13208422760010325221414),(2198,14647106637931078631428),(2199,65289853400911829846261893),(2200,7748456756011550802067),(2201,7932928706946014584982),(2202,15976758422209103831069),(2203,10330568516986596392967),(2204,70126110225840185325715588),(2205,9408979023552627589310),(2209,115465033918169381509677135),(2211,1711436586065633325),(2213,1013411083510292628),(2216,11363649242107258052628),(2218,98966247743509),(2221,1387164214124453908),(2223,1153061709319823535),(2224,631424986976103888759909777558),(2226,74357498236005667501957255),(2227,1387137825308483604),(2230,9408695262138332397718),(2231,8301863581822666064020),(2232,1783494178157273166),(2234,3763563682484472832006),(2235,65288783381669163501142148),(2236,855785096552456327),(2240,8264713350009015689241),(2241,139103322218702),(2243,9445881518900173889758),(2244,8523368653935823323305),(2251,114859316620739711664037924),(2252,222105442885678),(2253,756690507694317608),(2254,100615448477828),(2257,6288180879510377426603067996160022),(2258,702640708921819161),(2260,8412526029114077519893),(2261,42041906573282533458586650241534165137),(2262,77380587521269540660560032),(2264,88520954478620),(2266,88520953921552),(2267,1148519072331612183),(2268,10330320810210796642311),(2269,83568588398613),(2271,1031427681043259561),(2272,12819292332),(2273,99516071190662),(2274,9445872513898734067886),(2276,140202699604172),(2277,17114587340),(2280,1387164214124494893),(2283,8302007711854148878472),(2284,85768417288277),(2285,10847144917140509089798),(2287,8523251547150365376681),(2289,8301863596116787011719),(2291,83568722632727),(2293,7748194936498224836865985079623724),(2294,1860056473280561207),(2295,74357940746170613403689108),(2296,140752589357225),(2297,628947897455209185316324098214),(2302,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148e35d8f090935 0x2294060832d1299 0x5e45f38ee700aa 0x3ec10980ed187e) (w 0xcb44b145bb89fe 0x403426b85bb12ca 0x23fc4118bd90dc2 0x21dc43c8b9d1eca)) (q (w 0x225c1b985ef0bea 0x1dd4291816f07fe 0x1c948f387d50e7e 0xb7c174836b065e) (w 0x1a9c42282bf05ca 0x39c1f88db9156e 0xba627587d50e6e 0xba4275cc6712cd))) (q (q (w 0x126c3118bce85d3 0x1cdc3ba8db90cda 0x472a291c7d50e7e 0x2a5c0438bcf0da6) (w 0xba432c852318ce 0x1cfc01e87370006 0xf41c084850faa 0x17b2174c991090a)) (q (w 0x36ca1c0c623083a 0x1ad47844485813a 0xba44eb45238caa 0x1d141c9901c85d3) (w 0x375a2ddc03d05d2 0x1f6c2ed83f11a76 0x178c2dd8c448bc7 0xc07382e9007a)))) (q (q (q (w 0x1c6c48791d68b77 0x1cac1cf857f1552 0x255c07b896c8bdb 0x25e41bc897a8cc3) (w 0x3ec07b80ed027a 0x1984480896709fe 0x17b42dd91fd080e 0xba400180e70bc6)) (q (w 0x1c543b04379807a 0x39922ddc7db1682 0x13aa2f1c49b0de2 0xf417480030b76) (w 0xe7c69745bb86f2 0xba43ed83790b76 0x27a42a04379807a 0x21e447f8bd9065a))) (q (q (w 0x25ec13391a310ee 0x13fc07b813d12f2 0x259c39f87750fb6 0x31143ba8b411202) (w 0x39c2f6866111de 0x1a2a2ddc7751682 0x1cfc3ed85bb0e56 0xba4001803d06f2)) (q (w 0xba65bc89a6807b 0xeea0ebc59903ad 0x116c19343799c32 0x283c40f8d74864f) (w 0x1666443888b1422 0x37322ddd1550005 0x17b620386e51c6e 0x2a02330ca770c6d))))) (q (q (q (q (w 0xba2345c72b0e7e 0x1f540b4800314a2 0xba601e85bb117a 0xba45ed8ca92361) (w 0x1cac79087450202 0x1fc0c681330ff6 0xc073803d0742 0xba64d185bb0b02)) (q (w 0x39c4d9842312cd 0xf4174839d0006 0xf400e82e88847 0x748c08966803b) (w 0x76211803d0d8e 0x92489c90e91cd5 0xe6c56c818d2046 0x1e0c2c0890700fe))) (q (q (w 0x14e4363839d0696 0xc073803d0a32 0xe741d6801d05d2 0x3232001c03d05d2) (w 0x13b47c3401d8bee 0xba6231800c807b 0x1b841c683ff0f69 0x4cc35481310e4a)) (q (w 0x292c5db8541089e 0xe6e2fb874f141e 0x3c0a211c6830a7d 0x2c747f487250686) (w 0xc2c848434384f6 0x1ace0998f608b77 0x2fea369c07f12cd 0x27023b6c9c518be)))) (q (q (q (w 0x1cac5fd87718006 0x28b40ba47938e9e 0xfce1f990f8901f 0xcd409b8df106a9) (w 0x1c046f18624908b 0x292c473916706aa 0x207440d88251602 0x448c1f94625846a)) (q (w 0x8d41e383d31c1e 0x2c047078c8887e7 0xfcc16383570806 0x5ec89b805d0fda) (w 0x8d442285f70c4a 0x4dc40743f38426 0xfcc4ef46258a0e 0x5d2407c68113da))) (q (q (w 0x203c4c84857940e 0x2c0483a480f8faa 0x1e4c40789a2912f 0x203e89184288f27) (w 0x29f245fc9011375 0x1e4c3c848d78fb6 0x1f5453847938d76 0x1ddc49648eb8eea)) (q (w 0x1e4e3c98966920b 0x26b41f988cb136d 0x256c4d483a30cea 0x1e4c4c289af132e) (w 0x3af21f9c6810006 0x40bc1728799005a 0x11045c88bfb1856 0x195400189c10f27)))))) (q (q (q (q (q (w 0xfcc39586b50e82 0x172c2ee849a87e7 0x4442878af89197 0x57c03386d0920f) (w 0x5d248ec28308c6 0xb4297438b8716 0x25562258a3b125f 0x1cd43ba89271485)) (q (w 0x234646889de924f 0x77a3fbc3ff0fed 0x2fa0efc08b0246 0x79e0d081e720fa) (w 0x19a24abc09d0401 0x1adc5c84437886e 0x135406246698caa 0xe524acc09d0402))) (q (q (w 0xe5613d8397108e 0x1d3c35e83971191 0xfce1f98771108f 0x26ca4b2c2ff0589) (w 0x1af446b43f387e6 0x289464d497b8e82 0x1ebc1ff86e10262 0x17dc1cd86ff13fa)) (q (w 0xe6e5258a0f0e9e 0x263e2e985db12e5 0x43424cbc0391149 0x86c0f345bb8b76) (w 0xf6442c41e78116 0xf7c42c43c98792 0x185448b43cd879a 0xf7e3ba87470fae)))) (q (q (q (w 0x245e09189070019 0x437470d86531561 0x67c7c586dc8ca7 0xc9419182c51c26) (w 0x267e0888ca68dbb 0x32e24d0c74111ad 0xc8c36e865523e6 0x9f435e87410562)) (q (w 0x8b40ef899f001a 0x17841a98355078a 0x21cc4a589771602 0x1cac7b08efb1f0a) (w 0x5dc02a87ab0662 0x77e09e8175040a 0x1af44d083df1389 0xc3958f85131e))) (q (q (w 0x1d043ed877287bf 0x433c1ff897b138a 0x4f41ef881b1422 0x178447543df8006) (w 0x3bec4bb89bb13b6 0xc395813d1f0a 0x126c88786a68dbb 0x1f5476887cb0c36)) (q (w 0xb24217477393b6 0x26ea475c3d306ae 0x3bec001890103be 0xfcc09e8175041e) (w 0x77c1ef86dc83bf 0x1e0c3b641df87e6 0x4f47b080030e56 0x403c44f88d28dbb))))) (q (q (q (q (w 0x141452f803f0b86 0x151431884a10c6a 0x1b7476885ef0a82 0x1d0435e87730426) (w 0xdd47b083ff07be 0x284450788e7219e 0x207440d88251602 0x1a04001878303be)) (q (w 0x77e1f98331027a 0x4f45078a4b0ca5 0x298c34543df8bee 0x3bec40d83df134e) (w 0x1d0435e88d7133a 0xfcc09e81df1332 0x1aec46441df8006 0x1d0400189bb0ca7))) (q (q (w 0x1db63a086528dbb 0x271435d87d51d59 0x206c5088f610eda 0x1cac09e86dd1df6) (w 0xfcc1b783a31202 0x2fea0efc00303be 0x268a1f9c7410d76 0x1f920efc96703be)) (q (w 0xfca36ec7350bc2 0x3dda3b9c7350faa 0x111c24d47e58ade 0x227e89190f8888f) (w 0x3182068c13b01a1 0x234e2f087770a1a 0x22424bdc13d2021 0x14ba1cac6bd072a)))) (q (q (q (w 0x236e483889191b6 0x254a423c8471365 0x211c4e049538bee 0x1f1c49b48478006) (w 0x275c4c7c7db0ae2 0x236a4ccc1df01ce 0x3d4073897d2006 0x1aec2ba839b0506)) (q (w 0x14c423188e48737 0x1aec2ba84890916 0x1542d084e511b7 0x84c0bc86310c6a) (w 0x1cac46e881b01ce 0x32472c39b0bee 0x94391850f19d6 0x15d446d85310a5e))) (q (q (w 0x139446dc7410d76 0x5ac31886350b42 0x39c1cd88dd11ca 0x194a0b5c5f70e56) (w 0x77c0b5839b8746 0x5ae4cc88470e82 0x1dc214cc22f0531 0x135c24d416b82d6)) (q (w 0x1c8c21d8f1f0ca7 0x236c57c852f09fa 0x2d0c2f788d30aea 0x21e443d8bd9127e) (w 0x39c35e84071ec2 0xcc409e87410e56 0xe6c07a89770bc2 0x263c0b5836f0e82))))))) (q (q (q (q (q (q (w 0x2d0a423c1df01ce 0x101c7b08eff10ea 0x4f442388d38bee 0xc45f484782d6) (w 0x5ac09e88d3108e 0x211e84f849a82d7 0x143c23791650019 0x14c446d84430e46)) (q (w 0x22fe35d87410a5e 0x10bc21484031c1d 0x5ae0b589a291cb 0x15042a185f5132d) (w 0x17842ba88be931f 0x39c39580f51302 0x31ea45fc16b03be 0x143421d8f1f0bc6))) (q (q (w 0x2be429784fd0e46 0x1cac35e857511b6 0xcc409e85e10e82 0x260407387410736) (w 0x22fc4db81df01ea 0x188c84e439b82d6 0x1dcc1cd45e38dda 0xfac35388468737)) (q (w 0x1dd4395915f0bc6 0xe6c4e289730faa 0x77c07a816b0006 0x2fa0efc9a302d7) (w 0x15021cdc02b004a 0x205408345e38a0a 0x77c4b34107990a 0x1dce2da8ade83bf)))) (q (q (q (w 0x194a40ac097017d 0x5046cd44b18962 0x23643f383568ca7 0x3bc07f87ec8fcf) (w 0x22fe1d08f92908f 0x28c21e6c8470799 0xcc45184847a1e2 0x265e06a8a309303)) (q (w 0x172c4ccc50d0a59 0x3fc165499d8e6a 0x2c0442688ff2166 0x2686198887310ee) (w 0x269e0ba8c651dd5 0x4f410480f50fe5 0x283c6d547f38662 0x5d440e881b1602))) (q (q (w 0x1c643938384935b 0x7e45c68200936f 0x2f9a4acc09b12b2 0x37b485949c5827a) (w 0x445447b884f0ff2 0xcc435882350cce 0x3d44d6466784ce 0x199c2f28a3093a3)) (q (w 0x419c0bd45e58662 0x27c61ea80f513d3 0x325c1ba870304e1 0x27f676286a884e3) (w 0x9c6246870704e1 0x269a246cf2706ad 0x4f413849a7827a 0x1ab2500c26704e3))))) (q (q (q (q (w 0x11a6378828108d2 0x15bc503c4ed0c89 0x28b60698128944b 0x28ce2b784f30c89) (w 0x27c2471c8e3219d 0x3ef24f8c207046a 0x1c5446b4a438e3e 0x1cd4744892091af)) (q (w 0x290a490c5710ba6 0x1cd476c87a30cde 0x1cd43d188d70ba6 0x35f2337c5710ba6) (w 0x4c45088a0f089e 0x31f40bc825f1036 0x184432548d7827a 0x294688185e49487))) (q (q (w 0x10b21e4c3c92155 0xf242028a5f8626 0x298e032800c8793 0x14c40c4850f1d35) (w 0x432c52985772196 0x297a535c11914cf 0x8245134a5f8812 0x1e7e3cf89a294e3)) (q (w 0x29de2bb807b0915 0x29fe22085770a59 0x29ae2f0821714d5 0x446a2e1c87d0b85) (w 0x1746ac487d80ba 0x2a2602e8c149503 0x292c50790590c69 0x1cd4535897c952b)))) (q (q (q (w 0xf6418c842e94d7 0x2ac635b848a952f 0x2f3255bc4f51cb5 0x4fc8964ac38722) (w 0x2bc601b8c2695b3 0x14f6227853d13f9 0x3be24fec4ef1f49 0x3ac3f74af3827a)) (q (w 0x22844214af781f2 0x2be63628b909087 0x318a589c11d1e29 0x3ff42454b198a1a) (w 0x122c02384809637 0x6660cc849a9653 0x21543f68ad91ba5 0x151256cc401161e))) (q (q (w 0x3f7a59ec13b08a6 0x89c78345078a0e 0x2d0e107894e9683 0x1c8c38c86bf2079) (w 0x1e9c6a7836a96a7 0x8c63cd823096e3 0xf3685983cd1461 0x1e6e1ea820d16c9)) (q (w 0x21725bcc13d11a5 0x282242ec3211022 0x2e3609d805b08a6 0x4f48828eff1d29) (w 0x8544a14b918bee 0x2a945184bad841a 0x2a9610683d5085e 0x26125d9c4072211)))))) (q (q (q (q (q (w 0x2dc24c2c995080e 0x1c7c3938f1b0972 0xfc43ab8d890a5e 0x1cd42f081250a6a) (w 0x62c0378ea2932b 0x8747508b6d0322 0x18342b1854e96e3 0x117c35f86a8976f)) (q (w 0x15b4577812a8d7f 0x1594332412b8ea2 0x2f1603a912e95df 0x390435386711a9d) (w 0xefe1df8d1f18de 0x156e285855b0a9d 0x2b82338c7110a9d 0x2da428f4ae18e62))) (q (q (w 0x2f3e07e8174978f 0x44625ebc6bb0d45 0x16ac0834bdb84c2 0x41e6138c5122e2) (w 0x2e0c428822f17b5 0x6d40d9888716ca 0x3fc07783310362 0x1fe41d8842a81ff)) (q (w 0x24cc0d6826510f6 0x3fc68d87df16e6 0x3fe3b3833101de 0x12b40d7885115bd) (w 0x346c5ea858509a2 0x292c49988c10f62 0x21943fc83130632 0x3fc5ff83530b36)))) (q (q (q (w 0xcc43ec89ed0ece 0x23a44be89eb13ae 0x3fe1d089910f86 0x1d4c3aa866513ad) (w 0x171432341ad8eae 0x2c4c29641af8c12 0x6b44f641b18a5e 0xe644d980ff080e)) (q (w 0x6b6257808881ff 0x132c26487030a7d 0x10341358d18836b 0x1a8c0288284845f) (w 0x1f5c72c43b18d4a 0x1ddc76a826e881b 0x1d0c4e6442b8b8e 0x171c395826f0ec2))) (q (q (w 0x10ac4e044af8eee 0xc13787610e32 0x19143bb872b095e 0xc2c20f426f8b8e) (w 0x146028838c8857 0x153a257c70b21e5 0x182c50344cb88b2 0x19e41718ff08b37)) (q (w 0x1d4e6a090b285c7 0x132e30585630995 0x5948588e6f0019 0x182c2b184ed08b2) (w 0x158c3058c9490a3 0x22063a48880940f 0x19c2589c60504dd 0x1d245db46718e16))))) (q (q (q (q (w 0x2f8e38a8d56976f 0x3ec0bd80170a49 0x237c54988e7104a 0x2c662e68b1897cb) (w 0x4e0bc801302e9 0x9c6136845304e1 0x2f9e1ed83cb20f5 0x23740bc80ab0c69)) (q (w 0x2fd609e8fff1036 0xddc0098af102f1 0x239c43d88251ada 0x2fd42fa84931c8e) (w 0xf2c18b885510b6 0x3b84214842d07b6 0xdc5d44af1827a 0x17d400981791c8e))) (q (q (w 0x207c5508d6d06ee 0x222c4468a111ffe 0x4f47708af1110e 0x1d24306913a95e3) (w 0x5ec01a8dca97eb 0xac25fbce4302ea 0x936126867d004a 0x1d0432a86b50d45)) (q (w 0x3a9c03a8ea297f7 0x124a615c1910316 0xc5c6d74c318b4a 0x26ac00189a89867) (w 0x30d635a867c9357 0x30f63ec874521f5 0x3eba621c20f1445 0x238a622c3970d7a)))) (q (q (q (w 0x16f45ee48e38662 0x312e053898897bb 0x5ba626c61d1af5 0x3e320b7c73f0faa) (w 0x25bc68d4c6389ee 0x17fe53985fe92df 0x17fa440c60d1101 0x17647ba4a738dc6)) (q (w 0x2d7e5aa8b5e8bb3 0x1152466c5d11199 0x6a44354c679c0e 0x3b9a0d4c33110ca) (w 0x17542974c7f991e 0x1a943328cca990f 0x1d0439686b51972 0x323625986489913))) (q (q (w 0x1afa647c20f2051 0x54459546bf8e9a 0xf6c58745678ace 0x324e1988f3c9657) (w 0x3bea64ac7d51ae5 0x1fb264dc8791046 0x1bea652c0ed01f6 0x329e35486a30612)) (q (w 0x14b2574c56915d1 0x1aec7384cab8e7a 0x32c604681d4995b 0x32ee360872d1749) (w 0x14b2656c7411959 0x1f647af4ccf8aea 0xcf45bd8ae099e3 0x15c459c4b7b8e8a)))))))) (q (q (q (q (q (q (q (w 0x340e3618ba49673 0x3d42643c573190d 0x18147a84d198c16 0x349637f85429a3f) (w 0x1204696d0431749 0x34ce587842c9a5f 0x1f8a69dc11d0a65 0x1a446414d4181d6)) (q (w 0x1f6482a46918ca2 0x19c40a4c838af6 0x13fc63f8a0a9a8f 0x1aec22d8e7698ff) (w 0x354650b91969a9f 0x355647388df0ff2 0x2c0450b8caf1461 0x288e10a8a22995f))) (q (q (w 0x1e2a6a8cb011aa1 0x1ac46954d578dfa 0x248449b4d598ca2 0x3a2c3ac49378ae2) (w 0x28f438c871f0972 0x28f639a85310a5e 0x4f43f4c2670fd1 0xc6018892e9ad7)) (q (w 0x5e2497c4411e29 0x319609e8bb118ca 0x2d92497c92f1e1d 0x34540184b6587ae) (w 0x1e1a08ec11d0046 0x1fe450789331a4a 0x24cc7ca4d1590ca 0x30e661c800c9ae7)))) (q (q (q (w 0x1d3435184df0a9d 0x136c26f85509aeb 0x35f68268e709af7 0x2d663a6846516b1) (w 0x38ca6c1c5c50935 0x1cf44704d898ca2 0x3d41f1835691c3 0x238628788e09b17)) (q (w 0xf226cbc3cf17b5 0x46e41904d9b81e6 0x204c3f6885f0276 0x10bc21482f110b2) (w 0x30e675c8c389b57 0x36ce1ee820b085d 0x3eb26c4c2351b11 0x195461a4db98c0a))) (q (q (w 0x15b41fb4c358e5a 0x111e30c84469b8b 0x14c269dc4431a75 0x1c8c33e4dd38b9a) (w 0x15d422086c11e1e 0x321e08c8c869baf 0x2e3c4ac82fd0da1 0x17548904959812e)) (q (w 0x143c0898530971f 0x44d446f4dd98e7a 0x2ac42364ddb91ce 0x2ffa03ac00700ea) (w 0x2ac6198820701ea 0x41c46084d10f61 0x64077803b1496 0x2ffc79d85bf110e))))) (q (q (q (q (w 0x2e0c3ef842916ca 0x101c55887670662 0x1904893410787ba 0x34f25b2ceed0a66) (w 0x3a9c0c88531004a 0x9611285d5190e 0x33b4320847f0321 0x1904297447f8a62)) (q (w 0x31ac7e08ea70ce6 0x11fc393850f001a 0x4748158b6488ff 0xc4c87c411d88fe) (w 0x19ce3608fa088ff 0x353a5b2c5f71c41 0x2f5c653849509ae 0x436c67185449707))) (q (q (w 0x32ea643c13d141e 0x1c5c3968ab50882 0x4547914ce38e32 0x326664c832c822b) (w 0x2662629cc531b65 0x4248b749998e5e 0x1ab68c386ac99db 0x192a64ac41b1929)) (q (w 0x326269ecd7b03c2 0x240c43d82671b32 0x36ec2aa4c99865a 0x142c7b58dbf0c32) (w 0x3b544964d9982c6 0x15b445f4de19b1e 0x37b600381289bd7 0x2f0643d88fd1781)))) (q (q (q (w 0x37da6f8c60f0c91 0x37fa11bc23701f6 0x19c4386845908be 0x158c3ec860d15de) (w 0x16bc4f746718e86 0x24cc857892893df 0x380607183c09bf7 0xfca5edc33717b5)) (q (w 0x9941b643f38e5e 0x381e3838c3f0272 0x24ea705c50b1629 0x2f063d8893f1782) (w 0x18b212ec2bf04b9 0xd1c072462d89ce 0x154c2cb87289c27 0x18da70cc0d301ae))) (q (q (w 0x15842a7438b8716 0x1d4474b4e1b8a16 0x5447d64e1d8ad6 0xab615687d29c3f) (w 0x135c2698a291419 0x2bc61098af0941b 0x387e3a1856d1c3d 0x1d0c2af850b0a9d)) (q (w 0x388e16c83429c43 0x3c3c22087231975 0x36ec2404e378aea 0x38e62ae8f6b0882) (w 0x195435b83090d51 0x1bd437d874d08be 0x396627c8f4e8deb 0x3472206c60d0819)))))) (q (q (q (q (q (w 0x1ae48614e5b9af6 0x11ac7894e658caa 0x28e60918a389cf7 0x3d5c6de80d30019) (w 0x39ee0b08e7a9d07 0x21620d2c1a51ab9 0x17346304e8985ee 0x37b60058dec98c3)) (q (w 0xbe296802f0b3d 0x37fa745c0970185 0x1cbc6674e958ef6 0x40041858b9c999f) (w 0x38d25cec7750f9a 0x142c2af8eef1d06 0x3a5e2038f3e9d07 0x4045b4cb6917d5))) (q (q (w 0x237c54988e70ff2 0x3ab618586fa9d37 0x248e32a86b91245 0xaac35484731869) (w 0x1d0432a86c1054e 0x448c256887e9d7b 0x1ec43c4878b0bfa 0x292c49990791146)) (q (w 0x3b163b388650ff2 0x6d26a0c0f91a81 0x17dc54a41b5898e 0xecc16d8964898f) (w 0x2a5627a8d4692cb 0x1db26a3c20d2031 0x118c8b24ec7873a 0x14545b14ed98e9e)))) (q (q (q (w 0x2e5628a8b949dbb 0xdf458e8ead0d49 0xcf43a783c306ce 0xd9c1bf87f09deb) (w 0xc2c1c64ef9867a 0x33463a7827f19a2 0xe3426d83b31de9 0xcf432a874f1232)) (q (w 0x143c38f82c10e76 0x3bd606f80d90a26 0xcf41d9837d06cd 0xfa41ad8b8a9e03) (w 0x1cec32a83c31a1a 0x144c287871f0582 0x3bd4352435b81be 0x1d3c06c835b1e02))) (q (q (w 0x24621adc73b0caa 0xd6c3948c0d23e6 0x1cec3a78655067a 0x2e2a1e1c2c10586) (w 0x3be40698d0d06be 0x1de41db83bd0786 0xb041ad87290782 0x1cec19e86550e9e)) (q (w 0x19e41738c6e86b7 0x195413f82c504a2 0x3ab213fc35b0e76 0x3641c687290f8a) (w 0x136c39d833d01a6 0x195413f86a51232 0xb9c1b5427f8e9e 0x94639d82510cf2))))) (q (q (q (q (w 0x944162815919a1 0xcf432a835b04fe 0x3432a8ed884a3 0x94632a882704a2) (w 0x3412a8a3b0019 0x1d3c235916484ff 0x94635b825086b7 0xf064c88c43129d)) (q (w 0xf0e3c084990df5 0x257a0a9c15319ed 0x26221f4c95d0006 0x196a235c9870006) (w 0x27ac4be89cd09fe 0x30743e8465b9382 0x1f64570474f9382 0x1f1635d8fc68f03))) (q (q (w 0x2f123e8c31f1b65 0x1d412b49198aee 0x2e2e25e8ba49477 0x10a43c782f11c19) (w 0xbc67728da5085e 0x210e22b884323b5 0x2f1654080d1184d 0x2cea60eca651855)) (q (w 0x476c1ba4b3b840a 0xb3c3c44cd186e6 0x50a167c3db084e 0x148267bc21f0afe) (w 0x29bc68d48a99152 0x29be20383dd084e 0x13fc09e814906ed 0x34360cf81fe8293)))) (q (q (q (w 0x37120d6c2d70359 0x1cf45724db38e86 0x2ff63078bfc95cb 0x69230cc6191c3d) (w 0x1ccc5de41a5868e 0x28ce2e88a328e67 0x19ba490c7db1241 0x1ce453f466f8fb6)) (q (w 0x2ad62b78ab494ff 0x4aa2cdc5630b35 0x1d045eb412b82ae 0x2f5e2888d1e977b) (w 0x19ca49bc7db126d 0x1cbc6eb46738aea 0x187630e8a0c9a3f 0x3182506c7511bf9))) (q (q (w 0x1cbc46d4c618a1a 0xefe3ea83be91b7 0x210a6bac4651ae9 0xcc41654843807e) (w 0x31c63718c708597 0x3222118c7970461 0x12546a747978caa 0x338e2ba8ce29913)) (q (w 0x2dea6a7c6b11b11 0xc7c0974b7b8e6e 0x133e18f84ce825f 0x6c2422c0eb1089) (w 0xf7462941b18e72 0x30760b48c1c98a7 0x2f723c9c72d0f25 0x17411b4bdd81ee))))))) (q (q (q (q (q (q (w 0xc76619831c846f 0x12225c1c7411705 0x322bec07f0afa 0x251e4a38c339f06) (w 0x30ca6c4c00313d5 0x108c4514c33868a 0x228e1ed8e148847 0x2ba267ec2bf19f9)) (q (w 0x2ba63a1839d0e62 0x37163b485850f15 0x375e4e480031379 0x37f6109813d1535) (w 0xcc48058b0f17dd 0x6c08287ed07ae 0x50409f8a930a3a 0x391471f8a9b11be))) (q (q (w 0x20f209fc5af09fe 0x20f616082c30df2 0x297214dc3ab0535 0x111433e43ab87c6) (w 0x1adc54f4a5d8d6e 0x14ba35bc74d0caa 0x2a523a6c6551716 0x17247ad4a95811e)) (q (w 0x2e2e2038bc0953f 0x81c20388b51e89 0x38360888f7a916b 0x4f477391750a81) (w 0x387e1ce8f929c2b 0x3b9a71fc6870475 0x1a1e34386851d1a 0x449402e80fb1bcd)))) (q (q (q (w 0x2b7a6f3d0d3114a 0x223c50b9125059e 0x379c77388cf118e 0x17ec130826704ca) (w 0x101c48f83770bfa 0x10b2132c13d09fe 0x329470790ab1656 0x209444780d1144e)) (q (w 0x17407d8176944f 0x138c18586f69657 0x1bde0b084670402 0x1f6c2ed821b1be1) (w 0xe7c3ae45db8aca 0x37c671e886c9bcf 0x285271ec61d0c95 0x5440c74e8d880e))) (q (q (w 0x1a943708f449deb 0x3c06269849a9df3 0x3c4e24084b71ced 0x3c6e02f820f1921) (w 0x2c0485980f90595 0x21dc47f884d10e6 0xe6a43bc3750597 0x1974585439b813a)) (q (w 0x15ec3ec8e588cbb 0x2424b851691ff 0x1b043918f151976 0x32ee2ea8f048a2f) (w 0x34da66ac39319a9 0x36ea69bc33d071e 0x17242cf4e598bb2 0x171476a4f158342))))) (q (q (q (q (w 0x15ac7304f1d8a1a 0x21ec447828c9cc3 0x3c7e1a288aa851b 0x206c41288e7098d) (w 0x5dc1478ad29e43 0x304446788250ff2 0x13fc09e80fd13f2 0x10d40d44f238662)) (q (w 0x2b666e68ad89e57 0x3bec0bc80ed131d 0x84c09e84ff1656 0x1d0435d86289e5b) (w 0xab2798c39f0c53 0x3312156c77b0342 0x1f32662c4530282 0x50a79ec77b0c36))) (q (q (w 0xe4c3af41438b02 0x3d2e4338a529e8f 0x296a7a6c73f0fb9 0x39ba7a7d0210e4e) (w 0x188c4ac4f519ffa 0x3d5e388902a9eab 0x3d6e0aa856b1f65 0x5ea5a4c33d1691)) (q (w 0x397a43ec17510fa 0x397e18c83db0d9a 0x3b22733c4631ccd 0x84c6d04ec98d76) (w 0x219c86a8b449ebf 0x17dc48f4b45831e 0xf2c19b8f3a9ec7 0x166609e85989ecb)))) (q (q (q (w 0x28445078ac106e5 0x1126224852e9583 0x1d827bacd011d81 0x24fc7a24f778fb2) (w 0xddc0a4887b0d06 0x101c09e84ff0d0e 0x29be2de8a6e8d0f 0x19ea7bcc0770915)) (q (w 0x2bf424082ab096a 0x31343ee42ab887a 0x3dee396908295fb 0x3a5a623c0ed188d) (w 0x451a7bfc93f111e 0x220e1ed83191106 0x131a7c1c93514bd 0x131e443888d1542))) (q (q (w 0x34bc17284b51475 0x28ee61a8eb3174a 0x23127c3c5af2215 0x1d047dd4f7f9efe) (w 0x3e2e2038fa69f13 0x3e3607180e10e51 0x3f52478c8f11ba1 0xb7c8944dd1848a)) (q (w 0xd0c12382af0fea 0xd0e13d8ff30d72 0x2f4a35cc5b71de5 0x25ba3fac2c5181a) (w 0x15bc5c786470b42 0x58c3108dbe92df 0xbc431b4bd38e96 0x2042779c5b707ba)))))) (q (q (q (q (q (w 0x126474a4811880a 0x39662b18e589d2b 0x98443d884f0535 0x2f5c68c849a8537) (w 0x1d1c3bd87cc97af 0x1c4438c8ac28e8f 0x126c7aa800c9587 0x67c0d0819d058a)) (q (w 0x294c10c8ac70402 0x278a68cc08f011a 0x470420a89af118a 0x14341da80e49eab) (w 0x25c24d82c5001a 0xed60fc809d0136 0x126c63083b70589 0x23404e81f50136))) (q (q (w 0x2c1475b41f5811e 0x318677f9010876f 0x13f475bc72f202d 0x47227cbcb990a82) (w 0x24ec6304f9d9632 0x26bc09981d31f2e 0x3e744f185ef076e 0x7341da81f503fe)) (q (w 0x70c10c808d0116 0x36a44e44c61811e 0x28d44e98c611f2f 0x8641da81f503fe) (w 0x734045808f011a 0x2e444b141f58386 0x11a406289dd00ca 0x143c006849b09aa)))) (q (q (q (w 0x3adc38c87230a1a 0x28d44e98d951392 0x28dc79d43b58136 0x11a61098eff0bee) (w 0x11a44e984f9171d 0x258c7cb8133078a 0x26c1da81fb14a6 0xecc4d7841f13c6)) (q (w 0xffc8e0841512ca 0x7340e181d303ea 0x22c047808d0432 0x2d605a84e28387) (w 0x119c182830b00a6 0x6840b0849b0402 0x8644cf81d9001a 0x365404d81c30116))) (q (q (w 0x36a40fd41cd811e 0x8646ca81cd038a 0x73604d808b011e 0x258c0facf63135d) (w 0x294c1db89e30767 0x126c4e981fb0146 0x17342ea81c513c2 0xc4483840a38bc2)) (q (w 0x27fa0e2ca2f17c2 0x2e427143b589e2 0x107e4f186f3061e 0x26bc1da89d3038a) (w 0x10c027804d12c6 0x126c0f48a53076e 0x26c051899f001a 0x23c04581c30432))))) (q (q (q (q (w 0x11c05a41e98342 0x14c26980c4816b 0xc1418582ff016a 0x68424d81e90402) (w 0x28c4cf81d9001a 0x70c045808f0432 0x28e0e689c90136 0xedc4b181c5135d)) (q (w 0xbfc17e89591a32 0x272404d808b0432 0x2b5a0e2c9d313c6 0x11418741e98b9a) (w 0x7c40f589590166 0x33840fa41eb8136 0x194059804512c6 0x2cc0e280c48167))) (q (q (w 0x7ac0ec85e113c2 0x278c0e689c90136 0x137c51a89d31f3a 0x70c0f4849b09aa) (w 0x2ce051808f0432 0x294c0e2c57916dd 0x17844f08f6312c6 0x34582899f135e)) (q (w 0x28d44f189d30166 0x7344e480a31f3a 0x70c045808f0432 0x105431181fe8147) (w 0x27240d28da68167 0x294c4d789631ec6 0x67c68681fb2382 0x3d8c0e28962834b)))) (q (q (q (w 0x7168e081f7135e 0x7e452983b70765 0x6946ca89c9038a 0x27844e980b313c6) (w 0x67c0ec85e10baa 0x22c04680a3058a 0x70c0f4849b013a 0x26ba051c08f0432)) (q (w 0x278c4e989c911a6 0x28d46ca8133076e 0x8640ff81f91f3a 0x4944d181bf011e) (w 0x28c088800d012e 0x28bc4e440b38116 0x67e51a8d9513a6 0x2724517912113a5))) (q (q (w 0x2e40cf81fb02c2 0x73c04782190622 0x25c08c8963037e 0x22c0518111001a) (w 0x47044d7841513c6 0x274a05cc08d0166 0x2f6449f897b09f2 0x27240e4887910f6)) (q (w 0x4cc0b08043147e 0x258c0df821903f6 0x25c09289a30232 0x22c0518111001a) (w 0x26bc20a89e307fe 0x2e404680b32382 0x274c5bc89c88173 0x278c05c8a351b2a))))))))) (q (q (q (q (q (q (q (q (w 0x2cc8e08415135e 0x46409289631346 0x28e047808d0146 0x27842d784ff1bf9) (w 0x4cc63a40b38006 0x84c62489a31536 0x23405989af2382 0x27842d784ff0bde)) (q (w 0x274c6ca89c90006 0x28c4de808f146a 0x340228d188167 0xe6478f809b0706) (w 0x28d404691c105da 0x258c529808f1b2a 0x298a05cc08b0166 0x8640fc8d19033a))) (q (q (w 0x294c0478d95146a 0x67e04580b312c6 0x342ca81091c25 0x25c0f7849b058a) (w 0x23c046809d0136 0x22c059896314a6 0x27e41eb81048167 0x6ac05c89af0f16)) (q (w 0x10544f187670bde 0x6c49d8b99142e 0x24e4549851f0a3a 0x234059819f1eaa) (w 0x13fc00189e10b5e 0x28c4de8a3513a6 0x6e0478d951392 0x68c1a381d318e5)))) (q (q (q (w 0x126c162800d0efe 0x23404e809b012e 0x2ce00d808b011e 0xed44e98ca9083d) (w 0x13c02689af1392 0x340af81610086 0x67416281330936 0x7fc68682010342)) (q (w 0x23c04682190166 0x6c05189bd0116 0x258c4d289c88167 0x14c4e98a5302c2) (w 0x2d406284d309e2 0xb14215830505fe 0x10544f191c1135e 0x2254135845680a7))) (q (q (w 0xddc6288ee720f6 0x285c6118b99059e 0x24e449d888f10f6 0x138c37087b1127e) (w 0x1d9c48f84f10bf6 0x13fc4d289e113a6 0x5844b189c90006 0x438c1dd813314a6)) (q (w 0x131402982c3074a 0x278c8e089af07fe 0x191a029c033082a 0x26944e985c90af6) (w 0x6c10c84f913c6 0x28c4de89a513a6 0x10544f191c1135e 0x23c24d808d0166))))) (q (q (q (q (w 0x294c0b089631392 0x14c24d81a103f6 0x26f4045808f0432 0x234059801b0146) (w 0xd9c1ce8e4e80a7 0x13e42bd864703a6 0x3406e91a90e62 0x258c4d289d30116)) (q (w 0x2d64e489e3135e 0x15ec4c686c721d5 0x27843b3826509f2 0xcdc4d289d30006) (w 0x272405a8d0906e6 0x4cc529815b12c6 0x3244e1819d03f6 0x26f410c8053001a))) (q (q (w 0x22c04780a3089a 0x47044d783ff0036 0x234059841513c6 0x3940e7859e80a7) (w 0x3428a83bd0772 0x25c0f6849b058a 0x14c0f9809d0136 0x23c045801b0166)) (q (w 0x1344702401b811a 0x24cc4fb87b117aa 0x14e43287f91496 0x28e3fc828d1761) (w 0x16ea059c2191529 0x2d613d8fe90686 0x3a7a05cc33917b5 0x426751810580d6)))) (q (q (q (w 0x353a0b0d0151d55 0x67e19890b31e56 0x29620d2c5af0a3d 0x99c43b41238246) (w 0x70e1368c12837f 0x71619882cb21ad 0x27ba0e4c70f1ce9 0x1bfc5e441cd8bee)) (q (w 0x362a0e7c5f71536 0xcc40df41d396be 0x7667b9800c837f 0x3c520f4c03d0935) (w 0x1c6c6ae41eb8c12 0x56c088819d1b7e 0x1c2c72e8afa83db 0x7b400681231e0a))) (q (q (w 0x7b62ae850b1576 0x1dec30b81a315d5 0x7be2548d608347 0x7c63a486171f59) (w 0x320fac5d1159d 0x7de73f906d1eb6 0x22c2132cdad17ed 0x341a28f990a26)) (q (w 0x15ac7ad913311f2 0x15746cc428d82ae 0xbb613984ae8597 0x182c2cd855b0bd5) (w 0xbfe24a849908b2 0xc1602280430705 0x320fac56f03e9 0x12842e1430b8042)))))) (q (q (q (q (q (w 0xb2e3a882ca861f 0x35da1a1c5b3220d 0xb9e4fd867905ce 0x11041af874d1d65) (w 0x337c35a872d0cd2 0x1bec15f8ff08707 0x15d42b489aa874b 0xed61e387a88767)) (q (w 0xede52f919911c9 0x3aca1decb950935 0x25545d7844b097a 0x270220fc6b50caa) (w 0x107c006442b9892 0x1954396874110e2 0x117c2228d2e883f 0x94c3fa444b8caa))) (q (q (w 0x111452e844b0a2e 0x3dec12886550e5a 0x126a129c6b50636 0x1ef428a8517087a) (w 0x94c00683452162 0x1efc128872d083e 0x148c32a8eaf0f72 0x1ad431387c70fba)) (q (w 0x1ad432a8ed91ef6 0x112e28a8ee884a7 0x37c86344678ef6 0x1b5c58e87f504ae) (w 0x126c21e8eb3186a 0x1cb4291831b08ce 0xd1412886b50caa 0x11a636f8ff081bf)))) (q (q (q (w 0x1f3225ecd550c61 0x15242a383870eae 0x1fd46068b1d0e4e 0x195439687410636) (w 0x10ac4f5431b8d6a 0x16042ba84f192ce 0x94e12889a304a6 0x390228bc5691e31)) (q (w 0xc6c63b86d505c2 0xc6e35a86550d16 0x1adc37a837f1af5 0x273418d85691d9e) (w 0x1954757825103be 0x3f244d982530d6a 0x144c77442539366 0x19541ad8de9068a))) (q (q (w 0x1ee43ee431b8d6a 0x3b642ba83f3083e 0x2c4a1adc6b50caa 0x145a2a3c7db0aca) (w 0x30d417282570046 0x152635a82511d66 0x332a2adc2bf08d1 0xc6c15f8be30f72)) (q (w 0x195439686791fe2 0xc6e3e382510d6a 0xc6c25c8c170935 0x58c6ef85691af6) (w 0xc6e4d987410a92 0x107c39480e30405 0xdec1be84df09c2 0x1e5c37d83c31d7e))))) (q (q (q (q (w 0x38e15f82c11996 0x1cb43a087db08d2 0x94435a8cdf0caa 0x77c3ee437d8f8e) (w 0x12e41be43c3938e 0xdf40718ff086fb 0x1cb43a083c30fb6 0x3eac66f87c70caa)) (q (w 0x2f52071c2510d6a 0xd4c364837d8e02 0x8b43fc89310cf2 0x148445488c31646) (w 0x107e1eb80fd09fe 0x271c20f835b1375 0x1a2c3ec89d912c2 0x3eac32a872d01c6))) (q (q (w 0x1f1c12889a30d6a 0x332c3ed855a81c7 0x111400680df0786 0xdfc65c804f087a) (w 0x94432a872d01c6 0x337c3e386b51f56 0x1cb481f8ba481bf 0x95c01186b50caa)) (q (w 0x30d41288eb305ca 0x77c3ed89c681c7 0x191c10d812c86b7 0x3ba42ce859701ca) (w 0x3424d85151dba 0x10f4222845b08de 0x195439687410882 0xa0c1bf837b0786)))) (q (q (q (w 0x37c35286a31cda 0x337c1ad80e30862 0x19543a08fab0f8e 0x37e1fe82510d6a) (w 0x37a071c6070e8d 0x37e4d982530636 0x271a072c57b138d 0x3ba2129c9c10006)) (q (w 0xc6e3bf82838b1e 0xe5c05a8ed91865 0x195435a89b301be 0x388c62240b58e5a) (w 0x104c26d84771fc6 0x1af43a0891b0d4a 0x467206fc27b072e 0x9ec6e882d903a2))) (q (q (w 0x74639291df2382 0x74485b8b3f2339 0x411c06f839504f6 0x3ab20e8c3970d7a) (w 0x37c26d8a8f0f82 0x1c3c257891b0d4a 0xe5c35e874103a2 0x2f1206fc9b304f6)) (q (w 0x13dc32641d18a0e 0x15540bf8ca284f7 0x39d422f87230a9e 0x35f216cc56d0e82) (w 0x182c5ac85510e46 0xd2c1d1435b88ca 0x7260e48cd286f7 0x216a08ec11f0239))))))) (q (q (q (q (q (q (w 0xdf41a9437f87b6 0xe563988cd486fb 0xf0e4b9800312e9 0x39c1ff8d130cfd) (w 0x33dc7e188ab00f6 0x8d41cc86290e26 0x268c1eb857b13be 0x1202209c90113d6)) (q (w 0x89c27c86471d0a 0x1d3c28f894f0b42 0x283c4118b23191e 0x22a4432886d0862) (w 0x104c4b3915506ae 0x27044ef823509fe 0x268c1eb857b0d76 0x32fa209c90113d6))) (q (q (w 0x1c8c2798aa71cde 0x19c44288b830936 0x104c4e6845f0db2 0x104e4c886bb0af6) (w 0x13e411081af03d1 0xd5c58088890782 0x7a655a853101ce 0x25f449987f91b15)) (q (w 0xf5c2d085d51a36 0x222427c83c0883f 0x362c0108b010916 0x32ec221897d0a5e) (w 0x1c8c2878ed9001a 0x259c4f6841f03d2 0x1cbc35d87c50cca 0x1f9a0f4c3d70ae2)))) (q (q (q (w 0x253a20fc2351602 0x168465744b996e2 0x7a420944f7883e 0x268c11a890113d6) (w 0x2d41ca899113be 0x47ba0f4c9b301be 0x259c0a981610236 0xcf41c987310e82)) (q (w 0x58620c8ce482a7 0x27021cac8e71de5 0x84c5ee84138eda 0x29e22a4c9d713d6) (w 0x34a42a4897d17a2 0x46dc0b087310836 0x23bc0538393067a 0x5860a9899113ae))) (q (q (w 0x26442a4c0a713ad 0x1f7446a415382a6 0x104e00184128ab7 0xe4c0b081530ab6) (w 0x5a43b684f082a7 0x7a40a989a313ae 0x2d406f84131366 0x16bc657893882c3)) (q (w 0xffc2fb89c113ee 0x254445589ed1f12 0x259c4f583d713ae 0x268c4c889df02c2) (w 0x104c4d981e902a6 0x13c20b0c0b501be 0x584389876d0c52 0x54c4d189d70826))))) (q (q (q (q (w 0x2d406f89b303d2 0x117c09584f082c3 0x268c4eb86bb0eda 0x37c4d981e902a6) (w 0x4ae0b089cd016a 0x2734095872b19a5 0x1c8c6d8412b82c2 0x15a422f868b1706)) (q (w 0x13c40ef89cd0d76 0x5861cc89a30e82 0x42d42c684df0935 0x1cbc22f8db71bde) (w 0x77e285855f1dde 0x142c0ef8cbf154d 0x247400641df8abe 0x104e44483c1160a))) (q (q (w 0x14c400687231db1 0xd5c2d080e71c1a 0x25f42098b01195e 0xf5c4c8823513e2) (w 0x10bc3f0898e8827 0xd5c14b870702da 0x211458084f71462 0x1741eb8213046a)) (q (w 0x247461c897c82db 0x383c3b5833316ae 0x253c0b68889085e 0x17402d805f0fda) (w 0x8d442286810826 0x104e4c8821307ae 0x126c31b85a11331 0x237c22d84e509ea)))) (q (q (q (w 0x5b4243848b129e 0x1aec340805500be 0x3c2457d416d8426 0x25f40918f050e46) (w 0x104c221816d13e2 0x264435d83f30fba 0x15d44f589d70e5e 0x5840ef89cd02d6)) (q (w 0x268c095839912ce 0x2d44ef89d702a6 0x2d60f489b301be 0x2e0a06fc5e11c69) (w 0x4ae35d856908be 0x2f3a0a9c0a71345 0x2a9a0b0c133040a 0x15a4541416d8e46))) (q (q (w 0x310a0efc9d90e56 0x50a0f4c0fd1592 0x25c20a1c07b043a 0x31240a944139a8e) (w 0x156e3988f4689eb 0x283c41182751c29 0x21b42dc85a91422 0x3f45058c0910ca)) (q (w 0x27ac1eb84ff027a 0xce445242758006 0x2cac77384cd0a7a 0x20945078c87226e) (w 0x342429088c31172 0xce609e84ff0d02 0x32b418480451eb9 0x195405a836f1972)))))) (q (q (q (q (q (w 0x16561988bf28b1f 0x165e0018a4513d5 0x1e9a2cdc7311c3d 0x16762d084e51fb6) (w 0x16ee21d84b32311 0x170e1a0811306d5 0x1c42e4c0670019 0x14bc09383a28c17)) (q (w 0x17c6484617a196 0x178e2f885e28cff 0x1cbc285855f0a59 0x2bcc07a87ba8dab) (w 0xe470a46d78662 0x126c57d84488073 0x10bc1648daa8893 0x2c04411888706a2))) (q (q (w 0x84c43988791422 0x1bd61eb80f901d6 0x216c5ea8fed0f15 0x17d450b8a0f1a4a) (w 0x282440e881b0592 0xfc0bc8c65169e 0x1bd41ba9089006e 0xf5c5a884050802)) (q (w 0x3ac1988213027a 0x2d414589eb01f2 0x5a41a5816b0d02 0xd2c0b589ea8593) (w 0x2074580859502d2 0x2d409e82c91df6 0x165c76389c08593 0x4f477d881d1526)))) (q (q (q (w 0x22347714595816a 0xf6c40e8823142e 0x1d1e2008f648deb 0x13ac2f78a751571) (w 0x15d44e08bdd027e 0x84c05a813d02d2 0xe7407387310b36 0x398c4f589a30b2a)) (q (w 0x27b435e82c91346 0x3a9c5c39176827f 0x196c614821701ce 0x166c4d1833107ae) (w 0xe8428c8783016a 0x14e42d789670b02 0x259c5d089c08b2b 0x1af43a085950e9b))) (q (q (w 0x1d3e25884888b2b 0x24a412f8a4b1df1 0x1d5e3b38d1b16e6 0x1d3635e87410e99) (w 0x2c3c0a080190fd9 0x41ac1a8835323a2 0x21ec3fc8bc306ea 0x3e3410140198662)) (q (w 0x1e5e58380b48eff 0x1af43a0869912cd 0x25f41128b248f4f 0x1e5c4b383a10afe) (w 0x1d3427f87a71346 0x27b23cbc9d7139a 0x3e4c3ec870f0eae 0xcc435e87410ec6))))) (q (q (q (q (w 0x22fa3abc3d7016a 0xc1f489c70afe 0x14643cb89eb0e56 0x16544f547978e9a) (w 0x27341d08f930e56 0x29123d3c5810f2e 0xf5c5498ca921c2 0x13fc4628a4d1272)) (q (w 0x16544af47a98b5e 0x14643d383e912d2 0x2ba42cac7970e9a 0x1ed443a8f608f2f) (w 0x153c2aa85ef0266 0x3ba23d3c6e1080e 0x1ada3bcc779068e 0x248c28987791882))) (q (q (w 0x15a43d381308ef3 0x1e9e05a874108be 0x81411188e9163d 0x91401683290322) (w 0x42dc1598311045a 0x5c40a5800d00e6 0x3f443df854f0aa6 0xcc43a089ed1cda)) (q (w 0x1d8c3958711016a 0x1c3c861856d0742 0x9720a5c6bd1bd6 0x9166658fe30d42) (w 0x2acc7a284d1172d 0x284443d8887127e 0x1a9412f8be9173e 0x1d9c2dc85a9048a)))) (q (q (q (w 0x1f744f583d70eae 0xcc43a08681194e 0x1cac3878cdf1346 0x101c3d586bd0ec6) (w 0x1c446ba814b016a 0xe842b68deb0e1e 0x1af43cb89a312ce 0x1e9a0a5c5950e9a)) (q (w 0x332c2c742458e46 0x2d41b787410762 0xdda12ec6b50caa 0x27b205cc3730172) (w 0x21ba1d8c0b5080e 0x3c322cac57f191a 0x1cc46f346a58dda 0x87c2ca849a8d7b))) (q (q (w 0x1f6407186a50c2a 0x1cac34f40e387fe 0xec407189d68d3f 0x1cc479840e392ce) (w 0x211c36743b19346 0x2e5c48482b90626 0x161425684d110fe 0xae63c488c10f62)) (q (w 0x8141148d130849 0x2c044449055084b 0x2d43ec89df1302 0xae468d44ad8afe) (w 0x1d9c0518933127e 0x1ab215cc3d70662 0x196a2c2c6ed09a6 0x126c54f85c51b72)))))))) (q (q (q (q (q (q (q (w 0x185443785950b0a 0x2f0c1b9825f0266 0x2c045088889084a 0x12b44ef898110ca) (w 0x1f641eb83310e82 0x24044f582b913da 0x15fc34080b501c6 0x1f643e3896713ae)) (q (w 0x2d434082b913da 0x275c48089eb0afe 0x52c4c8896701c6 0xdcc1e290128573) (w 0x6441978d1319ce 0x3408d8cdb1d32 0x10960998147029a 0x62c07381172145))) (q (q (w 0x93c4e684ff084a 0x344c537897c849f 0x27041278229044a 0x1af4418811d1322) (w 0x268c398839f0d32 0x15fc05a87410572 0x38c4eb890113d6 0xf32071c14b12ce)) (q (w 0x21ec3fc829b0ca6 0x28ea08ec2350662 0x1cb43a086bb07ee 0xf846cb42298caa) (w 0x1ec28b424f86a2 0xdbc35d81c905b2 0x38c313814b016a 0x1c8c0bf85548537)))) (q (q (q (w 0x1d0473a845f1e82 0x5fe2b680b506de 0x3f4a15cc1511b45 0x1c3c79943cd8c9e) (w 0x2d41b785691cea 0x15d41c144258d76 0x12b62868dd28707 0xc041d7c2df075d)) (q (w 0x160403d83f7018e 0x1d0439686550d6a 0x259c10e89df0296 0x3408681888603) (w 0x29dc03d844314a6 0x16162bc821d0d76 0x16041fb8f7d05c5 0x1ad432a872d0e82))) (q (q (w 0x64c0dd42e38296 0x105444481f91066 0x31418882dd085e 0x8740a6809700ca) (w 0x2c1c1d840658106 0x1942c289bd09fe 0xf742db87df13da 0xb8c00d8979041a)) (q (w 0x38c3c180b50602 0x152c61a401b92ce 0x64e6758d0e80cb 0x3e3400681470405) (w 0x1f743df87b90f82 0x189c05a836f0cd2 0x3cd40718ec30caa 0x1ad42c083f70e5a))))) (q (q (q (q (w 0x1f0410141bb8e82 0x126c4f681a70c36 0x3acc525843d118a 0x51c1a882e510ca) (w 0x116c006822d04ae 0x64c7388a1f0376 0xfdc4d1833107ae 0xdbc3a085811e6a)) (q (w 0x259c3c1814b016a 0x3b0c35a86550e5a 0x111403a41a781c6 0x1c738845b0b02) (w 0x1d0432a86b5034e 0x259c0a580b506de 0x1dfa00dc01b13be 0x1efc3dc87c10092))) (q (q (w 0x1f7465c8cad1afa 0x3cd41fb844108de 0x3b0c26b85810452 0x277c39686550d6a) (w 0x2d41b787410036 0x1e0c07186270296 0x259a00dc9cd12ce 0x39c61540758c52)) (q (w 0x16bc10b88690b02 0x26444e0865b1302 0x268c1eb83310f06 0x2d403a87310e5e) (w 0x6c4b380e30296 0x1fe42db8d7280eb 0xa4c44c8436834f 0x2c3c00786cb0dfa)))) (q (q (q (w 0x1e2c1068aa5152e 0xdcc1ba800d1f2a 0x5340a385a112fa 0x2dbc5338afb0266) (w 0x284411a8331064e 0x24cc43588f310ca 0x288c4a7821d0ff2 0xf5c4c08b011112)) (q (w 0x20c05e414d9382 0x16dc552834f0622 0x2db44be8097041a 0x53407381850232) (w 0xcc453289c10e5e 0x292c46289ed046a 0x253c10e89cd10ca 0x260458088891446))) (q (q (w 0x52c4c880b50036 0xe7c4d183d701c6 0x622041c96700ea 0x1ec07384310302) (w 0x21a428e86bb0b02 0x87404185af09fe 0x2c8c4448a23129e 0x21944368b01141e)) (q (w 0x268c1eb89911302 0x38c0a58075073e 0x2d44e6801b12ce 0x1c8c6c087dc8037) (w 0x39d422f842500eb 0x2d41b787410ad2 0x1e0c07186270296 0x5b473a401b8036)))))) (q (q (q (q (q (w 0x20e05a836f0ad2 0x25e4f08c5b0d3d 0x6c0a6c68b13d5 0x6c04b85810d6a) (w 0xc6c24d40978f56 0x471416286a7067e 0x1bbc1d19031174e 0x148c3ba87d5010e)) (q (w 0x25a432a86b51d86 0x2d41b7809712c6 0x21e00d80e30296 0x1cb43a083f70749) (w 0x1f7204bc6b50caa 0x163c26d849b0e66 0x52c32a8ec30f8e 0x277c35d80e30c4e))) (q (q (w 0x60604389670b02 0x125c22087931749 0x2eb468341858e5a 0x17bc5638b6f1a26) (w 0x2ccc1a480dd06b2 0x1b844f684071dd2 0x3e34756846b0c52 0x1e6405a836f0eee)) (q (w 0x1cb479a8499012e 0x27ac12e830d0586 0x195435a83f7030a 0x21c00d87410302) (w 0x3b0c0a589670b02 0xf0a0ddc0e313be 0x8b401481dd0f36 0x14540068a5d005a)))) (q (q (q (w 0x8c47c687990376 0x6144f58777012e 0xfdc23189a30662 0x1d042c08f350b1e) (w 0x101c00d814b06de 0x259c04389ed016a 0x195439681810932 0x38c4ef8ec30d6a)) (q (w 0x2d41b789df1f36 0x1f545ce40878296 0x8d43cd8a6a812f 0x101c0a580e31322) (w 0xcc41f987d513da 0x259c1fb89a3016a 0x21c3a086bb0aea 0x20a0c0c01b13d6))) (q (q (w 0x6c4f5418582a2 0xd445458f608037 0x46ac0c483c50266 0x1ddc198822300f6) (w 0x1dc44e641bb8b9e 0x38c31382d90453 0x1d043af83a30302 0xd2c0a580b506de)) (q (w 0x8c600d86bb0e56 0x6ec114817f0935 0x27b404381810cb2 0x8c403d89fd0d16) (w 0x6c395875f0746 0x2d41b786bb0e82 0x439a0ddc34b0296 0x1ec0be8c4f08c6))))) (q (q (q (q (w 0x153c2e781d682fb 0x1c8c735849b0056 0x39d422f817f0536 0x5f40dd823508d6) (w 0x60404386590446 0xe8c118807b13fa 0x1d0400d872b0ebe 0xd2c0a580b506de)) (q (w 0x614235402b8d76 0x1cac3af83a30302 0x52c05a836f0e82 0x5f600d86bb0696) (w 0x8d43cd81850785 0x27b4203802b02fa 0x1d043af868b0746 0x1aec0a580e306de))) (q (q (w 0xd2c00d872b0302 0xae04380b50662 0x21e2c0856907d1 0x21c01587ad1345) (w 0x152400dc1810036 0x14e43988f350fb6 0x166c05a836f1f36 0x18c42ce86348057)) (q (w 0x262c4c282131b3e 0x1f6c00d83f10056 0x1a2c4f687311e6a 0x4cc38e8f9b0d76) (w 0x1c8c2a785ef0106 0x166c05a836f1cea 0x25b2015c74108be 0x262c4c389851c62)))) (q (q (q (w 0x153c2f7802b0a92 0x3e6c73a845f0e46 0x6c05a836f0a72 0x3cd43ed87410b36) (w 0x1aec34589ed0e62 0x1ddc1a0844a8057 0x123c378849b001a 0x3b0c413825d0e66)) (q (w 0x1aec345859b0caa 0x3cd43ed802b04a6 0x1dc405340878e62 0xac2358253010e) (w 0x3cd42cd801b0fb6 0x10740ff402b8e62 0xfb465840878136 0x43c0ce80871032))) (q (q (w 0x754046881881c7 0x41247af414b810e 0x283c473851d1dce 0x207440d88251526) (w 0x3d7a0bec4ff0b5e 0x2a4c46e851d1226 0x1544c788c7141e 0x3ec076817d02f2)) (q (w 0x16bc27f8213193e 0x2d409e86bb0d02 0x27ac4e689c10036 0x2fea0bec9a30056) (w 0x32240bfc6bb0b1e 0x5fc789418188b6 0x22ec4be41858d76 0x6040c2844f010a))))))) (q (q (w 0x253c11084f90c8e 0x270469f84cf0bde 0x273409e859b080e 0x1f744f680b50036) (w 0x268c01587311e6a 0x6064d1859b1322 0x61635d817f1ced 0x6043988b751e69)) (w 0x39d20bec9a302fa 0x117c05a836f00ea 0xc3406140758e82 0xc0cfe30df6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,220453289377796),(9,1261025489527685125),(12,130869946607432654112858150),(13,1892376),(14,129661980063560699528552469),(15,7674638256168252850309),(18,604182749218571704770613158036),(19,66800826099900788803485832),(20,98967322140813),(21,1139537713814995125),(23,41543324325933788479261859339272626310),(24,990910679572848773),(28,56826565848440230270574402809408725001),(30,1013430876934627488),(40,74356280566225577106915463),(41,51344007512733925101650884412827934764),(49,761165517469425716),(50,73753035326200004061274276),(58,77682782109707747811057832),(65,127008022790294),(66,123709890871453),(67,9408839372927153684625),(74,1216014784571498502),(75,9408979023553902657756),(81,15975159623998408925225),(82,127006949040225),(83,8412530502476195242009),(89,112710479126663),(90,1892406),(92,93694038664121072536961028),(101,1153049063056547993),(103,12544200348019135275027),(104,10330568516987066195975),(106,11400574282943886073892),(111,1139528917520195732),(112,100067639189659),(113,77077212170040840950014097),(114,119311373697110),(121,1823973793681547270),(127,9482761462708102701152),(130,972878685320454279),(131,4686035974915774218269),(132,7969822190145161584772),(138,7969714102104837243013),(142,1072087509819083444718221467677),(145,9002984002601855721605),(149,9371986446317868736724),(150,954862087519273109),(151,3837107434709196111889),(152,1071984270166769830),(159,8523156939666581282841),(161,12282175633),(162,3173083187703512612868),(164,26297272838396777641328665),(165,5172564151134810630853120736002193),(166,140203303567484),(169,8412152194057900466201),(176,10330901843836188139545),(178,999917878961954951),(181,76473081297118850762317849),(182,1040456322989613206),(183,1148557008636985518),(184,127006949040254),(190,1040450275541418036),(191,9371986446866953322664),(192,76775608026058168688844940),(194,628943363393004241810024349864),(201,74357498236005668710121607),(204,9445746396616359346380),(207,31133566480215799031472148),(209,77077138554231571340304516),(210,12544348973407935283220),(211,11400650846886062104605),(212,93393320049403090404974596),(214,1207024624592855044),(215,8302021240249244057760),(216,4706086071084070274140598082797721),(218,108211478896886720404004943),(219,240186059803931909357631078412),(223,31133566345106709893292054),(224,623995532835148849702751412388),(225,255044061059598031454329839623),(226,31133566376633007601950745),(228,1040449723772092584),(230,38388006895679902000087060),(231,38386973855493774584840214),(232,8052963448264860111160699103977497),(233,38388006895661207014055961),(236,123709487726724),(237,972878135564640404),(239,8265109688219318665312),(241,59485062437019035182344139724971720708),(243,68007870329103000978653317),(244,25691887514813037763829777),(245,1126023616599310493),(246,122060220833949),(247,490947339595644932),(248,1148538315999994006),(250,123709353992340),(251,7969961814929628725401),(264,10330613552982870097937),(279,314473646274736963223181254703),(283,257522056684467054420552785925),(285,92915712581717),(287,125909182357673),(288,115758373853242590039801861),(290,70126220955845870000005173),(294,604184865318429918686031954053),(295,51177813275109141998960365701242699780),(296,127008962437301),(297,1139533865390080096),(306,58492928527078490931552604244706271252),(308,89464348038143194538647559),(311,9445872500154973249752),(312,3837386685925652897799),(314,3763527650937265365017),(317,77379554481080115515359377),(319,70126147164364877029589126),(321,9224412494277612626098),(326,968375087236645017),(330,38387896273767753061204000),(332,89462466222551896017911816),(334,1153060607929024669),(341,70126147119324483850543273),(342,631423777459952433325743014045),(348,972895730905170073),(350,4648863265240792809516),(355,38386863039906499495460884),(356,8523156923722991312921),(357,139102651064503),(359,14020966716627682312237),(361,11363685274753373192237),(362,1387155418165714973),(371,4949482416688577880360226479358100),(372,127006948868228),(374,9039760381214232797353),(376,7708107968795103873711117114507296),(380,15237452002731508555814),(381,1648386740299874367),(383,77380550722358634616578204),(386,855785096552194183),(389,81923415285894),(391,58488547073515932024524565088693387292),(394,810742502202318983),(398,3320778767723590533169),(405,11879645328),(406,13208364209366676987945),(412,2743307479841811727777163596690126799502516244),(413,19042574141505591390339090),(417,314474553005990655443782287404),(422,7748194942241212775846932816257068),(423,1866130252360779871084523250941964),(428,837771247731761301),(429,4990047236500307431212312052547752),(432,1148557009576755388),(433,846777897163456660),(438,1265541735216627734),(444,76774980719650129333895310),(445,833265997897203765),(446,114859316620748507757060116),(447,1842040971165384750),(448,1148555360443424943),(449,1135034115060048053),(453,29319845686869884097708052),(458,8762941879926056204241544367308829),(461,7674777888098673107077),(467,9445881522749001269438),(469,11363757328498918924313),(470,139103321915561),(471,604184865318429920885592137896),(473,139102785028150),(474,1387155418434150425),(475,14906410433260621733920),(477,76774980719648480066453646),(478,609140252142259762632718696595),(479,1148557005549920437),(480,1441244249399459865),(481,1139528367697264668),(484,14906410393677397753885),(486,1044962114592858209),(488,1711436584052023325),(495,1022608598670229528097451335705),(498,2535603289261842429467073706270749),(501,139100905914525),(502,103915996954781),(507,1108013066178961561),(508,138551150149788),(509,77380661308244735987122336),(510,1777760),(517,4685968444562810036279),(518,9408979014756534509774),(519,9445881507353825239200),(521,55011880739633654970171446),(522,17114325164),(527,8458309563629885174702225714749481),(529,7748727257969816233773376708730962),(533,954831846989275161),(543,972890232742617221),(547,8449613206687674122437),(548,65894427121817113412665477),(563,9408879935014573588627),(564,5111771404985539376768787257065640),(565,1139528367697362984),(575,11806353090425982885913),(578,932333093527847048),(582,1607818055877165076),(585,224306412503116),(592,1585320401457225760),(598,9002997515050206601364),(599,1103486374659940518),(600,131406270963909),(604,972894629849669648),(606,309514329740872973494287368224),(607,1035950524204638342),(608,227807264501402406704572997652),(609,1139536613564719249),(611,11843381705806361255968),(613,1108009217821393103),(615,279245718563242001),(620,972894631594852500),(629,85772108210197),(632,1135023664531251253),(634,68913383840948738905677849),(635,8458299659199629899992081759641641),(640,77077212138522240829595798),(643,1540282755445891091),(644,11363649242107861958661),(651,1044962121572974728),(657,140203236565199),(663,990910679573102740),(666,1139527816062607517),(667,9261364524272049627284),(670,51512574883901990418802218112551149618),(675,139103322202327),(680,999917878962077846),(683,140202229817479),(685,1108013066178977973),(691,123709488152729),(702,8560302674479888539801),(707,1531276106215890964),(708,140200014946457),(709,124826092304153396034289690),(715,1531277205459083284),(716,11843201538727830822919),(717,127008090005673),(733,69823620516520045720420521),(736,4685896366076239069216),(737,9002970478057132163219),(740,80274080735364),(748,8302034751047588905117),(749,139103322169501),(753,1540284404982276118),(754,51180470761051022679028470000407453737),(755,1135030266232471708),(758,4685936917164583174191),(767,3542202753600629358668),(768,31133160660864922755940356),(769,31434358922440823179313160),(773,9799082121),(779,544758907139022293575323156613),(780,14698602649),(782,9445881502405955821775),(786,3468379716618840866835),(790,12986944728738600443921),(809,11437373169107428777991),(813,9298122900028573261874),(814,257522056684620191652699734036),(816,1400672816600842272),(818,1148552060969165016),(819,3984960646211910934569),(820,127008962683044),(822,9445872513899338244253),(823,1139536614907355324),(824,140203303641303),(825,125908377272518),(826,139103322153144),(829,1062977070777794724),(831,257506036793998641153001570321),(835,314473646090265010089291603993),(837,140204712984792),(839,140751985369257),(840,108210667240147478122979360),(842,11474370266987869290534),(844,1108013066782941337),(851,140204712763580),(853,8523422683936004055175),(857,1396198906136027189),(859,127008962699430),(860,12987070831176628543513),(862,1153056759034060953),(863,1040455773166313638),(872,7305658333200229924999),(873,11342520344),(874,120960709206212),(875,26296350433634148407287833),(876,127008694296791),(878,9445872513898264248477),(884,1108013065977659545),(890,1265580220942229536),(891,5152301558848911588035202412298375),(900,1927607717301207090),(921,1139538264443338957),(931,562982392705581078),(935,72241877993127773732380808),(937,2190757759251544510709586683265044),(941,1153056759906500777),(944,140753999012065),(945,140753059381432),(950,15503892664),(953,240188478467435059386320781341),(956,9335092958719466872979),(959,2787928028211416341860434942110181431255941262),(960,1148541614534615221),(966,33249260523574189116170278),(968,16980435040),(970,92919471218838),(973,3578947602616963858461),(975,1153060607123234868),(976,139103322169528),(978,1031424932129742981),(979,70126220901799925692489781),(980,38388006895679902000275484),(985,945824577910272770929064509484),(987,140753059094681),(990,77682892848727232232439986),(993,12416393268),(995,140752992379096),(997,9445881522749001294014),(999,1153061708313116862),(1000,1441220602986995729),(1007,4686035995257209282592),(1009,216055242866692),(1010,1031448024491663508),(1012,11437445226701668032534),(1013,30829748429675369062522886),(1014,222652312633348),(1015,224851335888900),(1016,7748447747163028619411),(1017,29319661129369800717606937),(1019,9076626847211916353587),(1020,3547445),(1021,92919471218836),(1022,13134545706772720951337),(1024,9445872500154973225117),(1025,1878069769794920477),(1027,3318029),(1028,2988723844902211919876),(1029,3318031),(1030,3547409),(1031,14906410433261091520544),(1032,1751934893556162604),(1033,216057927548972),(1034,7674566190327542120583),(1035,1013431976714248337),(1036,1148517422460141725),(1039,3449113),(1041,3514649),(1042,3547417),(1043,1044961022799421573),(1044,3219739),(1047,3318043),(1051,4575283464424686755886),(1052,3547421),(1054,77078245408419438575182007),(1055,2140043011473245519876),(1057,3763487110844574400551),(1058,3209972179399069605907),(1061,3449129),(1062,3481897),(1063,3547433),(1065,126035017979635242799349786),(1066,217707194990636),(1067,28412966809682178847457300),(1068,222105241501740),(1069,224854020571180),(1070,2140043014223769698320),(1073,216060075294796),(1075,7969822190145430036613),(1085,3547447),(1086,123622995624112820179902484),(1087,222657145061452),(1088,1148557009174143191),(1089,4612235513110284541984),(1090,103366375415941),(1095,3547457),(1096,8117540287059636404358),(1097,15053115173532311601228),(1099,126034501659974902867107860),(1100,3318085),(1101,3099395315889445421062),(1103,122113314269295202969944089),(1104,3318087),(1105,1441220603255398417),(1106,3763487110841554223108),(1107,1878068121400131634),(1110,6896328780477671077391603794493444),(1111,1032479776197330570708345331732),(1113,972895731106373767),(1114,38387896273747409478328345),(1115,114852565098906733662429217),(1118,17181253785),(1120,1720444885033271351),(1124,135255501217976),(1125,139103053717710),(1126,9445746394417000456352),(1128,881506403671502825724102123540),(1131,4827787959666002072814074915397640),(1132,126034354072493372836585513),(1133,1040452474497532052),(1136,972894630655205523),(1137,26296424243129542303227924),(1141,11807303344999421444116),(1144,14056905430107952029764),(1145,3481957),(1148,7969822190145161576581),(1150,3449191),(1151,17114603665),(1152,16980435169),(1154,77380587606841232384024780),(1155,1139529467276009619),(1157,59153161086265785941850845480564891684),(1159,604183654732200676539210301577),(1162,1108011416911544489),(1163,9335025395925070815366),(1164,959367885968556165),(1167,4686035996358532849689),(1168,1139536614907355284),(1169,1139537714687090857),(1170,140202833862860),(1171,9445881522747256512685),(1173,15385147558008749203476),(1174,77380587633871626778149068),(1175,574473397201542190603923783812),(1178,3137857),(1179,139103322153108),(1187,9408938482909912047762),(1192,140200014921881),(1193,15200689127221835259936),(1195,8191286718314249896081),(1202,12819341489),(1207,7707872789508555420658668837789821),(1215,37782363340203724858834988),(1216,11363649245956488470569),(1217,4686035998007800537158),(1226,9482765989951055503517),(1227,267426182052009764086845087780),(1229,2287643989510319243286),(1230,1139531116745236676),(1232,93997782959210404992327709),(1234,4685909891720541560857),(1235,26296350433634148407255060),(1237,1139528367697477686),(1238,232759023736076107084845989908),(1243,950363987329343654),(1249,999887088206897294),(1250,84628386433217748785111057),(1256,232759023736076107085114449942),(1268,18135842811238431282331656),(1271,37782510954693660795731988),(1273,9076653869361651949718),(1274,6936804533563372576901),(1275,1720444885033271358),(1276,1540282755446382614),(1280,31435871731111196889522201),(1281,10268852361),(1282,3416421),(1283,1153045214095073440),(1285,11363577188362450542617),(1286,968378385771675814),(1287,3383639),(1288,3383607),(1289,1265545583842869270),(1290,25691961310803128658108438),(1291,3416445),(1292,37782916796576829731733536),(1293,37783433323428041827393568),(1294,9335025395928627650713),(1295,131401304367238),(1296,122610379243724),(1297,1441205211099373585),(1298,9445746397716005167311),(1299,8782592869688267422987617470513177),(1300,1153061708313116883),(1301,1265563178176782358),(1302,6641530511650326749316),(1305,1153045214564884685),(1308,117108525670534),(1310,9445872497405791477908),(1311,1396149973036736534),(1312,140204713017564),(1313,77380661308242536427020448),(1315,9408839395470833500310),(1316,1148536666665402521),(1317,3383679),(1318,38388006895682650913603639),(1319,38388006882168002063015965),(1320,42540427933790799723709891247849513001),(1321,10268893316),(1322,123709488226454),(1323,10330559503190271901704),(1325,972894631594729605),(1327,1441221702901375008),(1328,8302007711855222661255),(1330,14563311640),(1331,9003002016997009727636),(1332,8117540287063797440665),(1333,139102516355100),(1334,2531613),(1336,84628386433217747979804692),(1337,314470321470442572765213671500),(1341,38387453493361538668937248),(1342,1153056760108163285),(1343,1031445275242807449),(1344,10330361346456203501573),(1346,3449141),(1347,119307280056406),(1348,10330415394599735599109),(1350,3689754181594427990053),(1352,1148519072331612310),(1353,3416405),(1355,1441176622521909277),(1356,9003074083391570215081),(1357,29319919527919614859411478),(1358,29319919527919614859722784),(1360,3514721),(1361,3579091739246187642912),(1362,30528955852337957577236509),(1363,1040450275608510614),(1364,1139545960756215992),(1365,3449173),(1366,1866192158128120523177374324523020),(1367,123709488251063),(1368,2287666511357753401369),(1370,1099002018432434381),(1371,14631444625),(1373,122060287959175),(1374,38388006922700398239588400),(1375,140751985352873),(1376,15237402456538739040278),(1377,7785350257353310781588),(1378,4685720720192743718944),(1381,1153055659522449561),(1382,1112492474403037332),(1384,1860020734655873062),(1385,11363577185613537116185),(1386,16576921686),(1388,6287802019076571733857219320627204),(1389,3514653),(1390,84122639433780),(1391,3320765255823988736044),(1392,140751985369269),(1393,9002857885867424587923),(1394,959370087072440467),(1395,117110136283270),(1396,14429888681),(1397,118210855846020),(1398,9076626847213796114495),(1399,1148552060969165015),(1400,37782510923154717495468049),(1402,114861087508177387602452557),(1403,1842001386330562566),(1404,1031448573777354916),(1405,121510330744989),(1406,9482761484153076244684),(1407,105015844151461),(1408,3416373),(1409,1153060607593439420),(1410,117110270566547),(1412,140753863360536),(1413,25692699239112873404039188),(1414,3800421137435417001991),(1415,222105577119788),(1416,257522057164249056065618214932),(1418,1108004270019068039),(1419,972894631258988691),(1420,140202431127709),(1421,8560302679978654859400),(1423,2213848007116409045024),(1424,70125962651884296510505096),(1425,3514709),(1427,1153056760107802793),(1428,1044953874766004359),(1430,3383655),(1431,1720444883154198590),(1432,65289927187904617560219783),(1434,1139532215585702045),(1435,15384967400829514850324),(1436,1148552060499304632),(1437,9445881507353825247265),(1438,12618036868861837647879),(1440,8302034753247350333585),(1441,9663946777),(1442,65289336892081614739415176),(1443,703187724824897537175839735820),(1444,7932928714644005372054),(1445,100615582834820),(1446,4686035991410394767380),(1447,2213825479221123923976),(1448,26296424243129542303285273),(1449,127007754363015),(1450,3121461),(1453,1391681012522254396),(1454,37783433282875301464145940),(1456,37783433282875301464260644),(1457,74357940935342691024781490),(1458,38388006895682650913603616),(1459,972894631258988692),(1460,841892317581220102634742194196),(1461,1441220603792457760),(1462,117108257235078),(1464,972894629849669777),(1467,1441220603456757785),(1469,76472897014360891016536245),(1470,1396185707164614694),(1471,707149264137011332),(1472,86321931657350),(1473,628943666177933535169052573894),(1474,4686035995257343541280),(1476,4686022485557973057568),(1477,38387896273771601955577894),(1478,31133308234798268361678855),(1480,4685936918815998140441),(1481,117112150016204),(1484,3449175),(1485,1724930340168548422),(1486,77380661434359821083853020),(1487,38387896201690914952200230),(1489,2140029502323630850052),(1490,76171329691790631067287748),(1491,139100905971886),(1492,3320765255821304053764),(1493,37783433305411993916112928),(1494,85771571437601),(1497,4685743240939995168800),(1498,100617461989524),(1499,1148541614467727558),(1500,139102919516317),(1501,1589804757013643302),(1502,130857387704518),(1503,1441221703438303264),(1504,314473646274736963220564008998),(1505,1396149973036736550),(1506,983009019209883096316450643986),(1507,102770058275970783923052564),(1508,38387896215219308503482400),(1509,9002839869818506739859),(1510,74357940746170613403664532),(1511,10330559516384881221654),(1512,99516339626118),(1513,140202162692279),(1515,74357239914028594649202823),(1516,3514711),(1519,10921215611965601529864),(1520,4685968444013389733913),(1522,13023815693936053395461),(1523,38388006886672702141603886),(1524,1396185707164639270),(1525,12544222866021097578525),(1526,1157559807160803478),(1527,3579091739246321958944),(1528,7859141737249454276765),(1530,1148557008301646014),(1532,563017030140674077),(1534,123709488275639),(1535,2287666510258040471572),(1536,70126184012817578937352326),(1537,9445881522749001547966),(1538,140753999036629),(1539,1777748),(1540,563000536660877337),(1541,833265998501306502),(1542,140204578291884),(1543,4612235516959716245536),(1544,28412966863738020437475350),(1546,10330415389651463372805),(1547,1108005919353659542),(1548,1261090910939324436),(1549,2007092),(1550,828750302635262036),(1551,12416524340),(1552,604184864986343509704958189725),(1554,114860497212360430753120276),(1555,218254266122244),(1556,4612100396326377136148),(1557,972878685320454292),(1558,2629913),(1559,1531274456545517588),(1560,15053106167432971141196),(1562,127008962543780),(1563,4611965271844411719712),(1565,9002857885867559002276),(1566,140204511600823),(1567,10330424401798990340103),(1568,1040433780048076967),(1569,1441184868859060241),(1571,2089298656513848450872936084185092),(1572,563003285439946777),(1573,68916667739741308687400985),(1574,140202699579596),(1576,217709342736460),(1577,4612172457767900258321),(1578,1711436584052219964),(1579,15385147558010427047996),(1580,3210116305033915244569),(1582,17249067132),(1583,17248010364),(1585,8302034751047588880529),(1587,3320801285721727492102),(1588,9002984002601855000597),(1589,9002839869819446468756),(1590,11363577184513824161817),(1591,103366375415972),(1592,38387232159456451411697686),(1594,104465887043734),(1595,9335097462319832473764),(1596,1720444882952634419),(1597,139654017458350),(1598,18740379517029239962648584),(1599,26297272838395678129823769),(1600,1265558230038773780),(1601,140202833838240),(1602,213856219611140),(1603,8377244302933689243461209767206937),(1605,100061396803607),(1607,1261030437329993745),(1609,4611965271844411670550),(1610,140204712845495),(1611,26297162157928486757777430),(1612,38387453520386983515840553),(1613,1400672812104073236),(1614,1148555359906676919),(1615,27808430166941764950343700),(1616,1148553160883396798),(1618,1824004580007124998),(1619,76775866388575340004491462),(1621,8117540287063797563573),(1622,8523413684433464918150),(1623,126035128835757662777286697),(1625,38387896201690915220488221),(1626,228702579818528),(1627,15790975927630359339028),(1628,127008962560166),(1629,1013428677709635717),(1630,9076770979995400183955),(1631,118209782145156),(1632,9445881521099733999806),(1633,135255299989688),(1634,257522661627167870578587910151),(1635,574473698252265855907775185030),(1636,42540407589477549259031706479166587036),(1638,38387490413869084560539692),(1639,120960574963908),(1640,767611684168060962188527058950),(1643,886396201694690895436865437737),(1644,7969822193993922060423),(1646,9445746394417134698656),(1647,127008962707640),(1649,1135042911153168597),(1651,846777897163235461),(1652,819750800968704151),(1653,9076843046387410083975),(1654,8301863581822666064019),(1655,1022420481855627428),(1656,1148541614803320989),(1657,1022418282630906004),(1658,8302021240249378193558),(1659,123707340300424),(1660,936845490053595281),(1661,1711436586065502237),(1662,138551150108828),(1663,8449437547608159715461),(1664,9076874545743393079471),(1665,76171329678278181441274025),(1666,9076626847213997645974),(1667,4685968442362444513312),(1668,93997672215712058747043860),(1669,13208364209916567396390),(1672,9408852906269715611798),(1673,9664077865),(1674,93394131737687874263891990),(1675,1108019663852732585),(1677,1711437685778513980),(1678,1071978770998018193),(1679,125908376912020),(1680,959375034069352613),(1681,6494006103054195196039),(1682,1540298698364862486),(1683,954848893111279751),(1684,104465887043719),(1685,886471457437845056170932953120),(1686,76171329691790631067328708),(1688,604184865318429917036764512392),(1689,14906410393677867614240),(1690,1720444885033402430),(1691,9002835366219214913669),(1692,9445881518899099713708),(1693,9002984002601855688837),(1694,5192888661883874720889247201091775),(1696,1769943792292634630),(1697,1720444882952609847),(1698,9002857885867424759941),(1699,563017030140936221),(1700,3136320334185749331972),(1701,3579051193653321211926),(1702,3579051193653321211912),(1703,31133566403653505653219348),(1704,15385147558008749203492),(1705,1787959290313760772),(1707,1711436584522055740),(1708,886471457400942560273295024160),(1709,1837521980522930254),(1711,118209647976595),(1713,103064911087296948547690516),(1714,309514329408786528776199782420),(1715,38388006895683750760792096),(1716,4685909893919564873760),(1717,93695551441256352915464217),(1718,1396149973036507155),(1719,1531277205727518788),(1720,12987079838376621940768),(1722,70126220951342823417462991),(1724,314466089898014508338383159316),(1725,1076479072627450006),(1727,118207634522244),(1729,1013431426489106636),(1730,108202698242201285109932073),(1731,7969930302377627287687),(1732,8322211925),(1733,11363757328497979400217),(1734,1148536666665402575),(1735,1139529467276443853),(1736,8117540287063797440645),(1737,122609976590540),(1741,792298249385440222263447298054),(1742,7674638256169058181253),(1744,12987070831176964505632),(1745,972895730905170070),(1746,208915598639163),(1751,405368501919383568),(1753,127557778710681),(1754,14094708658021262041135),(1755,127008492937429),(1756,9076811514592278274198),(1757,119861197504711),(1758,122060220833942),(1759,1108007568553975958),(1760,1153061709319749815),(1761,1711436584051941421),(1762,1711436584253612092),(1763,1153060606586691772),(1764,10330559509787811454981),(1765,841829755485587614731245502468),(1766,1396172513025081391),(1767,1135029716073300092),(1770,2515249074903823188992562502352900),(1771,1139536064413335652),(1772,990910679572979859),(1773,1589824000480419869),(1774,881516070503235683983752314957),(1775,130857387729111),(1776,5192923331761572781402765901078738),(1777,115465402853049207104331808),(1778,1441221708136013856),(1782,810733705035423879),(1784,11400231966485950660616),(1785,959366236432646278),(1786,10367538570177045381128),(1787,257506036793989633953746812936),(1788,115465402853036562720612384),(1789,115154243070420634778779670),(1790,29319919527919614859599897),(1791,77380661420849021262217422),(1792,74357940935338842264133787),(1793,5111771402567281864138860839272596),(1794,4021840617514677665836),(1795,3062407236757427003399),(1796,1044953874093973513),(1797,1108004270019092615),(1798,9003002018649833971859),(1799,222105241526313),(1800,279245718563225617),(1802,6936836651420926546700975831457798),(1803,13245230645675735433224),(1804,4990076945549871644891738849583251),(1805,9076798001594171441305),(1806,999917328870596761),(1808,122060220833990),(1810,2941239),(1811,1616826354777866278),(1812,1824027674583752780),(1813,1783495277937418316),(1814,4685896367176019271718),(1815,1148538315999994054),(1817,257522057164172478927826354196),(1818,120960709206164),(1819,1135033014474604692),(1820,76473118411319672397537488),(1821,31133566412661804285370376),(1822,633902377437149884406499500192),(1823,6235463415509908250663),(1824,140204713017532),(1825,12544240884268098854917),(1826,12987070831177568526368),(1827,12987070831176427241489),(1828,1585335794821480477),(1829,29319919473846178935898120),(1830,9297978721614351212598),(1832,4685743240939995267094),(1833,77682892794679637919309990),(1834,118211795656837),(1835,1044953874564259973),(1836,68010268689594547740868765),(1837,67103352950439494349406353),(1838,1108004270019068111),(1839,4612140932570307436576),(1840,1040453574142926998),(1842,1040457422433755271),(1843,8560329700476370165895),(1844,70125741290960360200872072),(1845,70126110225840184721735812),(1846,1148548762434330850),(1847,1044953874766020741),(1848,609136625549358428175966994566),(1849,9076784491345179459782),(1850,1040455773166420136),(1851,70126110225840185393381574),(1852,981902380739747991),(1853,1040450275608510599),(1854,1720444885033271343),(1855,7969822201690503454853),(1856,9445881522748464226476),(1857,122060556394709),(1859,139103321907353),(1860,1819515276245696551),(1861,7674638256168252833927),(1862,38386530966984125631897622),(1863,1108009217821393049),(1864,609131788111892360949530787975),(1865,9297915671219567656989),(1866,9445881518899636977883),(1867,11806488217656794357777),(1869,13023838211936069525533),(1870,135255299915960),(1872,972878684850626695),(1874,66796730625444760787353622),(1876,3689691126247949647876),(1878,139654017433791),(1879,1071984270166999137),(1880,100617260753049),(1881,129757876101316),(1882,6457112614906776092808),(1884,12282159236),(1885,9076770979996407218326),(1886,1040457420420489353),(1888,609136019573626447386241253544),(1889,130857387728993),(1890,93394205601235258371964972),(1892,127008023118020),(1893,125908847091925),(1894,1108019664322748600),(1895,15369691320),(1896,140204712902846),(1897,9003042553245705347282),(1898,1031448024491663570),(1899,1035925232349929606),(1901,8449437547608159789189),(1902,74357940935342691024519315),(1903,29319919527921814218211350),(1904,4612122917624860639254),(1906,14020966716625668907040),(1907,12617964804669589348377),(1909,1387141674270367764),(1910,9003002018649834406021),(1911,990910679573217413),(1912,38388006873147058442969113),(1914,7969961814928219381896),(1915,73751743860435318383739014),(1917,1261061223655587860),(1918,12544222866020157857817),(1920,119860794851527),(1921,77077581330138582339649705),(1922,990910679572783237),(1923,8302034753247350358161),(1924,1148545463832297679),(1925,140202162692249),(1927,1031443076219551892),(1928,1387155418031472669),(1931,28412966877236173258014740),(1933,31433842382079911780335633),(1934,125909182669013),(1936,10367642179909597126688),(1937,28412966877248819520938009),(1938,140204712927407),(1939,2924853),(1940,9076770979996205965462),(1942,6937277361702058558327147574140953),(1943,36875853429412795251048468),(1946,140753864810712),(1947,11843246591219194896409),(1948,9002984002601856114836),(1949,2287666511357552099350),(1950,1153061708849963198),(1951,1441205211233591313),(1952,127008023093384),(1953,140753999012056),(1954,1720444884832075831),(1956,140754468790488),(1957,7969822190145430036631),(1958,141304157626592),(1959,7969952807730374058117),(1960,8560302679978654875781),(1961,14430150791),(1963,950360688592978068),(1964,9076770979996205637767),(1967,12987070831176964505625),(1968,1396185707164639254),(1969,4686035998007800291353),(1970,4611965274043569143830),(1971,1616862088905768998),(1972,1720444884026638391),(1973,139102651064525),(1974,9002997515050206584980),(1975,118761685901447),(1976,1441185969645789209),(1977,15101255815),(1978,609138741132487128346504085672),(1979,140204243198177),(1980,8560262142083107987589),(1981,125908578394281),(1982,16913375373),(1983,38388006895679899986894865),(1984,1031443076219043987),(1985,1724948479425716256),(1986,1261023840260243476),(1987,12544348973408069525572),(1989,11806488217657130016797),(1990,5071211541165059901782640270147739),(1991,11437553330685045284889),(1992,138554371571901),(1993,1099005317168431273),(1994,1711436585126035509),(1997,1040457422433861800),(1999,62871706577752443885592712),(2003,1441205211233746973),(2006,9076798003793396162710),(2008,125908376821907),(2010,7969822202790015082631),(2011,1148518522240155798),(2012,140204712853688),(2014,9335065929974743187652),(2017,8302007711856162185364),(2018,1950163645703176214),(2020,15369429145),(2021,8449437548707872800916),(2023,1441185969176182829),(2027,11806479210458009477145),(2028,7969952820925654245509),(2032,6287802009404685512048074960191492),(2033,139654017433777),(2034,10470006845),(2038,1837528577726980174),(2042,38388006954232195318456352),(2044,15385147560759206117436),(2045,959366236768223379),(2046,15101280465),(2049,1139532205316579349),(2050,2793783),(2051,517280375533267470266346813816649917022214),(2052,6789122479188201341073),(2053,15385147558008279416877),(2066,828762948495548566),(2067,959382181498790021),(2069,9002961468658854166676),(2073,125908511531156),(2074,1400689311288770615),(2075,1148552060499321016),(2076,1148552060969164984),(2077,14093884498193632993367),(2079,8744801644812892143752),(2080,604184865318429940678680674440),(2083,1099005866924236969),(2087,6789217066326187810969),(2088,1391682107537268774),(2089,2941237),(2095,1945624866401779772),(2098,118207768879236),(2100,103669263303120226372460564),(2103,1148555359436914863),(2107,999917878961823879),(2109,38386900045993434027507756),(2110,123709689569425),(2111,140204712927415),(2114,126452360929359),(2115,8560262144832021004421),(2116,30829305680793252013326340),(2117,134154915602601),(2118,25691961333321128002977817),(2122,999903581216817175),(2124,1475820599486753849348),(2126,140204713033950),(2134,1022632168259496368033604354070),(2136,999917878961954963),(2137,11363649242107862130708),(2140,954848886466486293),(2141,5755956176875372060692),(2143,9076622342514455814294),(2144,103915929854108),(2146,1783478785128718412),(2149,120960574496901),(2150,8117540287063663362181),(2151,11437373172956055117849),(2155,11437445230550093045801),(2156,38387195256953955764576297),(2158,103367843486942513972305945),(2162,4685909891719534927894),(2164,1035945575865442455),(2166,10773132750418941878293),(2167,224854221955118),(2170,31131795439656287464644612),(2171,38386973868998523199995908),(2174,1112492474403037348),(2182,38387195184879868917915677),(2184,1396149973305188390),(2185,107598235323386772274356229),(2186,13134568225872583925796),(2187,14020088513050138288205),(2190,9076653868811761819798),(2193,222109872152620),(2194,15385147574503235821645),(2197,13208422760010325221414),(2200,7748456756011550802067),(2204,70126110225840185325715588),(2209,115465033918169381509677135),(2211,1711436586065633325),(2213,1013411083510292628),(2216,11363649242107258052628),(2221,1387164214124453908),(2224,631424986976103888759909777558),(2227,1387137825308483604),(2230,9408695262138332397718),(2236,855785096552456327),(2241,139103322218702),(2253,756690507694317608),(2254,100615448477828),(2258,702640708921819161),(2262,77380587521269540660560032),(2266,88520953921552),(2269,83568588398613),(2271,1031427681043259561),(2272,12819292332),(2273,99516071190662),(2280,1387164214124494893),(2284,85768417288277),(2289,8301863596116787011719),(2293,7748194936498224836865985079623724),(2294,1860056473280561207),(2296,140752589357225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a460583070185 0x10c04081810262 0x3b2424481850976 0xd6c31e863f1ea2) (w 0x153c03a8aef0db2 0x39d422f80830e46 0x2d41b7802b02fa 0x3cd42cd801b02d2)) (q (w 0x1d0439886bb0ebe 0x183c6db402b9346 0x30e0d7849a80eb 0x5f655a863d0c7e) (w 0x12424486430775 0x118c02680450502 0x6065bb8942809b 0x223c4be83dd0781))) (q (q (w 0x1d9c27c8f45127e 0x1d9c8f6881a830b 0x5cc09e89cc835f 0x81402a81af0377) (w 0x1b840c286470912 0x39c092804d0262 0x118c24d85c50a62 0x1d40be8ab506de)) (q (w 0x27ac33289ed0b36 0x1aec79a802b1202 0x2d400d89a30e62 0x346c18dd8809b) (w 0x296c3988ab5009a 0xa12026c9a30056 0x27e09884e3013e 0x1d9c4be83dd1169)))) (q (q (q (w 0x175404f86e102fb 0x340408dd90c72 0x6c0b480b506de 0x24044f58f350b36) (w 0x1224398866513da 0x20622d86bb09da 0x27e37085d502f9 0x191c07382050375)) (q (w 0x137c0d7809f0a62 0x20402281310dc2 0x13b422d848900aa 0x27ac00d8a5b009a) (w 0x1cc433289ed1202 0xac03a80b50d76 0x37cc46d404d9346 0x1c8c35d87410326))) (q (q (w 0x116c24d40758a1e 0x64c03a8cad0ba2 0x134391850d1ffa 0x166c05a836f0e82) (w 0x13601586bb1346 0x1f043df8a1f0401 0x395c3ee822b1cda 0x116c224849b0bba)) (q (w 0xdbc0068cad02ce 0x166c00d8169016a 0x1c8c39886bb1e6a 0x14a4287850b0a1a) (w 0x118c675848680eb 0x25dc1ee8ef08103 0x20403a409f93d6 0x1d0435d87230a4e))))) (q (q (q (q (w 0x5f6573853280eb 0x2ac0628d131289 0x237421686370622 0x7cc56088d7110e) (w 0x27b43e983ff03c2 0x6c05a874121ca 0x1aec2cd8c4b0266 0x275c00d82130036)) (q (w 0x16442c9869b1ff6 0xd0424d8edd0b1a 0x11042378473001a 0x117c231817d0876) (w 0x1d04398844f08b6 0x2ae03a8a5b0b42 0x29c4c4815b0105 0x2384220859b0036))) (q (q (w 0x61620381ce82fb 0x188c8378ce90261 0x466c4c941af8dda 0x75e7f289ea8377) (w 0x2b0440f80131149 0x221c44585990bea 0x3240eb842917de 0x10ba0f9c213027a)) (q (w 0x317a114c9911c1e 0x228422b8d250f16 0x239c31885f50452 0x209450b8a0f111a) (w 0x4c40e881b1046 0x84c0c286810002 0x605a801b027a 0x20942fa8a170729)))) (q (q (q (w 0x3444be8dfd103a 0x84c0c28c5f1c0e 0x1fb405a801b027a 0x4e00d82130452) (w 0x2a840bc8e090c6d 0x8a6445888d103e 0x100400080131321 0x7cc11481d7016a)) (q (w 0x6bc24d85830b9a 0x84c0c289ed0faa 0x1cc435d8f350d02 0x238421d80c90b42) (w 0x166c0058cad0e3a 0x2d41b7801b027a 0x4e1ef89528003 0xa142e182bf1a41))) (q (q (w 0x1bb47018131038e 0x84c00989ed0faa 0x43f88f6d0936 0x44c21d89d702fa) (w 0x2d41b7800b11c2 0x1aec79a859b0036 0x2ac03a85a10e62 0x1f4c7e288e68003)) (q (w 0x122427284d50c6e 0x1c74098825f008a 0x1982064cf090dda 0xffc244837709ca) (w 0x4c43e9825f008a 0x1394330837482fb 0x1a743de8193065e 0x1b44590418584be)))))) (q (q (q (q (q (w 0x239c412817900aa 0x8ac02081fa8327 0x18dc2728e670912 0x164c0be81850326) (w 0x126c2e6858d0b22 0x27b406481691e72 0x168400d813d0026 0x1d0405a86bb1e6a)) (q (w 0x12cc03384fa82fb 0x25f20c2c481090e 0x209477d89911b36 0x1224272863711ce) (w 0x126c0be85cd0086 0x3240c2843b0a56 0x8a44f6800d0066 0x6c05a813d0026))) (q (q (w 0x296c2d087310b36 0x1aec3a080ab00ea 0x268c015804d0002 0x26247ac8e528027) (w 0x1f540068383014e 0x1aec79a859b0036 0x32652d87410e62 0x1634098874f0a2d)) (q (w 0x20c6db8f590086 0x5fc0538989001a 0x296c2cd801b0192 0x4a041c6bb0e82) (w 0x1d400d80830426 0xac02680010156 0x602689d71346 0x6a009c4430c2d)))) (q (q (q (w 0x16dc62f40758426 0xf7c473863712fa 0x49477d881b104a 0x6c05a813d01ce) (w 0x143425886a28107 0x2ae298852f0e46 0x20e00d8083014d 0x27b431b87d51d25)) (q (w 0x206c41283df11ce 0x32600d80b514e2 0x25b40648e0b1311 0xd7c09286690106) (w 0x166c27280ab01ce 0x1d4398875f1e6a 0x80203ac6bb0e82 0x2f844f687bf0f82))) (q (q (w 0x6c05a8991014e 0x4c411586e10b36 0x10c0208045024a 0x19cc733848911b6) (w 0x3cd400d816900ea 0x344eb87310d76 0x1aec3af80131bb2 0xdbc2cd87410e62)) (q (w 0x376400982e9016a 0x1d7c015804d0002 0x2d41b787410d76 0x64d1859b0e62) (w 0x40aa009c2eb1a71 0xae6c881270062 0x31405f82dd0125 0x6c04f80b48063))))) (q (q (q (q (w 0x136113827a8083 0x19203ac4d10bfd 0x2e8a032c6b50caa 0x297c6b68c3f1b92) (w 0x223c43d88251bca 0xff40004083880e 0x27e2df907a8127 0x29e2f885a71dbd)) (q (w 0x25d4203876717f1 0x301c00040ab939e 0x5f62b489cc8193 0x5fe06480010006) (w 0x2e2000c17d0001 0x1bd443f8a11161e 0x3cb431b849f1036 0x230c46788e70a3a))) (q (q (w 0x3ec2fa8991144e 0x3b8464f8dfd027e 0x4f427f89a50e8e 0x84c05a85af0d02) (w 0x3240bf89eb0036 0x22b2000c0010126 0x11fa049c0ed01f6 0x3bea05cc859080a)) (q (w 0x15a44dc40c9826a 0x2cd41e1417d8aea 0x42341e283d50d4e 0x1d047688b9d07fe) (w 0x2d400083310036 0x1e8a0bfc7d50e56 0x1f5439586a71442 0x376c31841858eea)))) (q (q (q (w 0x6141f583c30b62 0x1bbc376817f0bde 0x5fe00d82130002 0x42341e286230309) (w 0x5fc601909d07fe 0x2d419887410426 0x5fe3ea801b0002 0x5ac0be85750ad2)) (q (w 0x6c0b480010696 0x5ac072419393da 0x6c0b480010696 0x3942b281de81cb) (w 0x64e3c186810326 0x2b4c4328a4b1ed1 0x329c2388c35045a 0x1eac0be80b50e82))) (q (q (w 0x137c2f786e10326 0x19540b580e51d86 0x6c0b485690d76 0x7fa0d7c0010696) (w 0x21b4411820302c2 0xc3461a822d15a6 0x329c37d8ead08e2 0x1d0424d87771f1a)) (q (w 0x15d439580b506de 0x64c3d5816b02fa 0x195439980e51d86 0x5a42b481af0d76) (w 0x586000834b0036 0x2f0c1ba83ff2129 0x1bfc1a641c78662 0x35bc29285210b5a))))))) (q (q (q (q (q (q (w 0x21cc43d8a93127e 0x10c41628e01038e 0xb441168c3518ee 0x97c8288a0b18da) (w 0x116c27086f11972 0x1b840d78161098a 0xcc43a086551d86 0x5f407e85750e56)) (q (w 0x3940b580b50326 0x6c0b485690d76 0x21520b0c0010696 0x4e46a99099062e) (w 0x2efc1e3817b026a 0x142416882131df6 0x221c5058c6d2166 0x21e45088b011046))) (q (q (w 0x3f405a833110e6 0x41a5816b1392 0x9920d7c01b02d2 0x2a4c40f8aa11ab6) (w 0x2224445888d0bf2 0xbbc17b8bbf1a0e 0x35b409c90890fde 0x84c2038f6116fa)) (q (w 0xcc434090b30a12 0x5ac4e480b501fa 0x6c0b480010696 0x36d414887ea838f) (w 0xf1c5df817b07a6 0x84c2038b7d0852 0x1a0409c81d78662 0x219452580b501fa)))) (q (q (q (w 0x2c04444886d1046 0x3940b081af038e 0x5ac0be81930ad2 0x6c0b480010696) (w 0x3940b081af1ec2 0x2d40be81930ad2 0x5a4000834b02d6 0xf5455840e58036)) (q (w 0xa8c18a828482c3 0xdbc26d86f11972 0x5f6000834b016a 0x320c9d0050a41) (w 0x1cac2858eed1cf6 0xd2c0b589cd01ca 0x241c00d81690002 0x3d220efc5e101ca))) (q (q (w 0xf1c5ff41f381ca 0x77e0ef89c08403 0x27b4203816112f9 0x40ef81f30faa) (w 0x64a0efc0b50036 0x30d412f83750862 0x5f465c84fd0266 0xcc42328d751af6)) (q (w 0x1ad432a81df01fa 0x2d41b783a31246 0x39466f80010696 0x320bec01b02d2) (w 0x1cac7f1824d0ef2 0x3b0c0be8ca7014a 0x195435a87410d16 0x2d41b783a31cca))))) (q (q (q (q (w 0x5a466f80010696 0x5ac4e680e50036 0x6c00081690696 0x208c44481d6814b) (w 0x21944368b011496 0x28540d78139038e 0x3f43408213080e 0x405a80a503be)) (q (w 0x14640bf89ed0036 0x5b4095416b83be 0x5ac052851901ca 0x27b42038a150266) (w 0x6c10981f30faa 0x1e440ef80b50002 0x31ec717849a814b 0x3af413b848909ae))) (q (q (w 0x3e6c6ef86b70556 0x1aec05a836f08be 0x86459040e599be 0x179c69882e702e2) (w 0x35c1a3859f1e06 0x110423385151f1a 0x2943a08d030936 0x1ee478487ab01ca)) (q (w 0x1aec32a8e6d0f7e 0xe8c3968ebd128e 0xd2c05a836f0f8e 0x6c0b48cdf0002) (w 0x10f481f8eb28257 0xdbc1d18ebd0256 0xd2c00d8169016a 0x1f7466f86bb0002)))) (q (q (q (w 0xef2095c7c7014a 0x17dc42b416b868e 0x2ae0558213027a 0xbac05b80b103f5) (w 0x35c06e84ad07f2 0x1ef42448b2101c2 0xa8c15382a51882 0x1aa46538e710f7e)) (q (w 0x41a5836f177a 0x1d043af80a5016a 0x14540058f350d76 0x273409f89d68163) (w 0xe8c3ee87ab016f 0x41a5816906de 0x1d7c052801b016a 0x2c422f80d78e82))) (q (q (w 0x4ac052844d0db6 0x5ac0048f350d76 0x3b72058c49b0e82 0xdbc667853306b2) (w 0x1aec3a0875f016a 0x9d44e340dd8a2a 0x31244dc416d9376 0x6c4f582c902e3)) (q (w 0x145a0bec0a50002 0x5fe35d86bf054e 0x5fc0c9c17d02d9 0x2d41b786810746) (w 0x41a5801b02d2 0x126c0b580b101ba 0x2c635d87410ebe 0x3762868b631ddd)))))) (q (q (q (q (q (w 0x6c05a86810325 0x117c717416b8002 0x29424d87dd02d6 0x2d41b783a31e6a) (w 0x1d043af80010696 0x5fe00d81690d76 0x13ec15880bb03f9 0x1044f640bb8d42)) (q (w 0xb405d8e6d1d5e 0xee409185a10b1a 0x333c29980e10692 0x110c06e848b0a1a) (w 0x59c00680770936 0x2c4052845f08c6 0xd2c05a836f0746 0x1aec3a0875f0002))) (q (q (w 0x1060bf801b02d2 0x9f415390870019 0xe8c0bf80410d52 0x5a405a836f0162) (w 0x1d7c000834b0036 0x1f72020c6bb0e82 0x29479a80411e12 0x113404040418d76)) (q (w 0x39cc0b54081800e 0x39dc26b8e710936 0x1c4405a836f177a 0x4ac020872f0102) (w 0x1faa040c7410d76 0x5dc85982f5006e 0x21ec41287f9147e 0x325c1f083cf119e)))) (q (q (q (w 0x3f427f8c7f0a86 0x271c4e989bb027a 0x27ac21580378662 0x4ac227845f014a) (w 0x1a0405a801b0002 0x106020872f0102 0x4040c171138d 0x2c605289eb0036)) (q (w 0xe8c05dcf63027d 0x5a41b7868102da 0x6c05a80010696 0x27ac35d87410ebe) (w 0x2c638780b1014a 0x153c73b84d51b25 0x1aec3a080b108be 0x37602087230256))) (q (q (w 0x4c424482a70745 0x5a41b784df09aa 0x6c05a80010696 0x117c2a786bb0ebe) (w 0x3d643d340e18e82 0x38d477680d3001a 0x126c717858d13da 0x117c553854f01c2)) (q (w 0x1c8c35d80010e82 0x1aec06b41238e1e 0x374091870f1e6a 0x2dc00d40418082) (w 0x35e0178530816f 0x3b2206ec0a513d5 0x48e21d86d50966 0x2a9c7a080771afd))))) (q (q (q (q (w 0x2324355871102d6 0x41a587411f26 0x4ae020812b0d76 0x4c635f82a71e81) (w 0x104387872f02d6 0xb244e6416b8256 0x10400d80010262 0x2ac05b412b8256)) (q (w 0x39c2dd85df089e 0x10ec0918f39199e 0x104052801b016a 0x1b46bf40ab82d6) (w 0x2c47a08aa700ee 0x4ac02087230156 0x1d9c81a8f608083 0x10602089d68157))) (q (q (w 0xe8c0e488c902d9 0x2d41b787410d02 0x41a5801b02d2 0x372058c0410d76) (w 0xe8c46480b10856 0x41a580b506de 0x1d0400d81690082 0x9d44e640418d76)) (q (w 0x6c05a86811382 0x14f464340b18002 0x31fc50588651422 0x2d4c00640b78662) (w 0x32ec70680e70a62 0x27344be88e30baa 0x27b41eb840702c2 0x1cbc3b686650746)))) (q (q (q (w 0x5a405a836f0162 0x27ac35d834b0036 0x2c600080a50082 0x48c28580e10935) (w 0x37602086d90e5e 0x2e0c4f682a70489 0x1d043af86650746 0x6c0b480b506de)) (q (w 0x37473580010696 0x10436c8f5101ca 0x37635d80b108be 0x1c446ba8bb7194d) (w 0x2c422f80dd0e1e 0x10602086bb0e82 0x2c2c28f84a71c29 0x3c8c27f86530b0e))) (q (q (w 0x283c50880fd0662 0x2b4c4368b2310ca 0x2c427a89c68163 0x15ec00d80b50d02) (w 0x29402089eb0ad2 0x301c00082350cb2 0xf5c47140dd8082 0x210c22b889d1a82)) (q (w 0x1a042a18541099a 0x4f400080a513d6 0x1faa070c0b50036 0xd547758239079e) (w 0x334417a88411a82 0x233c43d87f9219e 0x27ac198868101c2 0x4f406e8001014a)))))))) (q (q (q (q (q (q (q (w 0x229a070c0b50036 0x4fc3b3903b079a 0x231c5ec8987127a 0x1a0401b8ee71892) (w 0x15ec35d801b0662 0x1044f585690aea 0x37432c8001014a 0xfc0704037816a)) (q (w 0x20400d403f806e 0x27ac2b485750af6 0x20600080a50082 0x161c0bb85b90071) (w 0x2a4c09e80fd0a3e 0x261c2fb813e8073 0x208c5ec80391376 0xdd4608887310f2))) (q (q (w 0x20409e8037007e 0x2d400083310d02 0x27ac2ba857b0036 0xde06e80a50082) (w 0x13fc4dd80bb130d 0x2d406e80370102 0x27ac2ba857b0036 0x261a01bc0a50082)) (q (w 0x15d42bd89bb02fa 0x2da01cc0410ad2 0x31244e9865507ae 0x6c05a87410072) (w 0x1044f5857b0d76 0xe601b8001014a 0x10c419c403f8102 0x8b44e98c350caa)))) (q (q (q (w 0x1a0407e80b11892 0x6c05a80010e82 0x1044f5857b0d76 0x20401f8037014a) (w 0x97c64d8374816f 0x419884711972 0x2d400d8081027a 0x2dc4de857b1376)) (q (w 0x2ee01b80410aea 0x113c0ba8d25116d 0x283c64388231266 0x219443687f91ce2) (w 0x8b412b8355000e 0x3acc61a86c905ca 0xd2c1b787410176 0x2944f586bb0662))) (q (q (w 0x4f401f828b0002 0x26ec05a801b0102 0x2dc4de86550af6 0x2ee01b80410aea) (w 0x27b410c86ef0a01 0x4f42a290dd0bde 0x25cc05a801b0102 0x26f42bd89bb1d86)) (q (w 0xdc0208575016e 0x1fe4127837481bb 0x1dfa070c33110f6 0x287c3778415181a) (w 0x437406e85ef13da 0x59c738844f0a8a 0x1d0412b8009000e 0x1aec1a5816906de))))) (q (q (q (q (w 0x26ec761828b0ad2 0x26f432a872d0af6 0x8b407088cf006e 0x2dc05d80eb01f2) (w 0xfc040813d0aea 0x6c052804113d6 0x77206ec0b50002 0x2c7c683490506)) (q (w 0x11c424d8e710ef6 0x27b47598523087a 0x40ec16082e505c2 0xa4070893f01ba) (w 0xd2c1b78741045a 0x2944f585690d76 0x20409e803f0516 0x19543968973016a))) (q (q (w 0x15ec4dd8ec30dc2 0x1042ba80b7137a 0x3e407580e7006e 0xa600d80010176) (w 0x11a47be83af0181 0x21e441189c51292 0x39c412f804906ea 0x11ec238847d1972)) (q (w 0xa461a80650cf2 0x26ec4de872d0caa 0xa2c040813d016e 0xd2c1b78741007e) (w 0x6c05a80010662 0x1042ba857b0d76 0x2c2014c037014a 0xdd40bb89bb051e)))) (q (q (q (w 0x1a0409e803914e2 0x284407a85750af6 0xeac436882310ca 0x1044f583310052) (w 0x6c05a8001014a 0x373c6de40018102 0x24cc167401b8266 0x2c043fc80531112)) (q (w 0xf5c50585b90b52 0xfea014c4070ece 0xb4c3c44037809a 0x38fc1ba403987c2) (w 0x31fc4328a1104ea 0x4f419883d71416 0x259c01fc00313d6 0x268c0658671139a))) (q (q (w 0x1063ec873f164e 0x25241ff820f1925 0x257409e88ff1982 0x2734332870d0082) (w 0x19c42bd868b13d6 0x32c53e8b271346 0x212020c7d90e7e 0x15ec3ec8c83081e)) (q (w 0xe5c02089b28093 0x34f2020c7d923e2 0x183420688810c3a 0x1063638040809b) (w 0x1f2424a84d71991 0x3dea029ce951bfe 0xe5c3a2875b0c76 0x3425f8f5080cb)))))) (q (q (q (q (q (w 0x5640af81630c12 0x270452783ff17da 0x411c2ad88c91346 0x27b43a283970d1e) (w 0x17bc02080011366 0x25f44f5857b0d8e 0x1e5489c90e88103 0x1fc73f8a690afa)) (q (w 0x8fc2bd86c70002 0xe7468b871915d2 0x6cc1a940a58e62 0xf7419881071a36) (w 0x18f405289668163 0x2afc31c863f1ee2 0x1fe450b80b11346 0xf7449f8939111e))) (q (q (w 0x27b44be84071182 0x17bc020857b0102 0x1f47cf408193d6 0x18244a7849b09f2) (w 0xc44102820f0c26 0x15f2052c4270852 0x22f41128b450c7a 0x1b1c4b386d30742)) (q (w 0x27e44e040b18af6 0x2734566813d024a 0x1cc41ce8ae91a2e 0x2941e283d71346) (w 0x24fc49d888f1732 0x2962f784071182 0x14fc21182410c01 0x302419a90690b52)))) (q (q (q (w 0x13fc24e8f2f0476 0x184c30489cd0936 0x19441eb80fd0c1e 0x23244ef89a31382) (w 0x1d141cb80650ab6 0x1d9c05880a51366 0x27944f686c70af6 0x27ac2f780410002)) (q (w 0x174c6f040658102 0x1d0c4e680031382 0x15ec3ac87150e32 0x19439587db0d8e) (w 0x4240168cc680cb 0x1fec3ca814f14c2 0x41d0807f043e 0xb64b3857b0d8e))) (q (q (w 0x9ba020c04113d9 0x17146dd40818fb6 0x44c5e540a59d06 0x3832058c72f073a) (w 0x30641c340b58baa 0xffc20389b3072e 0x2de389870b0852 0x126c245839b2271)) (q (w 0x17640f584f900fa 0x81c107897d129e 0x1c3407e80b7040a 0x222440e872d0e22) (w 0x22bc363857b07ae 0x277c1eb876701fa 0x154a05bc9eb0e5a 0x2d6a05dc51302b6))))) (q (q (q (q (w 0x3f44d98eeb0052 0x154a014c3d70ece 0x13f43a18a110d66 0x3bac79789cd10ca) (w 0x26cc3288331007e 0x3f42bd800113ca 0x10401483d70ece 0x2dc8458065005a)) (q (w 0x1042bd806513d6 0x20041e14029805a 0x1d0c4d5840702c2 0x1cac3ed908b0eb2) (w 0x15ec36380650052 0x18a014c02d0082 0x27943b389b30d0e 0x422c1d689eb139a))) (q (q (w 0x268c398839d15d2 0xb42bd80010052 0x1f6c40040298082 0x18e2038c92807f) (w 0x2de39587db0eb1 0x292014c0291381 0x1cbc2858e21156a 0x1cbc84589b2814b)) (q (w 0x3e3c0b089748183 0x24cc43d80c1080e 0x1754052857b12de 0x17442e2849b09da) (w 0x104032802d1346 0xca415a40c18052 0x33f417080310512 0x136477b80b108e6)))) (q (q (q (w 0xe747a78ae7001a 0x422c36380010182 0x17543c1857b0e5e 0x126c26e845d09da) (w 0xc601485d10b8a 0xf5c058c7df1365 0x8143208abf1346 0x15ec397908b0062)) (q (w 0xc601485a10082 0x21ec4d98f8f1399 0x3061eb8d1b1266 0x1f7c065c2072349) (w 0xe7457283c51366 0x1b400680c11346 0x1b1c2448e6f00fa 0x3062d0872f2116))) (q (q (w 0x143c2938f790019 0x13b4060845d0062 0x17542e885c50936 0x294020802d0af6) (w 0xc603286c70052 0x306198840717fd 0xf5c06580dd9366 0x143c4d1853101ce)) (q (w 0x1f4036800d1bb2 0x3c7458d40e180ee 0x27c3ef40e58882 0x277c09e91471eca) (w 0x285c37289cd12fa 0x292c7a289f71112 0x1d9c2038429110e 0x3c1c065409f93ca))))))) (q (q (q (q (q (q (w 0x3f9404f4109840a 0x15ec00089b30212 0x1cbc84580e101ca 0x27e36380a50af6) (w 0x1cbc363839d1841 0x285c803891e81c3 0x21cc07590851602 0x4f47c788e30156)) (q (w 0x101c1eb8767139a 0x3844d189b30662 0x32ec706800d0066 0xb40008031013e) (w 0x15ec397908b0082 0xb60328029014a 0x2045198a250935 0xb44f587db0ba6))) (q (q (w 0xa62bd80650052 0x126c6dd861f1cb5 0xc62008810805b 0xfdc6008007125d) (w 0x426c87191406 0x3ec422086c10b02 0x1062f08f048067 0x35a032c7491d29)) (q (w 0x2063bb85cb0e6a 0x27e3a1850b0995 0x3a52052c4971209 0x35e000873f0c0e) (w 0x38ca070c87b1785 0x292084c435047a 0x3b4c49640a58b96 0x4ae6a289a28247)))) (q (q (q (w 0x14ca098c62312ad 0xdda09fc70d0e3e 0x3c7424d415b84d6 0xae20b0c4f309da) (w 0x3714178416788b2 0x15dc22081b082d7 0x49609289a282db 0x268a0b8c7d90d79)) (q (w 0xf5c6144117822e 0x5f663a89a282ef 0x305c24d8dbb1b45 0x64e1a089a282ff) (w 0x2eaa0d7c3991d21 0x28620d8c7690b4a 0x268a0d9c6cb09d2 0x1c045ff41c7910a))) (q (q (w 0x7261ea8bf9041a 0x75e46189331849 0x16f40eb88390379 0x77612189a283af) (w 0x268a0efc3651345 0x27cc4d141f386d2 0x80e1b389a283fb 0x268a114c3931345)) (q (w 0xdac4d1411f823e 0x8c61b189a28457 0x4a211dc9f51345 0x4844d141298696) (w 0x43e08789a28243 0x268a085c10b1345 0x46c4d141138226 0x8fe1ae89a28237))))) (q (q (q (q (w 0x268a093c1271345 0x1cf44d142418e6e 0x91639d89a28487 0x268a124c2491345) (w 0xe444d1424d871e 0x97619e89a2849f 0x268a12fc34b07e9 0xf9c4d14265867e)) (q (w 0x92e12589a284df 0x95a12ac2551345 0xd2c12d42578696 0x9d61a583f884b7) (w 0x268a13bc3f11345 0x29a44d1427b87de 0xa0661d89a284fb 0x268a141cc6f1345))) (q (q (w 0xfb44d14285979a 0xa4e5da89a28513 0x268a14dc6991345 0x339c4d142a387ee) (w 0xa9e2c489a2854b 0x268a155cc6b1345 0x34144d142b1974e 0xae667f89a2856b)) (q (w 0x268a160ccef1345 0x357c4d142c999e6 0xb4648789a2859f 0x268a169cbf11345) (w 0x34a44d142d995ce 0xb8673f89a285bb 0x268a171cbd11345 0x39544d142e79db6)))) (q (q (q (w 0xbae81389a285d3 0x4b2178cfcb1345 0x43f44d1412d8696 0xc0685f89a285ef) (w 0x4302186c7a51345 0x44744d143118696 0xc5e40c89a2862b 0x268a18dd1bf1345)) (q (w 0x2b8c4d14327a09e 0xce629a89a28653 0x268a19ec7b71345 0xefc4d1433f904e) (w 0xd1e57089a28683 0x268a1a4c34b1459 0x36cc4d1434d932a 0xd4e6ec89a286a3))) (q (q (w 0x268a1acccab1345 0x2b944d1435b91c2 0xd7e5bd89a286bb 0x268a1b1c7811345) (w 0xd2c6f6427f84fe 0x94612889a286cb 0x268a1b3cb491345 0x34dc4d143699eae)) (q (w 0x7de0fb89a286d7 0x268a1b9d1c31345 0x1af44d143759586 0x38e07189a28707) (w 0x268a0a5c14b1345 0xd2c0b6402b8056 0x5c60b889a282db 0x54290870718d9)))))) (q (q (q (q (q (w 0x44df434b802e 0x1ec403a89f6871f 0xaa414340758ece 0xaa60c7838919b2) (w 0x26ac026c04d17e9 0x99c713832c8723 0xe3c00189ca865b 0xb94115832f065a)) (q (w 0x42741ff8e410dc2 0x18546608d390562 0x11ac6eb837b1e4a 0x1cac01487d90002) (w 0x1dd449b873f1552 0x41fc1c8804d13d6 0x1cfc3b089eb126e 0x13600087d90af6))) (q (q (w 0x7d402687831c6d 0x1df41328728865b 0x3f642e484828723 0x19fa1c9ca2909b6) (w 0x253c09e831f04ce 0x27344c889e51366 0x1abc014800111fe 0x81404f873f14fa)) (q (w 0x18442b784ed0c96 0x7d43ec80d70936 0x24412d8012872b 0x4fc3e784430de6) (w 0xa41958c3d0836 0x184451285d50e7e 0xd1c0fa80d70936 0x362a009c7d90ade)))) (q (q (q (w 0x25f411a87fd1e4e 0x2464c889df13ca 0x143c1c9425b8862 0x9d4009825b09b2) (w 0x28942ea8395068e 0x35c24d861109da 0x1b6c00087d90052 0x259c2b781f5065a)) (q (w 0x24aa009c04d0f06 0x23420ddc7830376 0xa844ef80910cc6 0x28140dd884d1a26) (w 0x5cc40e88211602 0x57c236848300aa 0xc245068fb70266 0x12dc20d87cf0df2))) (q (q (w 0x17ac47f8205092a 0x1abc322864b0b42 0x14c38687210cca 0xa439f80010f06) (w 0xd1c85c80d71ffa 0x24630a87d90af6 0x1d74386861500a5 0x1f64000878306f6)) (q (w 0x244014873f0af6 0x3dc6458c9e8377 0x16844e084ff12fa 0x3ff44e686150c8a) (w 0x4c04887d901ae 0x96e2bd8967009a 0x2c3c02f88070111 0xddc0b981bd2226))))) (q (q (q (q (w 0x21ec4128839140a 0xf94349890311f6 0x25f4328826707ba 0x13ac4ef89e51366) (w 0x306c33286af0002 0x15ec30686450b42 0xbfc24d849d1ffa 0x1f6406b87830e7e)) (q (w 0x113c4e089910266 0x1c7c3b28bb71a22 0x6ec12d860d00a6 0x1cfc2bd80010f06) (w 0x4c04887d90052 0x15ec59d8967009a 0xa63ec80d71ffa 0xa4026c21b0091))) (q (q (w 0x24616781d88053 0x192c7fe86d900c9 0x1c8c78740658c1a 0x122c02382d904fe) (w 0x19f2023c35b0902 0x15cc01241bb8592 0x96e1e5837e804b 0x21e0a580870511)) (q (w 0x52e285855d1b19 0x7420fec24f03f9 0x221c4458a0f103e 0x3e9c54b912283a3) (w 0x83443f8c5103a2 0x7462da85a70bee 0x34461380f30c49 0x2a04201912310aa)))) (q (q (q (w 0x3c847d38a9714be 0x17dc10681d1098e 0x9d6074862483a3 0xdf213fc6ff1a8d) (w 0xc2a150cb01142e 0x3943f2850f06ca 0x10ec36a40e59daa 0x2954017849a85b3)) (q (w 0x1c2c38a8eed0692 0xbe16c850b0ac6 0x158c52a8cf50935 0xbc7d642ff88c2) (w 0x34c52a849b0c0a 0xb642b1800b06a6 0x3dcc174800c8017 0xbc7778128805f))) (q (q (w 0x2e28585630016 0x434006815505fd 0x762017c2d92196 0x2c08885631e0a) (w 0x2f5c448400b805e 0x142c00585310e16 0x167a017c56305b2 0x126c3028fad01b6)) (q (w 0x1c2c38684cb005e 0x158c16c800b0a62 0x27c24d400b8a16 0x2e00585d10b8a) (w 0xbe2e385d71b75 0x361204fc5ab14e5 0x34e59683710e0a 0x36e2b18a072359))))))))) (q (q (q (q (q (q (q (q (w 0x436385871b03e5 0x2f1a0ecc60d1c79 0x62216ccb011526 0x556035856b02aa) (w 0x3cea17fc72b06c1 0x44aa185c33107aa 0xcae5e087011ece 0x99c5c5432d880e)) (q (w 0xd6e2008cd686a7 0x11041b0c6c10915 0xdc67d88a030aee 0x5b21bec4b30bd1) (w 0xdc47fe837d0d82 0x12d436f416d8a1a 0x1ce457c8a99048e 0x91e1b887230882))) (q (q (w 0x142c0b681190065 0x16dc495416d848e 0x169c3b9424787c6 0x121c25a8f0086fb) (w 0x110439c86c51532 0x280c28687230aee 0x3c021bfc3711f62 0x1b0439184870e66)) (q (w 0x280c2bb844102da 0x5b67d8850d06e2 0xdfc0b6811f0065 0x361c24d40338a16) (w 0x110478e85d11ffa 0x3ec4006806b14fe 0x1ce42bb80331a76 0xdc62778d8682db)))) (q (q (q (w 0x164c750818303f5 0x12c27d849b0b1a 0x5b478784d3009e 0x15dc69d8fb1001a) (w 0xcc53f84b30e72 0x12c36084868097 0x34ec7d8800d00d6 0x110401987390aee)) (q (w 0x3ec4006806b06c2 0x15dc39c8d3b0882 0x13c02840338066 0x8241f186d68097) (w 0x1460888f80809f 0x5ca035c06706e1 0x44609e82671bea 0x40cc17481130019))) (q (q (w 0x2f14074887c8227 0x34457b40e9903e 0x43d41aa417390fa 0x8a41a041fb851e) (w 0x191474a8ffc851f 0x1912174c73f0002 0x1cfc04b43419ffa 0x1d0c3ed8760812f)) (q (w 0xd86829869686ab 0xdc62b5815102fd 0x3021bfc73f1eed 0x5742ac40c187aa) (w 0x3e2a0aec7510a26 0x1ea46c443939e6e 0xb3c0aa800c872b 0x85c2b58115022e))))) (q (q (q (q (w 0xf5c0b5411582a2 0x1b0457741558992 0x3fe43318d5082d7 0x285c2d783d71f2a) (w 0x1f640e582e8859f 0x1302174c0290092 0x36242de84ff01ee 0x2a243f683b681ef)) (q (w 0xca4095800c8737 0xc54812870b0512 0xc56126917904ba 0x8ec1b582ed0511) (w 0x93418a8eb90242 0x27ac1098b6a85db 0x264218ac96713ae 0x39344d4431b8636))) (q (q (w 0xe763838c9e86d7 0xe7e07c805d13d1 0x209442782690735 0x342c21c4269911e) (w 0x22642d68b0b199a 0x100c18c82970522 0x35c419a80cf0a06 0xe6c214842f076e)) (q (w 0x2cb44f4805b073e 0x22245508b2310ca 0x21b441181751602 0x97a067c21306ae) (w 0xb0c0c2849b0cda 0x1f2c7688f3d057e 0x1cfc3ba800102de 0x46740be425f8faa)))) (q (q (q (w 0x17e4316429185ba 0xade15b8990857f 0x7ca125c24b1321 0x36120c9c10b0326) (w 0x55c18042c39c4a 0xe8e7c38d888737 0x26421d2c9151321 0x464012406980d2)) (q (w 0xace1598990804b 0x142c7b580811b75 0xc6442d408188c2 0x43bc214842f0806) (w 0x9cc14443ad94be 0xebe126825d070a 0x2f21d8ca4b00e9 0x15bc65d40bd80e2))) (q (q (w 0x90c1148b38876f 0xeee15389668773 0x2f21dec41b02f9 0x57c76b82870136) (w 0xe1205eceb90116 0x1d2c12e80bd0452 0xebc11d40bd8836 0x3ae420d80bd049a)) (q (w 0x2f63a589771296 0x9341d7823b0019 0x253a11dc41b0e96 0x1c340ff82d103ce) (w 0x3b041738c9d060e 0x48411483851eea 0x57c0ac823b001a 0x1d2c12e86150836)))))) (q (q (q (q (q (w 0x84c10383bd017a 0x7fe10283bb041e 0x2f40ff88ff0195 0x83c1098207077a) (w 0x25f205ec2050776 0x2f2065c967040e 0x13fc5a640bd8002 0x93c10291e283ff)) (q (w 0x8ec1b9914a8477 0x1c2c155423b849e 0xc1402291c10712 0x82c4bb430784ba) (w 0xc041938bad1296 0x61c0378023021a 0x8ec12782050236 0x44c4006406f829e))) (q (q (w 0x61c1ba810d860e 0xa12180c24f022e 0x4022183cc1b0e8a 0x25dc105894b049e) (w 0x8140a7806f0602 0x7fc4f543278476 0x7fe4dd8253138e 0x3a840ff8539150d)) (q (w 0x39c08f810b001a 0x25dc105894b064e 0x2f410289db0602 0x1bc0a7823b049e) (w 0x342c08ea0817b 0x93c08b810b175a 0x1ec5d641ff80de 0x2f40ff8205030e)))) (q (q (q (w 0xdd4086824f029e 0x81405e81ff030e 0x1be037814f049e 0x22c15281e703a9) (w 0x2504109894a817b 0x83c10a8960821b 0xa0c57f8d22830f 0x43c144808d001a)) (q (w 0xad48e084110242 0x1d140be83070712 0x434087c20504ba 0xe120bec06f030e) (w 0x470414480231d6a 0xaac10181f30116 0x3ae460d87450242 0x9740c3810d02fa))) (q (q (w 0x7a011c06f040a 0xbf4006809b09f2 0x2fa086c15902be 0x48415c808b05a2) (w 0x7ac75c907d05da 0xe1425789b70e2a 0x97420b809b021a 0x3409080bc817f)) (q (w 0x2fc0ac815f0512 0x259a011c023040a 0x8c05ecb4300de 0x1bc06580bd021e) (w 0x1be2838c268047 0x59a011c2290045 0x1f6406b40bd8ad6 0x32e4c18d88817f))))) (q (q (q (q (w 0x362206bc00102dd 0x15bc466410d839a 0x29639a80a4821f 0xaa090c57f02e1) (w 0x158c032402b8486 0x25e395809680cb 0x36220b3c72d02d5 0xd343cf416ba24a)) (q (w 0x5c64f78d8882df 0x6ba0bec56b03ed 0x9140dd41878e8a 0x6ee372822e835f) (w 0x331206cc0d91c31 0x89c01b41cd84da 0x4260818108806f 0xab20eac3d70541))) (q (q (w 0x86404341e78c36 0x28605086f6810f 0x3920fbc0fb0695 0xe844c840e58ade) (w 0x2642117c76303ff 0x7744c8423b864a 0x94e361899083bb 0x2642141c6c71321)) (q (w 0xc8c4c84289872e 0x1e603c89908543 0x264203ec07d1321 0x1cc4c8407f80fe) (w 0x1b6036899080e7 0x2642124c2491321 0x9cc4c8424d849a 0x1de03b899084e7)))) (q (q (q (w 0x264213cc2791321 0xabc4c842a5983e 0xa1e1458286855b 0x95a12cc28b04b1) (w 0xa2c1bd42578516 0x19dc17282568517 0xf7452642578cfa 0x4240d442af872a)) (q (w 0x6a61eb87de8213 0xae610788a3101d 0x3b9c6d0849f0c01 0x230c46788e70746) (w 0x359451380ed01f6 0x4f477084ff0e8e 0x372c75442d18426 0x14416819b0922))) (q (q (w 0x222002c0cd006a 0x38ac15d862f09ce 0x2fac2558d49000a 0x20144368b231dfa) (w 0x5146428c271416 0xb6440e817b006a 0x1606680fd1d36 0x5140de8a6d1415)) (q (w 0x20740bd8035000a 0x1606680fd05b2 0x441a787071559 0x2da200ac015002e) (w 0x6e441a8aab150a 0x20740bd8015000a 0x1d4a002c0fd05b2 0x358c28f87070e06))))))) (q (q (q (q (q (q (w 0x16bc7ca4015846a 0x62c5988b7e802f 0xd647c8157031e 0x68a044cafb1e09) (w 0x52c0448e2f0b9a 0x68e83b8286828b 0x320b2c165050d 0x61e393850f030e)) (q (w 0x6e667e82870709 0x3a747a1868b01fd 0x36120dec73f0d82 0x1fe459689331aae) (w 0x10c75d42bb90ca 0xa943af404388c2 0x1c5c69642ed8506 0x11043608e9d008e))) (q (q (w 0x1b3466643018486 0x1d7a183c5bf0b56 0x306c17643238506 0xc8e144832285db) (w 0x10f42228cbf02fd 0x1c8c12b417f8ea2 0x37e48b80de84af 0x62c0c780691701)) (q (w 0xbc612582f0831f 0x4442192c65f0f1d 0xc9e18c8e0f161e 0xc8a1a5c2831191) (w 0xd3639787450aea 0x3cbc19a90f503c5 0x147c36685a90f0a 0x2cb44798b23222a)))) (q (q (q (w 0x10d4432886b10da 0x8d458883570866 0x362427f86510d62 0x110412b8cce83c7) (w 0x2db212bc72f0d82 0x419471a855508c2 0x36ea19ac7430a16 0x38d40068cbd01b2)) (q (w 0x1cbc2858b151ed6 0xd3e00086570aea 0xd5a1b9c5f71679 0x23ec3fc88d918d2) (w 0x3ff21bac2351206 0x15bc32586490b8a 0x32087c10f124a 0xada034c06900e6))) (q (q (w 0xa02039c2df05ca 0x904126827b03ba 0x84c011895a83bb 0x23c04c849a8483) (w 0x214a047ce8b018a 0x204c0cb876b066e 0x266190885f1052 0x126a062d1831739)) (q (w 0x15ac05e815103e2 0x65e0999160817b 0x2a4c50b8c550349 0x36244e641a58b5e) (w 0x9ee7fe864c83e3 0x1a60c8814700d1 0x320a3c26503bd 0x31a0efc06d00ee))))) (q (q (q (q (w 0x31e10c808d0476 0x31630687d70189 0x340ae84772161 0xa1a0aec07100ce) (w 0xc24143409b8136 0x12e02587d322da 0x7663eb81d90819 0x602025c7270095)) (q (w 0x12c2a841819a26 0x12e0ab87491c3a 0x1d244408d7b0189 0x3edc04d81f8818b) (w 0x10fc0068345033a 0x4c424d80b308da 0x10fa04dc74b03ce 0x22c242849b08da))) (q (q (w 0x57c0ac800d00e2 0x22e3a581e70136 0x21e30d81a1010d 0x5e80581ef002d) (w 0x32204dc15703f9 0x2d82064c7ed194a 0xc9c699413187ae 0x28e1eb80a282bf)) (q (w 0x3dac62680811c35 0x36ea040c5610e92 0x2240a28aeb162e 0x356a0a2c14b0aba) (w 0x6762fc862b075a 0x3b320d0c3330401 0x1d44141872b0512 0x15b40ff8ef483cf)))) (q (q (q (w 0x21720f7c21700f2 0x29ec2f68d0709ce 0x1a520fcc4070bf2 0x22746e6826b08aa) (w 0x33340fc886315be 0x28540d083d30272 0x259c2038213211a 0x27940ff89ed2376)) (q (w 0x1d0c395875f0d16 0xcc414185690002 0x168c29c81e71366 0xbbc07041f98b5a) (w 0x1b9c3da8d07127e 0x2a32070c4070bf2 0x2c0459b835722b6 0x24fc6fc8d2a83fb))) (q (q (w 0x32d2100c8e71206 0x356c56f90ef03fa 0x7f60d085ad0b46 0x341c27383d310b9) (w 0x17e43718a7b058e 0x3bea0d0c1a103fa 0x7dc60a41fd9426 0x1fbc5808a931046)) (q (w 0x37346ad887310f2 0x68409a813901c2 0x259c1988407142a 0x27944d989ed2376) (w 0x15a4345875f03fe 0x1d0c00086af03ce 0x253a070c1f90e56 0x854109896703de)))))) (q (q (q (q (q (w 0x37a070c9c101c2 0x386070855f1ea6 0x68607091d91381 0x36624d865701b1) (w 0x4a47948f6b1d96 0xd2a0f7c50b0692 0x38d477781ef03fe 0x1cac0d0850b0abe)) (q (w 0x168407080010e86 0x301421d8afc81c3 0x1b540d0c7430506 0x7de31385a11d06) (w 0x7dc0fcc5af1381 0x38607089eb01c2 0x7de11a848d0ff9 0x1b5421d8e5d1b25))) (q (q (w 0x15a43a1850b1d06 0x8562d085af1382 0x313211dc61f088d 0x1dd404b87d50cda) (w 0x15b41cc803484cb 0x9ae00089e4806b 0xb65dc84c30059 0x16840738e351381)) (q (w 0x26cc1988d4e8503 0x10c476588b313be 0x1b542af8e351472 0xb1e4e085a10a16) (w 0x16842858eef0669 0x38d477781ef0abe 0x1d0c000850b0abe 0x27ac4e085a10e56)))) (q (q (q (w 0x8540708281058e 0x55c01a41ef84d6 0x277c33389b2806b 0x9942b68acb0d92) (w 0x27b44b38c5f1482 0x27ac39580fd0b42 0xb1e10b80348503 0x8141d68d591ab5)) (q (w 0xd44478b2d1542 0x26cc47b88ed11ea 0x259c28d90d90ffa 0xc647e7403581fa) (w 0x6746a187b5199a 0x284443d8887127e 0x26cc133840717d2 0x259c01a89df1f92))) (q (q (w 0x3f42d685a30502 0xd5a01ac5b112fa 0xf144ef823501aa 0x290417f82650d92) (w 0xd42d089eb13da 0x1fe41008ade81ab 0x37dc3c681fb04c6 0x33343588235046e)) (q (w 0x225c49c87b483f7 0x383c41b84211c52 0xf1c66681fb0626 0x8d410980cf07a6) (w 0xb1c4b340cf8d62 0x168c0cf89b3019e 0x7ee06a80350b5a 0x253c11bc5690059))))) (q (q (q (q (w 0x139c4a742118422 0x297c11b8adf0c6a 0x239c1da9167033a 0x208c4128b01111a) (w 0x16b41098211103a 0x3a344d942638b46 0x84c131813302c6 0x6746a191ea84c7)) (q (w 0x2c04443893f22ce 0x2fa44398a1110f6 0xb1c4d98267080e 0x7ec4ef826312ce) (w 0x16b42d180d513d6 0x7bc2d8897d006a 0xd6135821501c2 0x8d46a787070cb9))) (q (q (w 0x8ec4e940d58d62 0x1d0c765834e81c3 0x27042af850b1dde 0x7dc070419d8b42) (w 0x183c21883d713aa 0x39c36a8e830002 0x183c0d040e19c6a 0x27ac74186d501c2)) (q (w 0x2fc306834081c3 0x3844e041ef8fb2 0x38601a85a1033a 0x6763a185691e85) (w 0x176c0fdc03513ad 0x323c6168c42842b 0x98e1d888648477 0x3ff2132c151031d)))) (q (q (q (w 0x191c3a181631b72 0x330a140c60f0aca 0xb1e3a182810516 0x259c0f48b41129d) (w 0x277a0f4c3d7046a 0x183c10d81e9058e 0x8544f585a10aca 0x39620f4c1fb01c2)) (q (w 0x89430785670c32 0x7a60fd81e9058f 0x26cc20382631415 0xa0429c83d712ce) (w 0x33c44f642638436 0x15940f742818aca 0x98e131828083df 0x98c11281ff04c9))) (q (q (w 0x16e40fd856503d2 0x38410a89eb0b52 0x362070c0350b42 0x4a47948ecb0876) (w 0x38d4777872f0692 0x428586d50abe 0xd0206cc9c10e86 0x1f6c2b281e98c1e)) (q (w 0x16844f581fb8a8e 0x16f44be421593ae 0x168406c821504c7 0x270206cc0e1006a) (w 0x9964eb82158016 0x15b43ed854703d1 0x7a413189ea83d3 0x36413289d70b42)))))))) (q (q (q (q (q (q (w 0x27aa01ac03501c2 0xa0c3b140d983f2 0x2d6c77540e18ad2 0x18c40aa863683d3) (w 0x209450b888d11ce 0x227a0aac81d1046 0xafc24f8e29063a 0x149431886371ae2)) (q (w 0x223447388eb076a 0x208c4128b011526 0x7e607e8213103a 0xb64002881d179d) (w 0x42ca002c20901fa 0x98e5808a93185e 0x32132c4e70c65 0x2c144598e5d0112))) (q (q (w 0x2262ae850b0ea2 0xf8c07a8df11dd5 0x29546dc849a8503 0x7ac24d42bf8ac6) (w 0x292438f804a85b3 0x12e2b586210836 0xb7e1978aed18f1 0x1fe45c287f71e21)) (q (w 0xb961ea8d1b1266 0x12177c0e71255 0x400c71a400587aa 0x784062431381ce) (w 0xe92062c1d917ea 0x28c82f41d98512 0x3e2a051c40707ae 0x1354710431d87aa)))) (q (q (q (w 0x26744658e391b76 0x142c6c784411d96 0x2c5406f43358ad2 0xb6099802c81bf) (w 0x25f219bc4c31cd1 0xc4c06e83d501be 0xdbc2b487430a16 0xd410981a913d6)) (q (w 0x3c24e90f681bb 0x2ec2a8800d1b76 0x4d42f78c171576 0x28546bc81330272) (w 0x101c06e89c12376 0x27b42b48743006a 0x3764b389d70426 0xa240f387dd01c1))) (q (q (w 0x2aba06ec0dd1366 0x7a44d983230e22 0x27041eb87672376 0x37400580b713d6) (w 0x15a43a1803513da 0x69c1d540b78506 0x38840d0852c81bb 0x1a2c338814515f6)) (q (w 0x142c0a585690506 0x2a40d640df8e5e 0xc4140800f100a 0x2d1c6e18133001a) (w 0xc544998dbf0176 0x1fe4310855715b6 0xeac06e8cb71112 0xcc407a81c9048e))))) (q (q (q (q (w 0xd3406f89b312fa 0x27ac278821307ae 0x19c4345896713ae 0x1d0c01a8283016e) (w 0x7144ef400f8ad2 0x27b4203896713ca 0x41b7828b1d9e 0x8440fc894e816f)) (q (w 0x58c002897d046e 0x1b0419a89c10a72 0x1f7419a89c12376 0x15a43a18f430d82) (w 0x259c05b89b30c4e 0x74c044897c800b 0x33a044c2cb13d6 0x98c25488df1ae2))) (q (q (w 0x1e0c8dd801501aa 0x1ac404484f11382 0x84c00289df046a 0xd44d9896713ca) (w 0x27b400780b70002 0x13e40ae848a800b 0x310c4a7860f02fe 0x27ac1eb892b1112)) (q (w 0x275c2b486c106aa 0x58c0178550802b 0xbe2b4860f03f6 0x27ac1eb876716b9) (w 0x544ef8235005e 0x26cc00589c12376 0x2dc01a896713ae 0x164f68005001e)))) (q (q (q (w 0x279c4f0801b037d 0x4b200ac001136a 0x7bc3ec80650396 0x2f4c278401b8052) (w 0x3b3c7a1828b0faa 0xd6a014c5690e86 0x277c0e28e5f06ea 0xf5c35789e51366)) (q (w 0x142c39780151192 0x3ee43d587430002 0xa2c7dc84f10ad2 0x5601482130ad2) (w 0x545e984f1192a 0x540b389d6802b 0x275c005801a8053 0x144b380150052))) (q (q (w 0x1f72002c035001e 0x1cac38880e11d1e 0x7fc2b482830ebe 0x1d7c3888a490e86) (w 0x15a43a181ff0506 0x280c21e9040801f 0x292405e87230a26 0x130c30c8e68802b)) (q (w 0x221c74b894f00f6 0x25f44eb8b7d1422 0x44341aa833104ce 0x27b44e089eb1366) (w 0x1b047e480330ad2 0x189c16380fe8037 0x3d0c00d87830fba 0x9ac76787430ad2)))))) (q (q (w 0x1b043968015001e 0x287200ac0050ad2 0x27044f5897d0a16 0x101c86c80a30f36) (w 0x68a00dc2350662 0xe1c1c48eb103ca 0x344c4be8aa5065e 0x1d0c0008143042e)) (w 0xe6414681570ad2 0x3c2b4801b1366 0x37 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,16979255381),(2,14429650997),(5,15101255893),(7,14429659176),(9,1148541614333034644),(10,15369691189),(11,567654128889473958345033364488164007624708),(12,130869946607432654112858150),(13,532360462991250698788248715317),(14,129661980063560699528552469),(15,7674638256168252850309),(17,12281348129),(18,9003024534996757225625),(19,66800826099900788803485832),(21,8117540287062052216884),(22,76473007672306781824098327),(24,213859239911468),(25,15369674905),(26,14429167669),(27,77380661308244735986737297),(28,114859316620756203868667949),(30,1013430876934627488),(31,1139534415682797725),(32,1139529467276009605),(33,9076770979996406718599),(35,70126147119328882568233012),(36,140202833346717),(37,9408875423715948699689),(38,17114603677),(39,37782510923150869070585881),(40,1031443076219117715),(41,348491517981192895277232465837911055171740),(49,4686035974915774218262),(50,1153061707440644256),(52,65288783381669163702583336),(53,972891332120027271),(54,9195020328),(55,119998505593084558329298948),(57,8744801627218558124072),(58,945824578020921707974638534718),(59,9195003944),(60,84122371432488),(62,9731907624),(63,10268778536),(64,1148557007630540953),(65,8782597832933219837330848030654489),(66,123709890871453),(67,9408825852231861542964),(69,42373807854707814846227014044406128681),(71,539804727765020336780639010951),(72,1013428124195520564),(73,6896328780477671077391604264378374),(74,1216014784571498502),(75,140204712902876),(76,38091780342023520295215826314350236083968960249872),(77,9076766462650870865972),(79,21104030009139818044563183467112267805),(80,628943061382923777836328419463),(81,4686035995256873721897),(82,1153060608130375893),(83,3579078225696647258134),(85,4686036005152478371862),(88,6715186868708604084256),(89,112710479126663),(90,9003024536647970824339),(92,1000352269387086021770032259097),(93,1108007568621101203),(95,17114603739),(96,4685720721840937345044),(97,68010047306143817268822176),(98,77078356151938674937495767),(99,7674624743720103247912),(100,1002816060207582233216747094020),(101,572010484829167686),(104,10330568516987066195975),(105,8377402720568368475406257415856166),(107,140204712640686),(108,138552692973661),(109,9445872500154973216928),(113,77077212075463598836686900),(114,574473397533615127269223890997),(116,1042469140390452417533277610009),(121,1823973793681547270),(123,391859900516638745),(130,972878685320454279),(131,4686035974915774218269),(132,51343540962837332450311918888868528169),(133,84122639949876),(134,4685909891720541372436),(135,1153061707440627872),(136,17282053248811273806551123588829839368),(137,1031442526463115316),(138,118208037330996),(139,86321931657268),(141,84122639835188),(142,1072087509819083444718221467677),(143,117108257234996),(144,1148553160010440756),(145,5192923331761572758882568539619532),(146,117108525670452),(147,117107988668468),(148,5756068780064155664437),(149,9002857885867223064628),(151,3837107434709196111889),(152,4612235508163019161636),(159,1130522268021588116),(161,12282175633),(163,9002857887516893413428),(164,26297272838396777641328665),(166,140203303567484),(169,8412152194057900466201),(170,10367633172710677717024),(173,11437445230550092996630),(175,1000352277245385480323903832096),(176,125909182619857),(178,569519521424225352752196542505),(179,140203102314711),(181,1878068120661958733),(182,125909182619801),(183,1139536064345776180),(184,3579091736499086163988),(185,123622995624119417853706265),(187,563000536660877332),(190,968375085693083700),(192,96719821601908399926353936),(194,1148557008167354556),(195,65289853522525512661106820),(199,65288783381671362860073000),(201,9002839860471919697972),(203,631424986976103888759909777431),(204,9445746396616359346380),(206,17181745367),(207,31133566480215799031472148),(210,15385147560759206051860),(215,70126147029240944149037108),(216,4612122919274396745760),(217,309515538777373061912037949457),(218,108211478896886720404004943),(219,240186059803931909357631078412),(220,343045504282601040517520241237607874347049),(221,38387896246749454301323311),(222,9408870920664265203808),(224,623995532835148849702751412388),(225,255044061059598031454329839623),(227,103366375022644),(230,31435871780660140451487751),(231,38386973855493774584840214),(232,314466089861098488447522545689),(234,1878069771338424340),(235,37782068079683264107937804),(236,1108011416911536168),(237,972878135564640404),(238,1139511322648936488),(239,9799016488),(241,255046176679849913798575333396),(245,1126023616599310493),(246,122060220833949),(248,14362312789),(249,9002839868169239298100),(250,123709353992340),(251,31133566403657354145243156),(254,29318738769638769375232020),(255,12416393256),(256,130568674459805665699946528),(257,9002857885867223187508),(266,15101255764),(276,12416639028),(277,9002857882567748780084),(279,1153049062452437032),(280,846777896022474804),(283,9335083943819738267793),(285,270238519308484625),(287,103916265185332),(288,684600473298567201),(289,16443416628),(290,16443547700),(291,15385147560757058314260),(292,90718635196456),(293,125905154768936),(294,101717106917416),(295,101717107744820),(296,127008962437172),(297,15638241320),(298,125905155432500),(299,8449599694783843311657),(300,1026915284114505769),(301,224858516987950),(302,12282388532),(303,1148557008569876533),(306,106389051217826614836723729),(308,71947041395400895349816111510145146898),(309,102),(311,103916399468596),(312,3837386685925652897799),(313,100617059360808),(314,3468379716619109343251),(315,139100905775156),(316,100616522227752),(317,9445746396616359346336),(318,8117540287063797211188),(319,563003286044172317),(321,1908776),(322,74357940746170611323273268),(323,1035923583015108649),(324,12416639016),(325,833265996822650921),(326,968375087236645017),(327,140204712583220),(328,104465886642228),(329,100616321007668),(330,38387896273767753061204000),(332,89462466222551896017911816),(333,1108013066782711860),(334,1153060607929024669),(336,97318524297256),(337,1108013066178732084),(338,12415565864),(339,140200014716980),(340,334876567481069738276954431220436457169046),(341,9002839868169843277876),(342,8560118009300832780328),(343,38388006895682650913808439),(344,139100905914420),(345,8560118003803140194344),(346,9076626847213594787892),(347,8560118009300698333224),(348,122113314269310596937883665),(349,6267574083974059259697620790468649),(350,4648863265240792809516),(351,1108009217821343894),(352,1022420481855488052),(353,93997819861729392307134505),(356,1022418281489924148),(359,15385147562959034818613),(360,309516143240260355626199490585),(361,7859141735599918260276),(362,1387155418165714973),(364,9224385462233481183389),(366,104465886666804),(367,945860545741162890045994811443),(368,7969822190145161437236),(369,86321663098932),(370,334868425006158878981085576100865294729245),(371,8449437545957482864692),(372,77077433729162197888901272),(373,959382179619577908),(374,135254426157096),(375,15385255662543895494709),(376,8449437548705657290792),(379,1112492474402897972),(380,15237452002731508555814),(381,1648386740299874367),(383,140204712886460),(384,9298190456225833353268),(386,855785096552194183),(387,2576175538225296837350347172691997),(389,2287643992258695634966),(390,1031424930250530868),(391,58488547073515932024524565088693387292),(392,103915594154037),(395,1148513574035103796),(397,1031427681042202664),(398,11806488217656794456093),(401,1108019663248744488),(402,114852565022341691370676284),(403,14906365357681660993574),(404,9002857885865813893172),(405,38387453524891682654838822),(406,4685968447862754172966),(411,5132024103121147959955592934727816),(412,1139527816062410804),(413,19042574141505591390339090),(414,140753058865204),(415,1044961022799028276),(417,314474553005990655443782287404),(419,140751985369140),(421,135254225911848),(422,14295687208),(424,127557778481204),(425,38387896273771601955577897),(426,139103590686935),(428,8117540287063797563444),(429,886396201694713413435002290217),(430,959370087072161844),(431,76472897014360891016536116),(432,11400583290142939725862),(433,1148541614534615092),(434,702645114753835061),(435,7932928714642998607924),(436,950360687451996212),(437,9298113876332685008950),(438,1265541735216627734),(440,135254360293529),(441,103367843513969610435272711),(444,76774980719650129333895310),(446,29319882571365127322697757),(447,17114636513),(448,1148555360443424943),(449,1153056759033831476),(453,29319845686869884097708052),(455,14227914836),(456,77078097897519442973646900),(457,314466089565865014876189204505),(461,9076766458802043297844),(462,27808430027330176501858324),(463,18135842833758628912242693),(466,1108011416911544360),(467,9445881522749001269438),(473,139102785028150),(475,123709353599109),(476,1148541614333288500),(484,14906410393677397753885),(488,1711436584052023325),(517,4685968444562810036279),(521,55011880739633654970171446),(527,8458309563629885174702225714749481),(585,224306412503116),(592,1585320401457225760),(598,9002997515050206601364),(604,972894629849669648),(606,309514329740872973494287368224),(607,1035950524204638342),(611,11843381705806361255968),(615,279245718563242001),(629,85772108210197),(632,1135023664531251253),(635,8458299659199629899992081759641641),(643,1540282755445891091),(663,990910679573102740),(667,9261364524272049627284),(675,139103322202327),(680,999917878962077846),(683,140202229817479),(709,124826092304153396034289690),(715,1531277205459083284),(736,4685896366076239069216),(748,8302034751047588905117),(753,1540284404982276118),(754,51180470761051022679028470000407453737),(767,3542202753600629358668),(768,31133160660864922755940356),(769,31434358922440823179313160),(773,9799082121),(813,9298122900028573261874),(818,1148552060969165016),(819,3984960646211910934569),(823,1139536614907355324),(825,125908377272518),(826,139103322153144),(829,1062977070777794724),(837,140204712984792),(840,108210667240147478122979360),(860,12987070831176628543513),(878,9445872513898264248477),(884,1108013065977659545),(900,1927607717301207090),(931,562982392705581078),(973,3578947602616963858461),(976,139103322169528),(985,945824577910272770929064509484),(993,12416393268),(997,9445881522749001294014),(999,1153061708313116862),(1000,1441220602986995729),(1007,4686035995257209282592),(1009,216055242866692),(1012,11437445226701668032534),(1014,222652312633348),(1015,224851335888900),(1017,29319661129369800717606937),(1020,3547445),(1022,13134545706772720951337),(1025,1878069769794920477),(1028,2988723844902211919876),(1029,3318031),(1030,3547409),(1034,7674566190327542120583),(1035,1013431976714248337),(1039,3449113),(1042,3547417),(1047,3318043),(1054,77078245408419438575182007),(1055,2140043011473245519876),(1058,3209972179399069605907),(1061,3449129),(1066,217707194990636),(1069,224854020571180),(1073,216060075294796),(1075,7969822190145430036613),(1085,3547447),(1087,222657145061452),(1089,4612235513110284541984),(1095,3547457),(1097,15053115173532311601228),(1101,3099395315889445421062),(1114,38387896273747409478328345),(1120,1720444885033271351),(1124,135255501217976),(1125,139103053717710),(1137,26296424243129542303227924),(1144,14056905430107952029764),(1150,3449191),(1151,17114603665),(1157,59153161086265785941850845480564891684),(1164,959367885968556165),(1167,4686035996358532849689),(1168,1139536614907355284),(1171,9445881522747256512685),(1178,3137857),(1179,139103322153108),(1192,140200014921881),(1202,12819341489),(1215,37782363340203724858834988),(1216,11363649245956488470569),(1227,267426182052009764086845087780),(1229,2287643989510319243286),(1230,1139531116745236676),(1232,93997782959210404992327709),(1235,26296350433634148407255060),(1238,232759023736076107084845989908),(1249,999887088206897294),(1256,232759023736076107085114449942),(1275,1720444885033271358),(1280,31435871731111196889522201),(1282,3416421),(1287,3383639),(1288,3383607),(1291,3416445),(1292,37782916796576829731733536),(1293,37783433323428041827393568),(1297,1441205211099373585),(1301,1265563178176782358),(1308,117108525670534),(1310,9445872497405791477908),(1312,140204713017564),(1313,77380661308242536427020448),(1315,9408839395470833500310),(1317,3383679),(1320,42540427933790799723709891247849513001),(1321,10268893316),(1322,123709488226454),(1323,10330559503190271901704),(1327,1441221702901375008),(1330,14563311640),(1331,9003002016997009727636),(1333,139102516355100),(1352,1148519072331612310),(1353,3416405),(1355,1441176622521909277),(1357,29319919527919614859411478),(1358,29319919527919614859722784),(1360,3514721),(1361,3579091739246187642912),(1362,30528955852337957577236509),(1367,123709488251063),(1371,14631444625),(1374,38388006922700398239588400),(1376,15237402456538739040278),(1378,4685720720192743718944),(1384,1860020734655873062),(1386,16576921686),(1388,6287802019076571733857219320627204),(1389,3514653),(1390,84122639433780),(1391,3320765255823988736044),(1397,118210855846020),(1399,1148552060969165015),(1400,37782510923154717495468049),(1402,114861087508177387602452557),(1405,121510330744989),(1408,3416373),(1409,1153060607593439420),(1410,117110270566547),(1412,140753863360536),(1414,3800421137435417001991),(1415,222105577119788),(1420,140202431127709),(1423,2213848007116409045024),(1425,3514709),(1428,1044953874766004359),(1431,1720444883154198590),(1435,15384967400829514850324),(1440,8302034753247350333585),(1443,703187724824897537175839735820),(1445,100615582834820),(1446,4686035991410394767380),(1447,2213825479221123923976),(1448,26296424243129542303285273),(1450,3121461),(1454,37783433282875301464145940),(1458,38388006895682650913603616),(1459,972894631258988692),(1462,117108257235078),(1464,972894629849669777),(1467,1441220603456757785),(1474,4686035995257343541280),(1476,4686022485557973057568),(1478,31133308234798268361678855),(1480,4685936918815998140441),(1481,117112150016204),(1484,3449175),(1485,1724930340168548422),(1487,38387896201690914952200230),(1490,76171329691790631067287748),(1492,3320765255821304053764),(1493,37783433305411993916112928),(1497,4685743240939995168800),(1499,1148541614467727558),(1500,139102919516317),(1501,1589804757013643302),(1503,1441221703438303264),(1506,983009019209883096316450643986),(1508,38387896215219308503482400),(1519,10921215611965601529864),(1522,13023815693936053395461),(1523,38388006886672702141603886),(1527,3579091739246321958944),(1532,563017030140674077),(1534,123709488275639),(1535,2287666510258040471572),(1536,70126184012817578937352326),(1538,140753999036629),(1540,563000536660877337),(1542,140204578291884),(1543,4612235516959716245536),(1549,2007092),(1550,828750302635262036),(1555,218254266122244),(1556,4612100396326377136148),(1557,972878685320454292),(1560,15053106167432971141196),(1563,4611965271844411719712),(1567,10330424401798990340103),(1569,1441184868859060241),(1571,2089298656513848450872936084185092),(1572,563003285439946777),(1576,217709342736460),(1577,4612172457767900258321),(1579,15385147558010427047996),(1580,3210116305033915244569),(1582,17249067132),(1583,17248010364),(1585,8302034751047588880529),(1587,3320801285721727492102),(1592,38387232159456451411697686),(1598,18740379517029239962648584),(1600,1265558230038773780),(1612,38387453520386983515840553),(1615,27808430166941764950343700),(1616,1148553160883396798),(1618,1824004580007124998),(1623,126035128835757662777286697),(1625,38387896201690915220488221),(1627,15790975927630359339028),(1633,135255299989688),(1638,38387490413869084560539692),(1639,120960574963908),(1643,886396201694690895436865437737),(1646,9445746394417134698656),(1649,1135042911153168597),(1654,8301863581822666064019),(1659,123707340300424),(1660,936845490053595281),(1661,1711436586065502237),(1662,138551150108828),(1664,9076874545743393079471),(1667,4685968442362444513312),(1668,93997672215712058747043860),(1673,9664077865),(1674,93394131737687874263891990),(1677,1711437685778513980),(1678,1071978770998018193),(1679,125908376912020),(1683,954848893111279751),(1686,76171329691790631067328708),(1690,1720444885033402430),(1699,563017030140936221),(1701,3579051193653321211926),(1702,3579051193653321211912),(1705,1787959290313760772),(1708,886471457400942560273295024160),(1714,309514329408786528776199782420),(1715,38388006895683750760792096),(1716,4685909893919564873760),(1717,93695551441256352915464217),(1732,8322211925),(1735,1139529467276443853),(1742,7674638256169058181253),(1746,208915598639163),(1751,405368501919383568),(1760,1153061709319749815),(1763,1153060606586691772),(1764,10330559509787811454981),(1770,2515249074903823188992562502352900),(1774,881516070503235683983752314957),(1777,115465402853049207104331808),(1778,1441221708136013856),(1786,10367538570177045381128),(1789,115154243070420634778779670),(1790,29319919527919614859599897),(1794,4021840617514677665836),(1800,279245718563225617),(1803,13245230645675735433224),(1810,2941239),(1813,1783495277937418316),(1814,4685896367176019271718),(1819,1135033014474604692),(1821,31133566412661804285370376),(1825,12544240884268098854917),(1826,12987070831177568526368),(1827,12987070831176427241489),(1828,1585335794821480477),(1829,29319919473846178935898120),(1832,4685743240939995267094),(1836,68010268689594547740868765),(1839,4612140932570307436576),(1840,1040453574142926998),(1847,1044953874766020741),(1852,981902380739747991),(1854,1720444885033271343),(1856,9445881522748464226476),(1859,139103321907353),(1860,1819515276245696551),(1870,135255299915960),(1872,972878684850626695),(1874,66796730625444760787353622),(1880,100617260753049),(1890,93394205601235258371964972),(1893,125908847091925),(1895,15369691320),(1904,4612122917624860639254),(1906,14020966716625668907040),(1922,990910679572783237),(1925,140202162692249),(1927,1031443076219551892),(1931,28412966877236173258014740),(1933,31433842382079911780335633),(1934,125909182669013),(1936,10367642179909597126688),(1943,36875853429412795251048468),(1951,1441205211233591313),(1953,140753999012056),(1954,1720444884832075831),(1957,7969822190145430036631),(1958,141304157626592),(1967,12987070831176964505625),(1969,4686035998007800291353),(1975,118761685901447),(1977,15101255815),(1983,38388006895679899986894865),(1985,1724948479425716256),(1986,1261023840260243476),(1991,11437553330685045284889),(1992,138554371571901),(1994,1711436585126035509),(2010,7969822202790015082631),(2012,140204712853688),(2014,9335065929974743187652),(2017,8302007711856162185364),(2020,15369429145),(2027,11806479210458009477145),(2028,7969952820925654245509),(2032,6287802009404685512048074960191492),(2038,1837528577726980174),(2042,38388006954232195318456352),(2044,15385147560759206117436),(2046,15101280465),(2075,1148552060499321016),(2076,1148552060969164984),(2109,38386900045993434027507756),(2110,123709689569425),(2114,126452360929359),(2124,1475820599486753849348),(2134,1022632168259496368033604354070),(2141,5755956176875372060692),(2146,1783478785128718412),(2149,120960574496901),(2150,8117540287063663362181),(2155,11437445230550093045801),(2156,38387195256953955764576297),(2166,10773132750418941878293),(2182,38387195184879868917915677),(2187,14020088513050138288205),(2193,222109872152620),(2209,115465033918169381509677135),(2211,1711436586065633325),(2216,11363649242107258052628),(2221,1387164214124453908),(2241,139103322218702),(2266,88520953921552),(2272,12819292332),(2280,1387164214124494893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8944f582e512f9 0xe641468e87040a 0x270486c89b302ae 0x277c00d89d70016) (w 0x3c3a1826b13da 0x2e00a8035000a 0x1f542f281091381 0x1ac4040872b0eea)) (q (w 0x335a00dc3310ca2 0x4c436688fb0ed6 0x6c4f583d7195e 0x3c11a83310cce) (w 0x6c02589b28037 0x9ac4ef800f0002 0xd400280150016 0x2e3868536800b))) (q (q (w 0x3e10983d513a1 0x285c07580390131 0x21cc47182f31602 0x3e3c2038e510156) (w 0x1d9c1eb8331027a 0x6e201883e802b 0xdcc250889b0ff9 0x9a446788e711ee)) (q (w 0x3ac07e82350d62 0x1ac415d40298426 0xbe466b402f9302 0x219447d86cd0a76) (w 0x32bc3338651005e 0x1eba017c2671302 0x38943f440359736 0x3a243da403999ae)))) (q (q (q (w 0xec3b78a4b0fda 0x221c11e823901de 0x3042e0830b1712 0x8341ea831d0f36) (w 0x2a7201dc4070662 0x12e10685b704fe 0x2b7c587876b17f1 0x2db40c8408190fe)) (q (w 0xb3c00b40899d42 0x40c1eb8a1718ae 0x41a00bc5af02ee 0x15e404440998416) (w 0x273203cc07903fe 0x17dc4f64089800a 0x2de119839e8157 0x1c5438c8d8f0245))) (q (q (w 0x277a05ec72b180a 0xec11680e71a3e 0x27041ea8bb30182 0x362405589ed1366) (w 0xa0a01dc20d0112 0x1f546028fb90516 0x1cfc4da89a90766 0x5a46c483d50fe6)) (q (w 0x306141814c8157 0x240c200831919ad 0x277c08e8a51154a 0x1dd43458f430d5e) (w 0x27944f58c5d0e56 0x30439f80010662 0x2ac4d98d8914ca 0x270201dc0890076))))) (q (q (q (q (w 0x6a055cd89069a 0x9d45f78aa30276 0x27b42fb81d1001e 0x3e1ea80ab016e) (w 0x2c7c511893505bd 0x53c11a894f1a26 0xe6401989df16e2 0xf544f689670bee)) (q (w 0x3c4e08a65069a 0x612007c7451b12 0x370406b87cb0622 0x1d144f58c5d0836) (w 0x22401d820d001e 0x1604141822e801f 0xee05889ec8037 0x26ca055c5b707c6))) (q (q (w 0x1ba432d404f809e 0x26cc4b3833103fe 0x1cfc3c180050506 0x397c01c40b1809e) (w 0x99c61b8401005e 0x277c019865a805f 0x26cc4b38331005e 0x2ac02780b113ca)) (q (w 0x16dc1f18783000a 0x8340008089001e 0x442fa8808805f 0x1ae45a380a9059a) (w 0x2b6c5bb817b0c62 0x32dc444881d11be 0x16dc1f180f5048e 0x1c4c4a887dc8023)))) (q (q (q (w 0x16043a283230036 0x10bc0a18d128073 0x277c01c8caf1112 0x22400889671f92) (w 0x3c2db83e30f06 0x275c4be820d005e 0x463a281d8801f 0xffc1c4832f17fd)) (q (w 0x2db41058305008a 0x2dc47e1894f01ce 0x15fc1ea8cf7029e 0x9ea017c3990e8a) (w 0xa2c3608183014a 0x174c33a8937017a 0x4a201cc7db0af6 0x3ef425f850f219a))) (q (q (w 0x3a1c218864506ca 0x29401c81f71ffa 0x39c360828313be 0x27042e98937017a) (w 0xc3ed83d513ca 0x400289eb139a 0x3d0a01cc00f0af6 0x259a022c57b19c6)) (q (w 0x253c102820700f2 0x19944f68099020e 0x346c4f6404f8e5e 0x1fe400d89330fb2) (w 0x31642de82d512ce 0x27344d9804f1382 0xf8c007857b000a 0x33da027c2830072)))))) (q (q (q (q (q (w 0x16f4604896700fe 0x3c027834d1382 0xa2c464404f8072 0x1e6360816d19c6) (w 0x1b3486b890306b5 0x99c33389a10032 0x27944e689b313be 0x3c000800500f2)) (q (w 0x13c01c83e30f06 0x27b40de89de8033 0x4048868967033e 0x27344d989c118b2) (w 0x4002801913ca 0x13c007857b0c4e 0x844e181288033 0x122c71b849b09ba))) (q (q (w 0x18e432085d10ce6 0x110402280e51ffa 0x1e62bd86c11e3a 0x16fc4448de51999) (w 0x2d7427b8ec50b56 0x8d435891511106 0x27b43b3807913be 0x27941f187830af6)) (q (w 0x259c10380f50002 0x310c47f818080f3 0x277c8a88b011112 0x3d403c87d9008a) (w 0xf8c3c1802f12ce 0x1f440a1894e805f 0x200c604888912ce 0x273401789c10b7a)))) (q (q (q (w 0x1401c804f0032 0x126a007c97d001e 0x34b200cc99d00d6 0x11042458ccf0e46) (w 0x2ca2017c5750e5e 0x39c51c838b09ca 0xe62ba84411c6e 0x11610b8069031d)) (q (w 0x6605984310031 0x95a027c2190115 0x85c0ed40699e0a 0x1e6187863080d7) (w 0x26b407385751479 0xbfc04b83c50bde 0x4f4044c9ed18be 0x270400089e51722))) (q (q (w 0x22e10989eb1b12 0x22c04bc34d1365 0x3c6c489c10bc2 0x144e689d713d6) (w 0x178c250890a8133 0x233c47388f707a6 0x21146388269135a 0x194411a86b10052)) (q (w 0x17dc2ba806913be 0x27ac2f0800113ca 0x2241098d891382 0x36244e089eb0bc2) (w 0x84c00289cd001e 0x1ff2044c09913ae 0x4bc47b894f0032 0x8d4358802904d2))))) (q (q (q (q (w 0x104034800d13be 0x44f285f70aea 0x22c4d98b050426 0x36244e089eb0bc2) (w 0x8d419789968033 0x97c18489df071a 0x3a0436e83c50d92 0xbfc520841b124e)) (q (w 0x644f68c5f0eea 0x2640448133026e 0x279404589b30e8a 0x27ac2f089d70002) (w 0x144e68d891382 0x29ac4b34019801e 0x6ac4f589c10032 0x144e68d89001e))) (q (q (w 0x1f6c2b8829c8033 0x362400c89c113d6 0x660078005139a 0x121c600845d15f5) (w 0x110402881df005e 0xa62ba82830002 0x6cc0aa909902f1 0xf5c22986010b66)) (q (w 0xd82017c2131dc2 0x24348e8826d0dd6 0x43144318adf184e 0x2b62020c6510662) (w 0x3e548e8893310f6 0xcc42d986cb1a2a 0x1040e187ee80a3 0x131401780510926)))) (q (q (q (w 0x101458c8b670936 0x1d1c07380f901d6 0x269c5a889ed1dc2 0xf5c1098b91027a) (w 0x15d401489b313be 0x27944e689d7069a 0x1e0c0078001000a 0x72c0cb40298032)) (q (w 0x38dc01c871d0836 0x16842ef8ba50516 0x110403486c11d3a 0x15d40b4872f0002) (w 0x13c4d9402f8e7e 0x310c6b583ff129e 0x3c44488731fae 0x641eb800113ca))) (q (q (w 0x144e685f713da 0x10635884f68073 0x27b401789df0072 0x1e0c00785ef0bee) (w 0x144e6800113ca 0x84c00c83d70aea 0x38dc17788de805f 0x1a42d085df0c62)) (q (w 0x124a01cc5750f06 0x237c47d81731ab2 0x12f42d98041103a 0x6c401c89df046a) (w 0x15d41eb8213005e 0xa44f289cd13ae 0x640078001000a 0xbe03589b28053))))))) (q (q (q (q (q (q (w 0x7fc00d8f4d0695 0xe643f489b28037 0x88c0c481910266 0x21cc511894f00f6) (w 0x6c35884f71112 0xf5c08c803313be 0x275c4f2896714ca 0x1e0c00780010052)) (q (w 0x92014c5190032 0x52012c72f03fe 0x247c03185fb041e 0x259c4f68015827a) (w 0xd3401286651366 0x15c439781ab0506 0x13e405980c2804b 0x310c4a7821b007a))) (q (q (w 0x2d41db800d0baa 0x299a01cc72f0ae2 0xe44b38119044a 0x277c358841f1112) (w 0x27341eb802500d2 0xa42b885d513ca 0x3c00080050e5e 0x39c02240258032)) (q (w 0x3c0ff858102ee 0x275c27889c101b2 0xa601280190f06 0x3f8419380610531) (w 0x21cc42487ff1446 0x5c3f687e31112 0x13fc1988b0d04ce 0x40c0788c4907ae)))) (q (q (q (w 0x5dc0738581005e 0x270406c84f10052 0x144f289cd13ae 0x643c1800f0002) (w 0x3d2c0c74017804a 0x290c042402983fe 0xbe113803720fa 0x10f405984bf0901)) (q (w 0x13e45a086090936 0x2cdc3318356806f 0x333449c8ec503aa 0x30a42d485b90f66) (w 0xf5c3288f2f0666 0x451a01cc4ff0ece 0x17bc01c915b16aa 0x277c0f58ffd0c8e))) (q (q (w 0xc8c661870d0e22 0x26cc3a282890af6 0x44f281ab002a 0x3f461485a10ece) (w 0x944e083d70436 0x3c00c8005139a 0x1b0401b4015802e 0x277c4a7857b007a)) (q (w 0x86c00a81e30476 0x44f28c290b42 0x944e083d701fa 0x6400b8005139a) (w 0x1340074005801e 0x1600b800513da 0x27b200ac02912cd 0x15fc00a40298092))))) (q (q (q (q (w 0x33b200ac967044a 0x3ed4433800d1696 0xde112857f0732 0x2e7c68985ef102d) (w 0x99c2038abd0b42 0xdc4d983310146 0x259c00089e50ece 0x944e08005002a)) (q (w 0xa400b800f0032 0x5c0028967044a 0x114401a4005801e 0x6c2007c5fd0dc6) (w 0x3ac415440158be2 0x1d14000821f029e 0x354c41540178732 0x9613983848033))) (q (q (w 0x36740068067011d 0xd62d98c308053 0x1da42c585070329 0xde50785f10a0a) (w 0xe62fa81b50c69 0xb62020c60f03d9 0x7d401e800b1726 0x2e10d85d50ade)) (q (w 0x58c3a885d9057d 0xa655b8028807b 0x270201cc03915bd 0x46d461540459b12) (w 0x15747b788ca8093 0x144f58ecb0226 0x1415283a4809b 0x1b040218486809f)))) (q (q (q (w 0x157c220811308c2 0x19ba021c0050e86 0x144908675047e 0xce019896680a3) (w 0x26cc3a282291191 0x279436080051722 0xcc02889d70002 0x1364f5804d139a)) (q (w 0x15d4360868b13d9 0x19e2026c9eb009a 0x96c01a40518582 0x18e50880d280c3) (w 0x3812033c2151399 0x259418240698946 0x9e412682ad0566 0x1f741c1406b800a))) (q (q (w 0x273203dc00512d6 0x3e4433c40438086 0x22e8da8c1c8113 0x11043608161008d) (w 0xe2a047c9d7000a 0x3c3c66780e70b42 0x11c2728d2d0e46 0x1e0c12284410d82)) (q (w 0x4f41098005009a 0x42b2019c0430066 0xcc04740439422 0xc02019c9b30aea) (w 0x1402687830aea 0x56416e800c808f 0x8a412e841b1522 0x8a4023404d800a)))))) (q (q (q (q (q (w 0x452019c0050066 0x1c045684047800a 0xf745fc8429110e 0x16bc157408f841a) (w 0x1cc02840999b12 0x92c15b824505b6 0xcc4e04051800a 0x18dc2f9806880e7)) (q (w 0x24fc3c38de30c62 0xf6c04188e71266 0x1a610987670fbe 0x3246d28ee50171) (w 0x223c4128a17187e 0x84c47388df17ca 0x66c02e80188107 0x352c1c983a9019a))) (q (q (w 0x129424f81b71a9a 0x18c431b85f91b5e 0x38441048d690b62 0xe741b64019880e) (w 0x11d42ac40a382ea 0xd444b340a98aa6 0x1b044e08d89139a 0xa8a055c0050066)) (q (w 0xcf42c087dd0e7e 0x1e0c31386c112ce 0x3752055c0050156 0x16c14b887b0402) (w 0x1413781468163 0x1a62d78068816b 0x1a24204833b0e11 0x3fd4076801d07b6)))) (q (q (q (w 0x4345b280cb1ace 0x13fc10987670bee 0xb44a7401d800a 0x341a016ce1103fa) (w 0x37547158d13210a 0x4cc09c8d53046e 0x3b3c15282130002 0x266a05bc005080e)) (q (w 0x2dc63e83770162 0x16b44be802d01f6 0x99c2b489eb0b62 0x101c6b48ecf054a) (w 0x317c109800113ca 0x27046c489cd033a 0x57a058c0050066 0x223c43d87ed152e))) (q (q (w 0x25f400c88e717ca 0x28c01681350272 0xcc4e084070426 0x212c5ef822a8033) (w 0x2efc562888b065e 0x31f409982371a26 0x101c76782a5048a 0x253a016c00504ee)) (q (w 0xb402a805f066e 0x6407384eb1772 0xa9462f82670162 0x2734767819d0ad2) (w 0x27040b489eb1b12 0x1b0400089e50066 0x6ba00cc0050426 0x39c11882c90382))))) (q (q (q (q (w 0x273409e84ff193e 0x91412582a51d9e 0x1436080331382 0xf140998b4e805b) (w 0x841158a471a26 0x1c94391805500e2 0x954222833f0916 0x17bc2ab80bb001a)) (q (w 0x3d7c722856909ca 0x20c4f689cd15aa 0x16bc016806905a2 0x1b0410980190f06) (w 0x44f282450cb2 0x26cc00280331382 0xb8c0d740198156 0x14125806d08fa))) (q (q (w 0xacc17e82c48043 0x2d401082b700a2 0x86002824b048a 0xb639f87d5074d) (w 0x117468e8303062d 0x2cc40a849b011a 0x1410c80e30c16 0x15600281f280a3)) (q (w 0x8aa034c0050405 0x14118406d800a 0x20e002812480e3 0x46a046c0050215) (w 0x1411f40a3800a 0x2c600281268157 0x90a059c0051835 0x1412240b5800a)))) (q (q (q (w 0x2e6002825c816f 0x9f205ec00504a9 0x1456e40c1800a 0x32600282848187) (w 0xa6a065c0050525 0x140e340cd800a 0x34e00282a6819f 0xac206ac0050555)) (q (w 0x1415a40d7800a 0x37e002815281bb 0xb72070c00505a5 0x1417040e5800a) (w 0x3be002812a81d7 0xbaa078c00505cd 0x1417b40f5800a 0x3f6002830c81f3))) (q (q (w 0xca207fc005062d 0x1419f4101800a 0x41e002828e8207 0x5ba084c005068d) (w 0x141a8410b800a 0x45600283588227 0xd7a08cc00506b9 0x141b1411b800a)) (q (w 0x48e0028250823b 0xda2092c00506cd 0x140be4127800a 0x4ae00283388253) (w 0x93a096c0050705 0x14114412f800a 0x48600281208263 0x45a09ac0050f85)))))))) (q (q (q (q (q (q (q (w 0x1408f4117800a 0xae002802a823f 0xb8a071c00501c5 0x141c84139800a) (w 0x24600280908287 0x92a0a2c0050549 0x141484147800a 0x53600282488297)) (q (w 0xee2011c0050045 0x141cd414f800a 0x556002819282a7 0xbc20acc0050635) (w 0x140ee415d800a 0x58600282ec82bf 0x9020b6c00521d9 0x14043416f800a))) (q (q (w 0x16002809a810f 0x18a04dc73f0241 0x2340c5406384ce 0x4140758a53001a) (w 0x15fc075c21f011b 0x275c082c967026a 0x644eb41218032 0x21ec19384268033)) (q (w 0x96c03a893f111e 0x1b94371887f0926 0x16e42d4840704ce 0x2a4c0b5809280eb) (w 0xddc22988731a12 0x24e133813d0292 0x19ec3928f9100d9 0x4e405e84450206)))) (q (q (q (w 0x3dcc10d80910bb2 0x1b62b180b70c1e 0x16f41ee82070075 0x1b044f5806d12fa) (w 0x270400c812106aa 0x27b2036c7ab0066 0x1b600c806d02ce 0x176438b808901f1)) (q (w 0x1b040a3804f028a 0x17bc049821b0af6 0x3dc48f897d001e 0xc05b8659080e) (w 0x1d9c00089e509fe 0x3e01989c11b12 0x2734007837f13d9 0x26cc090801900da))) (q (q (w 0x660a287a0801f 0x13e00782891d9d 0x1b60398d89139a 0x2dc07e81550019) (w 0x259c0078289028e 0x5640a3825300d6 0xb5c7024089801e 0x25f43c781d70946)) (q (w 0x842fa8f5f1262 0x94c0b888df1646 0x6942cb80150022 0x19644eb89cd01b2) (w 0x39c0ac83c50066 0x3c011828902ba 0x1b403980890f06 0x4e485d4011809e))))) (q (q (q (q (w 0x40e403589cd13da 0x1cc027801104a6 0x5640a380b700da 0x3c144815d01ce) (w 0x3c0988ece8023 0x39c1e280688043 0x8601089cc8067 0x4342d780331755)) (q (w 0x3c05c80b70bee 0x72019cd890ece 0x330c4eb404f8b5e 0x4c43a280230066) (w 0xce0108073001e 0x6e2035ccfd050d 0x106c00380cf01e2 0xc01989ed009a))) (q (q (w 0x843a2813100e6 0x4400781230172 0x464077800c8007 0x15c04a400f816a) (w 0x492008c0af015a 0x54c2b58e6102ca 0x1c2010c751025e 0x46400680b1029a)) (q (w 0x39c09980c88067 0x39409c806880af 0x2f245d583ff078a 0x1b605c87670166) (w 0x1c63a1856902c1 0x37c4b34073939a 0x113c16183768113 0x99c2a9854f0266)))) (q (q (q (w 0x25609a80888127 0x1cc06f804712cd 0xc04a40478006 0x18c5978c66812b) (w 0x180c44380591496 0x1274689894f085a 0x32648428371043a 0x277c357840704ce)) (q (w 0x25f4106800113ca 0x1d7c06f89670252 0x15a40398047012a 0x11e00180b30e86) (w 0x55c00281e50041 0x259c09480471366 0x1d0c039809501be 0x349c14340058006))) (q (q (w 0x1b2c04f402181ba 0x303c3ef832b0b82 0x101c358876707ba 0x144eb404784ce) (w 0x166133832c800b 0x2bac23c80a30319 0x37c4af40638176 0x1600289cc812b)) (q (w 0x9cc13c80d70065 0x1c641a540338512 0x63204fc1450182 0x16840e7813300fe) (w 0x2994203820d013e 0x4ac4b380c312fa 0x14e40f8814513d6 0x2e444f2407f800a)))))) (q (q (q (q (q (w 0x2704000800500fe 0x1fe002853903e2 0xcc0af91c10709 0x27ac4d980b90e8a) (w 0x7c44e0807f028a 0x259a019c0050a72 0x3d8c01987830036 0x257200dc033000a)) (q (w 0x2644b9407f8132 0x6c04c89c0813f 0x26604b801b800a 0x72046c2170119) (w 0x1e0c4d489b106d6 0x277402789bc803b 0x15c54d40a38006 0x17dc27f85af021a))) (q (q (w 0x1f740278b0880af 0x6c04c89e51382 0x405980330f06 0x2eea00dc0050f56) (w 0xdf45e486310e02 0x170437286e307b2 0x99c35880591c5a 0x3a92019c20d080e)) (q (w 0x246486584fd0266 0x2f14628404f81ea 0x84c2508d8900f2 0xf640e88aa280b3) (w 0x1e610985f70632 0x16204cc76f1965 0x292c40f8aa1165e 0x221c445888d098e)))) (q (q (q (w 0x9d404c885514be 0x16603c82130bee 0xd0c318803711b9 0x39f201bc5f7199a) (w 0xc08540799f06 0x2b600189de8133 0x49c057c0d504b1 0xc86585310e4e)) (q (w 0x2f608f8966816f 0xcc4d981870235 0x4d405b804f13ca 0x432b80b30bee) (w 0x259c001820d0aea 0x2f4056809912fa 0xce00d800513d6 0x1a412c879d0055))) (q (q (w 0x2e405980cb01aa 0xae00181090262 0x392c59784a11b5d 0x3c8402e8a4b11ce) (w 0x2f14613881b104a 0x52c1ff80591c22 0x26cc01580e70162 0x25f45c88b8d04ea)) (q (w 0x15d44f289eb0216 0xc10980010bee 0xae00d80050066 0x2cc019c7dd1611) (w 0x4d408f808a809f 0x24f45508e4912ce 0x1eac0278f7f1182 0x146400d80050bee))))) (q (q (q (q (w 0x2e22027c02b0f06 0x1663b38d6700c2 0x20bc01a80370529 0x164201912310b6) (w 0x286c441849b098a 0x6ac0418b67095a 0x1d9c20989af1362 0x17dc10980791ec6)) (q (w 0x1f7408440378006 0x43d58575006e 0x13c00287830166 0x122015c02b0036) (w 0x27c09a8581022e 0x17dc6a38f7f00fe 0x2cc3d580330ece 0x6c01580450f06))) (q (q (w 0x379401c4033800a 0x223c5cc88fd1542 0x1ecc49f893b127a 0x25cc358806d0b4a) (w 0x1d140988057071e 0x28c50d888300f2 0x3d8c109801d1a8e 0x2cc00080050bee)) (q (w 0x1402280330ece 0x164eb802b0036 0x4a2005c0830015 0x259c0028135043e) (w 0x158c01e401b939a 0x445a00ec21b0c1e 0x1d54737402b8d96 0x24472c8cdd01de)))) (q (q (q (w 0x183c2b280b31ffa 0xf1428887270436 0xfc4f587ab0076 0xce002860f0aca) (w 0x138c00f854d06f1 0x126c050809d001a 0x83c4a7907d18c6 0x1b8403a85110066)) (q (w 0x26cc2038c990126 0x194400d86270f56 0x2ec056800113ca 0x1044e0821b0e86) (w 0x183c2b2803f13d6 0x7403989cd000a 0x17fa00ec005139a 0x2e242df85ab210a))) (q (q (w 0x189c20387df116a 0xf743b38207000a 0x27040738b4c803f 0x2ff40b180c909fa) (w 0x27ac00f89b3155e 0x2cc00d8019028a 0x44e680050e86 0x295a00cc01d12fa)) (q (w 0x295402f81331bea 0x8848c18d13129e 0x36c13380670c8a 0x151c08489b31ffa) (w 0x44f285650fb6 0xe2200fc9cd0c1e 0x2ff40b180c90042 0x11c4d980b90262))))))) (q (q (q (q (q (q (w 0x81c00c801f13d6 0x2b4313801d12fa 0x1d0c059801b02d2 0x2734002800113ca) (w 0x1ac40a2875e8033 0x15944f280190d5e 0x273400080b30e86 0x34d200cc0ad000a)) (q (w 0x292c56083770d1a 0xae4190401b9422 0x2f9c43f842710c2 0x22e447691471bba) (w 0x6ec00d88871252 0x101c09e80ad0ca2 0x17ec2fe84ff0ece 0x52200ec019123e))) (q (q (w 0x56a00fc6850d06 0x102c49f907b10f6 0x451c015801f1e8a 0x4f4328801b1252) (w 0x13fc0568767080e 0x7400dc019123e 0x7e2b980ea803b 0x8600180af00a9)) (q (w 0x222c7f680e918a1 0x10a42fe85fb0d96 0x645c48c0f170a 0xae1ee80ad0ece) (w 0x5ac4fb91431125 0x22243f78a0f1496 0x3ec076813b110e 0xc7c70884cf085a)))) (q (q (q (w 0xce6c4876709fe 0x21546e480d100dd 0x24ec1e588251732 0x1e44fb8b89127e) (w 0x5e201bcd890ece 0x32046e440399456 0x4dc65287ed086a 0x329201dc4ff0276)) (q (w 0xe601c8f1700b6 0x327c40e80d11949 0x17f483d897f02d6 0x100c891803b0072) (w 0x1d9c44184ff0812 0xe605680191b12 0x7e0028135003d 0x2c0c08a8dc70331))) (q (q (w 0x24dc2e980a50156 0x142b887db0cea 0xc1c45a403b8006 0xf743a38c0f0fbe) (w 0x1d9c00089e5040e 0x101c00c813d015a 0xf4005897c807b 0xec4f5801f12ce)) (q (w 0xfe04b803d800a 0x3941c2806b001d 0x1d1409880b90002 0x3c1ff802a801f) (w 0x7c4b3800b12fa 0x8c002803b13d6 0x2e01f803d1366 0x2d0200fc1050009))))) (q (q (q (q (w 0x1b842bd8d1d010a 0xd4c227894f0bde 0x2804267891f12fa 0x3dc00e813d0036) (w 0x27940028407003e 0x27046c487670002 0x33200dc0190016 0x2e4002857f002e)) (q (w 0x5e00d89b30e8a 0x404034860b004d 0x2145c2809d078a 0x17bc27c8b410b42) (w 0x220c0198037129e 0x2cc2bd81610072 0x4c405c8767015a 0x6c4d987450046))) (q (q (w 0x27046c480050436 0x5c4b380190016 0x25f42758b4c800b 0x13fc6c48017000a) (w 0x1600c800b1382 0x33e406382a101fd 0x5e00289ec8017 0x662fa84510095)) (q (w 0x231c50b83251ff1 0x50422981cd0a86 0x6e2d784ff0ca2 0x5b400884ab0cd5) (w 0x237c1c5880d140a 0x1b2c72384e911ce 0x2b7c01a880b1076 0x108412d8b0f0062)))) (q (q (q (w 0x46202821307b6 0x28643c7849f11e1 0x6cc5d4401d8d96 0x194457880110036) (w 0x3b407d87471dc2 0x17d4109813d1aca 0x4627f85af1bfa 0x21c0718ab70015)) (q (w 0x2e420c80248017 0x58200dc74b0512 0x7e00b873f0b02 0x4fc297838115f5) (w 0x9e39f834a804b 0x259a015c07103e1 0x9c00b401f803e 0xac013c9c1028a))) (q (q (w 0x86403e800a8057 0x25f44a785ef01ce 0x3dc0088dfd193e 0x1c44e684ff027a) (w 0x84c00089df13ca 0x5c013802b0b5e 0x2e4d98003003e 0xa0c00b903913ad)) (q (w 0x2c008c1450166 0x50c24c8e788017 0xb6c1628c0d107a 0x1dc54d82b70bde) (w 0x13409980cf029a 0xa0c4e684ff1522 0x41c00d80d900e2 0x2cc0138519002e)))))) (q (q (q (q (q (w 0x2e40008657028a 0xc00587450046 0x4b44b3400b8022 0x5c39f8c5d14ca) (w 0x1014130808e8023 0x17d4132401b8016 0xf443c5876915be 0x314c50b8aa10d96)) (q (w 0x1f4418f8889111a 0x16dc1068e5f07ba 0x25f400d84b90016 0x26cc00189df011a) (w 0x259c09a8f0b139a 0x27040088a6513ae 0x259c00b80d3002e 0x464b380170136))) (q (q (w 0x7e005831f1e35 0x8e005800301bd 0x38c01480510019 0x126c7ec82190c46) (w 0x20c2568b67156e 0xdda006c575016a 0x221c508804305f6 0x1413389110792)) (q (w 0x2bd44f540278016 0xe2c5028a17005a 0x12742da881d07fe 0x3cc43f8f8503fa) (w 0x344be80a7004e 0x114400f844f129e 0x1ac41338a0104e2 0x4109813d13ca)))) (q (q (q (w 0x4401189df1366 0x275c001800b002e 0x8e08389ea801b 0x38401084430049) (w 0x1d2c05c80b50106 0x106c00740218016 0x1e0c09885750042 0x2c00b800d0046)) (q (w 0x253c02f8110801b 0x81447f800b1a26 0x39c4f2810f0d5e 0x4c00087d90cca) (w 0x440b489b300ce 0x342b78017016a 0x27040068017029e 0x202007c519001b))) (q (q (w 0x397c00d8019003a 0x36241ee80150b5e 0x46005800d041a 0xaf417a8e170d21) (w 0xc7c5118f3f0796 0x2c2d78e5f00be 0xa7a009c00d000a 0x165c7218da5188e)) (q (w 0x222c5498a171096 0x17c18f80131112 0x54403185508027 0x4d4089856d0e86) (w 0x22200ac0170c42 0x275c001800b0a72 0x99c6fd4015802a 0x26bc4ee897919f6))))) (q (q (q (q (w 0x66001800d0016 0x38ec4b3805f129d 0x644f289b30016 0x78468987cf0dc2) (w 0x2a4227813311fe 0x14c38f8765176e 0x3144f582e900ca 0x1f6404d87430002)) (q (w 0x40dc098860d0aca 0x5c00a8aef0d5e 0xc007800b0166 0x2c16880de801f) (w 0x4a00ac003001a 0x340058e5f0d62 0x1ac4008897c8027 0x275c2c0808d0016))) (q (q (w 0x2b40078135139a 0x7c400a89668023 0x444eb800d001e 0x1ea008c00113ca) (w 0x16044d9874501a6 0x3c0f8878302d2 0x5600680050022 0x6600580030129)) (q (w 0xbf410c8ca10051 0x253c1438cfd1a02 0x2400380cf070a 0x27b4026841b0026) (w 0x26cc05c87450262 0x16bc0b7801912ce 0x3c0f887830002 0x275c00680050016)))) (q (q (q (w 0x27940088015015a 0x3c4e640078002 0xbc00f894c8013 0x15ec33280bf0d5e) (w 0x258c09e80f712f2 0x277404d87d904ce 0x1c059800113c6 0x2c00680030012)) (q (w 0x4140034003800a 0x25f4017894e800b 0x4f407b801f0af6 0x5c3ec80bf000a) (w 0x2400382670d62 0x2794006800b0006 0x4744d940018002 0x4003857b002e))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h64 h79 h100 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u79 Z775 79),(R u32 Z1554 32),(R Z2406 u15 15)⟩,⟨⟨Z188,Z3596,Z188,Z188⟩,Z981,(R u100 Z1865 100),Z2594⟩,⟨⟨Z478,Z3791,Z478,Z478⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z601,Z3960,Z601,Z601⟩,Z1384,(R u124 (R u100 Z2269 100) 124),(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u79 Z812 79),(R u32 Z1608 32),(R u79 Z2427 79)⟩,⟨⟨(R u79 Z344 79),Z3647,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1015 u28 28),(R u37 Z1907 37),Z2639⟩,⟨⟨Z502,Z3861,Z502,Z502⟩,(R Z1205 u56 56),(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z648 79),Z4043,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u124 Z1440 124),Z2329,Z3206⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z906 u17 17),(R u100 Z1752 100),Z2477⟩,⟨⟨Z402,Z3713,Z402,Z402⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z532,Z3895,Z532,Z532⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z703,(R (R Z4120 u56 56) u120 120),Z703,Z703⟩,(R u85 Z1493 85),Z2353,Z3246⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3550,(R Z163 u36 36),(R Z163 u36 36)⟩,Z941,(R u100 Z1800 100),Z2557⟩,⟨⟨(R u65 Z449 65),Z3760,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z2806⟩,⟨⟨(R u79 Z556 79),Z3931,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1331,Z2253,(R u124 Z3103 124)⟩,⟨⟨(R u79 Z756 79),Z4146,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1518,Z2374,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,(R u32 Z1562 32),(R u79 Z2412 79)⟩,⟨⟨(R Z270 u5 5),Z3615,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z988 u81 81),(R u100 Z1869 100),Z2606⟩,⟨⟨Z486,Z3816,Z486,Z486⟩,(R u85 Z1168 85),(R u57 Z2083 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z613,Z4024,Z613,Z613⟩,Z1391,(R u37 Z2291 37),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2437⟩,⟨⟨Z365,Z3663,Z365,Z365⟩,Z1025,(R u37 Z1911 37),Z2644⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,(R (R Z1232 u96 96) u120 120),Z2150,(R u121 Z2945 121)⟩,⟨⟨(R Z669 u69 69),Z4054,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1455 21),Z2335,Z3210⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,Z1756,Z2484⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2753⟩,⟨⟨Z541,Z3907,Z541,Z541⟩,(R Z1282 u81 81),Z2200,(R u121 Z3037 121)⟩,⟨⟨Z708,Z4125,Z708,Z708⟩,(R u32 Z1503 32),Z2359,Z3258⟩⟩,⟨⟨⟨Z175,Z3566,Z175,Z175⟩,Z946,Z1810,(R Z2565 u58 58)⟩,⟨⟨Z460,Z3773,Z460,Z460⟩,(R u85 Z1112 85),Z2026,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z565,Z3938,Z565,Z565⟩,Z1338,(R u124 (R u100 Z2257 100) 124),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z762 79),Z4153,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1533,Z2379,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3403,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,(R u79 Z1591 79),Z2416⟩,⟨⟨(R Z295 u69 69),Z3620,(R Z295 u69 69),(R Z295 u69 69)⟩,Z995,(R u37 Z1879 37),(R Z2616 u59 59)⟩,⟨⟨Z492,Z3824,Z492,Z492⟩,Z1182,(R u121 Z2102 121),(R u121 Z2933 121)⟩,⟨⟨Z617,(R (R Z4030 u56 56) u120 120),Z617,Z617⟩,Z1423,(R u101 Z2310 101),Z3186⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R u65 Z71 65),(R u65 Z71 65)⟩,Z896,Z1712,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z383,Z3670,Z383,Z383⟩,Z1038,(R u101 Z1932 101),Z2651⟩,⟨⟨Z511,Z3878,Z511,Z511⟩,(R u57 Z1239 57),Z2166,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z678,Z4058,Z678,Z678⟩,Z1470,Z2342,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R u65 Z130 65),(R u65 Z130 65)⟩,Z927,Z1782,(R u57 Z2490 57)⟩,⟨⟨Z429,Z3733,Z429,Z429⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u79 Z545 79),Z3916,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1310 u28 28) u58 58),Z2218,(R u121 Z3041 121)⟩,⟨⟨Z716,Z4132,Z716,Z716⟩,Z1510,Z2366,Z3262⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3572,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z959 u17 17),(R u100 Z1846 100),Z2580⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,(R u21 Z1131 21),Z2046,Z2851⟩,⟨⟨Z576,Z3945,Z576,Z576⟩,(R (R Z1363 u28 28) u59 59),(R u124 Z2261 124),(R u57 Z3124 57)⟩,⟨(R u79 Z766 79),Z1545,Z2383,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u79 Z805 79),Z1597,(R u79 Z2421 79)⟩,⟨⟨Z333,Z3639,Z333,Z333⟩,(R Z1010 u28 28),(R u101 Z1895 101),Z2630⟩,⟨⟨Z498,Z3835,Z498,Z498⟩,(R u32 Z1193 32),Z2117,(R u121 Z2937 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4039,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u124 Z1430 124),(R u101 Z2317 101),Z3198⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R u1 Z92 1),(R u1 Z92 1)⟩,Z901,(R (R Z1735 u33 33) u36 36),Z2464⟩,⟨⟨Z395,Z3707,Z395,Z395⟩,(R u21 Z1044 21),(R u101 Z1937 101),Z2677⟩,⟨⟨Z520,Z3882,Z520,Z520⟩,(R u57 Z1251 57),Z2170,(R u121 Z2980 121)⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,(R u85 Z1484 85),Z2346,Z3239⟩⟩,⟨⟨⟨Z147,Z3524,Z147,Z147⟩,(R Z932 u81 81),(R u100 Z1796 100),Z2541⟩,⟨⟨(R u65 Z441 65),Z3755,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),Z2799⟩,⟨⟨(R u79 Z550 79),Z3923,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1317,Z2222,(R u124 Z3099 124)⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,(R u32 Z1514 32),Z2370,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z184,Z3578,Z184,Z184⟩,Z970,(R u100 Z1854 100),Z2589⟩,⟨⟨Z473,Z3784,Z473,Z473⟩,(R u21 Z1143 21),(R u100 Z2055 100),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3953,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1367 u59 59),(R u124 Z2265 124),(R u121 Z3138 121)⟩,⟨(R u79 Z771 79),(R Z1549 u96 96),Z2390,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u79 Z776 79),(R u32 Z1557 32),(R Z2408 u15 15)⟩,⟨⟨Z247,Z3610,Z247,Z247⟩,Z982,(R u100 Z1866 100),Z2600⟩,⟨⟨Z479,Z3792,Z479,Z479⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z603,Z4017,Z603,Z603⟩,Z1388,Z2276,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,(R u32 Z1609 32),(R u79 Z2428 79)⟩,⟨⟨(R u79 Z346 79),Z3649,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1017,(R u37 Z1908 37),Z2641⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,Z1214,(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z651,(R (R Z4046 u56 56) u120 120),Z651,Z651⟩,(R Z1441 u96 96),Z2330,Z3207⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,(R u100 Z1753 100),Z2481⟩,⟨⟨Z403,Z3715,Z403,Z403⟩,(R u85 Z1066 85),Z1957,(R u124 Z2688 124)⟩,⟨⟨(R Z533 u15 15),Z3896,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u121 Z1274 121),(R (R Z2194 u44 44) u59 59),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z705,Z4122,Z705,Z705⟩,Z1496,Z2354,Z3247⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3557,(R Z164 u36 36),(R Z164 u36 36)⟩,Z943,(R u100 Z1801 100),Z2560⟩,⟨⟨(R u65 Z450 65),Z3762,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1108 85),Z2009,Z2823⟩,⟨⟨(R u79 Z557 79),Z3932,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1335,(R u100 Z2254 100),(R u124 Z3104 124)⟩,⟨⟨(R u79 Z757 79),Z4147,(R u79 Z757 79),(R u79 Z757 79)⟩,Z1519,Z2375,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z791 32),Z1566,Z2413⟩,⟨⟨Z284,Z3616,Z284,Z284⟩,Z989,(R u100 Z1870 100),Z2610⟩,⟨⟨Z488,Z3817,Z488,Z488⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2930 121)⟩,⟨⟨Z614,Z4025,Z614,Z614⟩,Z1392,Z2299,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z829 u96 96),(R (R u32 Z1630 32) u64 64),Z2439⟩,⟨⟨Z372,Z3665,Z372,Z372⟩,Z1029,(R u37 Z1912 37),Z2645⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,(R (R Z1233 u96 96) u120 120),Z2161,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z671,Z4055,Z671,Z671⟩,(R u21 Z1458 21),Z2339,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,Z1758,Z2486⟩,⟨⟨(R u1 Z408 1),Z3721,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2770⟩,⟨⟨Z542,Z3909,Z542,Z542⟩,Z1288,Z2201,(R u121 Z3038 121)⟩,⟨⟨Z710,Z4126,Z710,Z710⟩,(R u32 Z1504 32),Z2361,Z3259⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3568,(R u100 Z176 100),(R u100 Z176 100)⟩,Z954,Z1811,(R Z2566 u58 58)⟩,⟨⟨Z462,Z3774,Z462,Z462⟩,Z1128,(R (R Z2034 u36 36) u56 56),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z566,Z3939,Z566,Z566⟩,Z1339,(R u100 Z2258 100),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z763 79),(R (R Z4163 u56 56) u120 120),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1536,Z2380,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3410,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z796 32),Z1592,(R u79 Z2417 79)⟩,⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,Z996,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2618 u59 59)⟩,⟨⟨Z495,Z3825,Z495,Z495⟩,(R u32 Z1187 32),(R u121 Z2106 121),(R u121 Z2934 121)⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,(R u124 Z1424 124),(R u101 Z2311 101),Z3187⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,Z897,Z1729,(R Z2459 u64 64)⟩,⟨⟨Z391,Z3690,Z391,Z391⟩,Z1039,(R u101 Z1933 101),(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,(R u57 Z1242 57),Z2167,(R u121 Z2977 121)⟩,⟨⟨Z684,(R (R Z4061 u56 56) u120 120),Z684,Z684⟩,(R u85 Z1475 85),Z2343,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z139,Z3519,Z139,Z139⟩,Z928,Z1785,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u65 Z434 65),Z3746,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1083 21),(R u101 Z1985 101),Z2796⟩,⟨⟨Z546,Z3917,Z546,Z546⟩,(R (R Z1311 u28 28) u58 58),Z2219,(R u124 Z3091 124)⟩,⟨⟨Z717,Z4133,Z717,Z717⟩,(R u32 Z1511 32),Z2367,Z3263⟩⟩,⟨⟨⟨Z181,Z3574,Z181,Z181⟩,Z967,(R u100 Z1848 100),Z2583⟩,⟨⟨Z470,Z3780,Z470,Z470⟩,(R u21 Z1133 21),(R u100 Z2048 100),Z2852⟩,⟨⟨(R Z586 u28 28),Z3950,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1364 u28 28) u59 59),Z2262,(R Z3129 u53 53)⟩,⟨(R u79 Z767 79),Z1546,Z2385,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u79 Z807 79),(R u79 Z1598 79),(R u79 Z2424 79)⟩,⟨⟨(R u79 Z334 79),Z3641,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1011 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2632⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,Z1194,Z2135,(R u121 Z2938 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4040,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1434,(R u101 Z2320 101),Z3199⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R u1 Z102 1),(R u1 Z102 1)⟩,Z902,(R u100 Z1749 100),Z2467⟩,⟨⟨Z399,Z3708,Z399,Z399⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z521,Z3883,Z521,Z521⟩,(R Z1256 u17 17),Z2185,(R u121 Z2981 121)⟩,⟨⟨Z695,Z4115,Z695,Z695⟩,(R u85 Z1487 85),Z2347,Z3241⟩⟩,⟨⟨⟨Z149,Z3525,Z149,Z149⟩,(R Z933 u81 81),(R u100 Z1797 100),Z2548⟩,⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u79 Z551 79),Z3924,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1325,Z2250,(R u124 Z3100 124)⟩,⟨⟨Z721,Z4140,Z721,Z721⟩,(R u32 Z1515 32),Z2371,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3579,(R u100 Z185 100),(R u100 Z185 100)⟩,Z971,(R u100 Z1855 100),Z2590⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,(R u21 Z1144 21),(R Z2061 u120 120),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3954,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1369,(R u124 (R u100 Z2266 100) 124),(R u121 Z3143 121)⟩,⟨(R u79 Z772 79),(R Z1550 u96 96),Z2394,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3372,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z777,(R u32 Z1558 32),Z2409⟩,⟨⟨Z258,Z3613,Z258,Z258⟩,(R Z983 u81 81),(R u100 Z1867 100),Z2601⟩,⟨⟨Z480,Z3794,Z480,Z480⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,Z1389,(R u37 Z2278 37),Z3166⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,(R u32 (R Z1627 u28 28) 32),Z2429⟩,⟨⟨(R Z349 u69 69),Z3651,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1020,(R u37 Z1909 37),Z2642⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,Z1220,(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z656 79),Z4048,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1447,Z2332,Z3208⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,(R u100 Z1754 100),Z2482⟩,⟨⟨Z404,Z3716,Z404,Z404⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1958,(R u100 Z2689 100)⟩,⟨⟨(R Z538 u15 15),Z3900,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u121 Z1277 121),(R (R Z2195 u44 44) u59 59),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z706,Z4123,Z706,Z706⟩,Z1500,Z2356,Z3252⟩⟩,⟨⟨⟨Z172,Z3563,Z172,Z172⟩,Z944,Z1808,(R Z2562 u58 58)⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,(R u85 Z1109 85),Z2011,Z2824⟩,⟨⟨Z558,Z3933,Z558,Z558⟩,Z1336,(R u124 Z2255 124),Z3105⟩,⟨⟨(R u79 Z760 79),(R (R Z4150 u56 56) u120 120),(R u79 Z760 79),(R u79 Z760 79)⟩,Z1520,Z2377,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3399,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u32 Z793 32),Z1571,Z2414⟩,⟨⟨Z287,Z3618,Z287,Z287⟩,Z990,(R u37 Z1873 37),Z2613⟩,⟨⟨Z489,Z3820,Z489,Z489⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2931 121)⟩,⟨⟨Z615,Z4026,Z615,Z615⟩,Z1393,(R u101 Z2304 101),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z377,Z3666,Z377,Z377⟩,Z1036,(R u37 Z1913 37),Z2646⟩,⟨⟨Z508,Z3875,Z508,Z508⟩,(R (R Z1234 u96 96) u120 120),Z2164,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z672,Z4056,Z672,Z672⟩,(R u21 Z1461 21),Z2340,Z3227⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3512,(R u65 Z128 65),(R u65 Z128 65)⟩,Z925,(R Z1763 u97 97),Z2487⟩,⟨⟨(R u1 Z417 1),Z3722,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1079 21),(R u37 Z1969 37),Z2771⟩,⟨⟨(R u79 Z543 79),Z3910,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1296,Z2211,(R u121 Z3039 121)⟩,⟨⟨Z714,(R (R Z4129 u56 56) u120 120),Z714,Z714⟩,Z1506,Z2362,Z3260⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3569,(R u100 Z177 100),(R u100 Z177 100)⟩,Z956,(R Z1817 u97 97),(R Z2567 u58 58)⟩,⟨⟨Z463,Z3775,Z463,Z463⟩,Z1129,(R u100 Z2042 100),Z2849⟩,⟨⟨Z567,Z3943,Z567,Z567⟩,Z1340,(R u124 Z2259 124),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z764 79),(R (R Z4164 u56 56) u120 120),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1543,Z2381,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z797 32),(R u79 Z1595 79),(R u79 Z2418 79)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3635,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1001,(R u101 Z1889 101),(R Z2619 u59 59)⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,Z1188,(R u121 Z2109 121),(R u121 Z2935 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4033,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1428,(R u101 Z2313 101),Z3188⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R u1 Z90 1),(R u1 Z90 1)⟩,Z898,Z1732,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z392,Z3691,Z392,Z392⟩,Z1040,(R u101 Z1934 101),(R u124 Z2675 124)⟩,⟨⟨Z515,Z3880,Z515,Z515⟩,(R u57 Z1245 57),Z2168,(R u121 Z2978 121)⟩,⟨⟨Z690,Z4063,Z690,Z690⟩,(R u85 Z1478 85),Z2344,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,Z929,(R (R Z1787 u33 33) u36 36),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z2797⟩,⟨⟨Z547,Z3918,Z547,Z547⟩,(R (R Z1312 u28 28) u58 58),Z2220,(R u124 Z3096 124)⟩,⟨⟨Z718,Z4134,Z718,Z718⟩,(R u32 Z1512 32),Z2368,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3575,(R u100 Z182 100),(R u100 Z182 100)⟩,Z968,(R u100 Z1852 100),Z2586⟩,⟨⟨Z471,Z3782,Z471,Z471⟩,(R u21 Z1140 21),(R u100 Z2050 100),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3951,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1365 u28 28) u59 59),(R u124 (R u100 Z2263 100) 124),(R u121 Z3132 121)⟩,⟨(R u79 Z768 79),(R Z1547 u96 96),Z2387,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u79 Z808 79),(R u79 Z1599 79),Z2425⟩,⟨⟨(R u79 Z335 79),Z3644,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1013 u28 28),Z1905,Z2633⟩,⟨⟨Z500,Z3841,Z500,Z500⟩,(R u32 Z1196 32),(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z645 79),Z4041,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u124 Z1435 124),(R u101 Z2322 101),Z3200⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,Z903,(R u100 Z1750 100),Z2469⟩,⟨⟨Z400,Z3710,Z400,Z400⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),(R u124 Z2682 124)⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,(R u121 Z1265 121),Z2188,(R u121 Z2982 121)⟩,⟨⟨Z697,Z4116,Z697,Z697⟩,(R u85 Z1488 85),Z2348,Z3242⟩⟩,⟨⟨⟨Z155,Z3545,Z155,Z155⟩,(R Z934 u81 81),(R u100 Z1798 100),Z2551⟩,⟨⟨(R u65 Z446 65),Z3758,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z554,Z3929,Z554,Z554⟩,Z1326,(R u100 Z2251 100),(R u124 Z3101 124)⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,(R u32 Z1516 32),Z2372,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3589,(R u100 Z186 100),(R u100 Z186 100)⟩,Z972,(R u100 Z1859 100),Z2591⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,(R u85 Z1156 85),Z2064,(R u57 Z2923 57)⟩,⟨⟨Z594,(R (R Z3957 u56 56) u120 120),Z594,Z594⟩,Z1372,(R u100 Z2267 100),(R u121 Z3144 121)⟩,⟨(R u79 Z773 79),(R Z1552 u96 96),Z2399,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z789 32),(R u32 Z1560 32),Z2411⟩,⟨⟨Z262,Z3614,Z262,Z262⟩,(R Z985 u81 81),(R u100 Z1868 100),Z2604⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z612,Z4023,Z612,Z612⟩,Z1390,(R u37 Z2287 37),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R u65 Z66 65),(R u65 Z66 65)⟩,Z818,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2435⟩,⟨⟨Z353,Z3661,Z353,Z353⟩,Z1023,(R u37 Z1910 37),Z2643⟩,⟨⟨Z505,Z3871,Z505,Z505⟩,(R (R Z1230 u96 96) u120 120),Z2148,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z657 79),Z4049,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u21 Z1449 21),Z2333,Z3209⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1755,Z2483⟩,⟨⟨Z405,Z3718,Z405,Z405⟩,Z1076,(R u37 Z1959 37),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u79 Z539 79),Z3902,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u121 Z1280 121),Z2197,(R u121 Z3036 121)⟩,⟨⟨Z707,Z4124,Z707,Z707⟩,(R u32 Z1501 32),Z2358,Z3257⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3564,(R u100 Z174 100),(R u100 Z174 100)⟩,Z945,Z1809,(R Z2563 u58 58)⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,(R u85 Z1111 85),Z2020,Z2826⟩,⟨⟨Z562,(R (R Z3936 u56 56) u120 120),Z562,Z562⟩,Z1337,Z2256,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z761 79),Z4152,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1532,Z2378,Z3321⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,(R u32 Z794 32),(R Z1579 u15 15),(R u79 Z2415 79)⟩,⟨⟨Z288,Z3619,Z288,Z288⟩,Z992,(R u37 Z1875 37),(R Z2615 u59 59)⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,Z1180,(R u121 Z2100 121),(R u121 Z2932 121)⟩,⟨⟨Z616,Z4027,Z616,Z616⟩,Z1422,(R u101 Z2307 101),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3447,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2457 u44 44)⟩,⟨⟨Z379,Z3668,Z379,Z379⟩,Z1037,(R u37 Z1915 37),Z2647⟩,⟨⟨Z509,Z3876,Z509,Z509⟩,Z1235,Z2165,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z675,Z4057,Z675,Z675⟩,(R u21 Z1462 21),Z2341,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1765,Z2488⟩,⟨⟨(R u1 Z421 1),Z3724,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u79 Z544 79),(R (R Z3914 u56 56) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1309 u28 28),Z2217,(R u121 Z3040 121)⟩,⟨⟨Z715,Z4131,Z715,Z715⟩,Z1507,Z2365,Z3261⟩⟩,⟨⟨⟨Z178,Z3570,Z178,Z178⟩,(R Z957 u17 17),(R u100 Z1845 100),Z2579⟩,⟨⟨Z465,Z3776,Z465,Z465⟩,(R u21 Z1130 21),(R u100 Z2044 100),Z2850⟩,⟨⟨Z570,Z3944,Z570,Z570⟩,Z1341,(R u100 Z2260 100),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z765 79),Z4167,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1544,Z2382,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u79 Z804 79),(R u79 Z1596 79),Z2420⟩,⟨⟨(R u79 Z331 79),Z3637,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1008,(R u101 Z1891 101),(R Z2620 u59 59)⟩,⟨⟨Z497,Z3833,Z497,Z497⟩,(R u32 Z1190 32),(R Z2112 u97 97),(R u121 Z2936 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4034,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u124 Z1429 124),(R u101 Z2316 101),Z3197⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R u1 Z91 1),(R u1 Z91 1)⟩,Z899,(R (R Z1734 u33 33) u36 36),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z394,Z3696,Z394,Z394⟩,Z1041,(R u101 Z1936 101),(R u100 Z2676 100)⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,(R u57 Z1248 57),Z2169,(R u121 Z2979 121)⟩,⟨⟨Z693,Z4064,Z693,Z693⟩,(R u85 Z1482 85),Z2345,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z146,Z3522,Z146,Z146⟩,(R Z930 u81 81),(R (R Z1788 u33 33) u36 36),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u65 Z440 65),Z3752,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1086 21),(R u101 Z1987 101),Z2798⟩,⟨⟨Z548,Z3922,Z548,Z548⟩,(R (R Z1314 u28 28) u58 58),Z2221,(R u124 Z3097 124)⟩,⟨⟨Z719,(R (R Z4137 u56 56) u120 120),Z719,Z719⟩,(R u32 Z1513 32),Z2369,Z3293⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3577,(R u100 Z183 100),(R u100 Z183 100)⟩,Z969,(R u100 Z1853 100),Z2588⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,(R u21 Z1142 21),Z2052,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3952,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R u100 Z2264 100),(R u121 Z3137 121)⟩,⟨(R u79 Z769 79),(R Z1548 u96 96),Z2388,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u79 Z810 79),(R Z1601 u96 96),(R u79 Z2426 79)⟩,⟨⟨Z336,Z3645,Z336,Z336⟩,(R Z1014 u28 28),(R u37 Z1906 37),Z2636⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,(R u32 Z1199 32),(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z647 79),Z4042,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u124 Z1436 124),Z2325,Z3205⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z904 u17 17),(R u100 Z1751 100),Z2471⟩,⟨⟨Z401,Z3712,Z401,Z401⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u100 Z2683 100)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z702,Z4117,Z702,Z702⟩,(R u85 Z1490 85),Z2349,Z3245⟩⟩,⟨⟨⟨Z158,Z3546,Z158,Z158⟩,Z936,(R u100 Z1799 100),Z2553⟩,⟨⟨(R u65 Z447 65),Z3759,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u79 Z555 79),Z3930,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1328,(R u124 Z2252 124),(R u124 Z3102 124)⟩,⟨⟨Z723,(R (R Z4144 u56 56) u120 120),Z723,Z723⟩,Z1517,Z2373,Z3317⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3591,(R u100 Z187 100),(R u100 Z187 100)⟩,Z980,(R u100 Z1860 100),Z2593⟩,⟨⟨Z476,Z3789,Z476,Z476⟩,(R u85 Z1157 85),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,Z1375,(R u124 Z2268 124),(R u121 Z3150 121)⟩,⟨(R u79 Z774 79),Z1553,(R Z2404 u15 15),Z3352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
